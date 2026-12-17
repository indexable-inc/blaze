//! Two dialects, the one home of each (`tools/homes.txt`): this module's, for cargo's
//! `workspace.members`, and [`path`]'s, for gitignore and a package's declared file patterns,
//! where no wildcard crosses a `/` and `**` is whole segments.
//!
//! Unix shell patterns as cargo reads `workspace.members`: glob 0.3's syntax, its matches and
//! its errors under its default options (case-sensitive, `*` and `?` match a `/`, a leading `.`
//! is matched by a wildcard), and [`glob`], the walk that expands one over a [`Tree`] in glob's
//! order. `?` is one character, `*` any run, `**` a whole component of any depth, `[ab]`,
//! `[a-z]` and `[!ab]` one character in or out of a class (`[]]` and `[!]]` hold `]`).
//!
//! Matching consumes fixed ends once. Between stars it uses a single row of a table over
//! (token, character) positions, bounded by O(pattern length × text length) without backtracking.
//!
//! A [`Pattern`] is a core: it borrows its text and keeps its tokens, and the table a match
//! fills, in the allocator it was made in ([`Pattern::new_in`]). [`glob_in`] and [`Tree`] are
//! sans-IO cores over `&str` paths, [`blaze_own::String`] and [`blaze_own::Vec`] in the caller's
//! explicit allocator `A`.

#![no_std]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

#[cfg(test)]
extern crate std;

#[cfg(test)]
mod tests;

pub mod path;
pub use path::{PathPattern, PathPatternError};

use core::alloc::Allocator;
use core::fmt;

use blaze_own::{BTreeMap, BTreeSet, String as OwnString, Vec as OwnVec};

#[inline]
fn is_separator(c: char) -> bool {
    c == '/' || c == '\\'
}

/// Why a pattern does not parse, as glob says it: `Pattern syntax error near position {pos}:
/// {msg}`, `pos` a character index.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PatternError {
    pub pos: usize,
    pub refusal: Refusal,
}

/// What is wrong at [`PatternError::pos`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// Three or more `*` in a row.
    Wildcards,
    /// `**` that is not a whole component.
    RecursiveWildcards,
    /// A `[` that opens no class.
    InvalidRange,
}

impl Refusal {
    /// glob's message.
    pub fn message(self) -> &'static str {
        match self {
            Refusal::Wildcards => "wildcards are either regular `*` or recursive `**`",
            Refusal::RecursiveWildcards => "recursive wildcards must form a single path component",
            Refusal::InvalidRange => "invalid range pattern",
        }
    }
}

impl fmt::Display for PatternError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Pattern syntax error near position {}: {}", self.pos, self.refusal.message())
    }
}

impl core::error::Error for PatternError {}

#[derive(Clone, Debug)]
enum Token<A: Allocator> {
    Char(char),
    AnyChar,
    AnySequence,
    /// `**`, with the separator after it when one followed.
    AnyRecursiveSequence,
    AnyWithin(OwnVec<Class, A>),
    AnyExcept(OwnVec<Class, A>),
}

impl<A: Allocator> Token<A> {
    fn variable(&self) -> bool {
        matches!(self, Self::AnySequence | Self::AnyRecursiveSequence)
    }

    fn takes(&self, c: char) -> bool {
        match self {
            Self::Char(it) => *it == c,
            Self::AnyChar => true,
            Self::AnyWithin(classes) => Class::holds(classes, c),
            Self::AnyExcept(classes) => !Class::holds(classes, c),
            Self::AnySequence | Self::AnyRecursiveSequence => false,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Class {
    One(char),
    Range(char, char),
}

impl Class {
    fn holds(classes: &[Class], c: char) -> bool {
        classes.iter().any(|it| match *it {
            Class::One(one) => one == c,
            Class::Range(first, last) => first <= c && c <= last,
        })
    }

    /// `[ab-z]`'s inside: a `-` between two characters makes a range, anywhere else it is one.
    fn parse<A: Allocator>(inside: &[char], alloc: A) -> OwnVec<Class, A> {
        let mut out = OwnVec::new_in(alloc);
        let mut remaining = inside;
        while let Some((&first, tail)) = remaining.split_first() {
            if let Some((&last, rest)) = tail.strip_prefix(&['-']).and_then(|more| more.split_first()) {
                out.push(Class::Range(first, last));
                remaining = rest;
            } else {
                out.push(Class::One(first));
                remaining = tail;
            }
        }
        out
    }
}

/// A parsed pattern: the text it was parsed from, borrowed, and its tokens in `A`.
#[derive(Clone, Debug)]
pub struct Pattern<'a, A: Allocator> {
    tokens: OwnVec<Token<A>, A>,
    original: &'a str,
    /// A `*`, `?` or `[` (glob's `has_metachars`): matching it needs a directory listed.
    meta: bool,
}

/// Equal when parsed from equal text, wherever either is allocated.
impl<A: Allocator, B: Allocator> PartialEq<Pattern<'_, B>> for Pattern<'_, A> {
    fn eq(&self, other: &Pattern<'_, B>) -> bool {
        self.original == other.original
    }
}

impl<A: Allocator> Eq for Pattern<'_, A> {}

impl<'a, A: Allocator + Clone> Pattern<'a, A> {
    /// `pattern` parsed, its tokens in `alloc` (with the characters it is read through, freed
    /// on return), or glob's error for it.
    pub fn new_in(pattern: &'a str, alloc: A) -> Result<Pattern<'a, A>, PatternError> {
        let chars: OwnVec<char, A> = {
            let mut it = OwnVec::new_in(alloc.clone());
            it.extend(pattern.chars());
            it
        };
        let mut tokens = OwnVec::new_in(alloc.clone());
        let mut meta = false;
        let mut at = 0;
        while at < chars.len() {
            match chars[at] {
                '?' => {
                    meta = true;
                    tokens.push(Token::AnyChar);
                    at += 1;
                }
                '*' => {
                    meta = true;
                    let first = at;
                    while at < chars.len() && chars[at] == '*' {
                        at += 1;
                    }
                    match at - first {
                        1 => tokens.push(Token::AnySequence),
                        2 => {
                            // `**` is a whole component: after a separator or at the start, and
                            // before a separator (taken with it) or at the end.
                            if !(first == 0 || is_separator(chars[first - 1])) {
                                return Err(PatternError { pos: first - 1, refusal: Refusal::RecursiveWildcards });
                            }
                            if at < chars.len() && is_separator(chars[at]) {
                                at += 1;
                            } else if at != chars.len() {
                                return Err(PatternError { pos: at, refusal: Refusal::RecursiveWildcards });
                            }
                            // Adjacent recursive components match exactly the same runs as one.
                            if !matches!(tokens.last(), Some(Token::AnyRecursiveSequence)) {
                                tokens.push(Token::AnyRecursiveSequence);
                            }
                        }
                        _ => return Err(PatternError { pos: first + 2, refusal: Refusal::Wildcards }),
                    }
                }
                '[' => {
                    meta = true;
                    // The class's first character may be `]`, so the closing one is looked for
                    // from the one after it.
                    let negated = at + 1 < chars.len() && chars[at + 1] == '!';
                    let (from, least) = if negated { (at + 2, at + 4) } else { (at + 1, at + 3) };
                    let close = (least <= chars.len())
                        .then(|| chars[from + 1..].iter().position(|it| *it == ']'))
                        .flatten();
                    let Some(close) = close.map(|it| from + 1 + it) else {
                        return Err(PatternError { pos: at, refusal: Refusal::InvalidRange });
                    };
                    let classes = Class::parse(&chars[from..close], alloc.clone());
                    tokens.push(if negated { Token::AnyExcept(classes) } else { Token::AnyWithin(classes) });
                    at = close + 1;
                }
                c => {
                    tokens.push(Token::Char(c));
                    at += 1;
                }
            }
        }
        Ok(Pattern { tokens, original: pattern, meta })
    }

    /// The text it was parsed from.
    pub fn as_str(&self) -> &'a str {
        self.original
    }

    /// Whether it has a `*`, `?` or `[`.
    pub fn has_metachars(&self) -> bool {
        self.meta
    }

    /// Fixed ends and patterns with at most one star token need no scratch allocation.
    pub fn matches(&self, text: &str) -> bool {
        if !self.meta {
            return self.original == text;
        }
        if !self.original.contains(['?', '[']) && !self.original.contains("**") {
            return path::literal_runs(self.original, text);
        }
        let mut chars = text.chars();
        let mut tokens = self.tokens.as_slice();
        while let Some((first, rest)) = tokens.split_first() {
            if first.variable() {
                break;
            }
            if !chars.next().is_some_and(|c| first.takes(c)) {
                return false;
            }
            tokens = rest;
        }
        let mut anchored = false;
        while let Some((last, rest)) = tokens.split_last() {
            if last.variable() {
                break;
            }
            if !chars.next_back().is_some_and(|c| last.takes(c)) {
                return false;
            }
            anchored = true;
            tokens = rest;
        }
        let middle = chars.as_str();
        let Some((last, rest)) = tokens.split_last() else {
            return middle.is_empty();
        };
        // A trailing ** can take the whole remaining text. Before a fixed suffix
        // it may stop only at its start or just after a separator.
        let free_end = !anchored || matches!(last, Token::AnySequence) || middle.ends_with(is_separator);
        if rest.is_empty() {
            return free_end || middle.is_empty();
        }
        // At UTF-8 boundaries row[p] says whether the processed tokens match
        // middle[p..]. Fold stars right to left and fixed tokens left to right
        // so each update still reads its predecessor's value.
        let n = middle.len();
        let mut row = OwnVec::new_in(self.tokens.allocator().clone());
        row.resize(n + 1, free_end);
        row[n] = true;
        for token in rest.iter().rev() {
            match token {
                Token::AnySequence | Token::AnyRecursiveSequence => {
                    let mut any = !anchored && row[n];
                    let mut next = n;
                    for (p, c) in middle.char_indices().rev() {
                        let matched = row[next];
                        row[next] |= any;
                        if matches!(token, Token::AnySequence) || is_separator(c) {
                            any |= matched;
                        }
                        next = p;
                    }
                    row[0] |= any;
                }
                Token::Char(_) | Token::AnyChar | Token::AnyWithin(_) | Token::AnyExcept(_) => {
                    for (p, c) in middle.char_indices() {
                        row[p] = row[p + c.len_utf8()] && token.takes(c);
                    }
                    row[n] = false;
                }
            }
        }
        row[0]
    }

    /// Whether its first token is a literal `.`, so that it may match `.` and `..`.
    fn leading_dot(&self) -> bool {
        matches!(self.tokens.first(), Some(Token::Char('.')))
    }

    fn recursive(&self) -> bool {
        self.tokens.len() == 1 && matches!(self.tokens.first(), Some(Token::AnyRecursiveSequence))
    }
}

impl<A: Allocator> fmt::Display for Pattern<'_, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.original)
    }
}

/// What [`glob_in`] walks: a tree of directories, read through this.
pub trait Tree<A: Allocator> {
    /// Error returned when a directory cannot be listed.
    type Error;

    /// Whether anything is at `path` (a dangling link counts, as glob's `symlink_metadata`).
    fn exists(&self, path: &str) -> bool;
    /// Whether `path` is a directory, following links.
    fn is_dir(&self, path: &str) -> bool;
    /// The names in a directory, sorted, each with whether it is a directory (not following a
    /// link); names that are not UTF-8 are left out.
    fn list(&self, path: &str, alloc: A) -> Result<OwnVec<(OwnString<A>, bool), A>, Self::Error>;
}

/// A directory of a pattern that could not be listed, as glob says it.
#[derive(Debug)]
pub struct GlobError<E, A: Allocator> {
    pub path: OwnString<A>,
    pub error: E,
}

impl<E: fmt::Display, A: Allocator> fmt::Display for GlobError<E, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "attempting to read `{}` resulted in an error: {}", self.path, self.error)
    }
}

impl<E: core::error::Error + 'static, A: Allocator + fmt::Debug> core::error::Error
    for GlobError<E, A>
{
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        Some(&self.error)
    }
}

/// Keep both matched prefixes and untested directory entries on the worklist.
/// Even a chain of literal `./` components can be arbitrarily deep.
enum Todo<A: Allocator> {
    Expand { parent: Prefix, name: OwnString<A>, dir: bool, at: usize },
    Match { parent: Prefix, name: OwnString<A>, dir: bool, at: usize },
}

/// Splits `pattern` into `(scope, rest)`:
/// - `"/w/m/*"` -> `("/", "w/m/*")`
/// - `"/"` -> `("/", "")`
/// - `"C:/w/m"` -> `("C:/", "w/m")`
/// - `"crates/*"` -> `(".", "crates/*")`
fn split_root(pattern: &str) -> (&str, &str, bool) {
    let bytes = pattern.as_bytes();
    // Optional drive prefix (`X:/` or `X:\`).
    let mut prefix = 0;
    if bytes.len() >= 2 && bytes[0].is_ascii_alphabetic() && bytes[1] == b':' {
        prefix = 2;
    }
    let mut sep_end = prefix;
    while sep_end < bytes.len() && (bytes[sep_end] == b'/' || bytes[sep_end] == b'\\') {
        sep_end += 1;
    }
    if sep_end > 0 {
        let scope_end = if sep_end > prefix { prefix + 1 } else { prefix };
        (&pattern[..scope_end], &pattern[sep_end..], true)
    } else {
        (".", pattern, false)
    }
}

#[derive(Clone, Copy)]
struct Prefix {
    len: usize,
    id: usize,
}

/// DFS keeps the parent prefix live until its last child has been popped.
/// With multiple globstars, intern edges so recording all visited prefixes
/// of a long chain costs linear space instead of storing each path in full.
struct WalkPath<A: Allocator> {
    text: OwnString<A>,
    id: usize,
    edges: Option<BTreeMap<(usize, OwnString<A>), usize, A>>,
}

impl<A: Allocator + Clone> WalkPath<A> {
    fn prefix(&self) -> Prefix {
        Prefix { len: self.text.len(), id: self.id }
    }

    fn descend(&mut self, parent: Prefix, name: &str) {
        self.text.truncate(parent.len);
        if parent.len != 0 && !self.text.ends_with(is_separator) {
            self.text.push('/');
        }
        self.text.push_str(name);
        if let Some(edges) = &mut self.edges {
            let key = (parent.id, OwnString::from_str_in(name, self.text.allocator().clone()));
            let next = edges.len() + 1;
            self.id = *edges.entry(key).or_insert(next);
        }
    }
}

/// The paths of `tree` that `pattern` matches, in glob's (alphabetical) order, with a
/// [`GlobError`] for each directory that could not be listed: glob 0.3's `glob_with` and
/// `fill_todo` under its default options, all allocations in `alloc`.
/// If several partitions of a path among recursive wildcards reach the same
/// directory at the same wildcard, only its first expansion contributes results.
/// A directory link can match and be followed by a finite pattern component.
/// Recursive `**` descent uses only directories reported directly by [`Tree::list`]
/// so a link back to an ancestor cannot keep the same wildcard active forever.
pub fn glob_in<A: Allocator + Clone, T: Tree<A>>(
    tree: &T,
    pattern: &str,
    alloc: A,
) -> Result<OwnVec<Result<OwnString<A>, GlobError<T::Error, A>>, A>, PatternError> {
    Pattern::new_in(pattern, alloc.clone())?;
    let (scope_str, rest, has_root) = split_root(pattern);

    let mut parts = OwnVec::new_in(alloc.clone());
    let mut first_recursive = usize::MAX;
    let mut overlapping = false;
    for component in rest.split_terminator(is_separator) {
        if component.is_empty() {
            continue;
        }
        if component == "**" {
            if parts.last().is_some_and(Pattern::recursive) {
                continue;
            }
            overlapping = first_recursive != usize::MAX;
            first_recursive = first_recursive.min(parts.len());
        }
        parts.push(Pattern::new_in(component, alloc.clone())?);
    }
    if has_root && rest.is_empty() {
        parts.push(Pattern::new_in("", alloc.clone())?);
    }
    let require_dir = pattern.chars().next_back().is_some_and(is_separator);

    let mut path = WalkPath {
        text: OwnString::from_str_in(scope_str, alloc.clone()),
        id: 0,
        edges: overlapping.then(|| BTreeMap::new_in(alloc.clone())),
    };
    let mut out = OwnVec::new_in(alloc.clone());
    let mut todo = OwnVec::new_in(alloc.clone());
    let mut expanded = BTreeSet::new_in(alloc.clone());
    let mut step = (!parts.is_empty()).then(|| (0, tree.is_dir(scope_str)));
    loop {
        if let Some((at, dir)) = step.take() {
            if at == parts.len() {
                if !require_dir || dir {
                    out.push(Ok(path.text.clone()));
                }
            } else {
                let part = &parts[at];
                let parent = if path.text.as_str() == "." { Prefix { len: 0, id: 0 } } else { path.prefix() };
                if !part.meta {
                    let s = part.as_str();
                    path.descend(parent, s);
                    let special = s == "." || s == "..";
                    if (special && dir) || (!special && tree.exists(path.text.as_str())) {
                        step = Some((at + 1, tree.is_dir(path.text.as_str())));
                        continue;
                    }
                } else if dir {
                    // Only a second ** can reach the same directory at the same
                    // pattern position through different partitions of a path.
                    let overlap = at > first_recursive && part.recursive();
                    if !overlap || expanded.insert((at, path.id)) {
                        match tree.list(path.text.as_str(), alloc.clone()) {
                            Ok(names) => {
                                for (name, dir) in names.into_iter().rev() {
                                    todo.push(Todo::Match { parent, name, dir, at });
                                }
                                if part.leading_dot() {
                                    for special in [".", ".."] {
                                        if part.matches(special) {
                                            todo.push(Todo::Expand {
                                                parent: path.prefix(),
                                                dir: false,
                                                name: OwnString::from_str_in(special, alloc.clone()),
                                                at: at + 1,
                                            });
                                        }
                                    }
                                }
                            }
                            Err(error) => out.push(Err(GlobError { path: path.text.clone(), error })),
                        }
                    }
                }
            }
        }
        let Some(next) = todo.pop() else { break };
        match next {
            Todo::Expand { parent, name, dir, at } => {
                path.descend(parent, name.as_str());
                step = Some((at, dir || tree.is_dir(path.text.as_str())));
            }
            Todo::Match { parent, name, dir: listed_dir, at } => {
                path.descend(parent, name.as_str());
                let dir = listed_dir || tree.is_dir(path.text.as_str());
                if parts[at].recursive() {
                    // Schedule the deeper walk first so the zero-depth match
                    // runs before it. A final ** emits only directories.
                    let matches_next = parts.get(at + 1).is_some_and(|part| part.matches(name.as_str()));
                    if listed_dir {
                        todo.push(Todo::Expand { parent, name, dir, at });
                    }
                    if at + 1 == parts.len() {
                        if dir {
                            out.push(Ok(path.text.clone()));
                        }
                    } else if matches_next {
                        step = Some((at + 2, dir));
                    }
                } else if parts[at].matches(name.as_str()) {
                    step = Some((at + 1, dir));
                }
            }
        }
    }
    Ok(out)
}
