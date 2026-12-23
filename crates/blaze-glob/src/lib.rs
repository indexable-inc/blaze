//! Two dialects, the one home of each (`tools/homes.txt`): this module's, for cargo's
//! `workspace.members`, and [`path`]'s, for gitignore and a package's declared file patterns,
//! where no wildcard crosses a `/` and `**` is whole segments.
//!
//! Unix shell patterns as cargo reads `workspace.members`: glob 0.3's syntax, its matches and
//! its errors under its default options (case-sensitive, `*` and `?` match a `/`, a leading `.`
//! is matched by a wildcard), and [`glob_in`], the walk that expands one over a [`Tree`] in glob's
//! order. `?` is one character, `*` any run, `**` a whole component of any depth, `[ab]`,
//! `[a-z]` and `[!ab]` one character in or out of a class (`[]]` and `[!]]` hold `]`).
//!
//! Matching consumes fixed ends once. Between stars it uses a single row of a table over
//! (token, character) positions, bounded by O(pattern length × text length) without backtracking.
//!
//! A [`Pattern`] is a core: it borrows its text and keeps its tokens, and the table a match
//! fills, in the allocator it was made in ([`Pattern::new_in`]). [`glob_in`] and [`Tree`] are
//! sans-IO cores over `&str` paths and capability-allocated strings and vectors.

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
mod tests;

pub mod path;
pub use path::{PathPattern, PathPatternError};

use core::alloc::Allocator;
use core::fmt;
use core::ops::Range;

use blaze_own::{Alloc, AllocFailure, DropWith, Erased, LinearGuard, cap, replace_linear};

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

// Standalone patterns preserve their syntax-only error contract. A walk can
// also report allocator refusal, including while parsing each component.
trait ParseError: From<PatternError> {
    fn push<T>(out: &mut cap::Vec<T>, value: T) -> Result<(), Self> using alloc: Alloc<'_>;
}

impl ParseError for PatternError {
    fn push<T>(out: &mut cap::Vec<T>, value: T) -> Result<(), Self> using alloc: Alloc<'_> {
        out.push(value);
        Ok(())
    }
}

impl ParseError for WalkError {
    fn push<T>(out: &mut cap::Vec<T>, value: T) -> Result<(), Self> using alloc: Alloc<'_> {
        out.try_push(value).map_err(|failure| Self::Alloc(failure.why))
    }
}

#[derive(Clone, Debug)]
enum Token {
    Char(char),
    AnyChar,
    AnySequence,
    /// `**`, with the separator after it when one followed.
    AnyRecursiveSequence,
    AnyWithin(Range<usize>),
    AnyExcept(Range<usize>),
}

impl Token {
    fn variable(&self) -> bool {
        matches!(self, Self::AnySequence | Self::AnyRecursiveSequence)
    }

    fn takes(&self, c: char, classes: &[Class]) -> bool {
        match self {
            Self::Char(it) => *it == c,
            Self::AnyChar => true,
            Self::AnyWithin(range) => classes.get(range.clone()).is_some_and(|set| Class::holds(set, c)),
            Self::AnyExcept(range) => classes.get(range.clone()).is_some_and(|set| !Class::holds(set, c)),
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
    fn parse<E: ParseError>(
        inside: &[char],
        out: &mut cap::Vec<Class>,
    ) -> Result<Range<usize>, E> using alloc: Alloc<'_> {
        let start = out.len();
        let mut remaining = inside;
        while let Some((&first, tail)) = remaining.split_first() {
            let class = if let Some((&last, rest)) = tail.strip_prefix(&['-']).and_then(|more| more.split_first()) {
                remaining = rest;
                Class::Range(first, last)
            } else {
                remaining = tail;
                Class::One(first)
            };
            E::push(out, class)?;
        }
        Ok(start..out.len())
    }
}

/// A parsed pattern: the text it was parsed from, borrowed, and its tokens in `A`.
#[derive(Debug)]
pub struct Pattern<'a, A: Allocator> {
    storage: A,
    tokens: cap::Vec<Token>,
    // All class tokens index one contiguous table, including after cloning.
    classes: cap::Vec<Class>,
    original: &'a str,
    /// A `*`, `?` or `[` (glob's `has_metachars`): matching it needs a directory listed.
    meta: bool,
}

impl<A: Allocator> Drop for Pattern<'_, A> {
    fn drop(&mut self) {
        replace_linear(&mut self.tokens, cap::Vec::new()).drop_with_fn(&self.storage, drop);
        replace_linear(&mut self.classes, cap::Vec::new()).drop_with_fn(&self.storage, drop);
    }
}

impl<A: Allocator + Clone> Clone for Pattern<'_, A> {
    fn clone(&self) -> Self {
        let mut copy = Self::empty(self.original, self.storage.clone());
        let erased = Erased::new(&copy.storage);
        with alloc = erased.handle() {
            for token in self.tokens.as_slice() {
                copy.tokens.push(token.clone());
            }
            copy.classes.extend_from_slice(self.classes.as_slice());
        };
        copy.meta = self.meta;
        copy
    }
}

/// Equal when parsed from equal text, wherever either is allocated.
impl<A: Allocator, B: Allocator> PartialEq<Pattern<'_, B>> for Pattern<'_, A> {
    fn eq(&self, other: &Pattern<'_, B>) -> bool {
        self.original == other.original
    }
}

impl<A: Allocator> Eq for Pattern<'_, A> {}

impl<'a, A: Allocator + Clone> Pattern<'a, A> {
    fn empty(original: &'a str, storage: A) -> Self {
        Self { storage, tokens: cap::Vec::new(), classes: cap::Vec::new(), original, meta: false }
    }

    /// `pattern` parsed, its tokens in `alloc` (with the characters it is read through, freed
    /// on return), or glob's error for it.
    pub fn new_in(pattern: &'a str, alloc: A) -> Result<Pattern<'a, A>, PatternError> {
        Self::parse_in::<PatternError>(pattern, alloc)
    }

    fn parse_in<E: ParseError>(pattern: &'a str, alloc: A) -> Result<Self, E> {
        let mut parsed = Self::empty(pattern, alloc);
        let erased = Erased::new(&parsed.storage);
        parsed.meta = with alloc = erased.handle() {
            Self::parse::<E>(pattern, &mut parsed.tokens, &mut parsed.classes)?
        };
        Ok(parsed)
    }

    fn parse<E: ParseError>(
        pattern: &str,
        tokens: &mut cap::Vec<Token>,
        classes: &mut cap::Vec<Class>,
    ) -> Result<bool, E> using alloc: Alloc<'_> {
        let mut chars = LinearGuard::new(cap::Vec::new(), move |v| v.drop_with(alloc));
        for ch in pattern.chars() {
            E::push(&mut chars, ch)?;
        }
        let chars = chars.as_slice();
        let mut meta = false;
        // All cursor advances consume characters of this slice, whose length fits isize.
        let mut at = 0usize;
        while let Some(&ch) = chars.get(at) {
            let first = at;
            at = at.saturating_add(1);
            let token = match ch {
                '?' => {
                    meta = true;
                    Token::AnyChar
                }
                '*' => {
                    meta = true;
                    while chars.get(at) == Some(&'*') {
                        at = at.saturating_add(1);
                    }
                    match at.saturating_sub(first) {
                        1 => Token::AnySequence,
                        2 => {
                            // `**` is a whole component: after a separator or at the start, and
                            // before a separator (taken with it) or at the end.
                            if let Some(pos) = first.checked_sub(1) {
                                if !chars.get(pos).copied().is_some_and(is_separator) {
                                    return Err(E::from(PatternError { pos, refusal: Refusal::RecursiveWildcards }));
                                }
                            }
                            if chars.get(at).copied().is_some_and(is_separator) {
                                at = at.saturating_add(1);
                            } else if at != chars.len() {
                                return Err(E::from(PatternError { pos: at, refusal: Refusal::RecursiveWildcards }));
                            }
                            // Adjacent recursive components match exactly the same runs as one.
                            if matches!(tokens.last(), Some(Token::AnyRecursiveSequence)) {
                                continue;
                            }
                            Token::AnyRecursiveSequence
                        }
                        _ => return Err(E::from(PatternError { pos: first.saturating_add(2), refusal: Refusal::Wildcards })),
                    }
                }
                '[' => {
                    meta = true;
                    // The class's first character may be `]`, so the closing one is looked for
                    // from the one after it.
                    let negated = chars.get(at) == Some(&'!');
                    let from = at.saturating_add(usize::from(negated));
                    let invalid = PatternError { pos: first, refusal: Refusal::InvalidRange };
                    let tail = chars.get(from.saturating_add(1)..).ok_or(invalid)?;
                    let offset = tail.iter().position(|it| *it == ']').ok_or(invalid)?;
                    let close = from.saturating_add(1).saturating_add(offset);
                    let range = Class::parse::<E>(chars.get(from..close).ok_or(invalid)?, classes)?;
                    at = close.saturating_add(1);
                    if negated { Token::AnyExcept(range) } else { Token::AnyWithin(range) }
                }
                c => Token::Char(c),
            };
            E::push(tokens, token)?;
        }
        Ok(meta)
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
        match self.match_with(text, |a, n, value| {
            Ok::<_, core::convert::Infallible>(with alloc = a { cap::Vec::from_elem(value, n) })
        }) {
            Ok(found) => found,
            Err(never) => match never {},
        }
    }

    fn try_matches(&self, text: &str) -> Result<bool, AllocFailure> {
        self.match_with(text, |a, n, value| with alloc = a { cap::Vec::try_from_elem(value, n) })
    }

    fn match_with<E>(
        &self,
        text: &str,
        make_row: impl FnOnce(Alloc<'_>, usize, bool) -> Result<cap::Vec<bool>, E>,
    ) -> Result<bool, E> {
        if !self.meta {
            return Ok(self.original == text);
        }
        if !self.original.contains(['?', '[']) && !self.original.contains("**") {
            return Ok(path::literal_runs(self.original, text));
        }
        let mut chars = text.chars();
        let mut tokens = self.tokens.as_slice();
        while let Some((first, rest)) = tokens.split_first() {
            if first.variable() {
                break;
            }
            if !chars.next().is_some_and(|c| first.takes(c, &self.classes)) {
                return Ok(false);
            }
            tokens = rest;
        }
        let mut anchored = false;
        while let Some((last, rest)) = tokens.split_last() {
            if last.variable() {
                break;
            }
            if !chars.next_back().is_some_and(|c| last.takes(c, &self.classes)) {
                return Ok(false);
            }
            anchored = true;
            tokens = rest;
        }
        let middle = chars.as_str();
        let Some((last, rest)) = tokens.split_last() else {
            return Ok(middle.is_empty());
        };
        // A trailing ** can take the whole remaining text. Before a fixed suffix
        // it may stop only at its start or just after a separator.
        let free_end = !anchored || matches!(last, Token::AnySequence) || middle.ends_with(is_separator);
        if rest.is_empty() {
            return Ok(free_end || middle.is_empty());
        }
        // One cell per character boundary, including the empty suffix.
        // Scan backwards, keeping the previous value of the next cell.
        let erased = Erased::new(&self.storage);
        let row = make_row(erased.handle(), middle.chars().count().saturating_add(1), free_end)?;
        let mut row = LinearGuard::new(row, |v| v.drop_with_fn(&self.storage, drop));
        let Some(end) = row.last_mut() else { return Ok(false) };
        *end = true;
        for token in rest.iter().rev() {
            match token {
                Token::AnySequence | Token::AnyRecursiveSequence => {
                    let Some((first, tail)) = row.as_mut_slice().split_first_mut() else { return Ok(false) };
                    let mut any = !anchored && tail.last().copied().unwrap_or(*first);
                    for (cell, c) in tail.iter_mut().rev().zip(middle.chars().rev()) {
                        let matched = *cell;
                        *cell |= any;
                        if matches!(token, Token::AnySequence) || is_separator(c) {
                            any |= matched;
                        }
                    }
                    *first |= any;
                }
                Token::Char(_) | Token::AnyChar | Token::AnyWithin(_) | Token::AnyExcept(_) => {
                    let Some((last, head)) = row.as_mut_slice().split_last_mut() else { return Ok(false) };
                    let mut next = core::mem::replace(last, false);
                    for (cell, c) in head.iter_mut().rev().zip(middle.chars().rev()) {
                        next = core::mem::replace(cell, next && token.takes(c, &self.classes));
                    }
                }
            }
        }
        Ok(row.first() == Some(&true))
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
pub trait Tree {
    /// Error returned when a directory cannot be listed.
    type Error;

    /// Whether anything is at `path` (a dangling link counts, as glob's `symlink_metadata`).
    fn exists(&self, path: &str) -> bool;
    /// Whether `path` is a directory, following links.
    fn is_dir(&self, path: &str) -> bool;
    /// The names in a directory, sorted, each with whether it is a directory (not following a
    /// link); names that are not UTF-8 are left out.
    /// Allocate the listing and its names in the supplied capability. The walker
    /// consumes the entries from the back to preserve sorted DFS order.
    fn list(&self, path: &str) -> Result<cap::Vec<DirEntry>, Self::Error> using alloc: Alloc<'_>;
}

/// A directory entry, with directory status determined without following links.
#[blaze::linear]
pub struct DirEntry {
    pub name: cap::String,
    pub dir: bool,
}

impl<'a> DropWith<Alloc<'a>> for DirEntry {
    fn drop_with(self, alloc: Alloc<'a>) {
        self.name.drop_with(alloc);
    }
}

/// Failures of the walk itself. Directory-specific failures stay on their entries.
#[derive(Debug)]
pub enum WalkError {
    Pattern(PatternError),
    Alloc(AllocFailure),
}

impl fmt::Display for WalkError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Pattern(error) => fmt::Display::fmt(error, f),
            Self::Alloc(error) => write!(f, "glob traversal allocation failed: {error}"),
        }
    }
}

impl core::error::Error for WalkError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Pattern(error) => Some(error),
            Self::Alloc(error) => Some(error),
        }
    }
}

impl From<PatternError> for WalkError {
    fn from(error: PatternError) -> Self {
        Self::Pattern(error)
    }
}

impl From<AllocFailure> for WalkError {
    fn from(error: AllocFailure) -> Self {
        Self::Alloc(error)
    }
}

/// The path belongs to the entry on both success and failure. Keeping it
/// outside Result lets a single teardown cover both outcomes.
#[derive(Debug)]
#[blaze::linear]
pub struct GlobEntry<E> {
    pub path: cap::String,
    /// Ok for a matched path, Err for a directory that could not be listed.
    pub status: Result<(), E>,
}

impl<'a, E> DropWith<Alloc<'a>> for GlobEntry<E> {
    fn drop_with(self, alloc: Alloc<'a>) {
        self.path.drop_with(alloc);
    }
}

/// Keep both matched prefixes and untested directory entries on the worklist.
/// Even a chain of literal `./` components can be arbitrarily deep.
enum Visit {
    Expand,
    Match,
}

#[blaze::linear]
struct Todo {
    parent: Prefix,
    entry: DirEntry,
    at: usize,
    visit: Visit,
}

impl<'a> DropWith<Alloc<'a>> for Todo {
    fn drop_with(self, alloc: Alloc<'a>) {
        self.entry.drop_with(alloc);
    }
}

/// Splits `pattern` into `(scope, rest)`:
/// - `"/w/m/*"` -> `("/", "w/m/*")`
/// - `"/"` -> `("/", "")`
/// - `"C:/w/m"` -> `("C:/", "w/m")`
/// - `"crates/*"` -> `(".", "crates/*")`
fn split_root(pattern: &str) -> (&str, &str, bool) {
    // A drive prefix and at most one following separator form the scope.
    let drive = matches!(pattern.as_bytes(), [letter, b':', ..] if letter.is_ascii_alphabetic());
    let prefix = if drive { 2usize } else { 0 };
    let Some(rest) = pattern.get(prefix..) else { return (".", pattern, false) };
    let end = prefix.saturating_add(usize::from(rest.starts_with(is_separator)));
    match pattern.get(..end) {
        Some(scope) if !scope.is_empty() => (scope, rest.trim_start_matches(is_separator), true),
        Some(_) | None => (".", pattern, false),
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
#[blaze::linear]
struct WalkPath {
    text: cap::String,
    drive_len: usize,
    id: usize,
    edges: Option<cap::BTreeMap<(usize, [u8; 16], usize), usize>>,
}

impl<'a> DropWith<Alloc<'a>> for WalkPath {
    fn drop_with(self, cx: Alloc<'a>) {
        self.text.drop_with(cx);
        if let Some(edges) = self.edges {
            edges.drop_with(cx);
        }
    }
}

impl WalkPath {
    fn prefix(&self) -> Prefix {
        Prefix { len: self.text.len(), id: self.id }
    }

    fn descend(&mut self, parent: Prefix, name: &str) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        self.text.truncate(parent.len);
        // A bare drive selects that drive's working directory. Adding a
        // separator here would silently change C:foo into C:/foo.
        // A component named "C:" under a relative root is still a directory.
        if parent.len > self.drive_len && !self.text.ends_with(is_separator) {
            self.text.try_push('/')?;
        }
        self.text.try_push_str(name)?;
        if let Some(edges) = &mut self.edges {
            // Intern bytes in fixed blocks. A final block records its exact length
            // (including zero). A continuation can never equal a directory boundary.
            let mut id = parent.id;
            let mut rest = name.as_bytes();
            loop {
                let mut bytes = [0u8; 16];
                let (block, tail): (&[u8], &[u8]) = match rest.split_at_checked(bytes.len()) {
                    Some((head, tail)) => (head, tail),
                    None => (rest, &[]),
                };
                for (slot, byte) in bytes.iter_mut().zip(block) {
                    *slot = *byte;
                }
                let key = (id, bytes, if tail.is_empty() { block.len() } else { usize::MAX });
                id = if let Some(&found) = edges.get(&key) {
                    found
                } else {
                    let next = edges.len().checked_add(1).ok_or(AllocFailure::CapacityOverflow {
                        what: "glob edges", len: edges.len(), additional: 1,
                    })?;
                    edges.try_insert(key, next).map_err(|refused| refused.why)?;
                    next
                };
                if tail.is_empty() {
                    self.id = id;
                    break;
                }
                rest = tail;
            }
        }
        Ok(())
    }
}

/// Matched paths and directory listing errors in glob's alphabetical order.
/// Release the returned vector and all its paths with `drop_with_alloc_elems(alloc)`.
/// If several partitions of a path among recursive wildcards reach the same
/// directory at the same wildcard, only its first expansion contributes results.
/// A directory link can match and be followed by a finite pattern component.
/// Recursive `**` descent uses only directories reported directly by [`Tree::list`]
/// so a link back to an ancestor cannot keep the same wildcard active forever.
pub fn glob_in<T: Tree>(
    tree: &T,
    pattern: &str,
) -> Result<cap::Vec<GlobEntry<T::Error>>, WalkError> using alloc: Alloc<'_> {
    let (scope_str, rest, has_root) = split_root(pattern);
    // In C:**/file the globstar starts a component. Keep syntax error
    // positions relative to the original pattern, including the drive.
    let drive_len = if has_root && scope_str.ends_with(':') { scope_str.len() } else { 0 };
    let body = if drive_len == 0 { pattern } else { rest };
    Pattern::parse_in::<WalkError>(body, alloc).map_err(|error| match error {
        WalkError::Pattern(mut syntax) => {
            syntax.pos = syntax.pos.saturating_add(drive_len);
            WalkError::Pattern(syntax)
        }
        WalkError::Alloc(reason) => WalkError::Alloc(reason),
    })?;

    let mut parts = LinearGuard::new(cap::Vec::new(), move |v| v.drop_with(alloc));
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
        let part = Pattern::parse_in::<WalkError>(component, alloc)?;
        parts.try_push(part).map_err(|refused| refused.why)?;
    }
    if has_root && rest.is_empty() {
        let root = Pattern::parse_in::<WalkError>("", alloc)?;
        parts.try_push(root).map_err(|refused| refused.why)?;
    }
    let require_dir = pattern.chars().next_back().is_some_and(is_separator);

    let path = WalkPath {
        text: cap::String::try_from_str(scope_str)?,
        drive_len,
        id: 0,
        edges: overlapping.then(cap::BTreeMap::new),
    };
    let mut path = LinearGuard::new(path, move |p| p.drop_with(alloc));
    let mut out = LinearGuard::new(cap::Vec::new(), move |v| v.drop_with_alloc_elems(alloc));
    let mut todo = LinearGuard::new(cap::Vec::<Todo>::new(), move |v| v.drop_with_alloc_elems(alloc));
    let mut expanded = LinearGuard::new(cap::BTreeSet::new(), move |s| s.drop_with(alloc));
    let mut step = (!parts.is_empty()).then(|| (0, tree.is_dir(scope_str)));
    loop {
        if let Some((at, dir)) = step.take() {
            if at == parts.len() {
                if !require_dir || dir {
                    out.try_reserve(1)?;
                    out.push(GlobEntry { path: cap::String::try_from_str(&path.text)?, status: Ok(()) });
                }
            } else if let Some(part) = parts.get(at) {
                let parent = if path.text.as_str() == "." { Prefix { len: 0, id: 0 } } else { path.prefix() };
                if !part.meta {
                    let s = part.as_str();
                    path.descend(parent, s)?;
                    let special = s == "." || s == "..";
                    if (special && dir) || (!special && tree.exists(path.text.as_str())) {
                        step = Some((at.saturating_add(1), special || tree.is_dir(path.text.as_str())));
                        continue;
                    }
                } else if dir {
                    // Only a second ** can reach the same directory at the same
                    // pattern position through different partitions of a path.
                    let overlap = at > first_recursive && part.recursive();
                    if !overlap || expanded.try_insert((at, path.id)).map_err(|refused| refused.why)? {
                        match tree.list(path.text.as_str()) {
                            Ok(names) => {
                                let mut names = LinearGuard::new(names, move |v| v.drop_with_alloc_elems(alloc));
                                todo.try_reserve(names.len())?;
                                while let Some(entry) = names.pop() {
                                    // A listing may include self and parent. Never let
                                    // an active globstar follow either back up the tree.
                                    if let "" | "." | ".." = entry.name.as_str() {
                                        entry.drop_with(alloc);
                                    } else {
                                        todo.push(Todo { parent, entry, at, visit: Visit::Match });
                                    }
                                }
                                // The zero-depth branch of ** matches the next
                                // component against this very same listing.
                                let dot_at = at.saturating_add(usize::from(part.recursive()));
                                if let Some(dot) = parts.get(dot_at).filter(|candidate| candidate.leading_dot()) {
                                    for special in [".", ".."] {
                                        if dot.try_matches(special)? {
                                            todo.try_reserve(1)?;
                                            todo.push(Todo {
                                                parent: path.prefix(),
                                                entry: DirEntry { name: cap::String::try_from_str(special)?, dir: true },
                                                at: dot_at.saturating_add(1),
                                                visit: Visit::Expand,
                                            });
                                        }
                                    }
                                }
                            }
                            Err(error) => {
                                out.try_reserve(1)?;
                                out.push(GlobEntry {
                                    path: cap::String::try_from_str(&path.text)?,
                                    status: Err(error),
                                });
                            }
                        }
                    }
                }
            }
        }
        let Some(Todo { parent, entry, at, visit }) = todo.pop() else { break };
        let entry = LinearGuard::new(entry, move |e| e.drop_with(alloc));
        path.descend(parent, &entry.name)?;
        let dir = entry.dir || tree.is_dir(path.text.as_str());
        match visit {
            Visit::Expand => step = Some((at, dir)),
            Visit::Match => {
                if parts.get(at).is_some_and(Pattern::recursive) {
                    // Schedule the deeper walk first so the zero-depth match
                    // runs before it. A final ** emits only directories.
                    let matches_next = match parts.get(at.saturating_add(1)) {
                        Some(part) => part.try_matches(&entry.name)?,
                        None => false,
                    };
                    if entry.dir {
                        todo.push(Todo { parent, entry: LinearGuard::dismiss(entry), at, visit: Visit::Expand });
                    }
                    if at.saturating_add(1) == parts.len() {
                        if dir {
                            out.try_reserve(1)?;
                            out.push(GlobEntry { path: cap::String::try_from_str(&path.text)?, status: Ok(()) });
                        }
                    } else if matches_next {
                        step = Some((at.saturating_add(2), dir));
                    }
                } else if let Some(part) = parts.get(at) {
                    if part.try_matches(&entry.name)? {
                        step = Some((at.saturating_add(1), dir));
                    }
                }
            }
        }
    }
    Ok(LinearGuard::dismiss(out))
}
