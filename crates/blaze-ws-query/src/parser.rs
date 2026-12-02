//! Query language AST and recursive-descent parser for `blaze query`.
//!
//! Grammar (precedence from lowest to highest):
//! ```text
//! expr       := intersect ( ('|' | '-') intersect )*
//! intersect  := atom ( '&' atom )*
//! atom       := '(' expr ')'
//!             | 'pkg'     '(' arg ')'
//!             | 'deps'    '(' expr ')'
//!             | 'rdeps'   '(' expr ')'
//!             | 'changed' '(' ')'
//!             | 'sigs'    '(' arg ')'
//!             | 'fields'  '(' arg ')'
//!             | 'item'    '(' arg ')'
//!             | 'callers' '(' arg ')'
//!             | 'tests'   '(' [ 'all' | 'pure' | 'sim' | 'nondet' ] ')'
//!             | bare_pkg_glob
//! ```
//!
//! Bare package names and globs (e.g. `blaze-cli`, `blaze-*`, `deps(blaze-ws-query)`,
//! `deps(blaze-cli) - blaze-gui`) desugar to `pkg(<pattern>)`. An internal hyphen is part of a
//! bare package/glob when immediately followed by another bare pattern character; set difference
//! around bare names is written with whitespace (`a - b`) or explicit call/parenthesis boundaries
//! (`pkg(a)-pkg(b)`).

use core::alloc::Allocator;
use core::fmt;

use blaze_own::{Box, String};

/// Maximum expression nesting depth (bounded recursion, Rule 18).
const MAX_PARSE_DEPTH: usize = 64;

/// Typed parse failure naming the exact byte offset and cause (Rule 19).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct QueryError {
    pub offset: usize,
    pub message: &'static str,
}

impl QueryError {
    #[inline]
    pub const fn new(offset: usize, message: &'static str) -> QueryError {
        QueryError { offset, message }
    }
}

impl fmt::Display for QueryError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "query parse error at byte {}: {}", self.offset, self.message)
    }
}

impl core::error::Error for QueryError {}

/// Determinism filter accepted by `tests(...)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TestFilter {
    /// Every discovered `#[test]` / `#[bstd::test]`.
    All,
    /// Pure unit tests (no simulation harness and no host IO).
    Pure,
    /// Deterministic simulation / model-checked tests (`Sim`, `SimDisk`, `blaze_sim`,
    /// `blaze_check`, `#[bstd::test]`).
    DetSim,
    /// Non-deterministic tests referencing host IO (`std::fs`, `std::process::Command`,
    /// `std::net`, `std::time::SystemTime`, `TempDir`, etc.).
    NonDet,
}

/// Composable query AST allocated in `A`.
#[derive(Debug)]
pub enum QueryExpr<A: Allocator> {
    /// `a | b` — set union.
    Union(Box<QueryExpr<A>, A>, Box<QueryExpr<A>, A>),
    /// `a & b` — set intersection (or package scoping when one side is `Packages`).
    Intersect(Box<QueryExpr<A>, A>, Box<QueryExpr<A>, A>),
    /// `a - b` — set difference (or package exclusion when right side is `Packages`).
    Diff(Box<QueryExpr<A>, A>, Box<QueryExpr<A>, A>),
    /// `pkg(<glob>)` — workspace packages whose name matches `<glob>`.
    Pkg(String<A>),
    /// `deps(<expr>)` — transitive workspace dependencies of packages in `<expr>`.
    Deps(Box<QueryExpr<A>, A>),
    /// `rdeps(<expr>)` — transitive reverse dependencies of packages in `<expr>`.
    Rdeps(Box<QueryExpr<A>, A>),
    /// `changed()` — workspace packages touched by modified files.
    Changed,
    /// `sigs(<TypeOrMod>)` — function and method signatures belonging to `<TypeOrMod>`.
    Sigs(String<A>),
    /// `fields(<Type>)` — struct fields or enum variants of `<Type>`.
    Fields(String<A>),
    /// `item(<NameOrPath>)` — exact source slice of a named item (`name`, `Type::method`, `file.rs::name`).
    Item(String<A>),
    /// `callers(<ident>)` — call and reference sites of `<ident>`.
    Callers(String<A>),
    /// `tests(...)` — tests classified by determinism (`All`, `Pure`, `DetSim`, `NonDet`).
    Tests(TestFilter),
}

impl<A: Allocator> PartialEq for QueryExpr<A> {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (QueryExpr::Union(a1, b1), QueryExpr::Union(a2, b2))
            | (QueryExpr::Intersect(a1, b1), QueryExpr::Intersect(a2, b2))
            | (QueryExpr::Diff(a1, b1), QueryExpr::Diff(a2, b2)) => **a1 == **a2 && **b1 == **b2,
            (QueryExpr::Pkg(a), QueryExpr::Pkg(b))
            | (QueryExpr::Sigs(a), QueryExpr::Sigs(b))
            | (QueryExpr::Fields(a), QueryExpr::Fields(b))
            | (QueryExpr::Item(a), QueryExpr::Item(b))
            | (QueryExpr::Callers(a), QueryExpr::Callers(b)) => a.as_str() == b.as_str(),
            (QueryExpr::Deps(a), QueryExpr::Deps(b))
            | (QueryExpr::Rdeps(a), QueryExpr::Rdeps(b)) => **a == **b,
            (QueryExpr::Changed, QueryExpr::Changed) => true,
            (QueryExpr::Tests(a), QueryExpr::Tests(b)) => a == b,
            _ => false,
        }
    }
}

impl<A: Allocator> Eq for QueryExpr<A> {}

impl<A: Allocator> QueryExpr<A> {
    /// Returns `true` if evaluating this expression requires scanning `.rs` source files.
    ///
    /// Pure package-level expressions (`pkg`, `deps`, `rdeps`, `changed`, and their set
    /// combinations) return `false`, letting the CLI skip reading any `.rs` files.
    pub fn needs_sources(&self) -> bool {
        match self {
            QueryExpr::Union(a, b) | QueryExpr::Intersect(a, b) | QueryExpr::Diff(a, b) => {
                a.needs_sources() || b.needs_sources()
            }
            QueryExpr::Deps(inner) | QueryExpr::Rdeps(inner) => inner.needs_sources(),
            QueryExpr::Pkg(_) | QueryExpr::Changed => false,
            QueryExpr::Sigs(_)
            | QueryExpr::Fields(_)
            | QueryExpr::Item(_)
            | QueryExpr::Callers(_)
            | QueryExpr::Tests(_) => true,
        }
    }

    /// Returns `true` if evaluating this expression depends on `changed()` (modified workspace
    /// files). Callers skip git status inspection whenever this returns `false`.
    pub fn uses_changed(&self) -> bool {
        match self {
            QueryExpr::Union(a, b) | QueryExpr::Intersect(a, b) | QueryExpr::Diff(a, b) => {
                a.uses_changed() || b.uses_changed()
            }
            QueryExpr::Deps(inner) | QueryExpr::Rdeps(inner) => inner.uses_changed(),
            QueryExpr::Changed => true,
            QueryExpr::Pkg(_)
            | QueryExpr::Sigs(_)
            | QueryExpr::Fields(_)
            | QueryExpr::Item(_)
            | QueryExpr::Callers(_)
            | QueryExpr::Tests(_) => false,
        }
    }
}

/// Returns `true` iff `spec` is a plain literal Cargo package name (no glob wildcards `*`/`?`,
/// no query operators `|`/`&`/`(`/`)`, no quotes, no whitespace, and not starting/ending with `-`).
///
/// Used by `-p <SPEC>` callers to take a zero-IO fast path without loading workspace `Cargo.toml`
/// manifests when every `-p` argument is an ordinary package name like `blaze-cli`.
pub fn is_plain_package_name(spec: &str) -> bool {
    let bytes = spec.as_bytes();
    let Some(&first) = bytes.first() else {
        return false;
    };
    let Some(&last) = bytes.last() else {
        return false;
    };
    if !(first.is_ascii_alphanumeric() || first == b'_') || last == b'-' {
        return false;
    }
    bytes.iter().all(|&b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-')
}

#[inline]
fn is_bare_pkg_start(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'*' || b == b'?'
}

#[inline]
fn is_bare_pkg_non_dash(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'*' || b == b'?'
}

/// Parses `input` into a [`QueryExpr`] allocated in `alloc`.
pub fn parse_query<A: Allocator + Copy>(input: &str, alloc: A) -> Result<QueryExpr<A>, QueryError> {
    let mut parser = Parser { src: input, pos: 0, alloc };
    parser.skip_ws();
    if parser.is_eof() {
        return Err(QueryError::new(0, "empty query expression"));
    }
    let expr = parser.parse_union_diff(0)?;
    parser.skip_ws();
    if !parser.is_eof() {
        return Err(QueryError::new(parser.pos, "unexpected trailing tokens in query"));
    }
    Ok(expr)
}

struct Parser<'s, A: Allocator + Copy> {
    src: &'s str,
    pos: usize,
    alloc: A,
}

impl<'s, A: Allocator + Copy> Parser<'s, A> {
    #[inline]
    fn bytes(&self) -> &'s [u8] {
        self.src.as_bytes()
    }

    #[inline]
    fn is_eof(&self) -> bool {
        self.pos >= self.src.len()
    }

    #[inline]
    fn peek(&self) -> Option<u8> {
        self.bytes().get(self.pos).copied()
    }

    fn skip_ws(&mut self) {
        let b = self.bytes();
        while self.pos < b.len() && b[self.pos].is_ascii_whitespace() {
            self.pos += 1;
        }
    }

    fn parse_union_diff(&mut self, depth: usize) -> Result<QueryExpr<A>, QueryError> {
        if depth >= MAX_PARSE_DEPTH {
            return Err(QueryError::new(self.pos, "query expression exceeds maximum nesting depth"));
        }
        let mut lhs = self.parse_intersect(depth + 1)?;
        loop {
            self.skip_ws();
            match self.peek() {
                Some(b'|') => {
                    self.pos += 1;
                    let rhs = self.parse_intersect(depth + 1)?;
                    lhs = QueryExpr::Union(
                        Box::new_in(lhs, self.alloc),
                        Box::new_in(rhs, self.alloc),
                    );
                }
                Some(b'-') => {
                    self.pos += 1;
                    let rhs = self.parse_intersect(depth + 1)?;
                    lhs = QueryExpr::Diff(
                        Box::new_in(lhs, self.alloc),
                        Box::new_in(rhs, self.alloc),
                    );
                }
                _ => break,
            }
        }
        Ok(lhs)
    }

    fn parse_intersect(&mut self, depth: usize) -> Result<QueryExpr<A>, QueryError> {
        if depth >= MAX_PARSE_DEPTH {
            return Err(QueryError::new(self.pos, "query expression exceeds maximum nesting depth"));
        }
        let mut lhs = self.parse_atom(depth + 1)?;
        loop {
            self.skip_ws();
            if self.peek() == Some(b'&') {
                self.pos += 1;
                let rhs = self.parse_atom(depth + 1)?;
                lhs = QueryExpr::Intersect(
                    Box::new_in(lhs, self.alloc),
                    Box::new_in(rhs, self.alloc),
                );
            } else {
                break;
            }
        }
        Ok(lhs)
    }

    fn parse_atom(&mut self, depth: usize) -> Result<QueryExpr<A>, QueryError> {
        if depth >= MAX_PARSE_DEPTH {
            return Err(QueryError::new(self.pos, "query expression exceeds maximum nesting depth"));
        }
        self.skip_ws();
        let start = self.pos;
        match self.peek() {
            None => Err(QueryError::new(start, "expected query expression, found end of input")),
            Some(b'(') => {
                self.pos += 1;
                let inner = self.parse_union_diff(depth + 1)?;
                self.skip_ws();
                if self.peek() != Some(b')') {
                    return Err(QueryError::new(self.pos, "expected closing `)`"));
                }
                self.pos += 1;
                Ok(inner)
            }
            Some(b) if b.is_ascii_alphabetic() || b == b'_' => self.parse_ident_or_bare(depth),
            Some(b) if is_bare_pkg_start(b) => self.parse_bare_pkg(start),
            Some(_) => Err(QueryError::new(
                start,
                "expected query atom (`pkg`, `deps`, `rdeps`, `changed`, `sigs`, `fields`, `item`, `callers`, `tests`), package/glob name, or `(`",
            )),
        }
    }

    fn parse_ident_or_bare(&mut self, depth: usize) -> Result<QueryExpr<A>, QueryError> {
        let name_start = self.pos;
        let b = self.bytes();
        while self.pos < b.len() && (b[self.pos].is_ascii_alphanumeric() || b[self.pos] == b'_') {
            self.pos += 1;
        }
        let after_ident = self.pos;
        self.skip_ws();
        if self.peek() == Some(b'(') {
            let name = &self.src[name_start..after_ident];
            return self.parse_call(name_start, name, depth);
        }
        self.pos = after_ident;
        self.parse_bare_pkg(name_start)
    }

    /// Scans a bare package name or glob pattern (e.g. `blaze-ws-query`, `blaze-*`, `*`), stopping
    /// before binary `-` when `-` is not immediately followed by a bare pattern character.
    fn parse_bare_pkg(&mut self, start: usize) -> Result<QueryExpr<A>, QueryError> {
        let b = self.bytes();
        while self.pos < b.len() {
            let ch = b[self.pos];
            if is_bare_pkg_non_dash(ch) {
                self.pos += 1;
            } else if ch == b'-'
                && self.pos + 1 < b.len()
                && (is_bare_pkg_non_dash(b[self.pos + 1]) || b[self.pos + 1] == b'-')
            {
                // Only consume a run of `-` if followed by a non-dash bare pattern character
                // (so trailing `-` before whitespace, `)`, or EOF stays a binary diff operator).
                let mut look = self.pos + 1;
                while look < b.len() && b[look] == b'-' {
                    look += 1;
                }
                if look < b.len() && is_bare_pkg_non_dash(b[look]) {
                    self.pos = look + 1;
                } else {
                    break;
                }
            } else {
                break;
            }
        }
        let pat = &self.src[start..self.pos];
        if pat.is_empty() {
            return Err(QueryError::new(start, "expected package name or glob pattern"));
        }
        Ok(QueryExpr::Pkg(String::from_str_in(pat, self.alloc)))
    }

    fn parse_call(&mut self, name_start: usize, name: &'s str, depth: usize) -> Result<QueryExpr<A>, QueryError> {
        self.pos += 1; // consume '('

        match name {
            "pkg" => {
                let arg = self.parse_raw_arg(false)?;
                Ok(QueryExpr::Pkg(arg))
            }
            "sigs" => {
                let arg = self.parse_raw_arg(false)?;
                Ok(QueryExpr::Sigs(arg))
            }
            "fields" => {
                let arg = self.parse_raw_arg(false)?;
                Ok(QueryExpr::Fields(arg))
            }
            "item" => {
                let arg = self.parse_raw_arg(false)?;
                Ok(QueryExpr::Item(arg))
            }
            "callers" => {
                let arg = self.parse_raw_arg(false)?;
                Ok(QueryExpr::Callers(arg))
            }
            "deps" => {
                let inner = self.parse_union_diff(depth + 1)?;
                self.skip_ws();
                if self.peek() != Some(b')') {
                    return Err(QueryError::new(self.pos, "expected closing `)` after `deps(...)`"));
                }
                self.pos += 1;
                Ok(QueryExpr::Deps(Box::new_in(inner, self.alloc)))
            }
            "rdeps" => {
                let inner = self.parse_union_diff(depth + 1)?;
                self.skip_ws();
                if self.peek() != Some(b')') {
                    return Err(QueryError::new(self.pos, "expected closing `)` after `rdeps(...)`"));
                }
                self.pos += 1;
                Ok(QueryExpr::Rdeps(Box::new_in(inner, self.alloc)))
            }
            "changed" => {
                self.skip_ws();
                if self.peek() != Some(b')') {
                    return Err(QueryError::new(self.pos, "`changed()` takes no arguments"));
                }
                self.pos += 1;
                Ok(QueryExpr::Changed)
            }
            "tests" => {
                let arg_pos = self.pos;
                let arg = self.parse_raw_arg(true)?;
                let filter = match arg.as_str() {
                    "" | "all" => TestFilter::All,
                    "pure" => TestFilter::Pure,
                    "sim" | "detsim" => TestFilter::DetSim,
                    "nondet" => TestFilter::NonDet,
                    _ => {
                        return Err(QueryError::new(
                            arg_pos,
                            "unknown `tests(...)` filter (expected empty, `all`, `pure`, `sim`, or `nondet`)",
                        ));
                    }
                };
                Ok(QueryExpr::Tests(filter))
            }
            _ => Err(QueryError::new(
                name_start,
                "unknown query function (expected `pkg`, `deps`, `rdeps`, `changed`, `sigs`, `fields`, `item`, `callers`, or `tests`)",
            )),
        }
    }

    /// Parses either a single/double-quoted string or an unquoted raw argument up to `)`.
    fn parse_raw_arg(&mut self, allow_empty: bool) -> Result<String<A>, QueryError> {
        self.skip_ws();
        let arg_start = self.pos;
        match self.peek() {
            None => Err(QueryError::new(arg_start, "unterminated argument list; expected `)`")),
            Some(b')') => {
                if !allow_empty {
                    return Err(QueryError::new(arg_start, "expected non-empty argument before `)`"));
                }
                self.pos += 1;
                Ok(String::new_in(self.alloc))
            }
            Some(quote @ (b'"' | b'\'')) => {
                self.pos += 1;
                let mut out = String::new_in(self.alloc);
                let bytes = self.bytes();
                let mut closed = false;
                while self.pos < bytes.len() {
                    let b = bytes[self.pos];
                    if b == b'\\' && self.pos + 1 < bytes.len() {
                        let next = bytes[self.pos + 1];
                        if next == quote || next == b'\\' {
                            out.push(next as char);
                            self.pos += 2;
                            continue;
                        }
                    }
                    if b == quote {
                        self.pos += 1;
                        closed = true;
                        break;
                    }
                    let ch = self.src[self.pos..].chars().next().unwrap_or('\0');
                    out.push(ch);
                    self.pos += ch.len_utf8();
                }
                if !closed {
                    return Err(QueryError::new(arg_start, "unterminated quoted query argument"));
                }
                self.skip_ws();
                if self.peek() != Some(b')') {
                    return Err(QueryError::new(self.pos, "expected closing `)` after quoted argument"));
                }
                self.pos += 1;
                if out.is_empty() && !allow_empty {
                    return Err(QueryError::new(arg_start, "query argument cannot be empty"));
                }
                Ok(out)
            }
            Some(_) => {
                let bytes = self.bytes();
                let mut end = self.pos;
                while end < bytes.len() && bytes[end] != b')' {
                    if bytes[end] == b'(' {
                        return Err(QueryError::new(end, "unexpected `(` inside raw argument"));
                    }
                    end += 1;
                }
                if end >= bytes.len() {
                    return Err(QueryError::new(arg_start, "unterminated argument list; expected `)`"));
                }
                let trimmed = self.src[self.pos..end].trim();
                self.pos = end + 1; // consume ')'
                if trimmed.is_empty() && !allow_empty {
                    return Err(QueryError::new(arg_start, "expected non-empty argument before `)`"));
                }
                Ok(String::from_str_in(trimmed, self.alloc))
            }
        }
    }
}
