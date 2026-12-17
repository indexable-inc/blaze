//! The library features a toolchain crate declares for one configuration, read from its own
//! source text: what `#![feature(name)]` of a library feature is checked against (rustc's
//! `lib_features`: every `#[stable(feature = "..")]`, `#[unstable(..)]`,
//! `#[rustc_const_stable(..)]`, `#[rustc_const_unstable(..)]` and
//! `#[rustc_default_body_unstable(..)]` of every crate loaded; a name none declares is E0635).
//!
//! The walk follows the crate's modules as the compiler does under the crate's cfg: `mod x;`
//! by the Reference's file rules and `#[path]`, inline modules, `cfg_select!` at item level
//! (its first arm whose predicate holds), `cfg_if!` of the cfg-if crate's grammar (std's
//! `backtrace` and `sys`: each chain's first branch that holds), `include!("file")` at item level, and `impl`,
//! `trait` and `extern` blocks; a struct's, union's or enum's fields and variants are read with
//! their own attributes. An item whose `#[cfg]` (or a module whose `#![cfg]`) is false is
//! skipped whole, so a feature declared only under another target's cfg is not declared
//! (std's `wasi_ext`, under `cfg(target_env = "p1" | ..)` of `target_family = "wasm"`).
//!
//! What expansion would make is not followed: a stability attribute inside a function's body,
//! a `macro_rules!` body or another macro call's tokens is a *mention* (the item it would be on
//! exists only once the macro is called), never a declaration. A caller treats a mentioned name
//! as not known either way. A `mod x;` inside such tokens would hide a file: it is
//! [`ScanError::Unfollowed`], so the listing never claims a name is absent while a file it did
//! not read could declare it (rule 3).
//!
//! Sans-IO: [`FeatureSources`] lends file contents and [`FeatureCfg`] evaluates predicates.

#![no_std]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

use core::{fmt, marker::PhantomData};

use blaze_own::cap::Vec;
use blaze_own::Alloc;

mod buffers;
pub use buffers::{FeatureNames, GuardedString};

/// One crate's text table. The listing borrows names from these texts.
pub trait FeatureSources<'t> {
    /// The source at a lexically normalized, slash-separated path.
    fn read(&self, path: &str) -> Option<&'t str>;
}

/// Evaluation of the crate's cfg predicates in the selected configuration.
pub trait FeatureCfg {
    /// `None` means the predicate could not be evaluated.
    fn eval(&self, predicate: &str) -> Option<bool>;
}

/// The most files one crate's walk reads (rule 18): core with stdarch's `core_arch` is about
/// 1,500.
pub const MOST_FILES: usize = 100_000;
/// The most nested a group, field list or attribute may be.
pub const MOST_DEPTH: usize = 512;
// Item walks retain several frames per level (including file paths and cfg branches).
// Keep the native stack budget separate from the iterative token stacks.
const MOST_ITEM_DEPTH: usize = 64;

/// The attributes that declare a library feature.
pub const STABILITY: &[&str] = &["rustc_const_stable", "rustc_const_unstable", "rustc_default_body_unstable", "stable", "unstable"];

/// Why a crate's features were not listed: each names the file (its path as read) and the byte.
#[derive(Debug, PartialEq)]
pub enum ScanError<'a> {
    /// A file a module, `#[path]` or `include!` names that the crate does not have.
    Missing { path: GuardedString<'a> },
    /// A cfg predicate [`FeatureCfg::eval`] does not read.
    Cfg { file: GuardedString<'a>, at: usize },
    /// Text that does not read as tokens: a comment, string or group that does not close.
    Text { file: GuardedString<'a>, at: usize },
    /// A form the walk does not follow and that could hide a module: a `mod x;` in a macro's
    /// tokens, a computed include, a malformed or non-borrowable feature name, or a `cfg_select!` arm not in braces.
    Unfollowed { file: GuardedString<'a>, at: usize },
    /// Nested past [`MOST_DEPTH`] or the smaller recursive item budget.
    TooDeep { file: GuardedString<'a>, at: usize },
    /// More than [`MOST_FILES`] files.
    TooManyFiles,
}

impl fmt::Display for ScanError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ScanError::Missing { path } => write!(f, "library features: the crate has no file `{path}`"),
            ScanError::Cfg { file, at } => write!(f, "library features: {file} byte {at}: a cfg predicate this does not read"),
            ScanError::Text { file, at } => write!(f, "library features: {file} byte {at}: a comment, string or group that does not close"),
            ScanError::Unfollowed { file, at } => write!(f, "library features: {file} byte {at}: a form that could hide a module or feature declaration"),
            ScanError::TooDeep { file, at } => write!(f, "library features: {file} byte {at}: nesting limit exceeded ({MOST_ITEM_DEPTH} item levels, {MOST_DEPTH} token levels)"),
            ScanError::TooManyFiles => write!(f, "library features: more than {MOST_FILES} files"),
        }
    }
}

/// [`LibFeatures::new`]'s options.
pub struct LibFeaturesOpts<'a> {
    pub alloc: Alloc<'a>,
}

/// The features read so far from one or more crates (the crates one compilation loads).
pub struct LibFeatures<'t, 'a> {
    alloc: Alloc<'a>,
    declared: Vec<&'t str>,
    mentioned: Vec<&'t str>,
    /// The current item's attributes' features, kept until its cfg is known.
    pending: Vec<&'t str>,
    files: usize,
}

impl Drop for LibFeatures<'_, '_> {
    fn drop(&mut self) {
        with alloc = self.alloc {
            self.declared.clear_and_free();
            self.mentioned.clear_and_free();
            self.pending.clear_and_free();
        }
    }
}

/// A listing: both lists sorted, each name once, no mentioned name declared.
#[derive(Debug)]
#[cfg_attr(test, derive(PartialEq))]
pub struct Listed<'t, 'a> {
    pub declared: FeatureNames<'t, 'a>,
    pub mentioned: FeatureNames<'t, 'a>,
    /// The files read.
    pub files: usize,
}

impl<'t, 'a> LibFeatures<'t, 'a> {
    pub fn new(opts: LibFeaturesOpts<'a>) -> LibFeatures<'t, 'a> {
        let alloc = opts.alloc;
        LibFeatures { declared: Vec::new(), mentioned: Vec::new(), pending: Vec::new(), alloc, files: 0 }
    }

    /// Scan one crate from borrowed inputs, using `J` to cross comments and strings.
    pub fn scan_with<J: Jump, T: FeatureSources<'t> + ?Sized, C: FeatureCfg + ?Sized>(
        &mut self, texts: &T, root: &str, cfg: &C,
    ) -> Result<(), ScanError<'a>> {
        let alloc = self.alloc;
        let mut walk = Walk { texts, cfg, out: self, alloc, jump: PhantomData::<J> };
        let result = walk.file(joined(root, &[], alloc), None, 0);
        // A failed attribute parse must not retain unresolved names across scans.
        walk.out.pending.truncate(0);
        result
    }

    /// What was read so far, as a listing in `alloc`.
    pub fn listed(&self, alloc: Alloc<'a>) -> Listed<'t, 'a> {
        let declared = FeatureNames::sorted(&self.declared, alloc);
        let mut mentioned = FeatureNames::sorted(&self.mentioned, alloc);
        mentioned.exclude(&declared);
        Listed { declared, mentioned, files: self.files }
    }
}

/// The containing directory, preserving an absolute root.
#[blaze::pure]
fn parent(path: &str) -> &str {
    let mut bytes = path.as_bytes();
    while let Some((&byte, prefix)) = bytes.split_last() {
        if byte == b'/' {
            // An ASCII slash always starts on a UTF-8 boundary.
            if prefix.is_empty() {
                return "/";
            }
            if let Some((dir, _)) = path.split_at_checked(prefix.len()) {
                return dir;
            }
        }
        bytes = prefix;
    }
    ""
}

/// Normalize source paths by text alone. An absolute component resets the base.
fn joined<'a>(dir: &str, parts: &[&str], alloc: Alloc<'a>) -> GuardedString<'a> {
    let mut path = GuardedString::new_in(alloc);
    for part in core::iter::once(dir).chain(parts.iter().copied()) {
        if part.starts_with('/') {
            path.clear();
            path.push('/');
        }
        for piece in part.split('/') {
            match piece {
                "" | "." => {}
                ".." if !path.is_empty() && path.as_str() != ".." && !path.ends_with("/..") => {
                    path.truncate(parent(&path).len());
                }
                name => {
                    if !path.is_empty() && !path.ends_with('/') {
                        path.push('/');
                    }
                    path.push_str(name);
                }
            }
        }
    }
    path
}

/// Where a module's files are.
struct Dirs<'a> {
    /// Where its `mod x;` finds `x.rs` and `x/mod.rs`.
    dir: &'a str,
    /// What its `#[path]` is relative to.
    path_dir: &'a str,
    /// The file being read: for errors, and what `include!` is relative to.
    file: &'a str,
}

impl Dirs<'_> {
    // Errors own their paths. Recursive walks borrow them.
    fn file_in<'a>(&self, alloc: Alloc<'a>) -> GuardedString<'a> {
        GuardedString::from_str_in(self.file, alloc)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Tok<'t> {
    Ident(&'t str),
    /// A string literal's contents as written (no escape is read).
    Str(&'t str),
    /// A number, a char, a byte or a lifetime.
    Lit,
    Punct(u8),
    Open(u8),
    Close(u8),
}

/// How the lexer crosses the inside of a comment or a string to the next byte that can end it
/// (rule 78: one seam, [`LibFeatures::scan_with`], each instantiation tested equal, `jump_tests`):
/// [`Scalar`] looks at every byte, [`Vector`] asks blaze-memchr, whose NEON, SSE2 or SWAR search
/// is chosen when blaze-memchr is compiled, so nothing is detected at run time (rule 75). Most of
/// a toolchain crate's bytes are doc comments, so crossing them is most of the walk's time.
pub trait Jump: Copy {
    /// The first index of `needle` in `hay`.
    fn byte(needle: u8, hay: &[u8]) -> Option<usize>;
    /// The first index of `a` or of `b` in `hay`.
    fn either(a: u8, b: u8, hay: &[u8]) -> Option<usize>;
}

/// A byte at a time: the reference [`Vector`] is held equal to, and the cost example's before.
#[derive(Clone, Copy)]
pub struct Scalar;

impl Jump for Scalar {
    fn byte(needle: u8, hay: &[u8]) -> Option<usize> {
        hay.iter().position(|c| *c == needle)
    }

    fn either(a: u8, b: u8, hay: &[u8]) -> Option<usize> {
        hay.iter().position(|c| *c == a || *c == b)
    }
}

/// blaze-memchr's search, sixteen or thirty-two bytes a step: the walk's.
#[derive(Clone, Copy)]
pub struct Vector;

impl Jump for Vector {
    #[inline]
    fn byte(needle: u8, hay: &[u8]) -> Option<usize> {
        blaze_memchr::memchr(needle, hay)
    }

    #[inline]
    fn either(a: u8, b: u8, hay: &[u8]) -> Option<usize> {
        blaze_memchr::memchr2(a, b, hay)
    }
}

/// Tokens of one text, comments skipped, crossing comments and strings by `J`. Copied to look
/// ahead.
#[derive(Clone, Copy)]
struct Lex<'t, J: Jump> {
    text: &'t str,
    at: usize,
    jump: PhantomData<J>,
}

fn ident_start(b: u8) -> bool {
    b == b'_' || b.is_ascii_alphabetic() || b >= 0x80
}

fn ident_byte(b: u8) -> bool {
    ident_start(b) || b.is_ascii_digit()
}

// Jump is publicly implementable. Only an in-bounds ASCII delimiter can become a
// token boundary. A miss advances to EOF, an invalid hit is a lexical error.
#[inline]
fn search_end(hay: &[u8], hit: Option<usize>, a: u8, b: u8) -> Option<usize> {
    match hit {
        Some(i) => {
            let byte = *hay.get(i)?;
            (byte == a || byte == b).then_some(i)
        }
        None => Some(hay.len()),
    }
}

/// The closing quote of the string whose contents start at `at`: from one `\` or `"` to the
/// next, a `\` taking the byte after it.
fn quoted<J: Jump>(b: &[u8], mut at: usize) -> Option<usize> {
    while at < b.len() {
        let hay = b.get(at..)?;
        at += search_end(hay, J::either(b'\\', b'"', hay), b'\\', b'"')?;
        if *b.get(at)? == b'"' {
            return Some(at);
        }
        at += 2;
    }
    None
}

/// Past the char literal or the lifetime whose quote is at `at`.
fn quote_or_lifetime<J: Jump>(b: &[u8], at: usize) -> Option<usize> {
    let n = at + 1;
    let c = *b.get(n)?;
    if c == b'\\' {
        let mut e = n + 2;
        if e < b.len() {
            let hay = b.get(e..)?;
            e += search_end(hay, J::byte(b'\'', hay), b'\'', b'\'')?;
        }
        return (e < b.len()).then_some(e + 1);
    }
    let width = match c {
        0..0x80 => 1,
        0xc0..0xe0 => 2,
        0xe0..0xf0 => 3,
        _ => 4,
    };
    if b.get(n + width) == Some(&b'\'') {
        return Some(n + width + 1);
    }
    let mut e = n;
    while b.get(e).copied().map_or(false, ident_byte) {
        e += 1;
    }
    Some(e)
}

impl<'t, J: Jump> Lex<'t, J> {
    /// The next token and its byte, `None` at the end; `Err(at)` where text does not lex.
    fn next(&mut self) -> Result<Option<(usize, Tok<'t>)>, usize> {
        let b = self.text.as_bytes();
        let text = self.text;
        let mut at = self.at;
        loop {
            while b.get(at).map_or(false, |c| c.is_ascii_whitespace()) {
                at += 1;
            }
            let hay = b.get(at..).ok_or(at)?;
            if hay.starts_with(b"//") {
                at += search_end(hay, J::byte(b'\n', hay), b'\n', b'\n').ok_or(at)?;
            } else if hay.starts_with(b"/*") {
                let start = at;
                let mut depth = 0usize;
                loop {
                    let tail = b.get(at..).ok_or(start)?;
                    if tail.starts_with(b"/*") {
                        depth += 1;
                        at += 2;
                    } else if tail.starts_with(b"*/") {
                        depth -= 1;
                        at += 2;
                        if depth == 0 {
                            break;
                        }
                    } else if let Some((_, hay)) = tail.split_first() {
                        // Only a `/` or a `*` can open or close a comment: to the next one.
                        at += 1 + search_end(hay, J::either(b'/', b'*', hay), b'/', b'*').ok_or(start)?;
                    } else {
                        return Err(start);
                    }
                }
            } else {
                break;
            }
        }
        let Some(&c) = b.get(at) else {
            self.at = at;
            return Ok(None);
        };
        let start = at;
        let tok = match c {
            b'"' => {
                let end = quoted::<J>(b, at + 1).ok_or(start)?;
                at = end + 1;
                Tok::Str(text.get(start + 1..end).ok_or(start)?)
            }
            b'\'' => {
                at = quote_or_lifetime::<J>(b, at).ok_or(start)?;
                Tok::Lit
            }
            b'(' | b'[' | b'{' => {
                at += 1;
                Tok::Open(c)
            }
            b')' | b']' | b'}' => {
                at += 1;
                Tok::Close(c)
            }
            b'0'..=b'9' => {
                at += 1;
                while b.get(at).copied().map_or(false, ident_byte) {
                    at += 1;
                }
                Tok::Lit
            }
            c if ident_start(c) => {
                // A prefixed literal (`b".."`, C strings, `b'.'`, `r#".."#`, `br".."`), a raw
                // identifier (`r#name`), else an identifier.
                let mut p = at;
                if c == b'b' || c == b'c' {
                    p += 1;
                }
                let mut hashes = 0;
                let mut q = p + 1;
                if b.get(p) == Some(&b'r') {
                    while b.get(q) == Some(&b'#') {
                        hashes += 1;
                        q += 1;
                    }
                }
                if b.get(p) == Some(&b'r') && b.get(q) == Some(&b'"') {
                    let body = q + 1;
                    let mut e = body;
                    loop {
                        // To the next `"`, then whether the hashes follow it.
                        let hay = b.get(e..).ok_or(start)?;
                        e += search_end(hay, J::byte(b'"', hay), b'"', b'"').ok_or(start)?;
                        if e == b.len() {
                            return Err(start);
                        }
                        let suffix = b.get(e + 1..).ok_or(start)?;
                        if suffix.get(..hashes).map_or(false, |tail| tail.iter().all(|h| *h == b'#')) {
                            break;
                        }
                        e += 1;
                    }
                    at = e + 1 + hashes;
                    Tok::Str(text.get(body..e).ok_or(start)?)
                } else if p == at && b.get(p) == Some(&b'r') && hashes == 1 && b.get(q).copied().map_or(false, ident_start) {
                    let s = q;
                    while b.get(q).copied().map_or(false, ident_byte) {
                        q += 1;
                    }
                    at = q;
                    Tok::Ident(text.get(s..q).ok_or(start)?)
                } else if p > at && b.get(p) == Some(&b'"') {
                    let end = quoted::<J>(b, p + 1).ok_or(start)?;
                    at = end + 1;
                    Tok::Str(text.get(p + 1..end).ok_or(start)?)
                } else if c == b'b' && b.get(at + 1) == Some(&b'\'') {
                    at = quote_or_lifetime::<J>(b, at + 1).ok_or(start)?;
                    Tok::Lit
                } else {
                    while b.get(at).copied().map_or(false, ident_byte) {
                        at += 1;
                    }
                    Tok::Ident(text.get(start..at).ok_or(start)?)
                }
            }
            _ => {
                at += 1;
                Tok::Punct(c)
            }
        };
        self.at = at;
        Ok(Some((start, tok)))
    }
}

/// How an attribute's meta item ended.
enum End {
    Comma,
    Close(usize, u8),
    Nested(usize),
}

/// What an item's attributes say besides the features (which go to `pending`).
struct Attrs<'a> {
    on: bool,
    path: Option<GuardedString<'a>>,
}

/// Whether the items go on.
enum Step {
    More,
    End,
    Close(usize, u8),
}

struct Walk<'w, 't, 'a, T: ?Sized, C: ?Sized, J: Jump> {
    texts: &'w T,
    cfg: &'w C,
    out: &'w mut LibFeatures<'t, 'a>,
    alloc: Alloc<'a>,
    jump: PhantomData<J>,
}

type R<'a, T> = Result<T, ScanError<'a>>;

impl<'w, 't, 'a, T: FeatureSources<'t> + ?Sized, C: FeatureCfg + ?Sized, J: Jump> Walk<'w, 't, 'a, T, C, J> {
    /// Every file resets both bases to its own parent. Only a flat `mod x;` in
    /// `x.rs` overrides the directory for child modules with `x/`.
    fn file(&mut self, file: GuardedString<'a>, child_dir: Option<&str>, depth: usize) -> R<'a, ()> {
        if self.out.files >= MOST_FILES {
            return Err(ScanError::TooManyFiles);
        }
        self.out.files += 1;
        let Some(text) = self.texts.read(&file) else {
            return Err(ScanError::Missing { path: file });
        };
        let at = if text.starts_with('\u{feff}') { 3 } else { 0 };
        let mut lex: Lex<'t, J> = Lex { text, at, jump: PhantomData };
        let path_dir = parent(&file);
        let dir = child_dir.unwrap_or(path_dir);
        self.items(&mut lex, &Dirs { dir, path_dir, file: &file }, true, depth, false)
    }

    fn next(&self, lex: &mut Lex<'t, J>, d: &Dirs<'_>) -> R<'a, Option<(usize, Tok<'t>)>> {
        lex.next().map_err(|at| ScanError::Text { file: d.file_in(self.alloc), at })
    }

    fn want(&self, lex: &mut Lex<'t, J>, d: &Dirs<'_>) -> R<'a, (usize, Tok<'t>)> {
        match self.next(lex, d)? {
            Some(it) => Ok(it),
            None => Err(ScanError::Text { file: d.file_in(self.alloc), at: lex.at }),
        }
    }

    fn peek(&self, lex: &Lex<'t, J>, d: &Dirs<'_>) -> R<'a, Option<Tok<'t>>> {
        let mut l = *lex;
        Ok(self.next(&mut l, d)?.map(|(_, tok)| tok))
    }

    /// Consumes the next token when it is `tok`.
    fn eat(&self, lex: &mut Lex<'t, J>, d: &Dirs<'_>, tok: Tok<'t>) -> R<'a, bool> {
        let mut l = *lex;
        if self.next(&mut l, d)?.map(|(_, t)| t) == Some(tok) {
            *lex = l;
            return Ok(true);
        }
        Ok(false)
    }

    fn deeper(&self, d: &Dirs<'_>, at: usize, depth: usize) -> R<'a, usize> {
        if depth >= MOST_DEPTH {
            return Err(ScanError::TooDeep { file: d.file_in(self.alloc), at });
        }
        Ok(depth + 1)
    }

    /// Past the group whose opener was just read, to its closer (returned: its byte). With
    /// `mention`, `feature = "x"` inside is a mention and `mod x;` is not followed.
    fn group(&mut self, lex: &mut Lex<'t, J>, d: &Dirs<'_>, delimiter: u8, mention: bool) -> R<'a, usize> {
        let mut nested = [0u8; MOST_DEPTH];
        let mut depth = 0usize;
        let mut last = (Tok::Lit, Tok::Lit);
        loop {
            let (at, tok) = self.want(lex, d)?;
            match tok {
                Tok::Open(open) => {
                    let slot = nested.get_mut(depth)
                        .ok_or_else(|| ScanError::TooDeep { file: d.file_in(self.alloc), at })?;
                    *slot = open;
                    depth += 1;
                }
                Tok::Close(close) if depth == 0 => {
                    self.check_close(d, delimiter, close, at)?;
                    return Ok(at);
                }
                Tok::Close(close) => {
                    depth -= 1;
                    let open = *nested.get(depth)
                        .ok_or_else(|| ScanError::Text { file: d.file_in(self.alloc), at })?;
                    self.check_close(d, open, close, at)?;
                }
                Tok::Str(name) if mention && last == (Tok::Ident("feature"), Tok::Punct(b'=')) => {
                    with alloc = self.alloc { self.out.mentioned.push(name) }
                }
                Tok::Punct(b';') if mention && matches!(last, (Tok::Ident("mod"), Tok::Ident(_))) => {
                    return Err(ScanError::Unfollowed { file: d.file_in(self.alloc), at });
                }
                Tok::Ident(_) | Tok::Str(_) | Tok::Lit | Tok::Punct(_) => {}
            }
            last = (last.1, tok);
        }
    }

    /// The pending features from `mark` on: declared when `on`, else dropped.
    fn settle(&mut self, mark: usize, on: bool) {
        if on && mark < self.out.pending.len() {
            if let Some(names) = self.out.pending.as_slice().get(mark..) {
                with alloc = self.alloc {
                    self.out.declared.extend_from_slice(names);
                }
            }
        }
        self.out.pending.truncate(mark);
    }

    /// The rest of a meta item, past the `,` or the closer that ends it.
    fn rest_of_meta(&mut self, lex: &mut Lex<'t, J>, d: &Dirs<'_>) -> R<'a, End> {
        loop {
            let (at, tok) = self.want(lex, d)?;
            match tok {
                Tok::Open(delimiter) => {
                    self.group(lex, d, delimiter, false)?;
                }
                Tok::Punct(b',') => return Ok(End::Comma),
                Tok::Close(close) => return Ok(End::Close(at, close)),
                Tok::Ident(_) | Tok::Str(_) | Tok::Lit | Tok::Punct(_) => {}
            }
        }
    }

    /// One meta item of an attribute (after `#[`, or in `cfg_attr(..)` after its predicate).
    fn meta(&mut self, lex: &mut Lex<'t, J>, d: &Dirs<'_>, st: &mut Attrs<'a>) -> R<'a, End> {
        let (at, token) = self.want(lex, d)?;
        let name = match token {
            Tok::Ident(name) => name,
            Tok::Close(close) => return Ok(End::Close(at, close)),
            Tok::Punct(b',') => return Ok(End::Comma),
            Tok::Open(delimiter) => {
                self.group(lex, d, delimiter, false)?;
                return self.rest_of_meta(lex, d);
            }
            Tok::Str(_) | Tok::Lit | Tok::Punct(_) => return self.rest_of_meta(lex, d),
        };
        let (open, tok) = self.want(lex, d)?;
        match tok {
            Tok::Punct(b',') => Ok(End::Comma),
            Tok::Close(close) => Ok(End::Close(open, close)),
            // A path (`rustfmt::skip`, `diagnostic::on_unimplemented`): no builtin.
            Tok::Punct(b':') => self.rest_of_meta(lex, d),
            Tok::Punct(b'=') => {
                if name == "path" {
                    let (at, value) = self.want(lex, d)?;
                    match value {
                        Tok::Str(_) => {
                            st.path = Some(self.path_literal(lex, d, at)?);
                            return match self.want(lex, d)? {
                                (_, Tok::Punct(b',')) => Ok(End::Comma),
                                (at, Tok::Close(close)) => Ok(End::Close(at, close)),
                                (extra, Tok::Ident(_) | Tok::Str(_) | Tok::Lit | Tok::Punct(_) | Tok::Open(_)) => {
                                    Err(ScanError::Unfollowed { file: d.file_in(self.alloc), at: extra })
                                }
                            };
                        }
                        Tok::Ident(_) | Tok::Lit | Tok::Punct(_) | Tok::Open(_) | Tok::Close(_) => {
                            return Err(ScanError::Unfollowed { file: d.file_in(self.alloc), at });
                        }
                    }
                }
                self.rest_of_meta(lex, d)
            }
            Tok::Open(b'(') => {
                match name {
                    "cfg" => {
                        let close = self.group(lex, d, b'(', false)?;
                        let predicate = lex.text.get(open + 1..close)
                            .ok_or_else(|| ScanError::Text { file: d.file_in(self.alloc), at: open })?;
                        match self.cfg.eval(predicate) {
                            Some(on) => st.on &= on,
                            None => return Err(ScanError::Cfg { file: d.file_in(self.alloc), at: open }),
                        }
                    }
                    "cfg_attr" => {
                        if self.cfg_attr(lex, d, open)? {
                            return Ok(End::Nested(open));
                        }
                    }
                    name if STABILITY.contains(&name) => {
                        let mut at_key = true;
                        let mut found = false;
                        loop {
                            let (at, tok) = self.want(lex, d)?;
                            match tok {
                                Tok::Open(delimiter) => {
                                    self.group(lex, d, delimiter, false)?;
                                }
                                Tok::Close(close) => {
                                    self.check_close(d, b'(', close, at)?;
                                    if !found {
                                        return Err(ScanError::Unfollowed { file: d.file_in(self.alloc), at: open });
                                    }
                                    break;
                                }
                                Tok::Ident("feature") if at_key => {
                                    if found || !self.eat(lex, d, Tok::Punct(b'='))? {
                                        return Err(ScanError::Text { file: d.file_in(self.alloc), at });
                                    }
                                    let (start, value) = self.want(lex, d)?;
                                    let Tok::Str(feature) = value else {
                                        return Err(ScanError::Unfollowed { file: d.file_in(self.alloc), at: start });
                                    };
                                    // Listed borrows names. Escaped spellings cannot be
                                    // returned decoded, and byte/C literals are not strings.
                                    let prefix = lex.text.as_bytes().get(start).copied();
                                    if feature.is_empty() || !matches!(prefix, Some(b'"' | b'r')) || feature.contains('\\')
                                        || !matches!(self.peek(lex, d)?, Some(Tok::Punct(b',') | Tok::Close(_)))
                                    {
                                        return Err(ScanError::Unfollowed { file: d.file_in(self.alloc), at: start });
                                    }
                                    found = true;
                                    with alloc = self.alloc { self.out.pending.push(feature) }
                                }
                                Tok::Ident(_) | Tok::Str(_) | Tok::Lit | Tok::Punct(_) => {}
                            }
                            at_key = tok == Tok::Punct(b',');
                        }
                    }
                    _ => {
                        self.group(lex, d, b'(', false)?;
                    }
                }
                self.rest_of_meta(lex, d)
            }
            Tok::Open(delimiter) => {
                self.group(lex, d, delimiter, false)?;
                self.rest_of_meta(lex, d)
            }
            Tok::Ident(_) | Tok::Str(_) | Tok::Lit | Tok::Punct(_) => self.rest_of_meta(lex, d),
        }
    }

    /// Leave the lexer at the first active attribute or skip the disabled list.
    fn cfg_attr(&mut self, lex: &mut Lex<'t, J>, d: &Dirs<'_>, open: usize) -> R<'a, bool> {
        let comma = loop {
            let (at, tok) = self.want(lex, d)?;
            match tok {
                Tok::Open(delimiter) => {
                    self.group(lex, d, delimiter, false)?;
                }
                Tok::Close(_) => return Err(ScanError::Text { file: d.file_in(self.alloc), at }),
                Tok::Punct(b',') => break at,
                Tok::Ident(_) | Tok::Str(_) | Tok::Lit | Tok::Punct(_) => {}
            }
        };
        let predicate = lex.text.get(open + 1..comma)
            .ok_or_else(|| ScanError::Text { file: d.file_in(self.alloc), at: open })?;
        match self.cfg.eval(predicate) {
            Some(true) => Ok(true),
            Some(false) => {
                self.group(lex, d, b'(', false)?;
                Ok(false)
            }
            None => Err(ScanError::Cfg { file: d.file_in(self.alloc), at: open }),
        }
    }

    /// The attributes `#[..]` (or, `inner`, `#![..]`) next, read into `st`.
    fn attributes(&mut self, lex: &mut Lex<'t, J>, d: &Dirs<'_>, inner: bool, st: &mut Attrs<'a>) -> R<'a, ()> {
        let before = lex.at;
        loop {
            let mut l = *lex;
            if self.next(&mut l, d)?.map(|(_, t)| t) != Some(Tok::Punct(b'#')) {
                break;
            }
            if inner && self.next(&mut l, d)?.map(|(_, t)| t) != Some(Tok::Punct(b'!')) {
                break;
            }
            let Some((at, Tok::Open(b'['))) = self.next(&mut l, d)? else { break };
            *lex = l;
            // Every active cfg_attr has the same continuation: after its closing
            // parenthesis, finish the enclosing meta item. A count suffices.
            let mut depth = 0;
            let mut end = self.meta(lex, d, st)?;
            loop {
                end = match end {
                    End::Nested(open) => {
                        depth = self.deeper(d, open, depth)?;
                        self.meta(lex, d, st)?
                    }
                    End::Comma if depth == 0 => return Err(ScanError::Text { file: d.file_in(self.alloc), at }),
                    End::Comma => self.meta(lex, d, st)?,
                    End::Close(end, close) if depth == 0 => {
                        self.check_close(d, b'[', close, end)?;
                        break;
                    }
                    End::Close(end, close) => {
                        self.check_close(d, b'(', close, end)?;
                        depth -= 1;
                        self.rest_of_meta(lex, d)?
                    }
                };
            }
        }
        // An outer attribute needs an item, field or variant before we settle its names.
        if !inner && lex.at != before
            && matches!(self.peek(lex, d)?, None | Some(Tok::Close(_) | Tok::Punct(b',' | b';')))
        {
            return Err(ScanError::Text { file: d.file_in(self.alloc), at: lex.at });
        }
        Ok(())
    }

    /// The items of a module or a block up to its closer (consumed) or the file's end.
    fn items(&mut self, lex: &mut Lex<'t, J>, d: &Dirs<'_>, on: bool, depth: usize, braced: bool) -> R<'a, ()> {
        if depth > MOST_ITEM_DEPTH {
            return Err(ScanError::TooDeep { file: d.file_in(self.alloc), at: lex.at });
        }
        let mark = self.out.pending.len();
        let mut st = Attrs { on: true, path: None };
        self.attributes(lex, d, true, &mut st)?;
        let on = on && st.on;
        self.settle(mark, on);
        loop {
            let mark = self.out.pending.len();
            let mut st = Attrs { on: true, path: None };
            self.attributes(lex, d, false, &mut st)?;
            let item_on = on && st.on;
            self.settle(mark, item_on);
            match self.item(lex, d, item_on, st.path.as_deref(), depth)? {
                Step::More => {}
                Step::End if !braced => return Ok(()),
                Step::End => return Err(ScanError::Text { file: d.file_in(self.alloc), at: lex.at }),
                Step::Close(at, close) if braced => return self.check_close(d, b'{', close, at),
                Step::Close(at, _) => return Err(ScanError::Text { file: d.file_in(self.alloc), at }),
            }
        }
    }

    /// One item, its attributes read.
    fn item(&mut self, lex: &mut Lex<'t, J>, d: &Dirs<'_>, on: bool, path: Option<&str>, depth: usize) -> R<'a, Step> {
        let Some((mut at, mut tok)) = self.next(lex, d)? else { return Ok(Step::End) };
        loop {
            match tok {
                Tok::Ident("pub") => {
                    if self.eat(lex, d, Tok::Open(b'('))? {
                        self.group(lex, d, b'(', false)?;
                    }
                }
                Tok::Ident("unsafe" | "async" | "default" | "auto" | "safe") => {}
                Tok::Ident("extern") => {
                    if let Some(Tok::Str(_)) = self.peek(lex, d)? {
                        self.want(lex, d)?;
                    }
                    match self.peek(lex, d)? {
                        Some(Tok::Open(b'{')) => {
                            let (open, _) = self.want(lex, d)?;
                            let depth = self.deeper(d, open, depth)?;
                            self.items(lex, d, on, depth, true)?;
                            return Ok(Step::More);
                        }
                        Some(Tok::Ident("crate")) => return self.rest(lex, d, on),
                        Some(Tok::Ident(_) | Tok::Str(_) | Tok::Lit | Tok::Punct(_) | Tok::Open(_) | Tok::Close(_)) | None => {}
                    }
                }
                Tok::Ident("const") => {
                    if !matches!(self.peek(lex, d)?, Some(Tok::Ident("fn" | "unsafe" | "async" | "extern"))) {
                        return self.rest(lex, d, on);
                    }
                }
                Tok::Ident(_) | Tok::Str(_) | Tok::Lit | Tok::Punct(_) | Tok::Open(_) | Tok::Close(_) => break,
            }
            (at, tok) = self.want(lex, d)?;
        }
        match tok {
            Tok::Close(close) => Ok(Step::Close(at, close)),
            Tok::Punct(b';') => Ok(Step::More),
            Tok::Ident("mod") => {
                let (start, token) = self.want(lex, d)?;
                let Tok::Ident(name) = token else {
                    return Err(ScanError::Text { file: d.file_in(self.alloc), at: start });
                };
                let (open, next) = self.want(lex, d)?;
                match next {
                    Tok::Punct(b';') => {
                        if on {
                            self.file_mod(d, name, path, at, depth)?;
                        }
                        Ok(Step::More)
                    }
                    Tok::Open(b'{') => {
                        let child = match path {
                            Some(p) => joined(d.path_dir, &[p], self.alloc),
                            None => joined(d.dir, &[name], self.alloc),
                        };
                        let dirs = Dirs { dir: &child, path_dir: &child, file: d.file };
                        let depth = self.deeper(d, open, depth)?;
                        self.items(lex, &dirs, on, depth, true)?;
                        Ok(Step::More)
                    }
                    Tok::Ident(_) | Tok::Str(_) | Tok::Lit | Tok::Punct(_) | Tok::Open(_) | Tok::Close(_) => {
                        Err(ScanError::Text { file: d.file_in(self.alloc), at: open })
                    }
                }
            }
            Tok::Ident("impl" | "trait") => loop {
                let (open, tok) = self.want(lex, d)?;
                match tok {
                    Tok::Open(b'{') => {
                        let depth = self.deeper(d, open, depth)?;
                        self.items(lex, d, on, depth, true)?;
                        return Ok(Step::More);
                    }
                    Tok::Open(delimiter) => {
                        self.group(lex, d, delimiter, on)?;
                    }
                    Tok::Punct(b';') => return Ok(Step::More),
                    Tok::Close(close) => return Ok(Step::Close(open, close)),
                    Tok::Ident(_) | Tok::Str(_) | Tok::Lit | Tok::Punct(_) => {}
                }
            },
            Tok::Ident("struct" | "union" | "enum") => loop {
                let (open, tok) = self.want(lex, d)?;
                match tok {
                    Tok::Open(b'{') => {
                        let depth = self.deeper(d, open, depth)?;
                        self.list(lex, d, on, depth, b'{')?;
                        return Ok(Step::More);
                    }
                    Tok::Open(b'(') => {
                        let depth = self.deeper(d, open, depth)?;
                        self.list(lex, d, on, depth, b'(')?;
                    }
                    Tok::Open(delimiter) => {
                        self.group(lex, d, delimiter, on)?;
                    }
                    Tok::Punct(b';') => return Ok(Step::More),
                    Tok::Close(close) => return Ok(Step::Close(open, close)),
                    Tok::Ident(_) | Tok::Str(_) | Tok::Lit | Tok::Punct(_) => {}
                }
            },
            Tok::Ident("fn" | "macro") => loop {
                let (open, tok) = self.want(lex, d)?;
                match tok {
                    Tok::Open(b'{') => {
                        self.group(lex, d, b'{', on)?;
                        return Ok(Step::More);
                    }
                    Tok::Open(delimiter) => {
                        self.group(lex, d, delimiter, on)?;
                    }
                    Tok::Punct(b';') => return Ok(Step::More),
                    Tok::Close(close) => return Ok(Step::Close(open, close)),
                    Tok::Ident(_) | Tok::Str(_) | Tok::Lit | Tok::Punct(_) => {}
                }
            },
            Tok::Ident(first) => {
                // A macro call `a::b!(..)`, `name! { .. }` (`macro_rules! name { .. }` among
                // them), else another item.
                let mut l = *lex;
                let mut name = first;
                let call = loop {
                    match self.next(&mut l, d)?.map(|(_, t)| t) {
                        Some(Tok::Punct(b'!')) => break true,
                        Some(Tok::Punct(b':')) => {
                            if self.next(&mut l, d)?.map(|(_, t)| t) != Some(Tok::Punct(b':')) {
                                break false;
                            }
                            match self.next(&mut l, d)?.map(|(_, t)| t) {
                                Some(Tok::Ident(segment)) => name = segment,
                                Some(Tok::Str(_) | Tok::Lit | Tok::Punct(_) | Tok::Open(_) | Tok::Close(_)) | None => break false,
                            }
                        }
                        Some(Tok::Ident(_) | Tok::Str(_) | Tok::Lit | Tok::Punct(_) | Tok::Open(_) | Tok::Close(_)) | None => break false,
                    }
                };
                if !call {
                    return self.rest(lex, d, on);
                }
                *lex = l;
                if name == "macro_rules" {
                    let (at, token) = self.want(lex, d)?;
                    if !matches!(token, Tok::Ident(_)) {
                        return Err(ScanError::Text { file: d.file_in(self.alloc), at });
                    }
                }
                let (open, tok) = self.want(lex, d)?;
                match (name, tok) {
                    // The selected branch charges one level when it enters items.
                    ("cfg_select", Tok::Open(b'{')) => self.cfg_select(lex, d, on, depth)?,
                    ("cfg_if", Tok::Open(b'{')) => self.cfg_if(lex, d, on, depth)?,
                    ("include", Tok::Open(delimiter)) => self.include(lex, d, open, delimiter, on, depth)?,
                    (_, Tok::Open(delimiter)) => {
                        self.group(lex, d, delimiter, on)?;
                    }
                    (_, Tok::Ident(_) | Tok::Str(_) | Tok::Lit | Tok::Punct(_) | Tok::Close(_)) => {
                        return Err(ScanError::Text { file: d.file_in(self.alloc), at: open });
                    }
                }
                self.eat(lex, d, Tok::Punct(b';'))?;
                Ok(Step::More)
            }
            Tok::Open(delimiter) => {
                self.group(lex, d, delimiter, on)?;
                self.rest(lex, d, on)
            }
            Tok::Str(_) | Tok::Lit | Tok::Punct(_) => self.rest(lex, d, on),
        }
    }

    /// The rest of an item of no body the walk reads: past its `;`, or past a `{..}` that ends
    /// it (`use a::{b, c}` leaves its `;` an empty item).
    fn rest(&mut self, lex: &mut Lex<'t, J>, d: &Dirs<'_>, on: bool) -> R<'a, Step> {
        loop {
            let Some((open, tok)) = self.next(lex, d)? else { return Ok(Step::End) };
            match tok {
                Tok::Punct(b';') => return Ok(Step::More),
                Tok::Open(b'{') => {
                    self.group(lex, d, b'{', on)?;
                    return Ok(Step::More);
                }
                Tok::Open(delimiter) => {
                    self.group(lex, d, delimiter, on)?;
                }
                Tok::Close(close) => return Ok(Step::Close(open, close)),
                Tok::Ident(_) | Tok::Str(_) | Tok::Lit | Tok::Punct(_) => {}
            }
        }
    }

    /// Fields or variants up to the list's closer, each with its own attributes.
    fn list(&mut self, lex: &mut Lex<'t, J>, d: &Dirs<'_>, on: bool, depth: usize, mut delimiter: u8) -> R<'a, ()> {
        let mut stack = [(false, false, 0u8); MOST_DEPTH];
        let mut sp = 0usize;
        let mut cur_on = on;
        let mut cur_depth = depth;
        'elem: loop {
            let mark = self.out.pending.len();
            let mut st = Attrs { on: true, path: None };
            self.attributes(lex, d, false, &mut st)?;
            let mut element_on = cur_on && st.on;
            self.settle(mark, element_on);
            loop {
                let (open, tok) = self.want(lex, d)?;
                match tok {
                    Tok::Close(close) => {
                        self.check_close(d, delimiter, close, open)?;
                        if sp == 0 {
                            return Ok(());
                        }
                        sp -= 1;
                        let &(prev_on, prev_elem, prev_delimiter) = stack.get(sp)
                            .ok_or_else(|| ScanError::Text { file: d.file_in(self.alloc), at: open })?;
                        delimiter = prev_delimiter;
                        cur_on = prev_on;
                        element_on = prev_elem;
                        cur_depth -= 1;
                    }
                    Tok::Punct(b',') => continue 'elem,
                    Tok::Open(next @ (b'{' | b'(')) => {
                        let next_depth = self.deeper(d, open, cur_depth)?;
                        let slot = stack.get_mut(sp)
                            .ok_or_else(|| ScanError::TooDeep { file: d.file_in(self.alloc), at: open })?;
                        *slot = (cur_on, element_on, delimiter);
                        delimiter = next;
                        sp += 1;
                        cur_on = element_on;
                        cur_depth = next_depth;
                        continue 'elem;
                    }
                    Tok::Open(delimiter) => {
                        self.group(lex, d, delimiter, element_on)?;
                    }
                    Tok::Ident(_) | Tok::Str(_) | Tok::Lit | Tok::Punct(_) => {}
                }
            }
        }
    }

    /// `cfg_select! { pred => { items } .. _ => { items } }` after its `{`: the first arm whose
    /// predicate holds.
    fn cfg_select(&mut self, lex: &mut Lex<'t, J>, d: &Dirs<'_>, on: bool, depth: usize) -> R<'a, ()> {
        let mut chosen = false;
        loop {
            let (start, tok) = self.want(lex, d)?;
            if let Tok::Close(close) = tok {
                self.check_close(d, b'{', close, start)?;
                return Ok(());
            }
            let mut tok = tok;
            let mut at = start;
            let arrow = loop {
                match tok {
                    Tok::Punct(b'=') if self.peek(lex, d)? == Some(Tok::Punct(b'>')) => {
                        self.want(lex, d)?;
                        break at;
                    }
                    Tok::Open(delimiter) => {
                        self.group(lex, d, delimiter, false)?;
                    }
                    Tok::Close(_) => return Err(ScanError::Text { file: d.file_in(self.alloc), at }),
                    Tok::Ident(_) | Tok::Str(_) | Tok::Lit | Tok::Punct(_) => {}
                }
                (at, tok) = self.want(lex, d)?;
            };
            let predicate = lex.text.get(start..arrow)
                .ok_or_else(|| ScanError::Text { file: d.file_in(self.alloc), at: start })?.trim();
            let holds = match predicate {
                "_" => true,
                predicate => match self.cfg.eval(predicate) {
                    Some(holds) => holds,
                    None => return Err(ScanError::Cfg { file: d.file_in(self.alloc), at: start }),
                },
            };
            let (open, body) = self.want(lex, d)?;
            if body != Tok::Open(b'{') {
                return Err(ScanError::Unfollowed { file: d.file_in(self.alloc), at: open });
            }
            if on && holds && !chosen {
                chosen = true;
                let depth = self.deeper(d, open, depth)?;
                self.items(lex, d, true, depth, true)?;
            } else {
                self.group(lex, d, b'{', false)?;
            }
            self.eat(lex, d, Tok::Punct(b','))?;
        }
    }

    /// `cfg_if! { if #[cfg(p)] { items } else if #[cfg(q)] { items } else { items } }` after its
    /// `{` (the cfg-if crate's grammar; std's `backtrace` and `sys` use it): in each chain, the
    /// first branch whose predicate holds. Any other shape could hide a module: `Unfollowed`.
    fn cfg_if(&mut self, lex: &mut Lex<'t, J>, d: &Dirs<'_>, on: bool, depth: usize) -> R<'a, ()> {
        loop {
            let (at, tok) = self.want(lex, d)?;
            match tok {
                Tok::Close(close) => return self.check_close(d, b'{', close, at),
                Tok::Ident("if") => {}
                Tok::Ident(_) | Tok::Str(_) | Tok::Lit | Tok::Punct(_) | Tok::Open(_) => {
                    return Err(ScanError::Unfollowed { file: d.file_in(self.alloc), at });
                }
            }
            let mut chosen = false;
            loop {
                let take = self.cfg_if_predicate(lex, d)? && !chosen;
                self.cfg_if_branch(lex, d, on && take, depth)?;
                chosen |= take;
                if !self.eat(lex, d, Tok::Ident("else"))? {
                    break;
                }
                if !self.eat(lex, d, Tok::Ident("if"))? {
                    self.cfg_if_branch(lex, d, on && !chosen, depth)?;
                    break;
                }
            }
        }
    }

    /// A `cfg_if!` branch's `#[cfg(predicate)]`, read and evaluated.
    fn cfg_if_predicate(&mut self, lex: &mut Lex<'t, J>, d: &Dirs<'_>) -> R<'a, bool> {
        for want in [Tok::Punct(b'#'), Tok::Open(b'['), Tok::Ident("cfg")] {
            let (at, got) = self.want(lex, d)?;
            if got != want {
                return Err(ScanError::Unfollowed { file: d.file_in(self.alloc), at });
            }
        }
        let (open, paren) = self.want(lex, d)?;
        if paren != Tok::Open(b'(') {
            return Err(ScanError::Unfollowed { file: d.file_in(self.alloc), at: open });
        }
        let close = self.group(lex, d, b'(', false)?;
        let (end, bracket) = self.want(lex, d)?;
        if !matches!(bracket, Tok::Close(b']')) {
            return Err(ScanError::Unfollowed { file: d.file_in(self.alloc), at: end });
        }
        let predicate = lex.text.get(open + 1..close)
            .ok_or_else(|| ScanError::Text { file: d.file_in(self.alloc), at: open })?;
        match self.cfg.eval(predicate.trim()) {
            Some(holds) => Ok(holds),
            None => Err(ScanError::Cfg { file: d.file_in(self.alloc), at: open }),
        }
    }

    /// A `cfg_if!` branch's `{ items }`: walked when `on`, else passed over.
    fn cfg_if_branch(&mut self, lex: &mut Lex<'t, J>, d: &Dirs<'_>, on: bool, depth: usize) -> R<'a, ()> {
        let (open, body) = self.want(lex, d)?;
        if body != Tok::Open(b'{') {
            return Err(ScanError::Unfollowed { file: d.file_in(self.alloc), at: open });
        }
        if on {
            let depth = self.deeper(d, open, depth)?;
            self.items(lex, d, true, depth, true)
        } else {
            self.group(lex, d, b'{', false).map(|_| ())
        }
    }

    /// Decode the complete token so raw and cooked paths follow the expander's newline rules.
    fn path_literal(&self, lex: &Lex<'t, J>, d: &Dirs<'_>, at: usize) -> R<'a, GuardedString<'a>> {
        let token = lex.text.get(at..lex.at)
            .ok_or_else(|| ScanError::Text { file: d.file_in(self.alloc), at })?;
        let bytes = token.as_bytes();
        let has_bare_cr = bytes.iter().enumerate().any(|(i, &b)| b == b'\r' && bytes.get(i + 1) != Some(&b'\n'));
        if has_bare_cr {
            return Err(ScanError::Unfollowed { file: d.file_in(self.alloc), at });
        }
        let mut path = GuardedString::new_in(self.alloc);
        if !blaze_expand::decode_str_literal(token, |ch| path.push(ch)) {
            return Err(ScanError::Unfollowed { file: d.file_in(self.alloc), at });
        }
        Ok(path)
    }

    fn check_close(&self, d: &Dirs<'_>, open: u8, close: u8, at: usize) -> R<'a, ()> {
        if !matches!((open, close), (b'(', b')') | (b'[', b']') | (b'{', b'}')) {
            return Err(ScanError::Text { file: d.file_in(self.alloc), at });
        }
        Ok(())
    }

    /// `include!("file")` after its opener: relative to the containing source file,
    /// even inside an inline module.
    fn include(&mut self, lex: &mut Lex<'t, J>, d: &Dirs<'_>, open: usize, delimiter: u8, on: bool, depth: usize) -> R<'a, ()> {
        if !on {
            // Disabled calls may have computed arguments. Only their groups must balance.
            return self.group(lex, d, delimiter, false).map(|_| ());
        }
        let (start, Tok::Str(_)) = self.want(lex, d)? else {
            return Err(ScanError::Unfollowed { file: d.file_in(self.alloc), at: open });
        };
        let file = self.path_literal(lex, d, start)?;
        self.eat(lex, d, Tok::Punct(b','))?;
        let (at, tok) = self.want(lex, d)?;
        let Tok::Close(close) = tok else {
            return Err(ScanError::Unfollowed { file: d.file_in(self.alloc), at: open });
        };
        self.check_close(d, delimiter, close, at)?;
        let depth = self.deeper(d, open, depth)?;
        self.file(joined(parent(d.file), &[file.as_str()], self.alloc), None, depth)
    }

    /// `mod name;` (on, at `at`): its file, by `#[path]` or the Reference's rules.
    fn file_mod(&mut self, d: &Dirs<'_>, name: &str, path: Option<&str>, at: usize, depth: usize) -> R<'a, ()> {
        let alloc = self.alloc;
        let depth = self.deeper(d, at, depth)?;
        if let Some(p) = path {
            return self.file(joined(d.path_dir, &[p], alloc), None, depth);
        }
        let sub = joined(d.dir, &[name], alloc);
        let mut flat_bl = sub.clone();
        flat_bl.push_str(".bl");
        let mut flat_rs = sub.clone();
        flat_rs.push_str(".rs");
        let mod_bl = joined(&sub, &["mod.bl"], alloc);
        let mod_rs = joined(&sub, &["mod.rs"], alloc);
        let exists = |path: &str| self.texts.read(path).is_some();
        match (exists(&flat_bl), exists(&flat_rs), exists(&mod_bl), exists(&mod_rs)) {
            (true, false, false, false) => self.file(flat_bl, Some(&sub), depth),
            // The module walk takes x.rs when both Rust paths exist.
            (false, true, false, _) => self.file(flat_rs, Some(&sub), depth),
            (false, false, true, false) => self.file(mod_bl, None, depth),
            (false, false, false, _) => self.file(mod_rs, None, depth),
            (true, true, _, _) | (_, _, true, true)
            | (true, false, true, false) | (true, false, false, true)
            | (false, true, true, false) => {
                Err(ScanError::Unfollowed { file: d.file_in(alloc), at })
            }
        }
    }
}

#[cfg(test)]
mod tests;
#[cfg(test)]
mod jump_tests;
