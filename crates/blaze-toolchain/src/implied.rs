//! A toolchain crate's implicit sysroot dependency: a fact of its own text, read once by the
//! cutter (scripts/src/bin/toolchain_cut.rs) and written into the manifest as data, one value
//! per unit and target ([`ImplicitSysroot`], the unit row's `sysroot`), and as real dependency
//! edges of that unit ([`implied_edges`]). So a reader opens Rust's `std` exactly when a crate
//! of its closure names it, by walking edges, with no special case; and which sysroot crates a
//! crate is given is read from its row's edges, in one home.
//!
//! The Rust Reference, "Preludes", "Extern prelude": "`core` is always added to the extern
//! prelude. `std` is added as long as the `no_std` attribute is not specified in the crate
//! root"; "The `no_std` attribute": it "prevents `std` from being added to the extern prelude"
//! and makes the standard prelude `core`'s; "The `no_core` attribute": it "prevents `core`
//! from being added to the extern prelude" (and with it every injected crate). `extern crate`:
//! "If the `extern crate` appears in the crate root, then the crate name is also added to the
//! extern prelude"; its crate is found in the sysroot when no `--extern` of that name is given
//! (so an explicit dependency of the same name wins, here and in [`implied_edges`]).
//!
//! What is read ([`crate_facts`]; sans-IO: the caller hands each file's text in by its path in
//! the crate's pack, which the crate's pack digest covers whole, so the row moves with every
//! file read here: rule 21):
//! - the ROOT file's inner attributes `#![no_std]`, `#![no_core]`, and `#![cfg_attr(pred, ..)]`
//!   holding them (nested `cfg_attr` too), the predicate evaluated under the unit's cfg: the
//!   target's atoms as the toolchain records them and `feature = ".."` per feature on. `test`
//!   is not among them (a library unit is no test). A predicate naming `debug_assertions` is
//!   refused by name: the cut is the same for every profile, so its value is not known here.
//! - EVERY module's `extern crate core|alloc|std` items (the Reference, "Extern crate
//!   declarations": the item asks for its crate wherever it is written, binding the name in
//!   that scope; bstd writes `extern crate std;` in `mod rt`), in the root file, in inline
//!   `mod m { .. }` bodies, inside blocks, and in every module file a live `mod m;` loads (the
//!   Reference, "Modules", "Module source filenames" and "The `path` attribute"). `extern
//!   crate x as y` asks for `x`; `extern crate self` for no crate. An item, a module or a
//!   module file counts only while every `#[cfg(..)]` (and `#[cfg_attr(.., cfg(..))]`) on it
//!   and on what holds it, and every `#![cfg(..)]` of a module, holds: one rule for all of them.
//! - Out of reach: an `extern crate` written by a macro call's expansion (the tokens of every
//!   macro call and `macro_rules!` body are passed unread, as the item is not written there).
//!   Taking it needs the expansion, which the cutter does not run; the names run then refuses
//!   the crate's `extern crate` by name (blaze-scope `ScopeError::ExternCrate`): it never
//!   resolves silently.
//!
//! Only attributes that can change the answer have their predicates evaluated: a
//! `#![cfg_attr(debug_assertions, allow(dead_code))]` is not refused.

use blaze_own::cap::{BTreeSet, ThinStr, Vec};
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard};

/// What a unit's root gives it from the sysroot with nothing in its manifest.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum ImplicitSysroot {
    /// `#![no_core]`: nothing (no `core`, no `std`, no prelude).
    None = 1,
    /// `#![no_std]`: `core`, and `core`'s prelude.
    Core = 2,
    /// Neither: `core`, `std`, and `std`'s prelude.
    Std = 3,
}

impl ImplicitSysroot {
    /// Stable sysroot tag shared by the manifest and world keys.
    pub const fn byte(self) -> u8 {
        match self {
            ImplicitSysroot::None => 1,
            ImplicitSysroot::Core => 2,
            ImplicitSysroot::Std => 3,
        }
    }

    /// The value whose byte in the record is `byte`.
    pub fn of(byte: u8) -> Option<ImplicitSysroot> {
        [ImplicitSysroot::None, ImplicitSysroot::Core, ImplicitSysroot::Std].into_iter().find(|s| s.byte() == byte)
    }

    /// As the record's documentation and a refusal name it.
    pub const fn name(self) -> &'static str {
        match self {
            ImplicitSysroot::None => "none",
            ImplicitSysroot::Core => "core",
            ImplicitSysroot::Std => "std",
        }
    }
}

/// What a crate's files say of the sysroot ([`crate_facts`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RootFacts {
    /// From the root's inner attributes.
    pub sysroot: ImplicitSysroot,
    /// A live `extern crate core` in any module of the crate.
    pub extern_core: bool,
    /// A live `extern crate alloc` in any module of the crate.
    pub extern_alloc: bool,
    /// A live `extern crate std` in any module of the crate.
    pub extern_std: bool,
}

/// How many files one crate's modules may span.
pub const MAX_FILES: usize = 4096;

type ErrorPath<'a> = (ThinStr, Alloc<'a>);

/// Why a crate's files could not be read for its sysroot: the file (its path in the pack) the
/// refusal is in, and why (its `line` is in that file).
pub struct CrateRefused<'t, 'a> {
    file: LinearGuard<ErrorPath<'a>, for<'b> fn(ErrorPath<'b>)>,
    pub why: ImpliedRefused<'t>,
}

impl CrateRefused<'_, '_> {
    /// The path in the pack, or empty if the root path itself could not be allocated.
    pub fn file(&self) -> &str {
        self.file.0.as_str()
    }
}

impl core::fmt::Debug for CrateRefused<'_, '_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("CrateRefused").field("file", &self.file()).field("why", &self.why).finish()
    }
}

impl core::fmt::Display for CrateRefused<'_, '_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{}: {}", self.file(), self.why)
    }
}

impl core::error::Error for CrateRefused<'_, '_> {}

/// Why a root's text could not be read for its sysroot. `line` is 1-based and saturates at `u32::MAX`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ImpliedRefused<'t> {
    /// A comment, string, character or bracket that does not close.
    Unclosed { what: &'static str, line: u32 },
    /// Why a cfg predicate or module's liveness could not be evaluated.
    Predicate { why: &'static str, line: u32 },
    /// A predicate word that is no `all`, `any` or `not`.
    UnknownPredicate { name: &'t str, line: u32 },
    /// A profile's atom: the cut is one for every profile.
    ProfileAtom { name: &'t str, line: u32 },
    /// A cfg value written with an escape or as no plain string.
    ValueForm { line: u32 },
    /// Predicates or `cfg_attr`s nested past [`MAX_DEPTH`].
    TooDeep { line: u32 },
    /// The crate's root is no UTF-8 file of its pack.
    NoRoot,
    /// A live `mod name;` whose file is not in the pack (`name.rs`, `name/mod.rs`, or its
    /// `#[path]`).
    ModuleFile { name: &'t str, line: u32 },
    /// A live `mod name;` with both `name.rs` and `name/mod.rs` (the Reference: an error, E0761).
    TwoModuleFiles { name: &'t str, line: u32 },
    /// A `#[path]` that is no plain string, or one that leaves the pack (`..` past its top).
    ModulePath { line: u32 },
    /// A constructed module path could not be decoded.
    PathEncoding { line: u32, why: core::str::Utf8Error },
    /// The scan could not allocate storage for paths or traversal state.
    Alloc { line: u32, why: AllocFailure },
    /// More than [`MAX_FILES`] module files.
    TooManyFiles,
}

impl core::fmt::Display for ImpliedRefused<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            ImpliedRefused::Unclosed { what, line } => write!(f, "line {line}: a {what} that does not close"),
            ImpliedRefused::Predicate { why, line } => write!(f, "line {line}: {why}"),
            ImpliedRefused::UnknownPredicate { name, line } => write!(f, "line {line}: `{name}(..)` is no cfg predicate (`all`, `any`, `not`)"),
            ImpliedRefused::ProfileAtom { name, line } => {
                write!(f, "line {line}: the sysroot a crate is given depends on `{name}`, a profile's atom; the toolchain is cut once for every profile")
            }
            ImpliedRefused::ValueForm { line } => write!(f, "line {line}: a cfg value that is not a plain string"),
            ImpliedRefused::TooDeep { line } => write!(f, "line {line}: cfg predicates or `cfg_attr`s nested past {MAX_DEPTH}"),
            ImpliedRefused::NoRoot => write!(f, "the crate's root is no UTF-8 file of its pack"),
            ImpliedRefused::ModuleFile { name, line } => {
                write!(f, "line {line}: `mod {name};` names no file of the crate's pack (`{name}.rs` or `{name}/mod.rs` beside it, or its `#[path]`)")
            }
            ImpliedRefused::TwoModuleFiles { name, line } => write!(f, "line {line}: `mod {name};` has both `{name}.rs` and `{name}/mod.rs` (E0761)"),
            ImpliedRefused::ModulePath { line } => write!(f, "line {line}: a `#[path]` that is no plain string or leaves the crate's pack"),
            ImpliedRefused::PathEncoding { line, why } => write!(f, "line {line}: invalid module path encoding: {why}"),
            ImpliedRefused::Alloc { line, why } => write!(f, "line {line}: while scanning modules: {why}"),
            ImpliedRefused::TooManyFiles => write!(f, "the crate's modules span more than {MAX_FILES} files"),
        }
    }
}

impl core::error::Error for ImpliedRefused<'_> {}

/// How deep predicates nest, and how many attributes one `cfg_attr` tree may hold.
pub const MAX_DEPTH: usize = 32;

fn line_of(text: &str, at: usize) -> u32 {
    let lines = text.bytes().take(at).filter(|b| *b == b'\n').count();
    u32::try_from(lines).unwrap_or(u32::MAX).saturating_add(1)
}

/// One token of Rust's lexical grammar, as far as attributes and item heads need it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Tok<'t> {
    Ident(&'t str),
    /// The name without `r#`, usable as an identifier but never a keyword.
    Raw(&'t str),
    /// A plain or raw string literal with no escape in it: its text.
    Str(&'t str),
    /// Any other literal (an escaped, byte or C string, a character, a number) or a lifetime.
    Lit,
    Punct(u8),
    Open(u8),
    Close(u8),
}

fn ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b >= 0x80
}

/// A lexer over `text[at..end]`.
#[derive(Clone, Copy)]
struct Lexer<'t> {
    text: &'t str,
    at: usize,
    end: usize,
}

impl<'t> Lexer<'t> {
    fn byte(&self, at: usize) -> Option<u8> {
        if at < self.end { self.text.as_bytes().get(at).copied() } else { None }
    }

    fn peek(&self, distance: usize) -> Option<u8> {
        self.byte(self.at.checked_add(distance)?)
    }

    // Each advance consumes matched bytes. A trailing backslash can skip one
    // past EOF, still below usize::MAX because str lengths fit isize.
    fn advance(&mut self, count: usize) {
        self.at = self.at.strict_add(count);
    }

    fn line(&self, at: usize) -> u32 {
        line_of(self.text, at)
    }

    fn token_text(&self, start: usize) -> Result<&'t str, ImpliedRefused<'t>> {
        self.text.get(start..self.at).ok_or_else(|| ImpliedRefused::Unclosed { what: "token", line: self.line(start) })
    }

    /// Past whitespace and comments (inner and outer doc comments are attributes that give no
    /// sysroot, so they are passed like comments).
    fn trivia(&mut self) -> Result<(), ImpliedRefused<'t>> {
        loop {
            match (self.byte(self.at), self.peek(1)) {
                (Some(c), _) if c.is_ascii_whitespace() => self.advance(1),
                (Some(b'/'), Some(b'/')) => {
                    while let Some(c) = self.byte(self.at) {
                        if c == b'\n' {
                            break;
                        }
                        self.advance(1);
                    }
                }
                (Some(b'/'), Some(b'*')) => {
                    let start = self.at;
                    self.advance(2);
                    let mut depth = 1usize;
                    while depth > 0 {
                        match (self.byte(self.at), self.peek(1)) {
                            (None, _) => return Err(ImpliedRefused::Unclosed { what: "block comment", line: self.line(start) }),
                            (Some(b'/'), Some(b'*')) => {
                                depth = depth.strict_add(1);
                                self.advance(2);
                            }
                            (Some(b'*'), Some(b'/')) => {
                                depth = depth.strict_sub(1);
                                self.advance(2);
                            }
                            (Some(_), _) => self.advance(1),
                        }
                    }
                }
                (None, _) | (Some(_), _) => return Ok(()),
            }
        }
    }

    /// A `"..."` whose opening quote is at `self.at`: its text and whether it holds an escape.
    fn quoted(&mut self) -> Result<(&'t str, bool), ImpliedRefused<'t>> {
        let open = self.at;
        self.advance(1);
        let mut escaped = false;
        loop {
            match self.byte(self.at) {
                None => return Err(ImpliedRefused::Unclosed { what: "string", line: self.line(open) }),
                Some(b'\\') => {
                    escaped = true;
                    self.advance(2);
                }
                Some(b'"') => {
                    let text = self.token_text(open.strict_add(1))?;
                    self.advance(1);
                    return Ok((text, escaped));
                }
                Some(_) => self.advance(1),
            }
        }
    }

    /// The hashes at `self.at` followed by `"`: their count, or `None` when no quote follows.
    fn raw_hashes(&self) -> Option<usize> {
        let mut n = 0usize;
        while self.peek(n) == Some(b'#') {
            n = n.strict_add(1);
        }
        (self.peek(n) == Some(b'"')).then_some(n)
    }

    /// A raw string whose hashes (`hashes` of them) start at `self.at`: its text.
    fn raw(&mut self, hashes: usize) -> Result<&'t str, ImpliedRefused<'t>> {
        let open = self.at;
        self.advance(hashes.strict_add(1));
        let start = self.at;
        loop {
            match self.byte(self.at) {
                None => return Err(ImpliedRefused::Unclosed { what: "raw string", line: self.line(open) }),
                Some(b'"') if (1..=hashes).all(|k| self.peek(k) == Some(b'#')) => {
                    let text = self.token_text(start)?;
                    self.advance(hashes.strict_add(1));
                    return Ok(text);
                }
                Some(_) => self.advance(1),
            }
        }
    }

    /// A character literal or a lifetime whose `'` is at `self.at`.
    fn quote(&mut self) -> Result<(), ImpliedRefused<'t>> {
        let open = self.at;
        self.advance(1);
        if self.byte(self.at) == Some(b'\\') {
            self.advance(2);
            loop {
                match self.byte(self.at) {
                    None => return Err(ImpliedRefused::Unclosed { what: "character", line: self.line(open) }),
                    Some(b'\'') => {
                        self.advance(1);
                        return Ok(());
                    }
                    Some(_) => self.advance(1),
                }
            }
        }
        let Some(first) = self.byte(self.at) else { return Err(ImpliedRefused::Unclosed { what: "character", line: self.line(open) }) };
        let width: usize = match first {
            0..0x80 => 1,
            0xC0..0xE0 => 2,
            0xE0..0xF0 => 3,
            _ => 4,
        };
        if self.peek(width) == Some(b'\'') {
            self.advance(width.strict_add(1));
            return Ok(());
        }
        // A lifetime or a label.
        while self.byte(self.at).map_or(false, ident_byte) {
            self.advance(1);
        }
        Ok(())
    }

    /// The next token and where it starts.
    fn next(&mut self) -> Result<Option<(Tok<'t>, usize)>, ImpliedRefused<'t>> {
        self.trivia()?;
        let start = self.at;
        let Some(c) = self.byte(start) else { return Ok(None) };
        let tok = match c {
            b'"' => match self.quoted()? {
                (text, false) => Tok::Str(text),
                (_, true) => Tok::Lit,
            },
            b'\'' => {
                self.quote()?;
                Tok::Lit
            }
            b'0'..=b'9' => {
                while self.byte(self.at).map_or(false, ident_byte) {
                    self.advance(1);
                }
                Tok::Lit
            }
            c if ident_byte(c) => {
                while self.byte(self.at).map_or(false, ident_byte) {
                    self.advance(1);
                }
                let word = self.token_text(start)?;
                match (word, self.byte(self.at)) {
                    ("b" | "c", Some(b'"')) => {
                        self.quoted()?;
                        Tok::Lit
                    }
                    ("b", Some(b'\'')) => {
                        self.quote()?;
                        Tok::Lit
                    }
                    ("r" | "br" | "cr", Some(b'"' | b'#')) => match self.raw_hashes() {
                        Some(hashes) => {
                            let text = self.raw(hashes)?;
                            if word == "r" { Tok::Str(text) } else { Tok::Lit }
                        }
                        // `r#ident`: a raw identifier.
                        None if word == "r" && self.peek(1).map_or(false, ident_byte) => {
                            self.advance(1);
                            let name = self.at;
                            while self.byte(self.at).map_or(false, ident_byte) {
                                self.advance(1);
                            }
                            Tok::Raw(self.token_text(name)?)
                        }
                        None => Tok::Ident(word),
                    },
                    (_, Some(_)) | (_, None) => Tok::Ident(word),
                }
            }
            b'(' | b'[' | b'{' => {
                self.advance(1);
                Tok::Open(c)
            }
            b')' | b']' | b'}' => {
                self.advance(1);
                Tok::Close(c)
            }
            _ => {
                self.advance(1);
                Tok::Punct(c)
            }
        };
        Ok(Some((tok, start)))
    }

    /// Past a bracketed group whose opener was just read at `open`: the range inside it.
    fn group(&mut self, open: usize) -> Result<(usize, usize), ImpliedRefused<'t>> {
        let inside = self.at;
        let mut depth = 1usize;
        loop {
            match self.next()? {
                None => return Err(ImpliedRefused::Unclosed { what: "bracket", line: self.line(open) }),
                Some((Tok::Open(_), _)) => depth = depth.strict_add(1),
                Some((Tok::Close(_), at)) => {
                    depth = depth.strict_sub(1);
                    if depth == 0 {
                        return Ok((inside, at));
                    }
                }
                Some(_) => {}
            }
        }
    }
}

/// A unit's cfg: (name, value) atoms.
pub type Cfg<'c> = &'c [(&'c str, Option<&'c str>)];

/// Whether a cfg predicate holds: or not known here, with the refusal it takes where the
/// answer depends on it (a profile's atom, a predicate this reader does not take).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Holds<'t> {
    Yes,
    No,
    Unknown(Undecided<'t>),
}

/// Retain the source offset until an edge actually needs this answer. Counting
/// lines eagerly rescans the file prefix for every profile-gated item.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Undecided<'t> {
    Profile(&'t str, &'t str, usize),
    Predicate(&'t str, &'t str, usize),
}

impl<'t> Holds<'t> {
    fn of(yes: bool) -> Holds<'t> {
        if yes { Holds::Yes } else { Holds::No }
    }

    /// Both: `No` wins over an unknown, which wins over `Yes`.
    fn and(self, other: Holds<'t>) -> Holds<'t> {
        match self {
            Holds::No => Holds::No,
            Holds::Yes => other,
            Holds::Unknown(_) => if other == Holds::No { Holds::No } else { self },
        }
    }

    /// Either: `Yes` wins over an unknown, which wins over `No`.
    fn or(self, other: Holds<'t>) -> Holds<'t> {
        match self {
            Holds::Yes => Holds::Yes,
            Holds::No => other,
            Holds::Unknown(_) => if other == Holds::Yes { Holds::Yes } else { self },
        }
    }

    fn not(self) -> Holds<'t> {
        match self {
            Holds::Yes => Holds::No,
            Holds::No => Holds::Yes,
            Holds::Unknown(e) => Holds::Unknown(e),
        }
    }

    /// As a yes or no, where the answer depends on it: an unknown is its refusal.
    fn known(self) -> Result<bool, ImpliedRefused<'t>> {
        match self {
            Holds::Yes => Ok(true),
            Holds::No => Ok(false),
            Holds::Unknown(Undecided::Profile(name, text, at)) => Err(ImpliedRefused::ProfileAtom { name, line: line_of(text, at) }),
            Holds::Unknown(Undecided::Predicate(name, text, at)) => Err(ImpliedRefused::UnknownPredicate { name, line: line_of(text, at) }),
        }
    }
}

fn atom<'t>(name: &'t str, value: Option<&str>, cfg: Cfg<'_>, text: &'t str, at: usize) -> Holds<'t> {
    if name == "debug_assertions" {
        return Holds::Unknown(Undecided::Profile(name, text, at));
    }
    Holds::of(cfg.iter().any(|(n, v)| *n == name && *v == value))
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Combine {
    All,
    Any,
    Not,
}

/// One cfg predicate read from `lx` and evaluated under `cfg`, where the answer depends on it:
/// one not known here is its refusal.
fn predicate<'t>(lx: &mut Lexer<'t>, cfg: Cfg<'_>) -> Result<bool, ImpliedRefused<'t>> {
    holds(lx, cfg)?.known()
}

/// One cfg predicate read from `lx` and evaluated under `cfg` (an explicit stack, no
/// recursion); `lx` is left just past it. A predicate this reader does not take, or a
/// profile's atom, is `Unknown` (its refusal kept); a token no predicate holds is refused.
fn holds<'t>(lx: &mut Lexer<'t>, cfg: Cfg<'_>) -> Result<Holds<'t>, ImpliedRefused<'t>> {
    let mut stack = [(Combine::All, Holds::No, 0usize); MAX_DEPTH];
    let mut depth = 0usize;
    loop {
        let before = lx.at;
        let Some((tok, at)) = lx.next()? else {
            return Err(ImpliedRefused::Predicate { why: "a cfg predicate cut short", line: lx.line(before) });
        };
        let value = match tok {
            Tok::Ident(name) | Tok::Raw(name) => {
                let save = lx.at;
                match lx.next()? {
                    Some((Tok::Open(b'('), open)) => {
                        let kind = match name {
                            "all" => Combine::All,
                            "any" => Combine::Any,
                            "not" => Combine::Not,
                            // `version(..)`, `target(..)`: not known here; passed whole.
                            _ => {
                                lx.group(open)?;
                                Combine::All
                            }
                        };
                        if !matches!(name, "all" | "any" | "not") {
                            Holds::Unknown(Undecided::Predicate(name, lx.text, at))
                        } else {
                            let slot = stack.get_mut(depth).ok_or_else(|| ImpliedRefused::TooDeep { line: lx.line(at) })?;
                            *slot = (kind, Holds::of(kind == Combine::All), 0);
                            depth = depth.strict_add(1);
                            continue;
                        }
                    }
                    Some((Tok::Punct(b'='), _)) => match lx.next()? {
                        Some((Tok::Str(value), _)) => atom(name, Some(value), cfg, lx.text, at),
                        Some(_) | None => return Err(ImpliedRefused::ValueForm { line: lx.line(at) }),
                    },
                    Some(_) | None => {
                        lx.at = save;
                        match name {
                            "true" if matches!(tok, Tok::Ident(_)) => Holds::Yes,
                            "false" if matches!(tok, Tok::Ident(_)) => Holds::No,
                            _ => atom(name, None, cfg, lx.text, at),
                        }
                    }
                }
            }
            Tok::Punct(b',') if depth > 0 => continue,
            Tok::Close(b')') if depth > 0 => {
                depth = depth.strict_sub(1);
                let &(kind, acc, n) = stack.get(depth).ok_or_else(|| ImpliedRefused::TooDeep { line: lx.line(at) })?;
                if kind == Combine::Not && n != 1 {
                    return Err(ImpliedRefused::Predicate { why: "`not(..)` of other than one predicate", line: lx.line(at) });
                }
                acc
            }
            Tok::Str(_) | Tok::Lit | Tok::Punct(_) | Tok::Open(_) | Tok::Close(_) => {
                return Err(ImpliedRefused::Predicate { why: "a token no cfg predicate holds", line: lx.line(at) });
            }
        };
        if depth == 0 {
            return Ok(value);
        }
        let top = stack.get_mut(depth.strict_sub(1)).ok_or_else(|| ImpliedRefused::TooDeep { line: lx.line(at) })?;
        top.2 = top.2.strict_add(1);
        top.1 = match top.0 {
            Combine::All => top.1.and(value),
            Combine::Any => top.1.or(value),
            Combine::Not => value.not(),
        };
    }
}

/// The attributes inside a `cfg_attr(pred, a, b, ..)` whose `(` was just read: `pred`'s
/// start, and the ranges of `a`, `b`, .. pushed onto `out`; `lx` is left past the `)`.
fn cfg_attr_parts<'t>(lx: &mut Lexer<'t>, out: &mut Ranges, child_depth: usize) -> Result<usize, ImpliedRefused<'t>> {
    let pred = lx.at;
    let mut depth = 0usize;
    // Past the predicate, to its depth-0 comma.
    loop {
        match lx.next()? {
            None => return Err(ImpliedRefused::Unclosed { what: "`cfg_attr`", line: lx.line(pred) }),
            Some((Tok::Open(_), _)) => depth = depth.strict_add(1),
            Some((Tok::Close(_), at)) if depth == 0 => {
                return Err(ImpliedRefused::Predicate { why: "a `cfg_attr` with no attribute", line: lx.line(at) });
            }
            Some((Tok::Close(_), _)) => depth = depth.strict_sub(1),
            Some((Tok::Punct(b','), _)) if depth == 0 => break,
            Some(_) => {}
        }
    }
    let mut start = lx.at;
    loop {
        match lx.next()? {
            None => return Err(ImpliedRefused::Unclosed { what: "`cfg_attr`", line: lx.line(pred) }),
            Some((Tok::Open(_), _)) => depth = depth.strict_add(1),
            Some((Tok::Close(_), at)) if depth == 0 => {
                out.push((start, at), child_depth, lx.text, at)?;
                return Ok(pred);
            }
            Some((Tok::Close(_), _)) => depth = depth.strict_sub(1),
            Some((Tok::Punct(b','), at)) if depth == 0 => {
                out.push((start, at), child_depth, lx.text, at)?;
                start = lx.at;
            }
            Some(_) => {}
        }
    }
}

/// A bounded work list of attribute ranges.
struct Ranges {
    items: [((usize, usize), usize); MAX_DEPTH],
    len: usize,
}

impl Ranges {
    fn new() -> Ranges {
        Ranges { items: [((0, 0), 0); MAX_DEPTH], len: 0 }
    }

    fn push<'t>(&mut self, range: (usize, usize), depth: usize, text: &str, at: usize) -> Result<(), ImpliedRefused<'t>> {
        let slot = self.items.get_mut(self.len).ok_or_else(|| ImpliedRefused::TooDeep { line: line_of(text, at) })?;
        *slot = (range, depth);
        self.len = self.len.strict_add(1);
        Ok(())
    }

    fn pop(&mut self) -> Option<((usize, usize), usize)> {
        self.len = self.len.checked_sub(1)?;
        self.items.get(self.len).copied()
    }
}

/// The first word of the attribute at `range` (`None` for an empty one or a path).
fn word_of<'t>(text: &'t str, range: (usize, usize)) -> Result<Option<(&'t str, Lexer<'t>)>, ImpliedRefused<'t>> {
    let mut lx = Lexer { text, at: range.0, end: range.1 };
    let Some((Tok::Ident(word) | Tok::Raw(word), _)) = lx.next()? else { return Ok(None) };
    let mut after = lx;
    if let Some((Tok::Punct(b':'), _)) = after.next()? {
        return Ok(None);
    }
    Ok(Some((word, lx)))
}

/// Runs the attribute at `range` with every `cfg_attr` in it expanded under `cfg` (a work
/// list, no recursion). `relevant` says which attribute words can change the caller's answer:
/// a `cfg_attr` holding none of them is passed without its predicate evaluated. `each` sees
/// each resulting relevant attribute's word and a lexer just past it.
fn expand<'t>(
    text: &'t str,
    range: (usize, usize),
    cfg: Cfg<'_>,
    relevant: fn(&str) -> bool,
    mut each: impl FnMut(&'t str, Lexer<'t>) -> Result<(), ImpliedRefused<'t>>,
) -> Result<(), ImpliedRefused<'t>> {
    let mut work = Ranges::new();
    work.push(range, 0, text, range.0)?;
    // Pending work alone cannot bound a single-child chain. Track depth
    // per entry so independent siblings do not consume each other's limit.
    while let Some((range, depth)) = work.pop() {
        let Some((word, mut lx)) = word_of(text, range)? else { continue };
        if word != "cfg_attr" {
            if relevant(word) {
                each(word, lx)?;
            }
            continue;
        }
        if depth == MAX_DEPTH {
            return Err(ImpliedRefused::TooDeep { line: lx.line(range.0) });
        }
        let Some((Tok::Open(b'('), _)) = lx.next()? else { continue };
        let mut parts = Ranges::new();
        let pred = cfg_attr_parts(&mut lx, &mut parts, depth.strict_add(1))?;
        let mut any = false;
        let parts = parts.items.get(..parts.len).ok_or_else(|| ImpliedRefused::TooDeep { line: lx.line(range.0) })?;
        for &(part, _) in parts {
            any |= word_of(text, part)?.map_or(false, |(w, _)| w == "cfg_attr" || relevant(w));
        }
        if !any {
            continue;
        }
        let mut p = Lexer { text, at: pred, end: range.1 };
        if predicate(&mut p, cfg)? {
            for &(part, child_depth) in parts {
                work.push(part, child_depth, text, part.0)?;
            }
        }
    }
    Ok(())
}

/// The sysroot facts of a crate whose root file is `root` (its path in the crate's pack), every
/// module file read by its pack path through `read` (`None`: no UTF-8 file there), under the
/// unit's `cfg` (the target's atoms and `feature = ".."` per feature on). A work list of
/// files, each scanned once per child-directory context; no recursion.
pub fn crate_facts<'t, 'a>(root: &str, read: impl Fn(&str) -> Option<&'t str>, cfg: Cfg<'_>, alloc: Alloc<'a>) -> Result<RootFacts, CrateRefused<'t, 'a>> {
    with alloc = alloc { scan_crate(root, read, cfg) }
}

fn scan_crate<'t, 'a>(root: &str, read: impl Fn(&str) -> Option<&'t str>, cfg: Cfg<'_>) -> Result<RootFacts, CrateRefused<'t, 'a>>
using alloc: Alloc<'a> {
    fn release_path(#[blaze::consumes] (file, alloc): ErrorPath<'_>) {
        file.drop_with(alloc);
    }
    let owned_refusal = |file: ThinStr, why: ImpliedRefused<'t>| {
        CrateRefused { file: LinearGuard::new((file, alloc), release_path), why }
    };
    // Keep the path even if indexing it failed for lack of memory.
    let refused = |file: &ThinStr, why: ImpliedRefused<'t>| {
        owned_refusal(file.share(), why)
    };
    // Each file: its pack path, whether its own module's children sit beside it (a root, a
    // `mod.rs`, or a file a `#[path]` loads: rustc's owned directory) or under its stem, and
    // whether the `mod` that loads it is live (`Unknown` under a profile's atom).
    let release = move |v: Vec<Found<'t>>| v.drop_with_fn(alloc, |f| f.path.drop_with(alloc));
    let mut files = LinearGuard::new(Vec::new(), release);
    let mut found = LinearGuard::new(Vec::new(), release);
    // The queue and the index share each path. Preserve first-discovery order for diagnostics.
    // A file reached both as `mod x;` and by `#[path = "x.rs"]` has
    // different children in those contexts, even though the bytes coincide.
    let release_index = move |mut paths: BTreeSet<ThinStr>| {
        with alloc = alloc {
            while let Some(path) = paths.pop_first() {
                path.drop_with(alloc);
            }
        }
        paths.drop_with(alloc);
    };
    let mut owned_paths = LinearGuard::new(BTreeSet::new(), release_index);
    let mut stem_paths = LinearGuard::new(BTreeSet::new(), release_index);
    let root = ThinStr::try_from_str(root).map_err(|err| owned_refusal(ThinStr::empty(), scan_alloc(err, 1)))?;
    files.try_push(Found { path: root, owned: true, live: Holds::Yes })
        .map_err(|err| owned_refusal(err.value.path, scan_alloc(err.why, 1)))?;
    let mut unique_files = 1usize;
    let mut facts = RootFacts { sysroot: ImplicitSysroot::Std, extern_core: false, extern_alloc: false, extern_std: false };
    let mut dir = LinearGuard::new(Vec::new(), move |v: Vec<u8>| v.drop_with(alloc));
    let mut next = 0usize;
    while let Some(entry) = files.get(next) {
        let at = next;
        next = next.strict_add(1);
        let current = &entry.path;
        if at == 0 {
            remember(&mut owned_paths, current).map_err(|why| refused(current, why))?;
        }
        let shown = current.as_str();
        let Some(text) = read(shown) else {
            // A module file was found by `read` before it was listed: only the root can be absent.
            return Err(refused(current, ImpliedRefused::NoRoot));
        };
        let start = if at == 0 {
            let (sysroot, start) = root_inner(text, cfg).map_err(|why| refused(current, why))?;
            facts.sysroot = sysroot;
            start
        } else if text.starts_with('\u{feff}') {
            3
        } else {
            0
        };
        let (parent, name) = shown.rsplit_once('/').unwrap_or(("", shown));
        let parent = parent.as_bytes();
        let name = name.as_bytes();
        dir.clear();
        dir.try_extend_from_slice(parent).map_err(|err| refused(current, scan_alloc(err, 1)))?;
        if !entry.owned && name != b"mod.rs".as_slice() {
            push_segment(&mut dir, name.strip_suffix(b".rs".as_slice()).unwrap_or(name))
                .map_err(|err| refused(current, scan_alloc(err, 1)))?;
        }
        scan_file(text, start, cfg, entry.live, parent, &mut dir, &read, &mut facts, &mut found).map_err(|why| refused(current, why))?;
        found.reverse();
        while let Some(file) = found.pop() {
            let file = LinearGuard::new(file, move |f: Found<'t>| f.path.drop_with(alloc));
            let (seen, other) = if file.owned { (&mut owned_paths, &stem_paths) } else { (&mut stem_paths, &owned_paths) };
            if seen.contains(file.path.as_str()) {
                continue;
            }
            if !other.contains(file.path.as_str()) {
                if unique_files == MAX_FILES {
                    let source = files.get(at).ok_or_else(|| refused(&file.path, ImpliedRefused::NoRoot))?;
                    return Err(refused(&source.path, ImpliedRefused::TooManyFiles));
                }
                unique_files = unique_files.strict_add(1);
            }
            remember(seen, &file.path).map_err(|why| refused(&file.path, why))?;
            files.try_push(LinearGuard::dismiss(file))
                .map_err(|err| owned_refusal(err.value.path, scan_alloc(err.why, 1)))?;
        }
    }
    Ok(facts)
}

/// Only called for new paths. A rejected insert returns ownership of the shared handle.
fn remember(seen: &mut BTreeSet<ThinStr>, path: &ThinStr) -> Result<(), ImpliedRefused<'static>> using alloc: Alloc<'_> {
    if let Err(err) = seen.try_insert(path.share()) {
        err.value.drop_with(alloc);
        return Err(scan_alloc(err.why, 1));
    }
    Ok(())
}

fn scan_alloc(why: AllocFailure, line: u32) -> ImpliedRefused<'static> {
    ImpliedRefused::Alloc { why, line }
}

/// `segment` appended to the path `dir` with a `/` between.
fn push_segment(dir: &mut Vec<u8>, segment: &[u8]) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
    if !dir.is_empty() {
        dir.try_push(b'/').map_err(|err| err.why)?;
    }
    dir.try_extend_from_slice(segment)
}

/// Remove `.` and `..` segments, refusing a `..` that leaves the top.
fn normalized(path: &[u8], out: &mut Vec<u8>, line: &impl Fn() -> u32) -> Result<(), ImpliedRefused<'static>> using alloc: Alloc<'_> {
    out.clear();
    for segment in path.split(|b| *b == b'/') {
        match segment {
            b"" | b"." => {}
            b".." => {
                let cut = out.iter().rposition(|b| *b == b'/').unwrap_or(0);
                if out.is_empty() {
                    return Err(ImpliedRefused::ModulePath { line: line() });
                }
                out.truncate(cut);
            }
            _ => push_segment(out, segment).map_err(|err| scan_alloc(err, line()))?,
        }
    }
    Ok(())
}

/// One brace a file's scan is inside: whether what it holds is live, the length of the
/// children's directory before it, the bracket depth around it, and whether it is an inline
/// module's body.
#[derive(Clone, Copy)]
struct Brace<'t> {
    live: Holds<'t>,
    dir_len: usize,
    group: usize,
    module: bool,
}

/// A module file to read: its pack path, whether it owns its directory, and whether the `mod`
/// that loads it is live.
struct Found<'t> {
    path: ThinStr,
    owned: bool,
    live: Holds<'t>,
}

/// One file's items from `start`: each live `extern crate core|alloc|std` set in `facts`, and
/// each live `mod name;`'s file pushed onto `found`. `loaded` is whether the `mod` that loads
/// this file is live; `parent` is the file's directory, `dir` its own children's. An
/// `extern crate` of the sysroot whose liveness is not known here (a profile's atom) is
/// refused by name: the answer depends on it.
#[expect(clippy::too_many_arguments, reason = "one file's scan: its text, the unit's cfg, its liveness, its directories, the reader and the two outputs")]
fn scan_file<'t>(
    text: &'t str,
    start: usize,
    cfg: Cfg<'_>,
    loaded: Holds<'t>,
    parent: &[u8],
    dir: &mut Vec<u8>,
    read: &impl Fn(&str) -> Option<&'t str>,
    facts: &mut RootFacts,
    found: &mut Vec<Found<'t>>,
) -> Result<(), ImpliedRefused<'t>> using alloc: Alloc<'_> {
    let mut lx = Lexer { text, at: start, end: text.len() };
    let mut braces = LinearGuard::new(Vec::new(), move |v: Vec<Brace<'t>>| v.drop_with(alloc));
    // The file's own module: `No` under a `#![cfg]` that does not hold.
    let mut file_live = loaded;
    // The outer attributes read since the last item or statement ended: whether their `cfg`s
    // hold, and the `#[path]` among them.
    let mut pending_live = Holds::Yes;
    let mut pending_path: Option<Lexer<'t>> = None;
    // Only a simple path starting immediately after the outer attributes can
    // introduce a macro item. A macro in a signature belongs to that item.
    #[derive(Clone, Copy)]
    enum Prefix {
        Start,
        Segment,
        Colon,
        Separator,
        Other,
    }
    let mut prefix = Prefix::Start;
    // `(` and `[` open inside the innermost brace.
    let mut group = 0usize;
    let mut inline = 0usize;
    let mut candidate = LinearGuard::new(Vec::new(), move |v: Vec<u8>| v.drop_with(alloc));
    let mut path_buf = LinearGuard::new(Vec::new(), move |v: Vec<u8>| v.drop_with(alloc));
    while let Some((tok, at)) = lx.next()? {
        // Count only on refusal. Counting on every module would rescan each prefix.
        let line = || line_of(text, at);
        let live = braces.last().map_or(file_live, |b| b.live).and(pending_live);
        // Module items never end at a comma. A generic parameter or where-clause
        // separator must keep the item's cfg in force through its body.
        let in_module = braces.last().map_or(true, |b| b.module);
        let boundary = group == 0 && (matches!(tok, Tok::Punct(b';'))
            || (matches!(tok, Tok::Punct(b',')) && !in_module));
        prefix = match tok {
            Tok::Punct(b'#') if matches!(prefix, Prefix::Start) => Prefix::Start,
            Tok::Ident(_) | Tok::Raw(_) if matches!(prefix, Prefix::Start | Prefix::Separator) => Prefix::Segment,
            Tok::Punct(b':') if matches!(prefix, Prefix::Start | Prefix::Segment) => Prefix::Colon,
            Tok::Punct(b':') if matches!(prefix, Prefix::Colon) => Prefix::Separator,
            Tok::Open(b'{') | Tok::Close(b'}') => Prefix::Start,
            Tok::Punct(_) if boundary => Prefix::Start,
            Tok::Ident(_) | Tok::Raw(_) | Tok::Punct(_) | Tok::Open(_) | Tok::Close(_) | Tok::Str(_) | Tok::Lit => Prefix::Other,
        };
        match tok {
            Tok::Punct(b'#') => {
                let save = lx.at;
                let mut probe = lx;
                let inner = matches!(probe.next()?, Some((Tok::Punct(b'!'), _)));
                if inner {
                    lx = probe;
                }
                let Some((Tok::Open(b'['), open)) = lx.next()? else {
                    lx.at = save;
                    continue;
                };
                let range = lx.group(open)?;
                // A parameter's cfg inside a module item's signature cannot disable the item.
                if !inner && in_module && !matches!(prefix, Prefix::Start) {
                    continue;
                }
                let (mut holds, mut path) = (Holds::Yes, None);
                expand(text, range, cfg, |w| matches!(w, "cfg" | "path"), |word, mut rest| {
                    let at_rest = rest.at;
                    if word == "path" {
                        // A later cfg can still disable the module.
                        path = Some(rest);
                        return Ok(());
                    }
                    let Some((Tok::Open(b'('), _)) = rest.next()? else {
                        return Err(ImpliedRefused::Predicate { why: "a `cfg` with no predicate", line: rest.line(at_rest) });
                    };
                    holds = holds.and(self::holds(&mut rest, cfg)?);
                    Ok(())
                })?;
                if inner {
                    match braces.last_mut() {
                        Some(b) => b.live = b.live.and(holds),
                        None => file_live = file_live.and(holds),
                    }
                } else {
                    pending_live = pending_live.and(holds);
                    if path.is_some() {
                        pending_path = path;
                    }
                }
            }
            Tok::Ident("mod") if group == 0 => {
                let save = lx.at;
                let (Some((Tok::Ident(name) | Tok::Raw(name), _)), Some((after, _))) = (lx.next()?, lx.next()?) else {
                    lx.at = save;
                    continue;
                };
                let path = match pending_path {
                    Some(mut rest) if live != Holds::No => {
                        let at_rest = rest.at;
                        match (rest.next()?, rest.next()?) {
                            (Some((Tok::Punct(b'='), _)), Some((Tok::Str(p), _)))
                                if !p.is_empty() && !p.starts_with('/') && !p.contains('\\') && !p.contains(':') && !p.contains('\0') => Some(p),
                            (None, _) | (Some(_), _) => return Err(ImpliedRefused::ModulePath { line: rest.line(at_rest) }),
                        }
                    }
                    Some(_) | None => None,
                };
                match after {
                    Tok::Punct(b';') => {
                        if live != Holds::No {
                            let base: &[u8] = if inline == 0 { parent } else { dir.as_slice() };
                            let owned = module_file(name, path, base, dir.as_slice(), read, (&mut candidate, &mut path_buf), line)?;
                            let path = core::str::from_utf8(&path_buf).map_err(|why| ImpliedRefused::PathEncoding { line: line(), why })?;
                            let path = ThinStr::try_from_str(path).map_err(|err| scan_alloc(err, line()))?;
                            if let Err(err) = found.try_push(Found { path, owned, live }) {
                                err.value.path.drop_with(alloc);
                                return Err(scan_alloc(err.why, line()));
                            }
                        }
                        prefix = Prefix::Start;
                        pending_live = Holds::Yes;
                        pending_path = None;
                    }
                    Tok::Open(b'{') => {
                        braces.try_push(Brace { live, dir_len: dir.len(), group, module: true })
                            .map_err(|err| scan_alloc(err.why, line()))?;
                        push_segment(dir, path.unwrap_or(name).as_bytes()).map_err(|err| scan_alloc(err, line()))?;
                        inline = inline.strict_add(1);
                        group = 0;
                        prefix = Prefix::Start;
                        pending_live = Holds::Yes;
                        pending_path = None;
                    }
                    Tok::Ident(_) | Tok::Raw(_) | Tok::Str(_) | Tok::Lit | Tok::Punct(_) | Tok::Open(_) | Tok::Close(_) => lx.at = save,
                }
            }
            Tok::Ident("extern") => {
                let save = lx.at;
                match (lx.next()?, lx.next()?) {
                    (Some((Tok::Ident("crate"), _)), Some((Tok::Ident(name) | Tok::Raw(name), _))) => {
                        let slot = match name {
                            "core" => Some(&mut facts.extern_core),
                            "alloc" => Some(&mut facts.extern_alloc),
                            "std" => Some(&mut facts.extern_std),
                            _ => None,
                        };
                        if let Some(slot) = slot {
                            *slot |= live.known()?;
                        }
                    }
                    (None, _) | (Some(_), _) => lx.at = save,
                }
            }
            // A `macro` item (decl_macro): its rules are no items.
            Tok::Ident("macro") if group == 0 => {
                let save = lx.at;
                let mut probe = lx;
                if let Some((Tok::Ident(_) | Tok::Raw(_), _)) = probe.next()? {
                    let mut skipped = false;
                    for _ in 0..2 {
                        let mut more = probe;
                        match more.next()? {
                            Some((Tok::Open(_), open)) => {
                                more.group(open)?;
                                probe = more;
                                skipped = true;
                            }
                            Some(_) | None => break,
                        }
                    }
                    if skipped {
                        lx = probe;
                        prefix = Prefix::Start;
                        pending_live = Holds::Yes;
                        pending_path = None;
                        continue;
                    }
                }
                lx.at = save;
            }
            // A macro call or `macro_rules!` body: its tokens are no items (see the module's
            // documentation for what an expansion writes).
            Tok::Ident("if" | "while" | "return" | "break" | "yield" | "else" | "match" | "in") => {}
            Tok::Ident(_) | Tok::Raw(_) => {
                let save = lx.at;
                let mut probe = lx;
                if matches!(probe.next()?, Some((Tok::Punct(b'!'), _))) {
                    let mut body = probe;
                    let mut opened = body.next()?;
                    if matches!(tok, Tok::Ident("macro_rules")) && matches!(opened, Some((Tok::Ident(_) | Tok::Raw(_), _))) {
                        opened = body.next()?;
                    }
                    if let Some((Tok::Open(delimiter), open)) = opened {
                        body.group(open)?;
                        lx = body;
                        // A braced macro item has no terminating semicolon.
                        if delimiter == b'{' && group == 0 && matches!(prefix, Prefix::Segment) {
                            prefix = Prefix::Start;
                            pending_live = Holds::Yes;
                            pending_path = None;
                        } else {
                            prefix = Prefix::Other;
                        }
                        continue;
                    }
                }
                lx.at = save;
            }
            Tok::Open(b'{') => {
                braces.try_push(Brace { live, dir_len: dir.len(), group, module: false })
                    .map_err(|err| scan_alloc(err.why, line()))?;
                group = 0;
                pending_live = Holds::Yes;
                pending_path = None;
            }
            Tok::Close(b'}') => {
                let Some(b) = braces.pop() else {
                    return Err(ImpliedRefused::Unclosed { what: "bracket closed before it opened", line: line() });
                };
                dir.truncate(b.dir_len);
                group = b.group;
                if b.module {
                    inline = inline.strict_sub(1);
                }
                if group == 0 {
                    pending_live = Holds::Yes;
                    pending_path = None;
                }
            }
            Tok::Open(_) => group = group.strict_add(1),
            Tok::Close(_) => group = group.checked_sub(1).ok_or_else(|| ImpliedRefused::Unclosed { what: "bracket closed before it opened", line: line() })?,
            Tok::Punct(_) if boundary => {
                pending_live = Holds::Yes;
                pending_path = None;
            }
            Tok::Punct(_) | Tok::Str(_) | Tok::Lit => {}
        }
    }
    if !braces.is_empty() || group != 0 {
        return Err(ImpliedRefused::Unclosed { what: "bracket", line: lx.line(lx.at) });
    }
    Ok(())
}

/// The file of a live `mod name;`: by its `#[path]` (`path`, relative to `base`: the file's
/// directory outside inline modules, the children's inside them), else `name.rs` or
/// `name/mod.rs` in `dir`; with whether it owns its directory.
fn module_file<'t>(
    name: &'t str,
    path: Option<&'t str>,
    base: &[u8],
    dir: &[u8],
    read: &impl Fn(&str) -> Option<&'t str>,
    (scratch, out): (&mut Vec<u8>, &mut Vec<u8>),
    line: impl Fn() -> u32,
) -> Result<bool, ImpliedRefused<'t>> using alloc: Alloc<'_> {
    let exists = |p: &[u8]| {
        core::str::from_utf8(p)
            .map(|path| read(path).is_some())
            .map_err(|why| ImpliedRefused::PathEncoding { line: line(), why })
    };
    let allocation = |err| scan_alloc(err, line());
    out.clear();
    if let Some(path) = path {
        scratch.clear();
        scratch.try_extend_from_slice(base).map_err(allocation)?;
        push_segment(scratch, path.as_bytes()).map_err(allocation)?;
        normalized(scratch, out, &line)?;
        if !exists(out)? {
            return Err(ImpliedRefused::ModuleFile { name, line: line() });
        }
        return Ok(true);
    }
    normalized(dir, scratch, &line)?;
    push_segment(scratch, name.as_bytes()).map_err(allocation)?;
    let stem = scratch.len();
    scratch.try_extend_from_slice(b".rs").map_err(allocation)?;
    let flat = exists(scratch)?;
    scratch.truncate(stem);
    scratch.try_extend_from_slice(b"/mod.rs").map_err(allocation)?;
    let nested = exists(scratch)?;
    match (flat, nested) {
        (true, true) => Err(ImpliedRefused::TwoModuleFiles { name, line: line() }),
        (false, false) => Err(ImpliedRefused::ModuleFile { name, line: line() }),
        (true, false) => {
            scratch.truncate(stem);
            scratch.try_extend_from_slice(b".rs").map_err(allocation)?;
            out.try_extend_from_slice(scratch).map_err(allocation)?;
            Ok(false)
        }
        (false, true) => {
            out.try_extend_from_slice(scratch).map_err(allocation)?;
            Ok(true)
        }
    }
}

/// Read the root's sysroot and keep the inner attributes for the item scan,
/// where a crate-level `#![cfg]` controls the liveness of every item.
fn root_inner<'t>(text: &'t str, cfg: Cfg<'_>) -> Result<(ImplicitSysroot, usize), ImpliedRefused<'t>> {
    let mut at = 0;
    if text.starts_with('\u{feff}') {
        at = 3;
    }
    let mut lx = Lexer { text, at, end: text.len() };
    // A shebang: `#!` not followed (past whitespace and comments) by `[`.
    if text.get(at..).map_or(false, |tail| tail.starts_with("#!")) {
        let mut probe = Lexer { text, at: at.strict_add(2), end: text.len() };
        probe.trivia()?;
        if probe.byte(probe.at) != Some(b'[') {
            while lx.byte(lx.at).map_or(false, |c| c != b'\n') {
                lx.advance(1);
            }
        }
    }
    let start = lx.at;
    let (mut no_std, mut no_core) = (false, false);
    // The inner attributes, before the first item.
    loop {
        let inner = matches!(lx.next()?, Some((Tok::Punct(b'#'), _))) && matches!(lx.next()?, Some((Tok::Punct(b'!'), _)));
        let open = if inner { lx.next()? } else { None };
        let Some((Tok::Open(b'['), open)) = open else {
            break;
        };
        let range = lx.group(open)?;
        expand(text, range, cfg, |w| matches!(w, "no_std" | "no_core"), |word, mut rest| {
            if rest.next()?.is_some() {
                return Err(ImpliedRefused::Predicate { why: "a `no_std` or `no_core` with arguments", line: rest.line(rest.at) });
            }
            match word {
                "no_std" => no_std = true,
                _ => no_core = true,
            }
            Ok(())
        })?;
    }
    let sysroot = if no_core {
        ImplicitSysroot::None
    } else if no_std {
        ImplicitSysroot::Core
    } else {
        ImplicitSysroot::Std
    };
    Ok((sysroot, start))
}

/// The toolchain's sysroot units of one target and side, by index in its unit list.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SysrootUnits {
    pub core: u32,
    pub alloc: u32,
    pub std: u32,
}

/// The edges `facts` add to a unit (extern name, unit), sorted by name: `core` unless
/// `#![no_core]` (or by `extern crate core`), `std` when its prelude is std's or it writes
/// `extern crate std`, `alloc` when it writes `extern crate alloc`. A name the unit already
/// depends on explicitly is left out (an explicit dependency wins, as `--extern` does).
pub fn implied_edges(facts: &RootFacts, units: SysrootUnits, explicit: impl Fn(&str) -> bool) -> [Option<(&'static str, u32)>; 3] {
    let core = facts.sysroot != ImplicitSysroot::None || facts.extern_core;
    let std = facts.sysroot == ImplicitSysroot::Std || facts.extern_std;
    let edge = |on: bool, name: &'static str, unit: u32| (on && !explicit(name)).then_some((name, unit));
    [edge(facts.extern_alloc, "alloc", units.alloc), edge(core, "core", units.core), edge(std, "std", units.std)]
}

/// A unit on or above a dependency cycle among `deps` (each unit's dependencies by index),
/// or `None` when they form a DAG. Visit each edge once, in root index order, so the first
/// root reaching a cycle or an invalid dependency is the first unit that cannot settle.
pub fn first_in_cycle(deps: &[&[u32]], alloc: Alloc<'_>) -> Result<Option<usize>, AllocFailure> {
    #[derive(Clone, Copy)]
    enum State { New, Visiting, Done }
    with alloc = alloc {
        let mut states = LinearGuard::new(Vec::try_from_elem(State::New, deps.len())?, move |v: Vec<State>| v.drop_with(alloc));
        let mut stack = LinearGuard::new(Vec::new(), move |v: Vec<(usize, usize)>| v.drop_with(alloc));
        for root in 0..deps.len() {
            let Some(state) = states.get_mut(root) else { return Ok(Some(root)) };
            if matches!(*state, State::Done) {
                continue;
            }
            *state = State::Visiting;
            stack.try_push((root, 0)).map_err(|e| e.why)?;
            while let Some(&mut (unit, ref mut next)) = stack.last_mut() {
                let Some(edges) = deps.get(unit) else { return Ok(Some(root)) };
                let Some(&dep) = edges.get(*next) else {
                    let Some(state) = states.get_mut(unit) else { return Ok(Some(root)) };
                    *state = State::Done;
                    stack.pop();
                    continue;
                };
                *next = (*next).strict_add(1);
                let Ok(dep) = usize::try_from(dep) else { return Ok(Some(root)) };
                let Some(state) = states.get_mut(dep) else { return Ok(Some(root)) };
                match *state {
                    State::Done => continue,
                    State::Visiting => return Ok(Some(root)),
                    State::New => {
                        *state = State::Visiting;
                        stack.try_push((dep, 0)).map_err(|e| e.why)?;
                    }
                }
            }
        }
        Ok(None)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_own::cap::String;
    use crate::record::{self, CrateIn, RecordRefused, Role, TargetIn, UnitIn, UnitKind};
    use crate::ToolchainView;

    const MAC: &[(&str, Option<&str>)] = &[("target_os", Some("macos")), ("unix", None)];

    /// A crate of one file, `lib.rs`.
    fn root_facts<'t>(text: &'t str, cfg: Cfg<'_>) -> Result<RootFacts, ImpliedRefused<'t>> {
        crate_facts("lib.rs", |p| (p == "lib.rs").then_some(text), cfg, blaze_own::testing::heap().alloc()).map_err(|e| e.why)
    }

    fn of(text: &str) -> RootFacts {
        match root_facts(text, MAC) {
            Ok(facts) => facts,
            Err(e) => panic!("{e}"),
        }
    }

    /// A crate of `files` (pack path, text), its root the first.
    fn files_of<'t>(files: &[(&str, &'t str)], cfg: Cfg<'_>) -> Result<RootFacts, CrateRefused<'t, 'static>> {
        let read = |p: &str| files.iter().find(|(path, _)| *path == p).map(|(_, text)| *text);
        let heap = blaze_own::testing::heap().alloc();
        crate_facts(files[0].0, read, cfg, heap)
    }

    #[test]
    fn disabled_module_skips_path_validation() {
        for source in [
            r#"#[cfg(false)] #[path = r"win\shim.rs"] mod shim; extern crate alloc;"#,
            r#"#[path = r"win\shim.rs"] #[cfg(false)] mod shim; extern crate alloc;"#,
        ] {
            assert!(of(source).extern_alloc);
        }
        assert_eq!(root_facts(r#"#[path = r"win\shim.rs"] mod shim;"#, MAC), Err(ImpliedRefused::ModulePath { line: 1 }));
    }

    #[test]
    fn raw_keyword_macro_skips_its_input() {
        assert!(of("r#if! { mod missing; } extern crate alloc;").extern_alloc);
    }

    #[test]
    fn braced_return_type_macro_keeps_function_cfg() {
        let facts = of("#![no_std] #[cfg(false)] fn f() -> ty!{} { extern crate std; }");
        assert!(!facts.extern_std);
        assert!(of("#![no_std] #[cfg(false)] crate::x!{} extern crate std;").extern_std);
    }

    #[test]
    fn root_cfg_and_macro_item_boundaries_control_edges() {
        let off = of("#![no_std] #![cfg_attr(unix, cfg(windows))] mod missing; extern crate std;");
        assert!(!off.extern_std);
        let live = of("#![no_std] #[cfg(false)] macro_rules! x { () => {} } #[cfg(true)] extern crate std;");
        assert!(live.extern_std);
        assert!(of("#![no_std] #[cfg(windows)] x! {} extern crate alloc;").extern_alloc);
        assert!(of("#![no_std] fn f(ok: bool) { if !ok { extern crate std; } }").extern_std);
        assert!(matches!(root_facts("mod x { extern crate std;", MAC), Err(ImpliedRefused::Unclosed { .. })));
        assert!(matches!(root_facts("fn f(", MAC), Err(ImpliedRefused::Unclosed { .. })));
    }

    #[test]
    fn module_identity_includes_child_directory() {
        for root in [
            r#"mod x; #[path = "x.rs"] mod alias;"#,
            r#"#[path = "x.rs"] mod alias; mod x;"#,
        ] {
            let files = [
                ("lib.rs", root),
                ("x.rs", "mod child;"),
                ("x/child.rs", "extern crate alloc;"),
                ("child.rs", "extern crate std;"),
            ];
            let facts = match files_of(&files, MAC) {
                Ok(value) => value,
                Err(err) => panic!("both child directories: {err:?}"),
            };
            assert!(facts.extern_alloc && facts.extern_std);
        }
        let files = [("lib.rs", r#"#[path = "./nested"] mod m { mod x; }"#), ("nested/x.rs", "extern crate alloc;")];
        let normalized = match files_of(&files, MAC) {
            Ok(value) => value,
            Err(err) => panic!("normalized: {err:?}"),
        };
        assert!(normalized.extern_alloc);
        for bad in [r#"#[path = "/x.rs"] mod x;"#, r#"#[path = ".."] mod m { mod x; }"#] {
            assert_eq!(root_facts(bad, MAC), Err(ImpliedRefused::ModulePath { line: 1 }));
        }
    }

    #[test]
    fn nested_single_child_cfg_attr_is_bounded() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut source = String::from_str("#![");
            for _ in 0..=MAX_DEPTH {
                source.push_str("cfg_attr(unix,");
            }
            source.push_str("no_std");
            for _ in 0..=MAX_DEPTH {
                source.push_str(")");
            }
            source.push_str("]");
            assert_eq!(root_facts(source.as_str(), MAC), Err(ImpliedRefused::TooDeep { line: 1 }));
            source.drop_with(alloc);
        }
    }

    #[test]
    fn module_paths_are_visited_once_and_errors_outlive_the_queue() {
        let counting = blaze_own::testing::Counting::new(blaze_own::testing::heap().alloc());
        let erased = blaze_own::Erased::new(&counting);
        let cycle = "#[path = \"./lib.rs\"] mod again; extern crate alloc;";
        let facts = match crate_facts("lib.rs", |p| (p == "lib.rs").then_some(cycle), MAC, erased.handle()) {
            Ok(value) => value,
            Err(err) => panic!("already queued: {err:?}"),
        };
        assert!(facts.extern_alloc);
        counting.assert_empty();
        let broken = [("lib.rs", "mod child;"), ("child.rs", "mod ok;\nmod gone;"), ("child/ok.rs", "")];
        let read = |p: &str| broken.iter().find(|(path, _)| *path == p).map(|(_, text)| *text);
        let error = match crate_facts("lib.rs", read, MAC, erased.handle()) {
            Err(err) => err,
            Ok(value) => panic!("missing second child: got Ok({value:?})"),
        };
        assert_eq!(error.file(), "child.rs");
        assert_eq!(error.why, ImpliedRefused::ModuleFile { name: "gone", line: 2 });
        drop(error);
        counting.assert_empty();
    }

    /// The Reference, "Extern crate declarations": the item asks for its crate wherever it is
    /// written. bstd's shape (crates/blaze-std: `#![no_std]`, `mod rt;`, and in rt.rs
    /// `extern crate std;`): the row gets `std`. Under a `#[cfg]` that does not hold on the
    /// `mod` (or a `#![cfg]` in the file) it does not; the same file through an inline module,
    /// a `#[path]`, a `name/mod.rs`, a nested `name.rs` beside a non-root file, a block, and
    /// `extern crate std as s` gets it; one in a `macro_rules!` body is no item.
    #[test]
    fn an_extern_crate_in_any_module_file_is_an_edge() {
        let root = "#![no_std]\nextern crate alloc;\nmod rt;\n";
        let rt = "pub(crate) type Mark = u8;\nextern crate std;\n";
        let nested = match files_of(&[("src/lib.rs", root), ("src/rt.rs", rt)], MAC) {
            Ok(value) => value,
            Err(err) => panic!("reads: {err:?}"),
        };
        assert!(nested.extern_std && nested.extern_alloc && nested.sysroot == ImplicitSysroot::Core, "{nested:?}");
        let off = match files_of(&[("src/lib.rs", "#![no_std]\n#[cfg(windows)]\nmod rt;\n"), ("src/rt.rs", rt)], MAC) {
            Ok(value) => value,
            Err(err) => panic!("reads: {err:?}"),
        };
        assert!(!off.extern_std, "CONTROL: under a cfg that does not hold the module is not read: {off:?}");
        let inner_off = match files_of(&[("src/lib.rs", root), ("src/rt.rs", "#![cfg(windows)]\nextern crate std;\n")], MAC) {
            Ok(value) => value,
            Err(err) => panic!("reads: {err:?}"),
        };
        assert!(!inner_off.extern_std, "a `#![cfg]` that does not hold takes its file's items");
        let on = match files_of(&[("src/lib.rs", "#![no_std]\n#[cfg(unix)]\nmod rt;\n"), ("src/rt.rs", rt)], MAC) {
            Ok(value) => value,
            Err(err) => panic!("reads: {err:?}"),
        };
        assert!(on.extern_std, "a cfg that holds");
        // Deeper: an inline module's `mod`, a `name/mod.rs`, a non-root file's child under its
        // stem, a `#[path]`, a block and a rename.
        let deep = [
            ("src/lib.rs", "#![no_std]\nmod a { mod b; }\n#[path = \"other/p.rs\"]\nmod p;\n"),
            ("src/a/b/mod.rs", "mod c;\n"),
            ("src/a/b/c.rs", "mod d;\n"),
            ("src/a/b/c/d.rs", "fn f() { extern crate std as s; }\n"),
            ("src/other/p.rs", "extern crate core;\n"),
        ];
        let deep = match files_of(&deep, MAC) {
            Ok(value) => value,
            Err(err) => panic!("reads: {err:?}"),
        };
        assert!(deep.extern_std && deep.extern_core, "{deep:?}");
        let in_macro = of("#![no_std]\nmacro_rules! m { () => { extern crate std; } }\nm! { extern crate std; }\nmacro m2($x:tt) { extern crate std; }\n");
        assert!(!in_macro.extern_std, "a macro's tokens are no items: {in_macro:?}");
        // A profile's atom (core's `#[cfg(debug_assertions)]` items) refuses only where it
        // decides an edge; a predicate this reader does not take, likewise.
        let profiled = of("#![no_std]\n#[cfg(debug_assertions)]\nfn check() {}\n#[cfg(version(\"1.0\"))]\nfn later() {}\n");
        assert!(!profiled.extern_std, "{profiled:?}");
        let decided = root_facts("#![no_std]\n#[cfg(debug_assertions)]\nmod d { extern crate std; }\n", MAC);
        assert!(matches!(decided, Err(ImpliedRefused::ProfileAtom { name: "debug_assertions", line: 2 })), "{decided:?}");
        let ruled_out = of("#![no_std]\n#[cfg(all(debug_assertions, windows))]\nextern crate std;\n");
        assert!(!ruled_out.extern_std, "`all(.., false)` is false whatever the profile");
        let fn_args = of("#![no_std]\n#[cfg(windows)]\nfn f(a: u8, b: u8) { extern crate std; }\nfn g() {}\n");
        assert!(!fn_args.extern_std, "a `,` inside the head keeps the item's cfg to its body");
        let generics = of("#![no_std]\n#[cfg(windows)] fn f<T, U>() { extern crate std; }\nfn g<#[cfg(windows)] T, U>() { extern crate alloc; }");
        assert!(!generics.extern_std && generics.extern_alloc, "only the item cfg controls its body");
        // A live `mod` with no file, or with two, is refused by name.
        let missing = match files_of(&[("src/lib.rs", "mod gone;\n")], MAC) {
            Err(err) => err,
            Ok(value) => panic!("no file: got Ok({value:?})"),
        };
        assert!(blaze_own::TextHead::<255>::shown(&missing).kept().contains("`mod gone;`"), "{missing}");
        let two = match files_of(&[("src/lib.rs", "mod x;\n"), ("src/x.rs", ""), ("src/x/mod.rs", "")], MAC) {
            Err(err) => err,
            Ok(value) => panic!("two files: got Ok({value:?})"),
        };
        assert!(blaze_own::TextHead::<255>::shown(&two).kept().contains("E0761"), "{two}");
    }

    /// The Reference, "The `no_std` attribute" and "The `no_core` attribute": the root's inner
    /// attribute decides; comments, doc comments and other attributes around it do not.
    /// CONTROL: a root with neither is `std`.
    #[test]
    fn the_cutter_reads_no_std_and_no_core() {
        let plain = of("//! A crate.\npub struct Bits<S = Vec<u64>>(S);");
        let no_std = of("/* a ] in a comment */\n#![doc = \"a ] in a string\"]\n#![no_std]\n#![allow(dead_code)]\npub fn f() {}");
        let no_core = of("#![feature(no_core)]\n#![no_core]\n");
        let shebang = of("#!/usr/bin/env run\n#![no_std]\n");
        let raw = of("#![doc = r#\"]\"#]\n#![no_std]");
        assert_eq!(plain.sysroot, ImplicitSysroot::Std, "no attribute: std");
        assert_eq!(no_std.sysroot, ImplicitSysroot::Core);
        assert_eq!(no_core.sysroot, ImplicitSysroot::None);
        assert_eq!(shebang.sysroot, ImplicitSysroot::Core, "a shebang is passed");
        assert_eq!(raw.sysroot, ImplicitSysroot::Core);
        // An inner attribute after the first item is not the root's: Rust refuses it there,
        // and it is not read as one.
        assert_eq!(of("pub fn f() {}\n#![no_std]").sysroot, ImplicitSysroot::Std);
    }

    /// `cfg_attr(not(test), no_std)` (bstd's form, crates/blaze-std/src/lib.rs:101): `test` is
    /// not among a library unit's atoms, so it is `no_std`; libc's pair (vendor/libc
    /// lib.rs:219-220) under `rustc-dep-of-std` is `no_core`, without it `no_std`. A
    /// `cfg_attr` holding no sysroot attribute is not evaluated, so `debug_assertions` there
    /// is no refusal; where it decides the sysroot, it is refused by name.
    #[test]
    fn the_cutter_evaluates_cfg_attr_under_the_units_cfg() {
        assert_eq!(of("#![cfg_attr(not(test), no_std)]").sysroot, ImplicitSysroot::Core);
        assert_eq!(of("#![cfg_attr(test, no_std)]").sysroot, ImplicitSysroot::Std, "CONTROL: `test` is false");
        let libc = "#![cfg_attr(feature = \"rustc-dep-of-std\", feature(link_cfg, no_core))]\n#![cfg_attr(not(feature = \"rustc-dep-of-std\"), no_std)]\n#![cfg_attr(feature = \"rustc-dep-of-std\", no_core)]";
        let dep_of_std: &[(&str, Option<&str>)] = &[("feature", Some("rustc-dep-of-std")), ("unix", None)];
        let in_std = match root_facts(libc, dep_of_std) {
            Ok(value) => value,
            Err(err) => panic!("libc reads: {err:?}"),
        };
        assert_eq!(in_std.sysroot, ImplicitSysroot::None);
        assert_eq!(of(libc).sysroot, ImplicitSysroot::Core);
        let gated = "#![cfg_attr(not(any(feature = \"std\", all(unix, not(unix)))), no_std)]";
        assert_eq!(of(gated).sysroot, ImplicitSysroot::Core);
        let with_std = match root_facts(gated, &[("feature", Some("std"))]) {
            Ok(value) => value,
            Err(err) => panic!("reads: {err:?}"),
        };
        assert_eq!(with_std.sysroot, ImplicitSysroot::Std);
        assert_eq!(of("#![cfg_attr(unix, cfg_attr(target_os = \"macos\", no_std))]").sysroot, ImplicitSysroot::Core, "nested");
        assert_eq!(of("#![cfg_attr(debug_assertions, allow(dead_code))]").sysroot, ImplicitSysroot::Std);
        assert!(matches!(root_facts("#![cfg_attr(debug_assertions, no_std)]", MAC), Err(ImpliedRefused::ProfileAtom { name: "debug_assertions", line: 1 })));
        assert!(matches!(root_facts("#![cfg_attr(version(\"1.0\"), no_std)]", MAC), Err(ImpliedRefused::UnknownPredicate { name: "version", .. })));
    }

    /// The Reference, "Extern crate declarations": `extern crate std;` in the root names
    /// `std` from the sysroot; under a false `#[cfg]` it is not there. blaze-own's form
    /// (lib.rs:98-100) under no feature names nothing; with `std` it names `std`.
    /// `extern crate self as std` and `extern "C"` are not sysroot crates; one in a nested
    /// module asks for its crate too (`an_extern_crate_in_any_module_file_is_an_edge`).
    #[test]
    fn the_cutter_reads_the_roots_extern_crates() {
        let own = "#![no_std]\n#[cfg(any(test, feature = \"std\"))]\nextern crate std;\nextern crate alloc;\nextern \"C\" { fn f(); }\nmod m { extern crate core; }\nextern crate self as me;";
        let plain = of(own);
        assert_eq!(plain.sysroot, ImplicitSysroot::Core);
        assert!(!plain.extern_std && plain.extern_alloc && plain.extern_core);
        let with_std = match root_facts(own, &[("feature", Some("std"))]) {
            Ok(value) => value,
            Err(err) => panic!("reads: {err:?}"),
        };
        assert!(with_std.extern_std, "CONTROL: under `std` it is live");
        let stacked = of("#![no_std]\n#[cfg(test)]\n#[macro_use]\nextern crate std;\nfn g<'a>(x: &'a u8) -> char { let _ = *x; '}' }\nextern crate core;");
        assert!(!stacked.extern_std && stacked.extern_core, "the `#[cfg(test)]` holds to its item only; a `'}}'` closes nothing");
    }

    /// The edges: a `std` row names core and std, a `no_std` one core (and alloc when it
    /// writes `extern crate alloc`), a `no_core` one nothing; an explicit `core` (as
    /// `rustc-std-workspace-core` is named) wins over the implied one.
    #[test]
    fn edges_follow_the_facts_and_explicit_names_win() {
        let units = SysrootUnits { core: 0, alloc: 1, std: 2 };
        let std_row = RootFacts { sysroot: ImplicitSysroot::Std, extern_core: false, extern_alloc: false, extern_std: false };
        assert_eq!(implied_edges(&std_row, units, |_| false), [None, Some(("core", 0)), Some(("std", 2))]);
        let core_row = RootFacts { sysroot: ImplicitSysroot::Core, extern_alloc: true, ..std_row };
        assert_eq!(implied_edges(&core_row, units, |_| false), [Some(("alloc", 1)), Some(("core", 0)), None]);
        assert_eq!(implied_edges(&core_row, units, |n| n == "core"), [Some(("alloc", 1)), None, None]);
        let none_row = RootFacts { sysroot: ImplicitSysroot::None, ..std_row };
        assert_eq!(implied_edges(&none_row, units, |_| false), [None, None, None]);
        // A std edge from a crate std is built from is a cycle: found, by unit.
        let deps: [&[u32]; 3] = [&[], &[0, 2], &[1]];
        let found = match first_in_cycle(&deps, blaze_own::testing::heap().alloc()) {
            Ok(value) => value,
            Err(err) => panic!("memory: {err:?}"),
        };
        assert!(matches!(found, Some(1 | 2)), "{found:?}");
        let dag: [&[u32]; 3] = [&[], &[0], &[1, 0]];
        assert_eq!(first_in_cycle(&dag, blaze_own::testing::heap().alloc()), Ok(None), "memory");
        let forward: [&[u32]; 4] = [&[1, 2], &[2], &[3], &[]];
        let heap = blaze_own::testing::heap().alloc();
        assert_eq!(first_in_cycle(&forward, heap), Ok(None), "memory");
        assert_eq!(first_in_cycle(&[&[2], &[], &[2]], heap), Ok(Some(0)), "memory");
        assert_eq!(first_in_cycle(&[&[], &[2]], heap), Ok(Some(1)), "memory");
    }

    fn manifest(sysroot: ImplicitSysroot) -> crate::tests::Bytes {
        let crates = [CrateIn { name: "core", version: "0.0.0", edition: "2024", lib: "core", root: "src/lib.rs", dir: "core", role: Role::Core, pack_kind: 3, pack_len: 0, pack: [0; 32] }];
        let units = [UnitIn { krate: 0, kind: UnitKind::Lib, for_host: false, root: "src/lib.rs", features: &[], deps: &[], sysroot }];
        let targets = [TargetIn { triple: "aarch64-apple-darwin", units: &units, cfg: &[] }];
        let record = match record::write(&crates, &targets, blaze_own::testing::heap().alloc()) {
            Ok(value) => value,
            Err(err) => panic!("a record: {err:?}"),
        };
        crate::tests::Bytes::own(record)
    }

    /// The unit row carries its sysroot; a manifest of the form before it (`BLZTCH02`, cut
    /// before the sysroot edge) is a typed refusal naming that form, never read as if its
    /// zero byte meant something. CONTROL: the same bytes under this form open.
    #[test]
    fn the_row_holds_the_sysroot_and_an_old_manifest_is_refused() {
        let bytes = manifest(ImplicitSysroot::Core);
        let bytes = bytes.as_ref();
        let view = match ToolchainView::open(bytes, ToolchainView::id_of_bytes(bytes)) {
            Ok(value) => value,
            Err(err) => panic!("this form opens: {err:?}"),
        };
        let Some(mut units) = view.units("aarch64-apple-darwin") else { panic!("the target") };
        let Some(row) = units.next() else { panic!("a unit") };
        assert_eq!(row.sysroot, ImplicitSysroot::Core);
        let mut old = crate::tests::Bytes::copy(bytes);
        let old = old.as_mut();
        old[..8].copy_from_slice(b"BLZTCH02");
        let body = old.len() - 32;
        let digest = blaze_pack::Blake3::of(&old[..body]).0;
        old[body..].copy_from_slice(&digest);
        let refused = ToolchainView::open(old, ToolchainView::id_of_bytes(old)).err();
        assert_eq!(refused, Some(RecordRefused::OldForm { found: *b"BLZTCH02" }));
    }
}
