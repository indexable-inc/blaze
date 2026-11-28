//! What one file's tokens say: its functions, impls, structs, macro token trees, test code,
//! imports of blaze-text, and each argument's [`Pin`]. All from tokens, none from types.

use std::collections::{BTreeMap, BTreeSet};

use blaze_lex::{LiteralKind, TokenKind};

use crate::chain::{ArgIn, Pin, Ty};
use crate::spec::{cook, cook_char};
use crate::toks::{KEYWORDS, NONE, Src, closes, opens};

/// A function with a body.
#[derive(Debug, Clone)]
pub struct Func {
    /// The `fn` token.
    pub at: usize,
    pub name: String,
    /// Tokens inside its parameter list's parentheses.
    pub params: (usize, usize),
    /// Its body's `{` and `}`.
    pub body: (usize, usize),
    pub has_self: bool,
}

/// An `impl` block.
#[derive(Debug, Clone)]
pub struct Impl {
    /// The `impl` token (or the `unsafe` before it).
    pub start: usize,
    /// The trait's path tokens, for a trait impl.
    pub trait_path: Option<(usize, usize)>,
    /// The self type's tokens.
    pub ty: (usize, usize),
    /// Its body's `{` and `}`.
    pub body: (usize, usize),
}

/// A struct's fields: (name, or the index of a tuple field; type text).
pub type Fields = Vec<(String, String)>;

pub struct Scan<'t> {
    pub src: Src<'t>,
    pub fns: Vec<Func>,
    pub impls: Vec<Impl>,
    pub structs: BTreeMap<String, Fields>,
    /// Token trees of macro calls, `macro_rules!` bodies and attributes: (open, close).
    pub trees: Vec<(usize, usize)>,
    /// Test code: token ranges.
    pub tests: Vec<(usize, usize)>,
    /// The whole file is test code (by its path or `#![cfg(test)]`).
    pub test_file: bool,
    /// Names the file imports from blaze_text (`Writes` for `Writes as _` too); `*` for a glob.
    pub text_names: BTreeSet<String>,
    /// The first `use` item outside every brace with no attribute on it: its first token (a
    /// `pub` when it has one) and its `;`. The import goes before it.
    pub first_use: Option<(usize, usize)>,
    /// Names the file imports from blaze_own or bstd.
    pub own_names: BTreeSet<String>,
    /// Inline modules' bodies (`mod name { .. }`): their braces.
    pub mods: Vec<(usize, usize)>,
    /// `#![no_std]` is in the file.
    pub no_std: bool,
}

/// Whether a file is a test's, a bench's or an example's by its path.
pub fn test_path(file: &str) -> bool {
    let parts: Vec<&str> = file.split('/').collect();
    parts.iter().any(|p| matches!(*p, "tests" | "examples" | "benches"))
        || parts.last().is_some_and(|f| *f == "tests.rs" || *f == "test.rs" || f.ends_with("_tests.rs") || f.ends_with("_test.rs"))
}

impl<'t> Scan<'t> {
    pub fn new(path: &str, text: &'t str) -> Scan<'t> {
        let src = Src::new(text);
        let mut s = Scan {
            src,
            fns: Vec::new(),
            impls: Vec::new(),
            structs: BTreeMap::new(),
            trees: Vec::new(),
            tests: Vec::new(),
            test_file: test_path(path),
            text_names: BTreeSet::new(),
            first_use: None,
            own_names: BTreeSet::new(),
            mods: Vec::new(),
            no_std: false,
        };
        s.read();
        s
    }

    fn read(&mut self) {
        let src = &self.src;
        let n = src.len();
        let mut depth = 0usize;
        let mut i = 0;
        // Bounded: `i` grows each turn, to the end of the tokens.
        while i < n {
            let k = src.kind(i);
            if k.is_some_and(opens) {
                if k == Some(TokenKind::OpenBrace) {
                    depth += 1;
                }
            } else if k.is_some_and(closes) {
                if k == Some(TokenKind::CloseBrace) {
                    depth = depth.saturating_sub(1);
                }
            }
            // A macro call's tokens: `name!(..)`, `name! {..}`, and `macro_rules! name {..}`.
            if src.is(i, TokenKind::Bang) && i >= 1 && src.kind(i - 1) == Some(TokenKind::Ident) && !KEYWORDS.contains(&src.s(i - 1)) {
                let open = if src.kind(i + 1) == Some(TokenKind::Ident) && src.s(i - 1) == "macro_rules" { i + 2 } else { i + 1 };
                if src.kind(open).is_some_and(opens) && src.pair[open] != NONE {
                    self.trees.push((open, src.pair[open]));
                }
            }
            // An attribute: `#[..]`, `#![..]`; a test attribute marks its item.
            if src.is(i, TokenKind::Pound) {
                let open = if src.is(i + 1, TokenKind::Bang) { i + 2 } else { i + 1 };
                if src.is(open, TokenKind::OpenBracket) && src.pair[open] != NONE {
                    let close = src.pair[open];
                    self.trees.push((open, close));
                    let inner = open != i + 1;
                    if inner && close == open + 2 && src.word(open + 1, "no_std") {
                        self.no_std = true;
                    }
                    if attr_is_test(src, open + 1, close) {
                        if inner && depth == 0 {
                            self.test_file = true;
                        } else if let Some(item) = item_after(src, close + 1) {
                            self.tests.push(item);
                        }
                    }
                }
            }
            if src.word(i, "mod") && src.kind(i + 1) == Some(TokenKind::Ident) && src.is(i + 2, TokenKind::OpenBrace) && src.pair[i + 2] != NONE {
                self.mods.push((i + 2, src.pair[i + 2]));
            }
            if src.word(i, "use") {
                let mut j = i + 1;
                while j < n && !src.is(j, TokenKind::Semi) {
                    j += 1;
                }
                // The item's first token: `use`, or the `pub` / `pub(..)` before it.
                let mut start = i;
                if start >= 1 && src.is(start - 1, TokenKind::CloseParen) && src.pair[start - 1] != NONE && src.pair[start - 1] >= 1 && src.word(src.pair[start - 1] - 1, "pub") {
                    start = src.pair[start - 1] - 1;
                } else if start >= 1 && src.word(start - 1, "pub") {
                    start -= 1;
                }
                let attributed = start >= 1 && src.is(start - 1, TokenKind::CloseBracket);
                if depth == 0 && !attributed && self.first_use.is_none() && j < n {
                    self.first_use = Some((start, j));
                }
                let first = if src.path_sep(i + 1) { i + 3 } else { i + 1 };
                if src.word(first, "blaze_own") || src.word(first, "bstd") {
                    for t in first + 1..j {
                        if src.kind(t) == Some(TokenKind::Ident) {
                            self.own_names.insert(src.s(t).to_owned());
                        }
                    }
                }
                if src.word(first, "blaze_text") {
                    for t in first + 1..j {
                        match src.s(t) {
                            "*" => {
                                self.text_names.insert("*".to_owned());
                            }
                            w if src.kind(t) == Some(TokenKind::Ident) && !matches!(w, "as" | "self" | "_") => {
                                self.text_names.insert(w.to_owned());
                            }
                            _ => {}
                        }
                    }
                }
            }
            if src.word(i, "fn") && src.kind(i + 1) == Some(TokenKind::Ident) {
                if let Some(f) = func_at(src, i) {
                    self.fns.push(f);
                }
            }
            // An `impl` item, not `impl Trait` in a type: it stands where an item starts.
            let before = if i >= 1 && (src.word(i - 1, "unsafe") || src.word(i - 1, "default")) { i - 1 } else { i };
            let item_start = before == 0 || matches!(src.kind(before - 1), Some(TokenKind::CloseBrace | TokenKind::OpenBrace | TokenKind::Semi | TokenKind::CloseBracket));
            if src.word(i, "impl") && item_start {
                if let Some(imp) = impl_at(src, i) {
                    self.impls.push(imp);
                }
            }
            if matches!(src.s(i), "struct" | "enum" | "union") && src.kind(i) == Some(TokenKind::Ident) && src.kind(i + 1) == Some(TokenKind::Ident) {
                let name = src.s(i + 1).to_owned();
                if src.s(i) == "struct"
                    && let Some(fields) = struct_fields(src, i + 2)
                {
                    self.structs.insert(name, fields);
                }
            }
            i += 1;
        }
    }

    /// The innermost function whose body holds token `at`.
    pub fn func_of(&self, at: usize) -> Option<&Func> {
        self.fns.iter().filter(|f| f.body.0 < at && at < f.body.1).min_by_key(|f| f.body.1 - f.body.0)
    }

    /// The innermost impl whose body holds token `at`.
    pub fn impl_of(&self, at: usize) -> Option<&Impl> {
        self.impls.iter().filter(|m| m.body.0 < at && at < m.body.1).min_by_key(|m| m.body.1 - m.body.0)
    }

    /// Whether token `at` is inside a macro call's tokens other than the one opening at `own`.
    pub fn in_tree(&self, at: usize, own: Option<usize>) -> bool {
        self.trees.iter().any(|(o, c)| *o < at && at < *c && Some(*o) != own)
    }

    pub fn in_test(&self, at: usize) -> bool {
        self.test_file || self.tests.iter().any(|(a, b)| *a <= at && at <= *b)
    }

    /// The self type's own name (`Foo` of `crate::m::Foo<'a, T>`).
    pub fn type_name(&self, ty: (usize, usize)) -> Option<String> {
        let src = &self.src;
        let mut name = None;
        let mut i = ty.0;
        while i < ty.1 {
            if src.is(i, TokenKind::Lt) {
                break;
            }
            if src.kind(i) == Some(TokenKind::Ident) {
                name = Some(src.s(i).to_owned());
            }
            i += 1;
        }
        name
    }

    /// An argument of a site: its text and what the text says of it.
    pub fn arg(&self, from: usize, to: usize) -> ArgIn {
        let src = &self.src;
        let text = src.span(from, to).to_owned();
        ArgIn { text, plain: plain(src, from, to), control: control(src, from, to), loose: loose(src, from, to), pin: self.pin(from, to) }
    }

    /// The pin of tokens `from..to` in the function around them.
    pub fn pin(&self, from: usize, to: usize) -> Pin {
        let src = &self.src;
        if let Some(p) = strong_pin(src, from, to) {
            return p;
        }
        if to == from + 1 && src.kind(from) == Some(TokenKind::Ident) {
            return self.name_pin(src.s(from), from);
        }
        // `self.field` of the impl's own struct.
        if to == from + 3 && src.word(from, "self") && src.is(from + 1, TokenKind::Dot)
            && let Some(ty) = self.field_type(src.s(from + 2), from)
        {
            return type_pin(ty);
        }
        Pin::other()
    }

    /// The pin of a variable `name` used at token `at`: its parameter's or its `let`'s written
    /// type in the function around it.
    pub fn name_pin(&self, name: &str, at: usize) -> Pin {
        self.decl_type(name, at).map_or_else(Pin::other, type_pin)
    }

    /// The written type of a variable `name` used at token `at`: its parameter's, or the last
    /// typed `let` of it before `at` (a later untyped `let` shadows it: none).
    pub fn decl_type(&self, name: &str, at: usize) -> Option<&'t str> {
        let f = self.func_of(at)?;
        let src = &self.src;
        let mut found = None;
        for (a, b) in src.split_commas(f.params.0, f.params.1) {
            let pat = if src.word(a, "mut") { a + 1 } else { a };
            if src.word(pat, name) && src.is(pat + 1, TokenKind::Colon) && !src.path_sep(pat + 1) {
                found = Some(src.span(pat + 2, b));
            }
        }
        for i in f.body.0..at {
            if !src.word(i, "let") {
                continue;
            }
            let pat = if src.word(i + 1, "mut") { i + 2 } else { i + 1 };
            if src.word(pat, name) && src.is(pat + 1, TokenKind::Colon) && !src.path_sep(pat + 1) {
                let mut j = pat + 2;
                while j < at && !src.is(j, TokenKind::Eq) && !src.is(j, TokenKind::Semi) {
                    j = if src.kind(j).is_some_and(opens) && src.pair[j] != NONE { src.pair[j] + 1 } else { j + 1 };
                }
                found = Some(src.span(pat + 2, j));
            } else if src.word(pat, name) {
                found = None;
            }
        }
        found
    }

    /// The written type of `self.field` in an impl of the file's struct around token `at`.
    pub fn field_type(&self, field: &str, at: usize) -> Option<&str> {
        let imp = self.impl_of(at)?;
        let name = self.type_name(imp.ty)?;
        self.structs.get(&name)?.iter().find(|(f, _)| f == field).map(|(_, ty)| ty.as_str())
    }

    /// Token `at` is inside an inline module's body.
    pub fn in_mod(&self, at: usize) -> bool {
        self.mods.iter().any(|(a, b)| *a < at && at < *b)
    }

    /// Whether `name` is bound in the function around token `at`: a parameter, or a `let`
    /// before it.
    pub fn bound(&self, name: &str, at: usize) -> bool {
        let Some(f) = self.func_of(at) else { return false };
        let src = &self.src;
        let param = src.split_commas(f.params.0, f.params.1).into_iter().any(|(a, _)| {
            let pat = if src.word(a, "mut") { a + 1 } else { a };
            src.word(pat, name) && src.is(pat + 1, TokenKind::Colon)
        });
        param
            || (f.body.0..at).any(|i| {
                src.word(i, "let") && {
                    let pat = if src.word(i + 1, "mut") { i + 2 } else { i + 1 };
                    src.word(pat, name)
                }
            })
    }
}

/// An attribute's tokens `from..to` (inside `[..]`) mark test code: `test`, a path ending in
/// `test` (`tokio::test`), or `cfg(..)` naming `test`.
fn attr_is_test(src: &Src<'_>, from: usize, to: usize) -> bool {
    if to == from + 1 && src.word(from, "test") {
        return true;
    }
    if to >= from + 3 && src.word(to - 1, "test") && src.path_sep(to - 3) {
        return true;
    }
    src.word(from, "cfg") && src.has_word(from + 1, to, "test") && !src.has_word(from + 1, to, "not")
}

/// The token range of the item after an attribute: to its body's `}` or its `;`.
pub fn item_after(src: &Src<'_>, from: usize) -> Option<(usize, usize)> {
    let mut i = from;
    // Bounded: `i` grows each turn, past brackets whole.
    while i < src.len() {
        match src.kind(i) {
            Some(TokenKind::OpenBrace) => return (src.pair[i] != NONE).then(|| (from, src.pair[i])),
            Some(TokenKind::Semi) => return Some((from, i)),
            Some(k) if opens(k) && src.pair[i] != NONE => i = src.pair[i] + 1,
            Some(k) if closes(k) => return None,
            _ => i += 1,
        }
    }
    None
}

/// The function whose `fn` is token `at`, if it has a body.
fn func_at(src: &Src<'_>, at: usize) -> Option<Func> {
    let name = src.s(at + 1).to_owned();
    let mut i = at + 2;
    // Generics, then the parameters.
    while i < src.len() && !src.is(i, TokenKind::OpenParen) {
        if src.is(i, TokenKind::Semi) || src.is(i, TokenKind::OpenBrace) {
            return None;
        }
        i += 1;
    }
    let open = i;
    let close = *src.pair.get(open)?;
    if close == NONE {
        return None;
    }
    let mut j = close + 1;
    while j < src.len() {
        match src.kind(j) {
            Some(TokenKind::OpenBrace) => break,
            Some(TokenKind::Semi) => return None,
            Some(k) if opens(k) && src.pair[j] != NONE => j = src.pair[j] + 1,
            _ => j += 1,
        }
    }
    let body_close = *src.pair.get(j)?;
    if body_close == NONE {
        return None;
    }
    let has_self = (open + 1..close).any(|t| src.word(t, "self"));
    Some(Func { at, name, params: (open + 1, close), body: (j, body_close), has_self })
}

/// Past a `<..>` opening at `at`, brackets and arrows inside skipped.
fn past_angles(src: &Src<'_>, at: usize) -> usize {
    let mut depth = 0usize;
    let mut i = at;
    while i < src.len() {
        match src.kind(i) {
            Some(TokenKind::Lt) => depth += 1,
            Some(TokenKind::Gt) if !src.fat_arrow_before(i) && !(i >= 1 && src.arrow(i - 1)) => {
                depth -= 1;
                if depth == 0 {
                    return i + 1;
                }
            }
            Some(k) if opens(k) && src.pair[i] != NONE => {
                i = src.pair[i] + 1;
                continue;
            }
            _ => {}
        }
        i += 1;
    }
    i
}

/// The impl whose `impl` is token `at`.
fn impl_at(src: &Src<'_>, at: usize) -> Option<Impl> {
    let start = if at >= 1 && src.word(at - 1, "unsafe") { at - 1 } else { at };
    let mut i = at + 1;
    if src.is(i, TokenKind::Lt) {
        i = past_angles(src, i);
    }
    let head = i;
    let mut for_at = None;
    let mut j = i;
    // The header to the body's `{`: `for` at angle depth 0 splits trait from type.
    while j < src.len() {
        match src.kind(j) {
            Some(TokenKind::OpenBrace) => break,
            Some(TokenKind::Semi) => return None,
            Some(TokenKind::Lt) => {
                j = past_angles(src, j);
                continue;
            }
            Some(k) if opens(k) && src.pair[j] != NONE => {
                j = src.pair[j] + 1;
                continue;
            }
            _ => {}
        }
        if src.word(j, "for") && for_at.is_none() {
            for_at = Some(j);
        }
        j += 1;
    }
    let body_close = *src.pair.get(j)?;
    if body_close == NONE {
        return None;
    }
    let ty_end = (head..j).find(|t| src.word(*t, "where")).unwrap_or(j);
    match for_at {
        Some(f) => Some(Impl { start, trait_path: Some((head, f)), ty: (f + 1, ty_end), body: (j, body_close) }),
        None => Some(Impl { start, trait_path: None, ty: (head, ty_end), body: (j, body_close) }),
    }
}

/// A struct's fields from the token after its name (generics, then `{..}` or `(..)`).
fn struct_fields(src: &Src<'_>, at: usize) -> Option<Fields> {
    let mut i = at;
    if src.is(i, TokenKind::Lt) {
        i = past_angles(src, i);
    }
    while src.word(i, "where") || (i < src.len() && !src.kind(i).is_some_and(opens) && !src.is(i, TokenKind::Semi)) {
        i += 1;
    }
    let close = *src.pair.get(i)?;
    if close == NONE {
        return None;
    }
    let named = src.is(i, TokenKind::OpenBrace);
    let mut out = Vec::new();
    for (n, (a, b)) in src.split_commas(i + 1, close).into_iter().enumerate() {
        let mut a = a;
        // Attributes and visibility.
        loop {
            if src.is(a, TokenKind::Pound) && src.is(a + 1, TokenKind::OpenBracket) && src.pair[a + 1] != NONE {
                a = src.pair[a + 1] + 1;
            } else if src.word(a, "pub") {
                a += 1;
                if src.is(a, TokenKind::OpenParen) && src.pair[a] != NONE {
                    a = src.pair[a] + 1;
                }
            } else {
                break;
            }
        }
        if named {
            if src.kind(a) == Some(TokenKind::Ident) && src.is(a + 1, TokenKind::Colon) {
                out.push((src.s(a).to_owned(), src.span(a + 2, b).to_owned()));
            }
        } else {
            out.push((n.to_string(), src.span(a, b).to_owned()));
        }
    }
    Some(out)
}

const INT_TYPES: &[&str] = &["u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize"];

/// What a written type says: a string, a number, or other.
pub fn type_pin(ty: &str) -> Pin {
    let mut t = ty.trim();
    let mut by_ref = false;
    if let Some(rest) = t.strip_prefix('&') {
        by_ref = true;
        t = rest.trim_start();
        if t.starts_with('\'') {
            t = t.split_once(char::is_whitespace).map_or("", |(_, r)| r).trim_start();
        }
        t = t.strip_prefix("mut ").unwrap_or(t).trim_start();
    }
    let head = t.split('<').next().unwrap_or(t).trim();
    let last = head.rsplit("::").next().unwrap_or(head);
    let ty = match (head, last) {
        (_, "str") => Ty::Str,
        ("String" | "blaze_own::String" | "alloc::string::String" | "std::string::String" | "bstd::String", _) => Ty::Owned,
        (_, l) if INT_TYPES.contains(&l) && head == l => Ty::Int,
        ("f32" | "f64", _) => Ty::Float,
        ("bool", _) => Ty::Bool,
        ("char", _) => Ty::Char,
        _ => Ty::Other,
    };
    Pin { ty, strong: false, by_ref: by_ref && ty != Ty::Str, lit: None }
}

/// The pin tokens `from..to` give by themselves: a literal, `-` and a number, `true`/`false`,
/// an `as` cast to a number type, `.len()`/`.count()`/`.capacity()`.
pub fn strong_pin(src: &Src<'_>, from: usize, to: usize) -> Option<Pin> {
    let n = to - from;
    if n == 1 {
        let t = src.s(from);
        return match src.kind(from)? {
            TokenKind::Literal { kind, suffix_start } => {
                let suffix = t.get(suffix_start as usize..).unwrap_or("");
                match kind {
                    LiteralKind::Str { .. } | LiteralKind::RawStr { .. } if suffix.is_empty() => {
                        Some(Pin { ty: Ty::Str, strong: true, by_ref: false, lit: cook(t) })
                    }
                    LiteralKind::Char { .. } => Some(Pin { ty: Ty::Char, strong: true, by_ref: false, lit: cook_char(t).map(String::from) }),
                    LiteralKind::Int { .. } if suffix == "f32" || suffix == "f64" => Some(Pin::strong(Ty::Float)),
                    LiteralKind::Int { .. } => Some(Pin::strong(Ty::Int)),
                    LiteralKind::Float { .. } => Some(Pin::strong(Ty::Float)),
                    _ => None,
                }
            }
            TokenKind::Ident if t == "true" || t == "false" => Some(Pin::strong(Ty::Bool)),
            _ => None,
        };
    }
    if n == 2 && src.is(from, TokenKind::Minus) {
        return match strong_pin(src, from + 1, to)? {
            p if matches!(p.ty, Ty::Int | Ty::Float) => Some(Pin::strong(p.ty)),
            _ => None,
        };
    }
    if n >= 3 && src.word(to - 2, "as") && src.kind(to - 1) == Some(TokenKind::Ident) {
        let ty = src.s(to - 1);
        if INT_TYPES.contains(&ty) {
            return Some(Pin::strong(Ty::Int));
        }
        if ty == "f32" || ty == "f64" {
            return Some(Pin::strong(Ty::Float));
        }
    }
    if n >= 4 && src.is(to - 4, TokenKind::Dot) && matches!(src.s(to - 3), "len" | "count" | "capacity") && src.is(to - 2, TokenKind::OpenParen) && src.is(to - 1, TokenKind::CloseParen) {
        return Some(Pin::strong(Ty::Int));
    }
    None
}

/// A path, a field chain, a literal, `-` and a literal, or an `as` cast or `.len()` of one,
/// each after any `&`, `&mut` or `*`: evaluated twice it is the same, and it does nothing.
pub fn plain(src: &Src<'_>, from: usize, mut to: usize) -> bool {
    let mut from = from;
    while from < to && (src.is(from, TokenKind::And) || src.is(from, TokenKind::Star) || src.word(from, "mut")) {
        from += 1;
    }
    if to >= from + 4 && src.is(to - 4, TokenKind::Dot) && src.word(to - 3, "len") && src.is(to - 2, TokenKind::OpenParen) && src.is(to - 1, TokenKind::CloseParen) {
        to -= 4;
    }
    if let Some(a) = (from..to).find(|i| src.word(*i, "as")) {
        let ty_ok = (a + 1..to).all(|i| src.kind(i) == Some(TokenKind::Ident) || src.is(i, TokenKind::Colon));
        return ty_ok && a + 1 < to && plain(src, from, a);
    }
    if from >= to {
        return false;
    }
    if src.is(from, TokenKind::OpenParen) && src.pair[from] == to - 1 {
        return plain(src, from + 1, to - 1);
    }
    if src.is(from, TokenKind::Minus) {
        return to == from + 2 && matches!(src.kind(from + 1), Some(TokenKind::Literal { .. }));
    }
    let mut i = from;
    let atom = |i: usize| match src.kind(i) {
        Some(TokenKind::Ident) => !KEYWORDS.contains(&src.s(i)) || matches!(src.s(i), "true" | "false" | "crate" | "super"),
        Some(TokenKind::Literal { .. }) => true,
        _ => false,
    };
    if !atom(i) {
        return false;
    }
    if matches!(src.kind(i), Some(TokenKind::Literal { .. })) {
        return to == from + 1;
    }
    i += 1;
    // Bounded: each turn takes two or three tokens.
    while i < to {
        if src.path_sep(i) && src.kind(i + 2) == Some(TokenKind::Ident) {
            i += 3;
        } else if src.is(i, TokenKind::Dot) && !src.is(i + 1, TokenKind::Dot) && (src.kind(i + 1) == Some(TokenKind::Ident) && src.s(i + 1) != "await" || matches!(src.kind(i + 1), Some(TokenKind::Literal { kind: LiteralKind::Int { .. }, .. }))) {
            i += 2;
        } else {
            return false;
        }
    }
    true
}

/// Holds `?`, `return`, `break`, `continue`, `.await` or `yield`.
fn control(src: &Src<'_>, from: usize, to: usize) -> bool {
    (from..to).any(|i| src.is(i, TokenKind::Question) || matches!(src.s(i), "return" | "break" | "continue" | "yield" | "await") && src.kind(i) == Some(TokenKind::Ident))
}

/// Has an operator, `as`, a range or a closure outside its brackets (after a first unary one
/// too), so it needs parentheses after a `&` or a `*`.
fn loose(src: &Src<'_>, from: usize, to: usize) -> bool {
    let mut i = from;
    while i < to {
        match src.kind(i) {
            Some(k) if opens(k) && src.pair[i] != NONE => {
                i = src.pair[i] + 1;
                continue;
            }
            Some(TokenKind::Ident) if matches!(src.s(i), "as" | "if" | "match" | "move" | "loop" | "while" | "for" | "unsafe" | "async") => return true,
            Some(
                TokenKind::Plus
                | TokenKind::Minus
                | TokenKind::Slash
                | TokenKind::Percent
                | TokenKind::Caret
                | TokenKind::Or
                | TokenKind::Eq
                | TokenKind::Lt
                | TokenKind::Gt
                | TokenKind::Question,
            ) if !(src.is(i, TokenKind::Question)) => return true,
            Some(TokenKind::Star | TokenKind::And | TokenKind::Bang) if i > from => {
                // `x!(..)` is a call; `!` after an identifier and before a bracket.
                if src.is(i, TokenKind::Bang) && src.kind(i + 1).is_some_and(opens) {
                    i += 1;
                    continue;
                }
                return true;
            }
            Some(TokenKind::Star | TokenKind::And | TokenKind::Bang) => return true,
            Some(TokenKind::Dot) if src.is(i + 1, TokenKind::Dot) => return true,
            _ => {}
        }
        i += 1;
    }
    false
}
