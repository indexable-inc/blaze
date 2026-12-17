//! A transmute cannot make the storage behind a borrow live for the whole program.

use blaze_own::{Alloc, DropWith, cap::Vec};
use super::scope_track::{is_locally_allowed, matching_angle_close};
use super::{K, Kind, Module, Sink, View, func_scan};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::TransmuteLifetimeExtend,
    template: Template::TransmuteLifetimeExtend,
    name: "transmute-lifetime-extend",
    lint: "transmute_lifetime_extend",
    version: 1,
    exempt: TestBits::ANY,
    kinds: &[Kind {
        name: "transmute-lifetime-extend",
        message: "transmuting a borrow to `'static` can outlive its storage and cause use-after-free. \
                  Carry the owner's lifetime through the type or move the data into owned storage",
    }],
};

/// Accept only the bare function and the standard memory paths, including absolute paths.
fn call_start(v: &View<'_, '_>, mut i: usize) -> Option<usize> {
    if v.has_path_prefix(i) {
        if v.path_ident(i - 3) != Some("mem") {
            return None;
        }
        i -= 3;
        if v.has_path_prefix(i) {
            if !matches!(v.path_ident(i - 3), Some("core" | "std")) || v.has_path_prefix(i - 3) {
                return None;
            }
            i -= 3;
        }
    }
    if i >= 2 && v.colons(i - 2) {
        i -= 2;
    }
    if i > 0 && (v.punct(i - 1, b'.') || v.is_ident(i - 1, "fn")) {
        return None;
    }
    Some(i)
}

#[derive(Clone, Copy)]
struct Ty {
    start: usize,
    end: usize,
}

impl Ty {
    fn inferred(self, v: &View<'_, '_>) -> bool {
        self.start + 1 == self.end && v.str_at(self.start) == "_"
    }

    fn statics(self, v: &View<'_, '_>) -> usize {
        (self.start..self.end).filter(|&i| v.str_at(i) == "'static").count()
    }

    fn borrowed(self, v: &View<'_, '_>) -> bool {
        (self.start..self.end).any(|i| {
            (v.kind(i) == Some(K::Life) && v.str_at(i) != "'static")
                || (v.punct(i, b'&') && v.kind(i + 1) != Some(K::Life))
        })
    }

    fn address(self, v: &View<'_, '_>) -> bool {
        v.punct(self.start, b'*') || matches!(v.ident(self.start),
            Some("usize" | "isize" | "u8" | "u16" | "u32" | "u64" | "u128"
                | "i8" | "i16" | "i32" | "i64" | "i128"))
    }

    /// The caller of a function pointer must supply these borrows. Casting an
    /// address to a callback creates no borrow of the argument storage.
    fn callback_inputs(self, v: &View<'_, '_>) -> Option<Self> {
        let mut i = self.start;
        if v.is_ident(i, "unsafe") {
            i += 1;
        }
        if v.is_ident(i, "extern") {
            i += 1;
            if v.kind(i) == Some(K::Lit) {
                i += 1;
            }
        }
        if v.is_ident(i, "fn") && v.punct(i + 1, b'(') {
            return Some(Self { start: i + 2, end: v.closing(i + 1)? });
        }
        None
    }

    fn next_lifetime(self, v: &View<'_, '_>, at: &mut usize) -> Option<bool> {
        while *at < self.end {
            let i = *at;
            *at += 1;
            if v.kind(i) == Some(K::Life) {
                return Some(v.str_at(i) == "'static");
            }
            if v.punct(i, b'&') && v.kind(i + 1) != Some(K::Life) {
                return Some(false);
            }
        }
        None
    }

    fn promotes_slot(self, v: &View<'_, '_>, src: Self) -> bool {
        let mut dst_at = self.start;
        let mut src_at = src.start;
        while let Some(dst_static) = self.next_lifetime(v, &mut dst_at) {
            let src_static = src.next_lifetime(v, &mut src_at).unwrap_or(false);
            if dst_static && !src_static {
                return true;
            }
        }
        false
    }

    fn extends(self, v: &View<'_, '_>, src: Option<Self>) -> bool {
        let count = self.statics(v);
        if count == 0 {
            return false;
        }
        let Some(src) = src else { return true };
        if src.address(v) && self.callback_inputs(v).is_some_and(|args| args.statics(v) == count) {
            return false;
        }
        count > src.statics(v) || self.promotes_slot(v, src)
    }
}

/// Exactly two top-level type arguments, with an optional trailing comma.
fn types(v: &View<'_, '_>, open: usize) -> Option<(Ty, Ty, usize)> {
    let close = matching_angle_close(v, open)?;
    let end = close - usize::from(v.punct(close - 1, b','));
    let mut comma = None;
    let mut i = open + 1;
    while i < end {
        if v.punct(i, b',') && comma.replace(i).is_some() {
            return None;
        }
        if v.punct(i, b'<') {
            i = matching_angle_close(v, i)?;
        } else if let Some(close) = v.closing(i) {
            i = close;
        }
        i += 1;
    }
    let split = comma?;
    if split <= open + 1 || split + 1 >= end {
        return None;
    }
    Some((Ty { start: open + 1, end: split }, Ty { start: split + 1, end }, close))
}

fn annotation(v: &View<'_, '_>, eq: usize) -> Option<Ty> {
    let mut i = eq;
    let mut colon = None;
    while i > 0 {
        i -= 1;
        if v.is_ident(i, "let") {
            let at = colon?;
            return (func_scan::skip_let_type_to_eq(v, at) == Some(eq))
                .then_some(Ty { start: at + 1, end: eq });
        }
        if matches!(v.kind(i), Some(K::P(b';' | b'{' | b'(' | b'['))) {
            return None;
        }
        if i > 0 && v.colons(i - 1) {
            i -= 1;
        } else if v.punct(i, b':') {
            colon = Some(i);
        } else if let Some(open) = v.opening(i) {
            i = open;
        }
    }
    None
}

#[derive(Clone, Copy)]
struct Function {
    body: usize,
    end: usize,
    params: Ty,
    result: Ty,
}

impl Function {
    fn parse(v: &View<'_, '_>, i: usize) -> Option<Self> {
        let (open, close, body, end) = super::find_fn_parts(v, i)?;
        let start = close + 3;
        let stop = (start..body).find(|&j| matches!(v.ident(j), Some("where" | "using" | "requires" | "ensures")));
        Some(Self {
            body, end,
            params: Ty { start: open + 1, end: close },
            result: Ty { start, end: if v.pair(close + 1, b'-', b'>') { stop.unwrap_or(body) } else { start } },
        })
    }
}

/// Only traverse wrappers preserving the value's type. A cast, a surrounding
/// invocation, or a statement semicolon breaks propagation of the expected type.
fn inferred(v: &View<'_, '_>, mut start: usize, mut end: usize, src: Option<Ty>, function: Option<Function>) -> bool {
    while start > 0 {
        if v.punct(start - 1, b'=') && (v.punct(end + 1, b';') || v.is_ident(end + 1, "else")) {
            return annotation(v, start - 1).is_some_and(|ty| ty.extends(v, src));
        }
        if v.is_ident(start - 1, "return") && matches!(v.kind(end + 1), Some(K::P(b';' | b'}' | b',' | b')'))) {
            break;
        }
        let Some(open) = v.opening(end + 1) else { return false };
        if open >= start {
            return false;
        }
        if v.punct(open, b'{') {
            if start != open + 1 && !matches!(v.kind(start - 1), Some(K::P(b';' | b'}') | K::Hole)) {
                return false;
            }
            if function.is_some_and(|f| f.body == open) {
                break;
            }
            start = if open > 0 && v.is_ident(open - 1, "unsafe") { open - 1 } else { open };
        } else if v.punct(open, b'(') && start == open + 1 {
            start = open;
        } else {
            return false;
        }
        end += 1;
    }
    function.is_some_and(|f| {
        (src.is_some_and(|ty| ty.borrowed(v)) || f.params.borrowed(v)) && f.result.extends(v, src)
    })
}

struct Binding<'u> {
    end: usize,
    /// None shadows bare transmute. An alias introduces a new bare call name.
    alias: Option<&'u str>,
}

pub(crate) struct Stream<'u> {
    names: Vec<Binding<'u>>,
    functions: Vec<Function>,
    indexed_root: bool,
}

impl<'u> Stream<'u> {
    pub(crate) const fn new() -> Self {
        Self { names: Vec::new(), functions: Vec::new(), indexed_root: false }
    }

    pub(crate) fn finish(self, alloc: Alloc<'_>) {
        self.names.drop_with(alloc);
        self.functions.drop_with(alloc);
    }

    /// Item names are visible before their declaration. Visit just direct
    /// children of each scope, jumping nested delimiters in constant time.
    fn declarations(&mut self, v: &View<'u, '_>, mut at: usize, end: usize) using alloc: Alloc<'_> {
        while at < end {
            if v.is_ident(at, "fn") && v.path_ident(at + 1) == Some("transmute") {
                self.names.push(Binding { end, alias: None });
            } else if v.is_ident(at, "use") {
                let start = at + 1;
                let mut mem = start + 2 * usize::from(v.colons(start));
                if matches!(v.path_ident(mem), Some("core" | "std")) && v.colons(mem + 1) {
                    mem += 3;
                }
                if v.path_ident(mem) == Some("mem") && v.colons(mem + 1)
                    && v.path_ident(mem + 3) == Some("transmute") && v.is_ident(mem + 4, "as")
                    && v.punct(mem + 6, b';')
                {
                    if let Some(name) = v.path_ident(mem + 5) {
                        self.names.push(Binding { end, alias: Some(name) });
                    }
                }
            }
            at = v.closing(at).unwrap_or(at) + 1;
        }
    }

    pub(crate) fn candidate(&mut self, v: &View<'u, '_>, i: usize) -> bool using alloc: Alloc<'_> {
        if !self.indexed_root {
            self.declarations(v, 0, v.len());
            self.indexed_root = true;
        }
        let Some(tok) = v.tok(i) else { return false };
        if tok.in_attr() || tok.after_dot() {
            return false;
        }
        if v.punct(i, b'{') {
            if let Some(end) = v.closing(i) {
                self.declarations(v, i + 1, end);
            }
        }
        if v.punct(i, b'}') {
            while self.names.last().is_some_and(|n| n.end <= i) {
                self.names.pop();
            }
            while self.functions.last().is_some_and(|f| f.end <= i) {
                self.functions.pop();
            }
        }
        let Some(name) = v.path_ident(i) else { return false };
        if v.is_ident(i, "fn") {
            if let Some(f) = Function::parse(v, i) {
                self.functions.push(f);
            }
            return false;
        }
        if name == "transmute" {
            return v.has_path_prefix(i) || !self.names.iter().any(|n| n.alias.is_none());
        }
        !tok.after_colons() && self.names.iter().any(|n| n.alias == Some(name))
    }

    pub(crate) fn check_at(&self, v: &View<'_, '_>, sink: &mut Sink<'_, '_>, i: usize) {
        let function = self.functions.last().copied().filter(|f| i > f.body);
        check_call(v, sink, i, function);
    }
}

fn check_call(v: &View<'_, '_>, sink: &mut Sink<'_, '_>, i: usize, function: Option<Function>) {
    let Some(mut start) = call_start(v, i) else { return };
    let mut next = i + 1;
    let mut src = None;
    let mut dst = None;
    if v.colons(next) {
        let Some((from, to, close)) = types(v, next + 2) else { return };
        src = Some(from);
        dst = (!to.inferred(v)).then_some(to);
        next = close + 1;
    }
    while start > 0 && v.punct(next, b')') && v.opening(next) == Some(start - 1) {
        if start >= 2 && v.path_ident(start - 2).is_some() && !v.is_ident(start - 2, "return") {
            return;
        }
        start -= 1;
        next += 1;
    }
    if !v.punct(next, b'(') {
        return;
    }
    let Some(end) = v.closing(next) else { return };
    let extends = match dst {
        Some(ty) => ty.extends(v, src),
        None => inferred(v, start, end, src, function),
    };
    if extends && !is_locally_allowed(v, i, RULE.lint) {
        sink.report(v.span(i, i), 0);
    }
}

#[cfg(test)]
mod tests {
    use super::RULE;
    use crate::rules::tests::{FILE, found, none};

    #[test]
    fn static_destination_without_static_source() {
        for text in [
            "fn f() { core::mem::transmute::<Alloc<'_>, Alloc<'static>>(alloc); }",
            "fn f() { ::std::mem::transmute::<_, &'static str>(s); }",
            "fn f() { mem::transmute::<&mut T, &'static mut T,>(p); }",
            "fn f() { transmute::<&T, &'static U>(x); }",
            "fn f() { transmute::<&'a T, &'static U>(x); }",
            "fn f() { transmute::<Alloc<'_>, Alloc<'static>>(a); }",
            "fn f() { transmute::<_, &'static str>(s); }",
            "fn f() { transmute::<(&'a T, &'static U), (&'static T, &'static U)>(p); }",
            "fn f() { (core::mem::transmute::<_, &'static T>)(x); }",
            "fn extend<'a>(x: &'a T) -> &'static T { unsafe { core::mem::transmute(x) } }",
            "fn extend(x: &T) -> &'static T { unsafe { if ready { prepare(); } transmute(x) } }",
            "fn extend(x: &T) -> &'static T { return unsafe { transmute::<_, _>(x) }; }",
            "fn extend() -> Alloc<'static> { unsafe { transmute::<Alloc<'_>, _>(a) } }",
            "fn f() { let y: &'static T = transmute::<&'a T, _>(x); }",
            "fn f() { let Some(y): Option<&'static T> = transmute(x) else { return }; }",
            "fn f() { fn transmute() {} core::mem::transmute::<_, &'static T>(x); }",
            "fn f() { transmute::<usize, fn() -> &'static T>(addr); }",
            "fn f() { transmute::<(&'a u8, &'static u8), (&'static u8, &'a u8)>(pair); }",
            "fn f() { transmute::<Map<K, V>, Result<(&'static T, U), E>>(x); }",
            "fn f() { transmute::<fn(T, U) -> V, fn(T, U) -> &'static V>(f); }",
            "fn f() { let x: Alloc<'static> = core::mem::transmute(alloc); }",
            "fn f() { let mut x: &'static str = mem::transmute(s); }",
            "fn f() { let _: a::B<'static, C> = unsafe { (::core::mem::transmute(x)) }; }",
            "fn f() { let _: Alloc<'static> = unsafe { prepare(); transmute(x) }; }",
            "fn f() { let (x,y): (&'static T, U) = (transmute(x)); }",
        ] {
            assert_eq!(found(RULE.rule, text, FILE), [("transmute-lifetime-extend", "transmute")], "{text}");
        }
    }

    #[test]
    fn alias_and_suppression_apply_to_the_intended_call() {
        let text = "fn f() {
            use core::mem::transmute as extend;
            #[expect(blaze::transmute_lifetime_extend)] let a: &'static T = transmute(x);
            let b: &'static T = extend(x);
        }";
        assert_eq!(found(RULE.rule, text, FILE), [("transmute-lifetime-extend", "extend")]);
    }

    #[test]
    fn unrelated_types_paths_and_expressions() {
        none(RULE.rule, &[
            "fn f() { transmute::<&'static T, &'static U>(x); }",
            "fn f() { transmute::<(&'a u8, &'static u8), (&'a u8, &'static u8)>(pair); }",
            "fn f() { transmute::<(K, Vec<&'static T>), &'static U>(x); }",
            "fn f() { transmute::<u32, f32>(x); }",
            "fn f() { transmute::<usize, fn(&'static T)>(addr); }",
            r#"fn f() { transmute::<*const (), unsafe extern "C" fn(&'static T)>(addr); }"#,
            "fn f() { transmute::<_, &'static T>(x); fn transmute() {} }",
            "fn f() { { use std::mem::transmute as cast; } cast::<_, &'static T>(x); }",
            "fn f(x: &'static T) -> &'static T { unsafe { transmute(x) } }",
            "fn f(x: &T) -> &'static T { unsafe { transmute(x); } other() }",
            "fn f(x: &T) -> &'static T { wrapper(transmute(x)) }",
            "fn f(x: &T) -> &'static T { fn g() { return transmute(x); } other() }",
            "fn f(x: &T) -> T where T: 'static { unsafe { transmute(x) } }",
            "fn f() { transmute::<_, &'static_data T>(x); }",
            "fn f() { transmute::<_, &'a T>(x); }",
            "fn f() { let x: &'a T = transmute(y); }",
            "fn f() { let x: &'static T = y; let z = transmute(y); }",
            "fn f() { let x: &'static T = wrapper(transmute(y)); }",
            "fn f() { let x: &'static T = unsafe { transmute(y); z }; }",
            "fn f() { let x: &'static T = transmute(y).as_ref(); }",
            "fn f() { let x: &'static T = transmute::<&'static U, _>(y); }",
            "fn f() { let x: &'static T = obj.transmute(y); }",
            "fn f() { custom::mem::transmute::<_, &'static T>(x); }",
            "fn f() { crate::core::mem::transmute::<_, &'static T>(x); }",
            "fn f() { T::transmute::<_, &'static T>(x); }",
            "fn f() { let f = transmute::<_, &'static T>; }",
            "fn f() { stringify!(transmute::<_, &'static T>(x)); }",
            "fn f() { /* transmute::<_, &'static T>(x) */ }",
            r#"fn f() { let s = "transmute::<_, &'static T>(x)"; }"#,
        ]);
    }

    #[test]
    fn test_and_attribute_scopes() {
        none(RULE.rule, &[
            "#[test] fn f() { transmute::<_, &'static T>(x); }",
            "#[cfg(test)] mod tests { fn f() { let x: &'static T = transmute(y); } }",
            "#[allow(blaze::transmute_lifetime_extend)] fn f() { transmute::<_, &'static T>(x); }",
            "#[expect(blaze::transmute_lifetime_extend)] fn f() { let x: &'static T = transmute(y); }",
            "fn f() { #[allow(blaze::transmute_lifetime_extend)] let x: &'static T = unsafe { transmute(y) }; }",
            "#![expect(blaze::transmute_lifetime_extend)] fn f() { transmute::<_, &'static T>(x); }",
            "mod m { #![allow(blaze::transmute_lifetime_extend)] fn f() { transmute::<_, &'static T>(x); } }",
        ]);
    }
}
