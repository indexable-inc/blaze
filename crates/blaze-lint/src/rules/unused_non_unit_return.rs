//! A token pass cannot infer arbitrary call signatures. Require a complete
//! statement and a value whose outer syntax identifies a non-unit result.
use super::{Kind, Module, View, discarded_error, ignored_fallible_result};
use crate::{Rule, Template, TestBits, engine::K};

pub(crate) const RULE: Module = Module {
    rule: Rule::UnusedNonUnitReturn,
    template: Template::UnusedNonUnitReturn,
    name: "unused-non-unit-return",
    lint: "unused_non_unit_return",
    version: 2,
    exempt: TestBits::ANY,
    kinds: &[Kind {
        name: "unused-non-unit-return",
        message: "Use the returned value, propagate failures with `?`, or remove the unused expression.",
    }],
};

pub(super) fn statement(v: &View<'_, '_>, semi: usize) -> Option<usize> {
    let mut last = semi.checked_sub(1)?;
    // Strip only parentheses enclosing the entire statement. In particular,
    // an argument list with a trailing comma is not a tuple expression.
    let mut grouped = None;
    while v.punct(last, b')') {
        let open = v.opening(last)?;
        let outer = match grouped {
            Some((outer, start)) if open == start => outer,
            None if matches!(v.kind(open.checked_sub(1)?), Some(K::P(b'{' | b';'))) => open,
            Some(_) | None => break,
        };
        last = last.checked_sub(1)?;
        if last <= open {
            return None;
        }
        // A comma after a single-token first element is also unambiguous.
        // Searching the whole expression would mistake closure parameter
        // lists and generic arguments for tuple elements.
        let simple_pair = v.punct(open + 2, b',')
            && matches!(v.kind(open + 1), Some(K::Ident | K::Raw | K::Int | K::Float | K::Lit));
        if last > open + 1 && (v.punct(last, b',') || simple_pair) {
            return Some(outer);
        }
        grouped = Some((outer, open + 1));
    }
    let start = match v.kind(last)? {
        K::Int | K::Float | K::Lit => last,
        K::Ident if matches!(v.ident(last), Some("true" | "false")) => last,
        K::P(b']') => v.opening(last)?,
        K::P(b')' | b'>') | K::Ident | K::Raw => {
            let call = v.punct(last, b')');
            let name = if call { discarded_error::callee_index(v, last)? } else {
                discarded_error::segment_before(v, last + 1)?
            };
            let standard = standard_call(v, name);
            let root = if v.path_ident(name) == Some("map_err") {
                super::lossy_map_err::pipe_target(v, name)?
            } else {
                standard.unwrap_or_else(|| super::scope_track::path_start(v, name))
            };
            let root = if root >= 2 && v.colons(root - 2) { root - 2 } else { root };
            if v.after_pipe(root) {
                let first = pipe_start(v, root, grouped.map(|(_, inner)| inner))?;
                if standard.is_none()
                    && !(root == name && matches!(v.path_ident(name), Some("get" | "get_mut" | "is_ok" | "is_err")))
                    && !ignored_fallible_result::fallible(v, first, last + 1)
                {
                    return None;
                }
                first
            } else if call && standard.is_some() {
                root
            } else {
                return None;
            }
        }
        K::Life | K::P(_) | K::Hole | K::Other => return None,
    };
    if let Some((outer, inner)) = grouped {
        return (start == inner).then_some(outer);
    }
    matches!(v.kind(start.checked_sub(1)?), Some(K::P(b'{' | b';'))).then_some(start)
}

// Skip entire argument lists and match arms. Stop at the enclosing statement,
// rejecting bindings, closure bodies and control flow that consume the pipe.
fn pipe_start(v: &View<'_, '_>, root: usize, inner: Option<usize>) -> Option<usize> {
    let pipe = root.checked_sub(2)?;
    let mut at = pipe;
    while let Some(prev) = at.checked_sub(1) {
        if inner == Some(at) || matches!(v.kind(prev), Some(K::P(b'{' | b';'))) {
            return (at < pipe).then_some(at);
        }
        if v.after_pipe(at) {
            at -= 2;
        } else if let Some(open) = v.opening(prev) {
            at = if v.punct(open, b'(') && open > 0 && v.punct(open - 1, b'>') && !v.after_pipe(open) {
                discarded_error::callee_index(v, prev)?
            } else {
                open
            };
        } else if matches!(v.kind(prev), Some(K::Ident | K::Raw | K::Lit | K::Int | K::Float
            | K::P(b'.' | b':' | b'?' | b'&' | b'*')))
            && !matches!(v.ident(prev), Some("return" | "break" | "yield" | "let"))
        {
            at = prev;
        } else {
            return None;
        }
    }
    None
}

// These explicit standard-library paths return a value even when the payload is unit.
pub(super) fn standard_call(v: &View<'_, '_>, name: usize) -> Option<usize> {
    if name < 6 || !v.colons(name - 2) || !v.colons(name - 5) {
        return None;
    }
    match (v.ident(name - 6)?, v.ident(name - 3)?, v.ident(name)?) {
        ("std", "fs", "read" | "read_to_string" | "read_dir" | "write" | "copy" | "rename"
            | "remove_file" | "remove_dir" | "remove_dir_all" | "create_dir" | "create_dir_all"
            | "metadata" | "canonicalize") => Some(name - 6),
        ("std" | "core", "mem", "size_of_val" | "align_of_val" | "discriminant") => Some(name - 6),
        ("option", "Option", "Some") | ("result", "Result", "Ok" | "Err")
            if name >= 9 && v.colons(name - 8) && matches!(v.ident(name - 9), Some("core" | "std")) =>
        {
            Some(name - 9)
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::super::tests::{FILE, found};
    use crate::Rule;

    #[test]
    fn only_the_final_unused_pipe_stage() {
        let scope = FILE.in_blaze_edition();
        let rule = Rule::UnusedNonUnitReturn;
        for text in [
            "fn f() { p |> normalize() |> std::fs::read(); }",
            "fn f() { (arr |> get(i)); }",
            "fn f() { r |> map_err(|e| E(e)); }",
            "fn f() { x |> try_read::<T>(); }",
            "fn f() { x |> try_read::<T>; }",
            "fn f() { x |> ::core::result::Result::map_err(E::from); }",
            "fn f() { x |> try_read; }",
            "fn f() { &buf |> try_read; }",
            "fn f() { x |> Result::map_err(E::from); }",
            "fn f() { x |> Result::<T, E>::map_err(E::from); }",
            "fn f() { x |> try_read::<T>() |> map_err(E::from); }",
            "fn f() { x |> crate::try_read() |> and_then(parse); }",
            "pub comptime fn f() { value |> core::mem::size_of_val(); }",
            "fn f() { x.match { A => y, B => z } |> flush(); }",
        ] {
            assert_eq!(found(rule, text, scope).len(), 1, "{text}");
            assert!(found(rule, text, FILE).is_empty());
        }
        for text in [
            "fn f() { p |> std::fs::read() |> consume(); }",
            "fn f() { let r = x |> try_read(); return x |> try_read(); }",
            "fn f() { let c = |x| x |> try_read(); call(x |> try_read()); }",
            "fn f() { x |> try_read().match { Ok(v) => use_it(v), Err(e) => report(e) }; }",
            "fn f() { x |> try_read()?; x |> push(v); x |> unknown(); }",
        ] {
            assert!(found(rule, text, scope).is_empty(), "{text}");
        }
    }
}
