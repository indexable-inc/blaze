//! A token pass cannot infer arbitrary call signatures. Require a complete
//! statement and a value whose outer syntax identifies a non-unit result.
use super::{Kind, Module, View};
use crate::{Rule, Template, TestBits, engine::K};

pub(crate) const RULE: Module = Module {
    rule: Rule::UnusedNonUnitReturn,
    template: Template::UnusedNonUnitReturn,
    name: "unused-non-unit-return",
    lint: "unused_non_unit_return",
    version: 1,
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
        K::P(b')') => {
            let open = v.opening(last)?;
            let name = open.checked_sub(1)?;
            let root = standard_call(v, name)?;
            if root >= 2 && v.colons(root - 2) { root - 2 } else { root }
        }
        K::Ident | K::Raw | K::Life | K::P(_) | K::Hole | K::Other => return None,
    };
    if let Some((outer, inner)) = grouped {
        return (start == inner).then_some(outer);
    }
    matches!(v.kind(start.checked_sub(1)?), Some(K::P(b'{' | b';'))).then_some(start)
}

// Never guess a signature from a bare name or method. These explicit
// standard-library paths return a value even when the payload is unit.
fn standard_call(v: &View<'_, '_>, name: usize) -> Option<usize> {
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
