//! Impl heads resolve where they were written, including private modules. Only
//! the resulting definition key crosses the boundary, never the lookup scope.

use blaze_hash::cap::Set;
use blaze_id::ItemKey;
use blaze_own::Alloc;
use blaze_own::cap::Vec;
use blaze_surface::ItemKind;

use crate::crate_roots::TextMarks;
use crate::guarded::guard;
use crate::names::Written;
use crate::resolve::{At, Built, CrateNames};
use crate::task::{ImplSrc, SplitTop, parse_path_marked};

pub(super) enum Head {
    Private,
    Visible { key: Option<ItemKey>, parameter: bool },
}

/// A public trait does not make an impl for a private type public. Check the
/// arguments too, e.g. `impl Public for (Wrapper<Hidden>,)`. Keep the walk
/// iterative and only resolve slices of the original, marked header.
pub(super) fn head<'a>(
    names: &CrateNames<'a>,
    built: &Built<'_, 'a>,
    source: &ImplSrc<'a>,
    ty: &'a str,
    params: &[&str],
    reachable: &impl Fn(ItemKey) -> bool,
) -> Head using alloc: Alloc<'_> {
    let mut parameters = guard(Set::new(), alloc);
    for &param in params {
        parameters.0.insert(param);
    }
    let mut stack = guard(Vec::new(), alloc);
    let pending = &mut stack.0;
    pending.push((ty, true));
    let mut key = None;
    let mut parameter = false;
    while let Some((part, outer)) = pending.pop() {
        let part = referent(part.trim());
        if let Some(bounds) = part.strip_prefix("dyn").filter(|s| s.starts_with(char::is_whitespace)) {
            // The principal trait owns inherent methods on a trait object.
            let mut principal = outer;
            for bound in bounds.split('+') {
                pending.push((bound, principal));
                principal = false;
            }
            continue;
        }
        if parameters.0.contains(&part) {
            parameter |= outer;
            continue;
        }
        if let Some(inner) = part.strip_prefix('(').and_then(|s| s.strip_suffix(')')) {
            for field in SplitTop::new(inner) {
                // Parentheses around one type are transparent. A trailing
                // comma makes a one-element tuple.
                pending.push((field, outer && field.len() == inner.len()));
            }
            continue;
        }
        if let Some(inner) = part.strip_prefix('[').and_then(|s| s.strip_suffix(']')) {
            let element = inner.split_once(';').map_or(inner, |(element, _)| element);
            pending.push((element, false));
            continue;
        }
        if let Some(rest) = part.strip_prefix('*') {
            let rest = rest.trim_start();
            if let Some(target) = rest.strip_prefix("const").or_else(|| rest.strip_prefix("mut")) {
                pending.push((target, false));
            }
            continue;
        }
        let path = match part.find(['<', '(']) {
            Some(at) => {
                let args = &part[at + 1..];
                if let Some(inner) = args.strip_suffix('>').or_else(|| args.strip_suffix(')')) {
                    for arg in SplitTop::new(inner) {
                        pending.push((arg, false));
                    }
                }
                part[..at].trim_end().trim_end_matches("::").trim_end()
            }
            None => part,
        };
        if let Some(mut found) = resolve(names, built, source.module, source.marks, path, alloc) {
            // A private spelling need not mean a private type. Follow simple
            // aliases in their own module, with their own expansion marks.
            let mut left = names.tables.texts.len();
            while !reachable(found) {
                if left == 0 {
                    return Head::Private;
                }
                left -= 1;
                let Some(next) = alias_target(names, built, found, alloc) else {
                    return Head::Private;
                };
                found = next;
            }
            if outer {
                key = Some(found);
            }
        }
    }
    Head::Visible { key, parameter }
}

fn alias_target<'a>(
    names: &CrateNames<'a>,
    built: &Built<'_, 'a>,
    key: ItemKey,
    alloc: Alloc<'_>,
) -> Option<ItemKey> {
    let &(source, at) = names.tables.texts.get(&key)?;
    let (whole, outline) = names.outline_at(at)?;
    let item = outline.items().get(source.item.at())?;
    if item.kind() != ItemKind::TypeAlias {
        return None;
    }
    let signature = item.text(whole, item.signature);
    let tail = signature.get(usize::try_from(item.name?.end).ok()?..)?;
    let (params, target) = tail.split_once('=')?;
    let target = target.trim();
    let path = if params.trim().is_empty() {
        target
    } else {
        // The caller already checks every supplied argument. Reuse that proof
        // only for an alias that forwards them in order, unchanged.
        let params = params.trim().strip_prefix('<')?.strip_suffix('>')?;
        let (path, args) = target.split_once('<')?;
        let mut args = SplitTop::new(args.strip_suffix('>')?);
        for param in SplitTop::new(params) {
            let param = param.trim();
            if param.is_empty() || args.next()?.trim() != param {
                return None;
            }
        }
        if args.next().is_some() {
            return None;
        }
        path.trim_end().trim_end_matches("::").trim_end()
    };
    let marks = match at {
        At::File(_) => None,
        At::Expansion(call) => {
            let made = names.expansions.get(&call)?.made?;
            Some(TextMarks { text: made.text, column: made.column.ok()? })
        }
    };
    resolve(names, built, source.module, marks, path, alloc)
}

/// References preserve the identity of their referent for reachability. The
/// original header still distinguishes mutability, lifetimes and nesting.
fn referent(mut ty: &str) -> &str {
    while let Some(rest) = ty.strip_prefix('&') {
        ty = rest.trim_start();
        if let Some(lifetime) = ty.strip_prefix('\'') {
            ty = lifetime.trim_start_matches(|c: char| c.is_alphanumeric() || c == '_').trim_start();
        }
        if let Some(after) = ty.strip_prefix("mut").filter(|s| !s.starts_with(|c: char| c.is_alphanumeric() || c == '_')) {
            ty = after.trim_start();
        }
    }
    ty
}

/// A path here is a slice of the original header, before its generic arguments.
/// Preserve the first token's mark so an expanded `$crate` names its own root.
fn resolve<'a>(
    names: &CrateNames<'a>,
    built: &Built<'_, 'a>,
    module: ItemKey,
    marks: Option<TextMarks<'a>>,
    path: &'a str,
    alloc: Alloc<'_>,
) -> Option<ItemKey> {
    let mark = |segment: &'a str| {
        marks?.mark_of(segment).expect("impl path token outside its expansion text")
    };
    let parsed = guard(parse_path_marked(path, names.key, &mark, alloc)?, alloc);
    let written = Written { kind: parsed.0.kind, segments: &parsed.0.segments };
    let resolved = crate::attr_values::type_path(names, built, module, written, alloc).ok()?;
    Some(resolved.whole(written.segments.len())?.key)
}
