//! Impl heads resolve where they were written, including private modules. Only
//! the resulting definition key crosses the boundary, never the lookup scope.

use blaze_expand::origin_column::{InputShape, input_places};
use blaze_hash::cap::Set;
use blaze_id::ItemKey;
use blaze_own::Alloc;
use blaze_surface::{BuildError, ItemKind, Range};

use crate::crate_roots::TextMarks;
use crate::guarded::guard;
use crate::names::{PathError, Resolved, Why, Written};
use crate::resolve::{At, Built, CrateNames};
use crate::task::{ImplSrc, SplitTop, parse_path_marked, skip_attr_trivia, unraw};

pub(super) struct Heads {
    pub self_key: Option<ItemKey>,
    pub trait_key: Option<ItemKey>,
    pub blanket: bool,
}

/// Check every path in the header, including generic bounds and where clauses.
/// Lexical places keep the original expansion marks. Walking consecutive path
/// segments leaves all nested arguments, projections and fn results in the
/// same stream, so neither nesting nor an arrow can hide a private owner.
pub(super) fn heads<'a>(
    names: &CrateNames<'a>,
    built: &Built<'_, 'a>,
    source: &ImplSrc<'a>,
    header: &blaze_zir::ImplHeader<'a, '_>,
    reachable: &impl Fn(ItemKey) -> bool,
) -> Result<Option<Heads>, BuildError> using alloc: Alloc<'_> {
    let text = source.header;
    let places = input_places(text, InputShape::Whole, names.edition, alloc)
        .map_err(|error| match error {
            blaze_expand::LexError::Refused { .. } => BuildError::Disagrees { table: super::TABLE, what: "impl header does not lex" },
            blaze_expand::LexError::Stream(blaze_expand::StreamError::TooLarge { .. }) => BuildError::TooLarge { table: "impl header token stream" },
            blaze_expand::LexError::Stream(_) => BuildError::Disagrees { table: super::TABLE, what: "invalid impl header token stream" },
        })?;
    let token = |i: usize| places.get(i).map_or("", |&(lo, hi)| Range::new(lo, hi).of(text));
    let colons = |i: usize| token(i) == ":" && token(i + 1) == ":" && places[i].1 == places[i + 1].0;
    let ident = |s: &str| {
        s.starts_with(|c: char| c == '_' || c.is_alphabetic() || !c.is_ascii()) && !s.contains(['"', '\''])
    };
    let mut i = (0..places.len()).find(|&i| token(i) == "impl")
        .ok_or(BuildError::Disagrees { table: super::TABLE, what: "impl header without impl token" })? + 1;
    // ZIR gives both kinds of parameter in declaration order as slices of
    // this header. Match those exact tokens so a bound, nested argument or
    // comment cannot be mistaken for a binder. Only types shadow type paths.
    let mut parameters = guard(Set::new(), alloc);
    let mut pos = i;
    for &param in header.params.iter() {
        while pos < places.len() && token(pos).as_ptr() != param.as_ptr() {
            pos += 1;
        }
        if pos == places.len() {
            return Err(BuildError::Disagrees { table: super::TABLE, what: "impl parameter and token places" });
        }
        if token(pos - 1) != "const" {
            parameters.0.insert(unraw(param));
        }
        pos += 1;
    }
    let owner = principal(header.self_ty);
    let mut heads = Heads { self_key: None, trait_key: None, blanket: parameters.0.contains(&unraw(owner)) };
    let mut depth = 0usize;
    let mut binders = header.params.iter().peekable();
    while i < places.len() {
        let start = i;
        let prev = if i == 0 { "" } else { token(i - 1) };
        let word = token(i);
        // Skip just the declaration name. The annotation after `const N:`
        // and the bounds after a type parameter are still part of the walk.
        if binders.peek().map_or(false, |param| param.as_ptr() == word.as_ptr()) {
            let _ = binders.next();
            i += 1;
            continue;
        }
        if matches!(word, "(" | "[" | "{" | "<") {
            depth += 1;
        } else if matches!(word, ")" | "]" | "}" | ">") && prev != "-" {
            depth = depth.saturating_sub(1);
        }
        // A trailing projection selects a member of the preceding type.
        // It cannot refer to an unrelated module-level name of that spelling.
        let absolute = colons(i);
        if absolute {
            i += 2;
        } else if word == "$" && token(i + 1) == "crate" {
            i += 1;
        } else if !ident(word) || matches!(word, "impl" | "unsafe" | "const" | "for" | "where"
            | "dyn" | "as" | "fn" | "mut" | "extern" | "_") {
            i += 1;
            continue;
        }
        if !ident(token(i)) {
            continue;
        }
        let first = token(i);
        i += 1;
        while colons(i) && ident(token(i + 2)) {
            i += 3;
        }
        let arrow = prev == ">" && start >= 2 && token(start - 2) == "-";
        let path = Range::new(places[start].0, places[i - 1].1).of(text);
        let is_trait = header.trait_.map_or(false, |ty| ty.as_ptr() == path.as_ptr());
        let is_owner = path.as_ptr() == owner.as_ptr();
        if absolute && matches!(prev, ">" | ")" | "]") && !arrow && !is_trait && !is_owner {
            continue;
        }
        if !absolute && (first == "Self" || parameters.0.contains(&unraw(first))) {
            continue;
        }
        // A bare array length or braced const argument is a value use.
        // An unbraced generic argument can still refer to a type.
        if i == start + 1 && matches!((prev, token(i)), (";", "]") | ("{", "}")) {
            continue;
        }
        // Named fn arguments and associated binding labels (Item = Ty,
        // Item: Bound) introduce no path. A where predicate's LHS does.
        if depth > 0 && i == start + 1 && matches!(prev, "(" | "<" | ",")
            && matches!(token(i), ":" | "=") && !colons(i) {
            continue;
        }
        let lookup = resolve(names, built, source.module, source.marks, path, alloc)
            .ok_or(BuildError::Disagrees { table: super::TABLE, what: "impl header and path tokens" })?;
        let (resolved, len) = match lookup {
            Ok(hit) => hit,
            Err(e) => match e.why {
                Why::Private | Why::Ambiguous | Why::SuperPastRoot | Why::NotAModule => return Ok(None),
                Why::Unbounded => return Err(BuildError::Disagrees { table: super::TABLE, what: "impl path exceeds lookup bound" }),
                // A partial world may still export a known self head with TRAIT_UNREAD.
                Why::NotFound | Why::NotRead { .. } | Why::Refused { .. } | Why::Empty => continue,
            },
        };
        // Even a prefix (Hidden::Assoc) has to be reachable. A private
        // spelling can be an alias for a public owner in another module.
        let mut found = resolved.def.key;
        let mut left = names.tables.texts.len();
        while !reachable(found) {
            if left == 0 {
                return Ok(None);
            }
            left -= 1;
            let Some(next) = alias_target(names, built, found, alloc) else { return Ok(None) };
            found = next;
        }
        if resolved.consumed == len {
            if is_owner {
                heads.self_key = Some(found);
            } else if is_trait {
                heads.trait_key = Some(found);
            }
        }
    }
    Ok(Some(heads))
}

/// Parentheses around one type and references preserve its identity.
/// For a trait object only its principal trait can own inherent methods.
fn principal(mut ty: &str) -> &str {
    loop {
        ty = referent(skip_attr_trivia(ty));
        if let Some(inner) = ty.strip_prefix('(').and_then(|s| s.strip_suffix(')')) {
            if SplitTop::new(inner).next() == Some(inner) {
                ty = inner.trim();
                continue;
            }
        }
        return match ty.strip_prefix("dyn").filter(|s| s.starts_with(char::is_whitespace)) {
            Some(bounds) => skip_attr_trivia(bounds),
            None => ty,
        };
    }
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
    let Ok((resolved, len)) = resolve(names, built, source.module, marks, path, alloc)? else { return None };
    Some(resolved.whole(len)?.key)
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

/// A path here is a slice of the original header or alias, before its generic arguments.
/// Preserve the first token's mark so an expanded `$crate` names its own root.
fn resolve<'a>(
    names: &CrateNames<'a>,
    built: &Built<'_, 'a>,
    module: ItemKey,
    marks: Option<TextMarks<'a>>,
    path: &'a str,
    alloc: Alloc<'_>,
) -> Option<Result<(Resolved, usize), PathError>> {
    // The parser only asks for segments borrowed from this path. Reject a
    // mismatched expansion before treating any missing mark as an unmarked token.
    if let Some(column) = marks {
        crate::expansion_origins::offset_in(column.text, path)?;
    }
    let mark = |segment: &'a str| {
        let column = marks?;
        column.mark_at(crate::expansion_origins::offset_in(column.text, segment)?)
    };
    let parsed = guard(parse_path_marked(path, names.key, &mark, alloc)?, alloc);
    let written = Written { kind: parsed.0.kind, segments: &parsed.0.segments };
    let len = written.segments.len();
    Some(crate::attr_values::type_path(names, built, module, written, alloc).map(|hit| (hit, len)))
}
