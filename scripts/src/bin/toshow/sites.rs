//! Format macro sites: a call's format string and arguments read from its tokens, its chain
//! rendered for where it runs, and `format` mode's plan of `format!`, `format_args!` and
//! `write!` on a blaze `Put`.

use blaze_lex::TokenKind;

use crate::chain::{ArgIn, Chain, Ctx, FIXED, Gates, HEX, Need, translate};
use crate::scan::Scan;
use crate::spec::{cook, parse};
use crate::toks::{NONE, opens, str_kind};
use crate::wall::Wall;
use crate::{FileCx, Names, Plan, edit_for};

/// The chain of the macro whose name is token `name` and whose tokens open at `open`, the
/// first `skip` arguments (a `write!`'s destination) not the format's.
pub fn chain_of(scan: &Scan<'_>, name: usize, open: usize, skip: usize, newline: bool, ctx: Ctx, gates: Gates) -> Result<Chain, Wall> {
    let src = &scan.src;
    let close = src.pair[open];
    let parts = src.split_commas(open + 1, close);
    let Some(&(fa, fb)) = parts.get(skip) else {
        // `writeln!(f)`: a line feed alone.
        return if newline && parts.len() == skip { Ok(Chain { prelude: Vec::new(), calls: ".str(\"\\n\")".to_owned(), needs: Default::default() }) } else { Err(Wall::NotLiteral) };
    };
    if fb != fa + 1 || src.kind(fa).and_then(str_kind).is_none() {
        return Err(Wall::NotLiteral);
    }
    let value = cook(src.s(fa)).ok_or(Wall::NotLiteral)?;
    let pieces = parse(&value).map_err(|e| Wall::BadFormat(format!("at {}: {}", e.at, e.what)))?;
    let mut args: Vec<ArgIn> = Vec::new();
    let mut named: Vec<(String, usize)> = Vec::new();
    for &(a, b) in &parts[skip + 1..] {
        // `name = expr`, not `a == b`.
        if src.kind(a) == Some(TokenKind::Ident) && src.is(a + 1, TokenKind::Eq) && !src.is(a + 2, TokenKind::Eq) && b > a + 2 {
            named.push((src.s(a).to_owned(), args.len()));
            args.push(scan.arg(a + 2, b));
        } else {
            args.push(scan.arg(a, b));
        }
    }
    let base = if (0..10).any(|n| src.has_word(0, src.len(), &format!("arg{n}"))) { "toshow_arg" } else { "arg" };
    translate(&pieces, &args, &named, newline, ctx, gates, &|n| scan.name_pin(n, name), base)
}

/// A chain as the text of its site: on a sink (`head` the sink), in a fresh string (`head`
/// the allocator), or as a lazy value.
pub fn render(c: &Chain, ctx: Ctx, head: &str, names: &Names<'_>) -> String {
    let calls = c.calls.replace(HEX, &names.get("Hex")).replace(FIXED, &names.get("Fixed"));
    let lets: String = c.prelude.iter().map(|(n, e)| format!("let {n} = &{e}; ")).collect();
    match ctx {
        Ctx::Sink if calls.is_empty() => "{}".to_owned(),
        Ctx::Sink if lets.is_empty() => format!("{head}{calls}"),
        Ctx::Sink => format!("{{ {lets}{head}{calls}; }}"),
        Ctx::Fresh => {
            let call = format!("{}({head}, |out| out{calls})", names.get("text_in"));
            if lets.is_empty() { call } else { format!("{{ {lets}{call} }}") }
        }
        Ctx::Lazy => format!("{}(|out| _ = out{calls})", names.get("show_with")),
    }
}

/// Whether a `write!` destination's written type is a blaze `Put` by its text.
fn sink_is_put(scan: &Scan<'_>, ty: &str, fn_header: &str) -> Result<(), Wall> {
    let t = ty.trim().trim_start_matches('&').trim_start();
    let t = t.strip_prefix("mut ").unwrap_or(t).trim_start();
    let t = t.strip_prefix("impl ").or_else(|| t.strip_prefix("dyn ")).unwrap_or(t).trim_start();
    let head = t.split('<').next().unwrap_or(t).trim();
    let last = head.rsplit("::").next().unwrap_or(head);
    if last == "FixedString" {
        return Err(Wall::FallibleSink);
    }
    if last == "Put" || t.starts_with("Put ") || t.starts_with("Put+") {
        return Ok(());
    }
    // blaze-own's `String<A>` has an allocator parameter; std's has none.
    if last == "String" && (t.contains('<') || head.starts_with("blaze_own::") || head.starts_with("bstd::") || scan.own_names.contains("String")) {
        return Ok(());
    }
    // A type parameter bounded by `Put` in the function's header.
    if last.chars().all(|c| c.is_alphanumeric() || c == '_') && [format!("{last}: Put"), format!("{last}: ?Sized + Put"), format!("{last}: blaze_text::Put")].iter().any(|b| fn_header.contains(b.as_str())) {
        return Ok(());
    }
    Err(Wall::SinkUnknown)
}

/// The macros `format` mode reads.
const NAMES: &[&str] = &["format", "format_args", "write", "writeln"];

/// `format` mode's plan for one file.
pub fn plan_format(fx: &FileCx<'_, '_>, alloc: &str, plan: &mut Plan) {
    let scan = fx.scan;
    let src = &scan.src;
    let names = fx.names();
    let gates = fx.gates();
    for i in 0..src.len() {
        if !(src.kind(i) == Some(TokenKind::Ident) && NAMES.contains(&src.s(i)) && src.is(i + 1, TokenKind::Bang) && src.kind(i + 2).is_some_and(opens) && src.pair[i + 2] != NONE) {
            continue;
        }
        if i >= 1 && (src.is(i - 1, TokenKind::Dot) || src.word(i - 1, "macro_rules")) {
            continue;
        }
        // `std::format!`: the site starts at the path's root.
        let mut start = i;
        while start >= 3 && src.path_sep(start - 2) && matches!(src.s(start - 3), "std" | "core" | "alloc" | "fmt") {
            start -= 3;
        }
        let open = i + 2;
        let close = src.pair[open];
        if scan.in_test(i) && !fx.tests {
            continue;
        }
        let name = src.s(i);
        let line = src.line_of(src.toks[start].start);
        let write = name == "write" || name == "writeln";
        // A `write!` on a formatter is `display`'s; on anything else this mode's.
        let parts = src.split_commas(open + 1, close);
        let sink = parts.first().copied();
        let sink_ty = sink.and_then(|(a, b)| sink_type(scan, a, b, i));
        if write && sink_ty.is_some_and(|t| t.contains("Formatter")) {
            continue;
        }
        if write && sink.is_some_and(|(a, b)| b == a + 1 && scan.func_of(i).is_some_and(|f| f.name == "fmt")) && sink_ty.is_none() {
            continue;
        }
        let r = (|| -> Result<Edit2, Wall> {
            if scan.in_tree(i, Some(open)) {
                return Err(Wall::InMacro);
            }
            let f = scan.func_of(i).ok_or(Wall::OutsideFn)?;
            fx.import_reaches(i)?;
            match name {
                "format" => {
                    let bound = if let Some(field) = alloc.strip_prefix("self.") {
                        f.has_self && !field.is_empty()
                    } else {
                        scan.bound(alloc, i) || (f.body.0..i).any(|j| src.word(j, alloc) && j >= 1 && (src.is(j - 1, TokenKind::Or) || src.is(j - 1, TokenKind::Comma)) && (f.body.0..j).rev().take(8).any(|k| src.is(k, TokenKind::Or)))
                    };
                    if !bound {
                        return Err(Wall::NeedsAlloc);
                    }
                    let c = chain_of(scan, i, open, 0, false, Ctx::Fresh, gates)?;
                    Ok(Edit2 { kind: "macro_invocation", from: start, to: close, text: render(&c, Ctx::Fresh, alloc, &names), needs: c.needs, head: "text_in" })
                }
                "format_args" => {
                    let c = chain_of(scan, i, open, 0, false, Ctx::Lazy, gates)?;
                    Ok(Edit2 { kind: "macro_invocation", from: start, to: close, text: render(&c, Ctx::Lazy, "", &names), needs: c.needs, head: "show_with" })
                }
                _ => {
                    let (sa, sb) = sink.ok_or(Wall::NotLiteral)?;
                    let ty = sink_ty.ok_or(Wall::SinkUnknown)?;
                    let header = src.span(f.at, f.body.0);
                    sink_is_put(scan, ty, header)?;
                    let mut sa = sa;
                    while src.is(sa, TokenKind::And) || src.is(sa, TokenKind::Star) || src.word(sa, "mut") {
                        sa += 1;
                    }
                    let head = src.span(sa, sb).to_owned();
                    let c = chain_of(scan, i, open, 1, name == "writeln", Ctx::Sink, gates)?;
                    let text = render(&c, Ctx::Sink, &head, &names);
                    // The result: `?`, `.unwrap()`, `.expect(..)`, `let _ = ..;` or a statement.
                    let stmt = |t: usize| src.is(t, TokenKind::Semi) || src.is(t, TokenKind::OpenBrace) || src.is(t, TokenKind::CloseBrace);
                    let before = start.checked_sub(1).ok_or(Wall::ResultUsed)?;
                    if src.is(close + 1, TokenKind::Question) && stmt(before) && src.is(close + 2, TokenKind::Semi) {
                        return Ok(Edit2 { kind: "try_expression", from: start, to: close + 1, text, needs: c.needs, head: "" });
                    }
                    if src.is(close + 1, TokenKind::Dot) && matches!(src.s(close + 2), "unwrap" | "expect") && src.is(close + 3, TokenKind::OpenParen) && stmt(before) {
                        let end = src.pair[close + 3];
                        if end != NONE && src.is(end + 1, TokenKind::Semi) {
                            return Ok(Edit2 { kind: "call_expression", from: start, to: end, text, needs: c.needs, head: "" });
                        }
                    }
                    if src.is(close + 1, TokenKind::Semi) && before >= 3 && src.word(before - 2, "let") && src.word(before - 1, "_") && src.is(before, TokenKind::Eq) && stmt(before - 3) {
                        return Ok(Edit2 { kind: "let_declaration", from: before - 2, to: close + 1, text: format!("{text};"), needs: c.needs, head: "" });
                    }
                    if src.is(close + 1, TokenKind::Semi) && stmt(before) {
                        return Ok(Edit2 { kind: "macro_invocation", from: start, to: close, text, needs: c.needs, head: "" });
                    }
                    Err(Wall::ResultUsed)
                }
            }
        })();
        match r.and_then(|e| edit_for(scan, e.kind, e.from, e.to, &e.text).map(|edit| (edit, e))) {
            Ok((edit, e)) => {
                plan.edits.push((line, edit));
                plan.done += 1;
                plan.names.insert("Writes");
                for n in [e.head].into_iter().filter(|h| !h.is_empty()).chain(e.needs.iter().map(|n| match n {
                    Need::Hex => "Hex",
                    Need::Fixed => "Fixed",
                })) {
                    if names.short(n) {
                        plan.names.insert(n);
                    }
                }
            }
            Err(w) => plan.walls.push((line, w)),
        }
    }
}

/// One planned site before it is an [`crate::grep::Edit`].
struct Edit2 {
    kind: &'static str,
    from: usize,
    to: usize,
    text: String,
    needs: std::collections::BTreeSet<Need>,
    head: &'static str,
}

/// A `write!` destination's written type: a variable's, or `self.field`'s; `&mut`/`*` before
/// it dropped.
fn sink_type<'t>(scan: &'t Scan<'_>, a: usize, b: usize, at: usize) -> Option<&'t str> {
    let src = &scan.src;
    let mut a = a;
    while a < b && (src.is(a, TokenKind::And) || src.is(a, TokenKind::Star) || src.word(a, "mut")) {
        a += 1;
    }
    if b == a + 1 && src.kind(a) == Some(TokenKind::Ident) {
        return scan.decl_type(src.s(a), at);
    }
    if b == a + 3 && src.word(a, "self") && src.is(a + 1, TokenKind::Dot) {
        return scan.field_type(src.s(a + 2), at);
    }
    None
}
