//! Boxed async methods for traits and trait implementations.

use core::fmt::Write as _;

use blaze_expand::{Delim, Raw, TokenKind, TokenStream};

use crate::comptime_patch::{
    Declined, find_top_level, is_any_ident, is_ident, is_punct, parse_attrs, parse_visibility,
    render_tokens,
};

use super::tracing_attrs::passive_function_attr;

#[derive(Clone, Copy, PartialEq, Eq)]
enum ItemKind {
    Trait,
    Impl,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Receiver {
    None,
    Value,
    Shared,
    Mutable,
}

impl Receiver {
    fn by_reference(self) -> bool {
        matches!(self, Self::Shared | Self::Mutable)
    }
}

struct Arguments {
    receiver: Receiver,
    signature: String,
    captures: String,
}

fn arguments(stream: &TokenStream<'_>, mut at: usize, end: usize) -> Result<Arguments, Declined> {
    let start = at;
    let mut receiver = Receiver::None;
    let mut signature = String::new();
    let mut captures = String::new();
    while at < end {
        let next = find_top_level(stream, at, end, &[',']);
        if is_punct(stream, at, '#') {
            let mut parameter = at;
            let attrs = parse_attrs(stream, &mut parameter, next).ok_or(Declined::Attribute)?;
            return Err(if attrs.iter().any(|attr| matches!(attr.path.as_str(), "cfg" | "cfg_attr")) {
                Declined::CfgOnMembers
            } else {
                Declined::Attribute
            });
        }
        let reference = is_punct(stream, at, '&');
        let mut name = at + usize::from(reference);
        if is_punct(stream, name, '\'') {
            return Err(Declined::Generics);
        }
        let mutable = is_ident(stream, name, "mut");
        name += usize::from(mutable);
        if at != start {
            signature.push_str(", ");
        }
        if is_ident(stream, name, "self") {
            if at != start || name + 1 != next {
                return Err(Declined::Shape);
            }
            receiver = match (reference, mutable) {
                (true, false) => Receiver::Shared,
                (true, true) => Receiver::Mutable,
                (false, _) => Receiver::Value,
            };
            let (parameter, mutable) = match receiver {
                Receiver::Shared => ("&'life0 self", false),
                Receiver::Mutable => ("&'life0 mut self", true),
                Receiver::Value | Receiver::None => ("self", mutable),
            };
            signature.push_str(parameter);
            let modifier = if mutable { "mut " } else { "" };
            let _ = write!(captures, "let {modifier}__blaze_async_trait_self = self;");
        } else {
            if reference || !is_any_ident(stream, name) || !is_punct(stream, name + 1, ':') {
                return Err(Declined::Shape);
            }
            let ty = name + 2;
            if ty >= next {
                return Err(Declined::Shape);
            }
            if (ty..next).any(|at| is_punct(stream, at, '\'') || is_ident(stream, at, "impl")) {
                return Err(Declined::Generics);
            }
            if (ty..next).any(|at| is_punct(stream, at, '&') || is_ident(stream, at, "Self")) {
                return Err(Declined::Shape);
            }
            let binding = render_tokens(stream, name, name + 1);
            // Move every parameter into the future, including parameters unused by the body.
            if binding == "_" {
                let generated = format!("__blaze_async_trait_arg_{at}");
                let _ = write!(signature, "{generated}: {}", render_tokens(stream, ty, next));
                let _ = write!(captures, "let {generated} = {generated};");
            } else {
                let modifiers = if mutable { "mut " } else { "" };
                let _ = write!(signature, "{binding}: {}", render_tokens(stream, ty, next));
                let _ = write!(captures, "let {modifiers}{binding} = {binding};");
            }
        }
        at = next + 1;
    }
    Ok(Arguments { receiver, signature, captures })
}

// Receiver bindings move into the future's body so their destruction follows the body-local
// argument bindings. Only rewrite expression-position self in bodies with no competing scope.
fn receiver_body(stream: &TokenStream<'_>, start: usize, end: usize) -> Result<String, Declined> {
    let mut out = String::new();
    let mut emit_from = start;
    for at in start..end {
        if ["fn", "impl", "trait", "mod", "use", "macro_rules"].iter().any(|name| is_ident(stream, at, name)) {
            return Err(Declined::Shape);
        }
        if is_punct(stream, at, '!')
            && matches!(stream.tokens().get(at + 1).map(|token| token.kind), Some(TokenKind::Open(_)))
        {
            let close = stream.close_of(at + 1).ok_or(Declined::Shape)?;
            if (at + 2..close).any(|at| is_ident(stream, at, "self")) {
                return Err(Declined::HygieneSensitive);
            }
        }
        if is_ident(stream, at, "self") && !is_punct(stream, at + 1, ':') {
            out.push_str(&render_tokens(stream, emit_from, at));
            out.push_str(" __blaze_async_trait_self ");
            emit_from = at + 1;
        }
    }
    out.push_str(&render_tokens(stream, emit_from, end));
    Ok(out)
}

// Skip groups in signatures and initializer expressions. Only method and brace-delimited macro
// items end at a bare brace; associated types and constants end at a semicolon.
fn member_end(stream: &TokenStream<'_>, mut at: usize, end: usize, method: bool) -> Result<usize, Declined> {
    while at < end {
        if is_punct(stream, at, ';') {
            return Ok(at);
        }
        if let TokenKind::Open(delim) = stream.tokens()[at].kind {
            let close = stream.close_of(at).ok_or(Declined::Shape)?;
            let macro_body = at.checked_sub(1).is_some_and(|before| is_punct(stream, before, '!'));
            if delim == Delim::Brace && (method || macro_body) {
                return Ok(at);
            }
            at = close + 1;
        } else {
            at += 1;
        }
    }
    Err(Declined::Shape)
}

fn emit_async_method(
    stream: &TokenStream<'_>, out: &mut String, start: usize, async_at: usize, end: usize,
    kind: ItemKind, send: bool,
) -> Result<usize, Declined> {
    let name = async_at + 2;
    if !is_ident(stream, async_at + 1, "fn") || !is_any_ident(stream, name) {
        return Err(Declined::Shape);
    }
    let params = name + 1;
    if is_punct(stream, params, '<') {
        return Err(Declined::Generics);
    }
    if !matches!(stream.tokens().get(params).map(|token| token.kind), Some(TokenKind::Open(Delim::Paren))) {
        return Err(Declined::Shape);
    }
    let close = stream.close_of(params).ok_or(Declined::Shape)?;
    let args = arguments(stream, params + 1, close)?;
    let terminator = member_end(stream, close + 1, end, true)?;
    let has_body = !is_punct(stream, terminator, ';');
    if has_body != (kind == ItemKind::Impl) {
        return Err(Declined::Shape);
    }
    let output = close + 1;
    if (output..terminator).any(|at| {
        is_punct(stream, at, '\'') || is_ident(stream, at, "impl") || is_ident(stream, at, "where")
    }) {
        return Err(Declined::Generics);
    }
    let result = if output == terminator {
        "()".to_owned()
    } else if is_punct(stream, output, '-') && is_punct(stream, output + 1, '>') && output + 2 < terminator {
        if is_punct(stream, output + 2, '!') {
            return Err(Declined::Shape);
        }
        render_tokens(stream, output + 2, terminator)
    } else {
        return Err(Declined::Shape);
    };
    let self_bound = args.receiver != Receiver::None
        || (output..terminator).any(|at| is_ident(stream, at, "Self"));
    let receiver_lifetime = args.receiver.by_reference();
    let lifetimes = if receiver_lifetime { "'life0, 'async_trait" } else { "'async_trait" };
    let send_bound = if send { " + ::core::marker::Send" } else { "" };
    let method = render_tokens(stream, name, name + 1);
    let _ = write!(
        out,
        "{} fn {method}<{lifetimes}>({}) -> ::core::pin::Pin<Box<dyn ::core::future::Future<Output = {result}>{send_bound} + 'async_trait>>",
        render_tokens(stream, start, async_at), args.signature,
    );
    if receiver_lifetime {
        out.push_str(" where 'life0: 'async_trait");
    }
    if self_bound {
        out.push_str(if receiver_lifetime { ", Self: " } else { " where Self: " });
        out.push_str("'async_trait");
    }
    if !has_body {
        out.push_str(";\n");
        return Ok(terminator + 1);
    }
    let close = stream.close_of(terminator).ok_or(Declined::Shape)?;
    if is_punct(stream, terminator + 1, '#') && is_punct(stream, terminator + 2, '!') {
        return Err(Declined::Attribute);
    }
    if args.receiver == Receiver::None && (terminator + 1..close).any(|at| is_ident(stream, at, "Self")) {
        // Versions that also infer the self bound from the impl body can change this signature.
        return Err(Declined::Generics);
    }
    let body = if args.receiver == Receiver::None {
        render_tokens(stream, terminator, close + 1)
    } else {
        receiver_body(stream, terminator, close + 1)?
    };
    // The pinned macro resolves Box through the caller's prelude or an explicit import. The
    // Send bound on the concrete future checks its receiver's Sync requirement when applicable.
    if output == terminator {
        let _ = write!(out, " {{ Box::pin(async move {{ {} let _: () = {body}; }}) }}\n", args.captures);
    } else {
        let _ = write!(
            out,
            " {{ Box::pin(async move {{ if let ::core::option::Option::Some(__blaze_async_trait_ret) = ::core::option::Option::None::<{result}> {{ return __blaze_async_trait_ret; }} {} {body} }}) }}\n",
            args.captures,
        );
    }
    Ok(close + 1)
}

fn trait_impl(stream: &TokenStream<'_>, mut at: usize, end: usize) -> bool {
    while at < end {
        if is_ident(stream, at, "where") {
            return false;
        }
        if is_ident(stream, at, "for") && !is_punct(stream, at + 1, '<') {
            return true;
        }
        if is_punct(stream, at, '<') {
            at = find_top_level(stream, at + 1, end, &['>']);
        } else if matches!(stream.tokens()[at].kind, TokenKind::Open(_)) {
            let Some(close) = stream.close_of(at) else { return false };
            at = close;
        }
        at += 1;
    }
    false
}

pub(crate) fn plan_async_trait(
    stream: &TokenStream<'_>, args: Option<&TokenStream<'_>>,
) -> Result<String, Declined> {
    let send = match args {
        None => true,
        Some(args) if args.is_empty() => true,
        Some(args) if args.len() == 2
            && is_punct(args, 0, '?')
            && is_ident(args, 1, "Send")
            && matches!(args.tokens()[1].kind, TokenKind::Ident { raw: Raw::No, .. }) => false,
        Some(_) => return Err(Declined::Attribute),
    };
    let end = stream.len();
    let mut at = 0;
    let attrs = parse_attrs(stream, &mut at, end).ok_or(Declined::Attribute)?;
    if attrs.iter().any(|attr| !passive_function_attr(&attr.path)) {
        return Err(Declined::Attribute);
    }
    parse_visibility(stream, &mut at, end);
    let body = (at + 1..end).find(|&at| {
        matches!(stream.tokens()[at].kind, TokenKind::Open(Delim::Brace))
            && stream.close_of(at) == Some(end - 1)
    }).ok_or(Declined::Shape)?;
    let kind = if is_ident(stream, at, "trait") {
        ItemKind::Trait
    } else if is_ident(stream, at, "impl") && trait_impl(stream, at + 1, body) {
        ItemKind::Impl
    } else {
        return Err(Declined::Shape);
    };
    if (0..end).filter(|at| is_any_ident(stream, *at)).any(|at| {
        let name = stream.text_at(at);
        (at > 0 && is_punct(stream, at - 1, '\'') && matches!(name, "async_trait" | "life0"))
            || matches!(name, "__self" | "__ret") || name.starts_with("__blaze_async_trait_")
    }) {
        return Err(Declined::HygieneSensitive);
    }
    let mut out = render_tokens(stream, 0, body + 1);
    at = body + 1;
    let end = end - 1;
    while at < end {
        let start = at;
        let attrs = parse_attrs(stream, &mut at, end).ok_or(Declined::Attribute)?;
        let prefix = at;
        parse_visibility(stream, &mut at, end);
        if attrs.iter().any(|attr| matches!(attr.path.as_str(), "cfg" | "cfg_attr")) {
            return Err(Declined::CfgOnMembers);
        }
        if attrs.iter().any(|attr| !passive_function_attr(&attr.path)) {
            return Err(Declined::Attribute);
        }
        let mut sig = at;
        while ["default", "const", "async", "unsafe", "extern"].iter().any(|word| is_ident(stream, sig, word)) {
            sig += 1;
            if matches!(stream.tokens().get(sig).map(|token| token.kind), Some(TokenKind::Literal { .. })) {
                sig += 1;
            }
        }
        let method = is_ident(stream, sig, "fn");
        let is_async = method && (at..sig).any(|at| is_ident(stream, at, "async"));
        if is_async {
            if !is_ident(stream, at, "async") {
                return Err(Declined::Shape);
            }
            at = emit_async_method(stream, &mut out, start, at, end, kind, send)?;
        } else {
            let terminator = member_end(stream, prefix, end, method)?;
            if is_ident(stream, prefix, "type") && (prefix + 1..terminator).any(|at| is_ident(stream, at, "impl")) {
                return Err(Declined::Generics);
            }
            at = if is_punct(stream, terminator, ';') {
                terminator + 1
            } else {
                stream.close_of(terminator).ok_or(Declined::Shape)? + 1
            };
            out.push_str(&render_tokens(stream, start, at));
        }
    }
    out.push('}');
    Ok(out)
}
