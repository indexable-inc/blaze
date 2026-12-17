//! Plans the synchronous runtime wrappers for Tokio's input-free async functions.

use core::fmt::Write as _;
use core::num::NonZeroU32;

use blaze_expand::{Delim, LitKind, Raw, TokenKind, TokenStream, decode_str_literal};

use crate::comptime_patch::{
    Declined, is_any_ident, is_ident, is_pair, is_punct, parse_attrs, parse_visibility, render_tokens,
};

use super::tracing_attrs::passive_function_attr;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Flavor {
    CurrentThread,
    MultiThread,
}

struct Runtime {
    flavor: Flavor,
    worker_threads: Option<NonZeroU32>,
    start_paused: Option<bool>,
}

pub(crate) struct TokioPlan {
    attrs: String,
    signature: String,
    body: String,
    output: String,
    assert_output: bool,
    is_test: bool,
    runtime: Runtime,
}

fn worker_count(text: &str) -> Option<NonZeroU32> {
    let (radix, digits) = if let Some(digits) = text.strip_prefix("0x") {
        (16, digits)
    } else if let Some(digits) = text.strip_prefix("0o") {
        (8, digits)
    } else if let Some(digits) = text.strip_prefix("0b") {
        (2, digits)
    } else {
        (10, text)
    };
    let count = u32::from_str_radix(&digits.replace('_', ""), radix).ok()?;
    NonZeroU32::new(count)
}

// The attribute stream excludes its enclosing parentheses. Every setting is exactly
// three tokens, with one optional final comma and no repeated keys.
fn runtime(args: Option<&TokenStream<'_>>, is_test: bool, multithread: bool) -> Result<Runtime, Declined> {
    let mut flavor = None;
    let mut worker_threads = None;
    let mut start_paused = None;
    let mut at = 0;
    while let Some(args) = args.filter(|args| at < args.len()) {
        let tokens = args.tokens();
        if !matches!(tokens.get(at).map(|token| token.kind), Some(TokenKind::Ident { raw: Raw::No, .. }))
            || !is_punct(args, at + 1, '=')
        {
            return Err(Declined::Attribute);
        }
        let value = tokens.get(at + 2).ok_or(Declined::Attribute)?;
        match args.text_at(at) {
            "flavor" if flavor.is_none() => {
                if !matches!(value.kind, TokenKind::Literal {
                    kind: LitKind::Str | LitKind::StrRaw(_), suffix_len: 0, ..
                }) {
                    return Err(Declined::Attribute);
                }
                let mut name = String::new();
                if !decode_str_literal(&render_tokens(args, at + 2, at + 3), |ch| name.push(ch)) {
                    return Err(Declined::Attribute);
                }
                flavor = match name.as_str() {
                    "current_thread" => Some(Flavor::CurrentThread),
                    "multi_thread" => Some(Flavor::MultiThread),
                    _ => return Err(Declined::Attribute),
                };
            }
            "worker_threads" if worker_threads.is_none() => {
                if !matches!(value.kind, TokenKind::Literal { kind: LitKind::Integer, suffix_len: 0, .. }) {
                    return Err(Declined::Attribute);
                }
                worker_threads = Some(worker_count(args.text_at(at + 2)).ok_or(Declined::Attribute)?);
            }
            "start_paused" if start_paused.is_none() => {
                if !matches!(value.kind, TokenKind::Ident { raw: Raw::No, .. }) {
                    return Err(Declined::Attribute);
                }
                start_paused = match args.text_at(at + 2) {
                    "true" => Some(true),
                    "false" => Some(false),
                    _ => return Err(Declined::Attribute),
                };
            }
            _ => return Err(Declined::Attribute),
        }
        at += 3;
        if at < tokens.len() {
            if !is_punct(args, at, ',') {
                return Err(Declined::Attribute);
            }
            at += 1;
        }
    }

    let flavor = flavor.unwrap_or(if is_test { Flavor::CurrentThread } else { Flavor::MultiThread });
    match flavor {
        Flavor::CurrentThread if worker_threads.is_some() => return Err(Declined::Attribute),
        Flavor::MultiThread if !multithread || start_paused.is_some() => return Err(Declined::Attribute),
        Flavor::CurrentThread | Flavor::MultiThread => {}
    }
    Ok(Runtime { flavor, worker_threads, start_paused })
}

pub(crate) fn plan_tokio(
    stream: &TokenStream<'_>,
    macro_name: &str,
    args: Option<&TokenStream<'_>>,
) -> Result<TokioPlan, Declined> {
    let (is_test, multithread) = match macro_name {
        "main" => (false, true),
        "test" => (true, true),
        "main_rt" => (false, false),
        "test_rt" => (true, false),
        _ => return Err(Declined::NotPatched),
    };
    let runtime = runtime(args, is_test, multithread)?;
    super::check_attribute_spans(stream)?;
    let tokens = stream.tokens();
    let end = tokens.len();
    let mut at = 0;
    let attrs = parse_attrs(stream, &mut at, end).ok_or(Declined::Attribute)?;
    if attrs.iter().any(|attr| {
        let path = attr.path.trim_start_matches("::");
        let prelude = path.strip_prefix("core::prelude::").or_else(|| path.strip_prefix("std::prelude::"));
        let builtin_test = attr.args.is_none()
            && (attr.path == "test"
                || prelude.and_then(|path| path.split_once("::")).map_or(false, |(_, name)| name == "test"));
        if builtin_test { is_test } else { !passive_function_attr(&attr.path) }
    }) {
        return Err(Declined::Attribute);
    }
    let attrs = render_tokens(stream, 0, at);
    let visibility = parse_visibility(stream, &mut at, end);
    if !is_ident(stream, at, "async") || !is_ident(stream, at + 1, "fn") || !is_any_ident(stream, at + 2) {
        return Err(Declined::Shape);
    }
    let sig = at + 1;
    at += 3;
    if is_punct(stream, at, '<') {
        return Err(Declined::Generics);
    }
    if !matches!(tokens.get(at).map(|token| token.kind), Some(TokenKind::Open(Delim::Paren)))
        || stream.close_of(at) != Some(at + 1)
    {
        return Err(Declined::Shape);
    }
    at += 2;
    let output_start = if is_pair(stream, at, '-', '>') {
        at += 2;
        Some(at)
    } else {
        None
    };
    let body = loop {
        match tokens.get(at).map(|token| token.kind) {
            Some(TokenKind::Open(Delim::Brace)) if stream.close_of(at) == Some(end - 1) => break at,
            Some(_) if output_start.is_none() => return Err(Declined::Shape),
            Some(TokenKind::Open(_)) => at = stream.close_of(at).ok_or(Declined::Shape)? + 1,
            Some(_) if is_ident(stream, at, "where") => return Err(Declined::Generics),
            Some(_) => at += 1,
            None => return Err(Declined::Shape),
        }
    };
    if is_punct(stream, body + 1, '#') && is_punct(stream, body + 2, '!') {
        return Err(Declined::Attribute);
    }
    let (output, assert_output) = match output_start {
        None => ("()".to_owned(), true),
        Some(start) if start == body => return Err(Declined::Shape),
        Some(start) => {
            let concrete = !is_punct(stream, start, '!')
                && !(start..body).any(|i| is_ident(stream, i, "impl"));
            if is_test && !concrete {
                return Err(Declined::Shape);
            }
            (render_tokens(stream, start, body), concrete)
        }
    };

    let signature = format!("{visibility} {}", render_tokens(stream, sig, body));
    let body = render_tokens(stream, body, end);
    Ok(TokioPlan { attrs, signature, body, output, assert_output, is_test, runtime })
}

pub(crate) fn emit_tokio(plan: &TokioPlan) -> String {
    let mut out = plan.attrs.clone();
    if plan.is_test {
        out.push_str("\n#[::core::prelude::v1::test]");
    }
    let _ = write!(out, "\n{} {{ let body = async {};", plan.signature, plan.body);
    if plan.is_test {
        let _ = write!(
            out,
            "tokio::pin!(body); let body: ::core::pin::Pin<&mut dyn ::core::future::Future<Output = {}>> = body;",
            plan.output,
        );
    } else if plan.assert_output {
        let _ = write!(out, "if false {{ let _: &dyn ::core::future::Future<Output = {}> = &body; }}", plan.output);
    }
    let builder = match plan.runtime.flavor {
        Flavor::CurrentThread => "new_current_thread",
        Flavor::MultiThread => "new_multi_thread",
    };
    let _ = write!(out, "{{ use tokio::runtime::Builder; return Builder::{builder}()");
    if let Some(count) = plan.runtime.worker_threads {
        let _ = write!(out, ".worker_threads({count})");
    }
    if let Some(paused) = plan.runtime.start_paused {
        let _ = write!(out, ".start_paused({paused})");
    }
    // Preserve Tokio’s caller-side startup failure for arbitrary function return types.
    out.push_str(".enable_all().build().expect(\"Failed building the Runtime\").block_on(body); } }");
    out
}
