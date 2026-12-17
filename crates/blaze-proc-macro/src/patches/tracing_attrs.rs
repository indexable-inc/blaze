//! The tracing attribute's span and result events for ordinary functions.

use core::fmt::Write as _;

use blaze_expand::{Delim, GuardedVec, Raw, SyntaxExtents, TokenKind, TokenStream, decode_str_literal};

use crate::comptime_patch::{
    Declined, find_top_level, is_any_ident, is_ident, is_pair, is_punct, parse_attrs, parse_visibility,
    quote_str, render_tokens,
};

struct Tracing {
    patch: u32,
    path: &'static str,
}

impl Tracing {
    fn for_version(version: Option<&str>) -> Self {
        let patch = version.and_then(|version| version.rsplit_once('.'))
            .and_then(|(_, patch)| patch.parse().ok()).unwrap_or(31);
        Self { patch, path: if patch >= 29 { "::tracing" } else { "tracing" } }
    }

    fn level_enabled(&self, level: &str) -> String {
        let path = self.path;
        if self.patch >= 27 {
            format!("{path}::level_enabled!({level}) || {path}::if_log_enabled!({level}, {{true}} else {{false}})")
        } else {
            format!("{path}::level_enabled!({level})")
        }
    }
}

#[derive(Default)]
struct Instrument<'a> {
    skip: Option<GuardedVec<'a, String>>,
    skip_all: bool,
    level: Option<String>,
    name: Option<String>,
    target: Option<String>,
    err: Option<char>,
    ret: Option<char>,
    fields: Option<GuardedVec<'a, Field>>,
}

struct Field {
    name: String,
    value: String,
}

fn paren(stream: &TokenStream<'_>, at: usize, end: usize) -> Result<usize, Declined> {
    if matches!(stream.tokens().get(at).map(|token| token.kind), Some(TokenKind::Open(Delim::Paren))) {
        return stream.close_of(at).filter(|close| *close < end).ok_or(Declined::Attribute);
    }
    Err(Declined::Attribute)
}

fn comma(stream: &TokenStream<'_>, at: &mut usize, end: usize) -> Result<(), Declined> {
    if *at < end {
        if !is_punct(stream, *at, ',') {
            return Err(Declined::Attribute);
        }
        *at += 1;
    }
    Ok(())
}

fn string_literal(stream: &TokenStream<'_>, at: usize) -> Result<String, Declined> {
    let text = render_tokens(stream, at, at + 1);
    decode_str_literal(&text, |_| {}).then_some(text).ok_or(Declined::Attribute)
}

fn level(stream: &TokenStream<'_>, start: usize, end: usize, path: &str) -> Result<String, Declined> {
    let text = render_tokens(stream, start, end);
    let mut name = String::new();
    let literal = decode_str_literal(&text, |ch| name.push(ch));
    if literal {
        name.make_ascii_uppercase();
    } else {
        name = text.strip_prefix("tracing::Level::")
            .or_else(|| text.strip_prefix("::tracing::Level::"))
            .or_else(|| text.strip_prefix("Level::"))
            .ok_or(Declined::Attribute)?.to_owned()
    }
    match name.as_str() {
        "TRACE" | "DEBUG" | "INFO" | "WARN" | "ERROR" if literal => Ok(format!("{path}::Level::{name}")),
        "TRACE" | "DEBUG" | "INFO" | "WARN" | "ERROR" => Ok(text),
        _ => Err(Declined::Attribute),
    }
}

fn format_mode(stream: &TokenStream<'_>, at: &mut usize, end: usize, default: char) -> Result<char, Declined> {
    if *at == end || is_punct(stream, *at, ',') {
        return Ok(default);
    }
    let close = paren(stream, *at, end)?;
    if close != *at + 2
        || !matches!(stream.tokens().get(*at + 1).map(|token| token.kind), Some(TokenKind::Ident { raw: Raw::No, .. }))
    {
        return Err(Declined::Attribute);
    }
    let mode = match stream.text_at(*at + 1) {
        "Debug" => '?',
        "Display" => '%',
        _ => return Err(Declined::Attribute),
    };
    *at = close + 1;
    Ok(mode)
}

fn field_mode(stream: &TokenStream<'_>, at: &mut usize) -> Option<char> {
    let mode = if is_punct(stream, *at, '?') {
        '?'
    } else if is_punct(stream, *at, '%') {
        '%'
    } else {
        return None;
    };
    *at += 1;
    Some(mode)
}

fn parse_fields<'a>(
    stream: &TokenStream<'a>, mut at: usize, end: usize, path: &str,
) -> Result<GuardedVec<'a, Field>, Declined> {
    let alloc = stream.allocator();
    let syntax = SyntaxExtents::new(stream, alloc);
    let mut fields = with alloc = alloc { GuardedVec::<Field>::empty() };
    while at < end {
        let shorthand = field_mode(stream, &mut at);
        let start = at;
        if !is_any_ident(stream, at) {
            return Err(Declined::Attribute);
        }
        at += 1;
        while is_punct(stream, at, '.') && is_any_ident(stream, at + 1) {
            at += 2;
        }
        let name = render_tokens(stream, start, at);
        if fields.iter().any(|field| field.name == name) {
            return Err(Declined::Attribute);
        }
        let value = if is_punct(stream, at, '=') {
            if shorthand.is_some() {
                return Err(Declined::Attribute);
            }
            at += 1;
            let mode = field_mode(stream, &mut at);
            let value_end = syntax.expression_end(at, alloc).map_err(Declined::Expression)?;
            if at >= value_end || value_end > end {
                return Err(Declined::Attribute);
            }
            let value = render_tokens(stream, at, value_end);
            at = value_end;
            match mode {
                Some(mode) => format!("{mode}{value}"),
                None => value,
            }
        } else if let Some(mode) = shorthand {
            if name.contains('.') {
                return Err(Declined::Attribute);
            }
            format!("{mode}{name}")
        } else {
            format!("{path}::field::Empty")
        };
        fields.push(Field { name, value });
        comma(stream, &mut at, end)?;
    }
    Ok(fields)
}

fn parse_args<'a>(args: Option<&TokenStream<'a>>, path: &str) -> Result<Instrument<'a>, Declined> {
    let mut options = Instrument::default();
    let Some(stream) = args else { return Ok(options) };
    let end = stream.len();
    let mut at = 0;
    while at < end {
        if !matches!(stream.tokens().get(at).map(|token| token.kind), Some(TokenKind::Ident { raw: Raw::No, .. })) {
            return Err(Declined::Attribute);
        }
        let key = stream.text_at(at);
        at += 1;
        match key {
            "skip" if options.skip.is_none() && !options.skip_all => {
                let close = paren(stream, at, end)?;
                let mut skip = with alloc = stream.allocator() { GuardedVec::empty() };
                at += 1;
                while at < close {
                    if !is_any_ident(stream, at) {
                        return Err(Declined::Attribute);
                    }
                    let name = render_tokens(stream, at, at + 1);
                    if skip.contains(&name) {
                        return Err(Declined::Attribute);
                    }
                    skip.push(name);
                    at += 1;
                    comma(stream, &mut at, close)?;
                }
                options.skip = Some(skip);
                at = close + 1;
            }
            "skip_all" if options.skip.is_none() && !options.skip_all => options.skip_all = true,
            "fields" if options.fields.is_none() => {
                let close = paren(stream, at, end)?;
                options.fields = Some(parse_fields(stream, at + 1, close, path)?);
                at = close + 1;
            }
            "level" if options.level.is_none() && is_punct(stream, at, '=') => {
                let value_end = find_top_level(stream, at + 1, end, &[',']);
                options.level = Some(level(stream, at + 1, value_end, path)?);
                at = value_end;
            }
            "name" if options.name.is_none() && is_punct(stream, at, '=') => {
                options.name = Some(string_literal(stream, at + 1)?);
                at += 2;
            }
            "target" if options.target.is_none() && is_punct(stream, at, '=') => {
                options.target = Some(string_literal(stream, at + 1)?);
                at += 2;
            }
            "err" if options.err.is_none() => options.err = Some(format_mode(stream, &mut at, end, '%')?),
            "ret" if options.ret.is_none() => options.ret = Some(format_mode(stream, &mut at, end, '?')?),
            _ => return Err(Declined::Attribute),
        }
        comma(stream, &mut at, end)?;
    }
    Ok(options)
}

// The upstream attribute chooses Value by the final path segment of the type.
fn records_value(stream: &TokenStream<'_>, mut at: usize, end: usize, patch: u32) -> bool {
    while is_punct(stream, at, '&') {
        at += 1;
        if is_punct(stream, at, '\'') {
            at += 2;
        }
        if is_ident(stream, at, "mut") {
            at += 1;
        }
    }
    let mut name = "";
    if is_punct(stream, at, '<') {
        at = find_top_level(stream, at + 1, end, &['>']).saturating_add(1);
    }
    while at < end {
        if is_pair(stream, at, ':', ':') {
            at += 2;
        }
        if at >= end || !is_any_ident(stream, at) {
            return false;
        }
        name = if matches!(stream.tokens().get(at).map(|token| token.kind), Some(TokenKind::Ident { raw: Raw::No, .. })) {
            stream.text_at(at)
        } else {
            ""
        };
        at += 1;
        if is_punct(stream, at, '<') {
            at = find_top_level(stream, at + 1, end, &['>']).saturating_add(1);
        }
        if at == end {
            break;
        }
        if !is_pair(stream, at, ':', ':') {
            return false;
        }
    }
    matches!(
        name,
        "bool" | "str" | "u8" | "i8" | "u16" | "i16" | "u32" | "i32" | "u64" | "i64"
            | "f32" | "f64" | "usize" | "isize" | "String" | "NonZeroU8"
            | "NonZeroI8" | "NonZeroU16" | "NonZeroI16" | "NonZeroU32" | "NonZeroI32"
            | "NonZeroU64" | "NonZeroI64" | "NonZeroUsize"
            | "NonZeroIsize" | "Wrapping"
    ) || patch >= 28 && matches!(name, "u128" | "i128" | "NonZeroU128" | "NonZeroI128")
}

fn parameter_fields<'a>(
    stream: &TokenStream<'a>, mut at: usize, end: usize, skip_all: bool, patch: u32,
) -> Result<GuardedVec<'a, Field>, Declined> {
    let mut fields = with alloc = stream.allocator() { GuardedVec::empty() };
    while at < end {
        let next = find_top_level(stream, at, end, &[',']);
        let mut name = at;
        if is_punct(stream, name, '#') {
            let attrs = parse_attrs(stream, &mut name, next).ok_or(Declined::Attribute)?;
            return Err(if attrs.iter().any(|attr| matches!(attr.path.as_str(), "cfg" | "cfg_attr")) {
                Declined::CfgOnMembers
            } else {
                Declined::Attribute
            });
        }
        while name < next && (is_punct(stream, name, '&') || is_ident(stream, name, "mut") || is_ident(stream, name, "ref")) {
            name += 1;
            if is_punct(stream, name, '\'') {
                name += 2;
            }
        }
        if is_ident(stream, name, "self")
            && (name + 1 == next || is_punct(stream, name + 1, ':'))
        {
            fields.push(Field { name: "self".to_owned(), value: "?self".to_owned() });
        } else if is_any_ident(stream, name) && is_punct(stream, name + 1, ':') {
            if name + 2 >= next {
                return Err(Declined::Shape);
            }
            let binding = render_tokens(stream, name, name + 1);
            if binding != "_" {
                let value = if records_value(stream, name + 2, next, patch) {
                    binding.clone()
                } else {
                    format!("?{binding}")
                };
                fields.push(Field { name: binding, value });
            }
        } else if !skip_all {
            return Err(Declined::Shape);
        }
        at = next + 1;
    }
    Ok(fields)
}

pub(super) fn passive_function_attr(path: &str) -> bool {
    matches!(
        path,
        "doc" | "deprecated" | "inline" | "cold" | "must_use" | "track_caller" | "test"
            | "ignore" | "should_panic" | "allow" | "expect" | "warn" | "deny" | "forbid" | "cfg"
    )
}

// Keep the declared output's coercion sites inside the new closure or async block.
fn return_edge(stream: &TokenStream<'_>, params_end: usize, body: usize) -> String {
    let start = params_end + 1;
    let ty = if is_pair(stream, start, '-', '>') {
        let end = (start + 2..body).find(|&at| is_ident(stream, at, "where")).unwrap_or(body);
        if is_punct(stream, start + 2, '!') || (start + 2..end).any(|at| is_ident(stream, at, "impl")) {
            return String::new();
        }
        render_tokens(stream, start + 2, end)
    } else {
        "()".to_owned()
    };
    format!("if let ::core::option::Option::Some(__tracing_attr_result) = ::core::option::Option::None::<{ty}> {{ return __tracing_attr_result; }}")
}

pub(crate) fn plan_instrument(
    stream: &TokenStream<'_>, args: Option<&TokenStream<'_>>, version: Option<&str>,
) -> Result<String, Declined> {
    super::check_attribute_spans(stream)?;
    if let Some(args) = args {
        super::check_attribute_spans(args)?;
    }
    let tracing = Tracing::for_version(version);
    let path = tracing.path;
    let options = parse_args(args, path)?;
    let end = stream.len();
    let mut at = 0;
    let attrs = parse_attrs(stream, &mut at, end).ok_or(Declined::Attribute)?;
    if attrs.iter().any(|attr| !passive_function_attr(&attr.path)) {
        return Err(Declined::Attribute);
    }
    parse_visibility(stream, &mut at, end);
    let is_async = is_ident(stream, at, "async");
    at += usize::from(is_async);
    if !is_ident(stream, at, "fn") || !is_any_ident(stream, at + 1) {
        return Err(Declined::Shape);
    }
    let function_name = render_tokens(stream, at + 1, at + 2);
    at += 2;
    if is_punct(stream, at, '<') {
        at = find_top_level(stream, at + 1, end, &['>']);
        if at == end {
            return Err(Declined::Generics);
        }
        at += 1;
    }
    let params = paren(stream, at, end).map_err(|_| Declined::Shape)?;
    let fields = parameter_fields(stream, at + 1, params, options.skip_all, tracing.patch)?;
    let body = (params + 1..end).find(|&at| {
        matches!(stream.tokens().get(at).map(|token| token.kind), Some(TokenKind::Open(Delim::Brace)))
            && stream.close_of(at) == Some(end - 1)
    }).ok_or(Declined::Shape)?;
    let output = params + 1;
    if output != body && !is_ident(stream, output, "where")
        && (!is_pair(stream, output, '-', '>')
            || output + 2 >= body || is_ident(stream, output + 2, "where"))
    {
        return Err(Declined::Shape);
    }
    if is_punct(stream, body + 1, '#') && is_punct(stream, body + 2, '!') {
        return Err(Declined::Attribute);
    }
    // Upstream separately recognizes synchronous functions that return an async block and
    // instruments the returned future. The ordinary synchronous wrapper is wrong for those.
    if !is_async && (body + 1..end).any(|at| is_ident(stream, at, "async")) {
        return Err(Declined::Shape);
    }
    let reserved = [
        "__tracing_attr_span", "__tracing_attr_guard", "__tracing_attr_result",
        "__tracing_instrument_future",
    ];
    if reserved.iter().any(|name| {
        (0..end).any(|at| is_ident(stream, at, name))
            || args.map_or(false, |args| (0..args.len()).any(|at| is_ident(args, at, name)))
    }) {
        return Err(Declined::HygieneSensitive);
    }
    let skip = options.skip.as_deref().unwrap_or_default();
    if skip.iter().any(|name| !fields.iter().any(|field| field.name == *name)) {
        return Err(Declined::Attribute);
    }
    let custom = options.fields.as_deref().unwrap_or_default();
    let visible = fields.iter().filter(|field| {
        !options.skip_all && !skip.contains(&field.name)
            && !custom.iter().any(|custom| custom.name == field.name)
    });
    let default_level = format!("{path}::Level::INFO");
    let level = options.level.as_deref().unwrap_or(&default_level);
    let target = options.target.as_deref().unwrap_or("module_path!()");
    let name = options.name.unwrap_or_else(|| quote_str(&function_name));
    let mut out = render_tokens(stream, 0, body);
    out.push_str(" { ");
    if is_async {
        out.push_str("let ");
    } else {
        let enabled = tracing.level_enabled(level);
        let _ = write!(out, "let __tracing_attr_span; let __tracing_attr_guard; if {enabled} {{ ");
    }
    let _ = write!(out, "__tracing_attr_span = {path}::span!(target: {target}, {level}, {name}");
    for field in visible.chain(custom) {
        let _ = write!(out, ", {} = {}", field.name, field.value);
    }
    out.push_str(");");
    if is_async {
        out.push_str("let __tracing_instrument_future = async move {");
    } else {
        out.push_str("__tracing_attr_guard = __tracing_attr_span.enter(); }");
    }

    let body_text = render_tokens(stream, body, end);
    let coercion = if tracing.patch >= 23 { return_edge(stream, params, body) } else { String::new() };
    if options.err.is_some() || options.ret.is_some() {
        if is_async {
            let _ = write!(out, "let __tracing_attr_result = (async move {{ {coercion} {body_text} }}).await;");
        } else {
            let _ = write!(out, "let __tracing_attr_result = (move || {{ {coercion} {body_text} }})();");
        }
        let event_target = if tracing.patch >= 22 { format!("target: {target}, ") } else { String::new() };
        if let Some(mode) = options.err {
            let err_event = if tracing.patch >= 24 {
                format!("{path}::event!({event_target}{path}::Level::ERROR, error = {mode}e);")
            } else {
                format!("{path}::error!({event_target}error = {mode}e);")
            };
            let _ = write!(out, "match __tracing_attr_result {{ ::core::result::Result::Err(e) => {{ {err_event} ::core::result::Result::Err(e) }}, ::core::result::Result::Ok(x) => {{");
            if let Some(mode) = options.ret {
                let _ = write!(out, "{path}::event!({event_target}{level}, return = {mode}x);");
            }
            out.push_str("::core::result::Result::Ok(x) } }");
        } else if let Some(mode) = options.ret {
            let _ = write!(out, "{path}::event!({event_target}{level}, return = {mode}__tracing_attr_result); __tracing_attr_result");
        }
    } else {
        out.push_str(&coercion);
        out.push_str(&body_text);
    }
    if is_async {
        let _ = write!(out, "}}; if !__tracing_attr_span.is_disabled() {{ {path}::Instrument::instrument(__tracing_instrument_future, __tracing_attr_span).await }} else {{ __tracing_instrument_future.await }}");
    }
    out.push('}');
    Ok(out)
}
