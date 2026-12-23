//! The `gpu` crate's macros (packages/gpu-emit/shaders.md), implemented in pure `proc_macro` with
//! zero external dependencies.
//!
//! Each macro only lists what it is given — the parameters' names and types, or the fields' names
//! and types; what a type means (a uniform, a built-in, a flat varying) is its trait constant in
//! `gpu`, and the rules (slots, locations, what a stage may take) are `const fn`s there.
//!
//! - `#[gpu::vertex]`, `#[gpu::fragment]`, `#[gpu::kernel(threads = ...)]`: the function
//!   forwarded verbatim, and beside it a module of its name holding `ENTRY: gpu::EntryDesc`,
//!   `PARAMS`, and one `gpu::Slot` per parameter, named like it.
//! - `#[derive(gpu::Varyings)]`: `gpu::Varyings` (the fields and their locations), and `gpu::Param`
//!   and `gpu::Output`, so the struct is what a vertex stage returns and a fragment stage takes.
//! - `#[derive(gpu::Pod)]`: `gpu::Pod` for a `#[repr(C)]` or `#[repr(transparent)]` struct whose
//!   fields are all `Pod` and which has no padding, both checked at compile time.

#![forbid(unsafe_code)]

mod ir;

use proc_macro::{Delimiter, Group, Ident, Literal, Punct, Spacing, Span, TokenStream, TokenTree};

#[proc_macro_attribute]
pub fn vertex(attr: TokenStream, item: TokenStream) -> TokenStream {
    entry(attr, item, "Vertex", "vertex")
}

#[proc_macro_attribute]
pub fn fragment(attr: TokenStream, item: TokenStream) -> TokenStream {
    entry(attr, item, "Fragment", "fragment")
}

/// A compute kernel: `#[gpu::kernel(threads = 64)]`, `(64,)`, `(8, 8)` or `(4, 4, 4)`, the
/// workgroup's size on each axis (threadgroup/workgroup dimensions); an axis left out is 1. Pass optional
/// `ir` (e.g. `#[gpu::kernel(threads = 64, ir)]`) to also emit `pub const IR_BODY`.
#[proc_macro_attribute]
pub fn kernel(attr: TokenStream, item: TokenStream) -> TokenStream {
    let original = item.clone();
    let parsed = match parse_fn(item, "kernel") {
        Ok(f) => f,
        Err(e) => return e.into_tokens(),
    };
    let what = format!("#[gpu::kernel] fn {}", parsed.name);
    let KernelAttr { threads: [x, y, z], emit_ir } = match parse_kernel_attr(attr, &what, parsed.name.span()) {
        Ok(k) => k,
        Err(e) => return e.into_tokens(),
    };
    let span = parsed.name.span();
    let mut stage = TokenStream::new();
    push_path(&mut stage, &["gpu", "Stage", "Compute"], span);
    let mut fields = TokenStream::new();
    push_ident(&mut fields, "x", span);
    push_punct(&mut fields, ':', Spacing::Alone, span);
    push_lit_u32(&mut fields, x, span);
    push_punct(&mut fields, ',', Spacing::Alone, span);
    push_ident(&mut fields, "y", span);
    push_punct(&mut fields, ':', Spacing::Alone, span);
    push_lit_u32(&mut fields, y, span);
    push_punct(&mut fields, ',', Spacing::Alone, span);
    push_ident(&mut fields, "z", span);
    push_punct(&mut fields, ':', Spacing::Alone, span);
    push_lit_u32(&mut fields, z, span);
    push_group(&mut stage, Delimiter::Brace, fields, span);

    emit_entry(original, parsed, stage, emit_ir, false)
}

#[proc_macro_derive(Varyings)]
pub fn derive_varyings(input: TokenStream) -> TokenStream {
    match expand_varyings(input) {
        Ok(ts) => ts,
        Err(e) => e.into_tokens(),
    }
}

#[proc_macro_derive(Pod)]
pub fn derive_pod(input: TokenStream) -> TokenStream {
    match expand_pod(input) {
        Ok(ts) => ts,
        Err(e) => e.into_tokens(),
    }
}

/// Derive `pub const IR: ::gpu::emit::IrStruct` from a `#[repr(C)]` struct definition (zero `unsafe`).
#[proc_macro_derive(ShaderStruct)]
pub fn derive_shader_struct(input: TokenStream) -> TokenStream {
    ir::expand_shader_struct(input)
}

/// Compile a plain Rust GPU helper function to both runnable CPU Rust and `pub mod <name> { pub const IR: gpu::emit::IrFn }`.
#[proc_macro_attribute]
pub fn helper(_attr: TokenStream, item: TokenStream) -> TokenStream {
    match parse_fn(item.clone(), "helper") {
        Ok(parsed) => ir::expand_helper(item, parsed),
        Err(error) => error.into_tokens(),
    }
}

// Bound the whole tree before collecting slices or lowering groups. Per-frame
// limits alone allow many individually small groups to expand without bound.
fn check_input(input: &TokenStream) -> Result<(), Error> {
    let mut remaining = 65_536usize;
    let mut stack = Vec::new();
    push_parsed(&mut stack, input.clone().into_iter(), Span::call_site())?;
    while let Some(iter) = stack.last_mut() {
        let Some(token) = iter.next() else {
            stack.pop().ok_or_else(|| Error::new(Span::call_site(), "missing GPU token frame"))?;
            continue;
        };
        remaining = remaining.checked_sub(1)
            .ok_or_else(|| Error::new(token.span(), "GPU macro input exceeds 65536 tokens"))?;
        if let TokenTree::Group(group) = token {
            if stack.len() > 64 {
                return Err(Error::new(group.span(), "GPU macro input exceeds 64 nested groups"));
            }
            push_parsed(&mut stack, group.stream().into_iter(), group.span())?;
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Error & TokenStream construction helpers
// ---------------------------------------------------------------------------

struct Error {
    span: Span,
    message: String,
}

impl Error {
    fn new(span: Span, message: impl Into<String>) -> Self {
        Self { span, message: message.into() }
    }

    fn into_tokens(self) -> TokenStream {
        let mut out = TokenStream::new();
        push_path(&mut out, &["core", "compile_error"], self.span);
        push_punct(&mut out, '!', Spacing::Alone, self.span);
        let mut inner = TokenStream::new();
        push_lit_str(&mut inner, &self.message, self.span);
        push_group(&mut out, Delimiter::Parenthesis, inner, self.span);
        push_punct(&mut out, ';', Spacing::Alone, self.span);
        out
    }
}

fn push_parsed<T>(items: &mut Vec<T>, item: T, span: Span) -> Result<(), Error> {
    if let Err(error) = items.try_reserve(1) {
        return Err(Error::new(span, format!("cannot allocate GPU macro parser storage: {error}")));
    }
    items.push(item);
    Ok(())
}

fn collect_tokens(tokens: impl IntoIterator<Item = TokenTree>) -> Result<Vec<TokenTree>, Error> {
    let mut items = Vec::new();
    for token in tokens {
        let span = token.span();
        push_parsed(&mut items, token, span)?;
    }
    Ok(items)
}

fn push_ident(out: &mut TokenStream, name: &str, span: Span) {
    out.extend([TokenTree::Ident(Ident::new(name, span))]);
}

fn push_punct(out: &mut TokenStream, ch: char, spacing: Spacing, span: Span) {
    let mut p = Punct::new(ch, spacing);
    p.set_span(span);
    out.extend([TokenTree::Punct(p)]);
}

fn push_colon2(out: &mut TokenStream, span: Span) {
    push_punct(out, ':', Spacing::Joint, span);
    push_punct(out, ':', Spacing::Alone, span);
}

fn push_path(out: &mut TokenStream, segments: &[&str], span: Span) {
    for seg in segments {
        push_colon2(out, span);
        push_ident(out, seg, span);
    }
}

fn push_lit_str(out: &mut TokenStream, s: &str, span: Span) {
    let mut lit = Literal::string(s);
    lit.set_span(span);
    out.extend([TokenTree::Literal(lit)]);
}

fn push_lit_u32(out: &mut TokenStream, v: u32, span: Span) {
    let mut lit = Literal::u32_unsuffixed(v);
    lit.set_span(span);
    out.extend([TokenTree::Literal(lit)]);
}

fn push_lit_usize(out: &mut TokenStream, v: usize, span: Span) {
    let mut lit = Literal::usize_unsuffixed(v);
    lit.set_span(span);
    out.extend([TokenTree::Literal(lit)]);
}

fn push_group(out: &mut TokenStream, delim: Delimiter, inner: TokenStream, span: Span) {
    let mut g = Group::new(delim, inner);
    g.set_span(span);
    out.extend([TokenTree::Group(g)]);
}

fn push_doc_attr(out: &mut TokenStream, doc: &str, span: Span) {
    push_punct(out, '#', Spacing::Alone, span);
    let mut inner = TokenStream::new();
    push_ident(&mut inner, "doc", span);
    push_punct(&mut inner, '=', Spacing::Alone, span);
    push_lit_str(&mut inner, doc, span);
    push_group(out, Delimiter::Bracket, inner, span);
}

fn push_tokens(out: &mut TokenStream, tokens: &[TokenTree]) {
    out.extend(tokens.iter().cloned());
}

fn is_punct(tt: &TokenTree, ch: char) -> bool {
    matches!(tt, TokenTree::Punct(p) if p.as_char() == ch)
}

fn is_joint_punct(tt: &TokenTree, ch: char) -> bool {
    matches!(tt, TokenTree::Punct(p) if p.as_char() == ch && p.spacing() == Spacing::Joint)
}

fn is_ident(tt: &TokenTree, name: &str) -> bool {
    matches!(tt, TokenTree::Ident(id) if id.to_string() == name)
}

fn is_ellipsis(tokens: &[TokenTree]) -> bool {
    matches!(tokens, [a, b, c, ..] if is_joint_punct(a, '.') && is_joint_punct(b, '.') && is_punct(c, '.'))
}

/// Consume outer attributes (`#[...]`), returning their bodies.
fn skip_outer_attrs(tokens: &mut &[TokenTree]) -> Result<Vec<Group>, Error> {
    let mut attrs = Vec::new();
    while let [hash, TokenTree::Group(g), rest @ ..] = *tokens {
        if !is_punct(hash, '#') || g.delimiter() != Delimiter::Bracket { break; }
        push_parsed(&mut attrs, g.clone(), g.span())?;
        *tokens = rest;
    }
    Ok(attrs)
}

/// Consume optional visibility (`pub` or `pub(...)`).
fn parse_visibility(tokens: &mut &[TokenTree]) -> Result<Vec<TokenTree>, Error> {
    let mut vis = Vec::new();
    let [keyword, rest @ ..] = *tokens else { return Ok(vis) };
    if is_ident(keyword, "pub") {
        push_parsed(&mut vis, keyword.clone(), keyword.span())?;
        *tokens = rest;
        // In a tuple struct, `pub (u32)` and `pub (crate::Word)` put the
        // field type immediately after `pub`. Only consume a visibility.
        let [TokenTree::Group(g), tail @ ..] = rest else { return Ok(vis) };
        if g.delimiter() != Delimiter::Parenthesis {
            return Ok(vis);
        }
        let mut inner = g.stream().into_iter();
        let Some(first) = inner.next() else { return Ok(vis) };
        if is_ident(&first, "in")
            || (inner.next().is_none()
                && (is_ident(&first, "crate") || is_ident(&first, "self") || is_ident(&first, "super")))
        {
            push_parsed(&mut vis, TokenTree::Group(g.clone()), g.span())?;
            *tokens = tail;
        }
    }
    Ok(vis)
}

/// Split `tokens` on top-level `,` separators, respecting `<...>` generic brackets (and ignoring
/// `->`). Trailing commas produce no trailing empty slice.
fn split_top_level_commas(mut tokens: &[TokenTree]) -> impl Iterator<Item = &[TokenTree]> {
    core::iter::from_fn(move || {
        if tokens.is_empty() {
            return None;
        }
        if let Some((part, _, tail)) = split_separator(tokens, ',') {
            tokens = tail;
            Some(part)
        } else {
            let last = tokens;
            tokens = &[];
            Some(last)
        }
    })
}

/// A top-level separator outside generics, skipping joint `->` and `::`.
fn split_separator(tokens: &[TokenTree], separator: char) -> Option<(&[TokenTree], &TokenTree, &[TokenTree])> {
    let mut angle_depth = 0usize;
    let mut iter = tokens.iter().enumerate().peekable();
    while let Some((i, token)) = iter.next() {
        if iter.peek().is_some_and(|(_, next)| {
            (is_joint_punct(token, '-') && is_punct(next, '>'))
                || (is_joint_punct(token, ':') && is_punct(next, ':'))
        }) {
            iter.next()?;
            continue;
        }
        if is_punct(token, '<') {
            // At most one increment per token in the slice.
            angle_depth += 1;
        } else if is_punct(token, '>') {
            angle_depth = angle_depth.saturating_sub(1);
        } else if angle_depth == 0 && is_punct(token, separator) {
            return Some((tokens.get(..i)?, token, tokens.get(i + 1..)?));
        }
    }
    None
}

/// Parse a base-10 `u32` integer literal (allowing `_` separators and an optional `u32` suffix).
fn parse_u32_literal(raw: &str) -> Option<u32> {
    let s = raw.strip_suffix("u32").unwrap_or(raw);
    if s.is_empty() {
        return None;
    }
    // Reject non-decimal prefixes (`0x`, `0b`, `0o`) and non-digit characters.
    let mut value: u32 = 0;
    let mut saw_digit = false;
    for b in s.bytes() {
        if b == b'_' {
            continue;
        }
        if !b.is_ascii_digit() {
            return None;
        }
        saw_digit = true;
        value = value.checked_mul(10)?.checked_add(u32::from(b - b'0'))?;
    }
    saw_digit.then_some(value)
}

// ---------------------------------------------------------------------------
// Entry points: #[gpu::vertex], #[gpu::fragment], #[gpu::kernel]
// ---------------------------------------------------------------------------

struct ParsedParam {
    ident: Ident,
    name: String,
    ty: Vec<TokenTree>,
}

struct ParsedFn {
    vis: Vec<TokenTree>,
    name: Ident,
    params: Vec<ParsedParam>,
    ret_ty: Vec<TokenTree>,
    body_stream: TokenStream,
}

fn entry(attr: TokenStream, item: TokenStream, stage_variant: &str, attr_name: &str) -> TokenStream {
    let mut emit_ir = false;
    let mut seen_any = false;
    for tt in attr {
        if !seen_any && is_ident(&tt, "ir") {
            emit_ir = true;
            seen_any = true;
        } else {
            return Error::new(tt.span(), format!("#[gpu::{attr_name}] takes no arguments (or `ir`)")).into_tokens();
        }
    }
    let original = item.clone();
    let parsed = match parse_fn(item, attr_name) {
        Ok(f) => f,
        Err(e) => return e.into_tokens(),
    };
    let span = parsed.name.span();
    let mut stage = TokenStream::new();
    push_path(&mut stage, &["gpu", "Stage", stage_variant], span);
    emit_entry(original, parsed, stage, emit_ir, stage_variant == "Vertex")
}

struct KernelAttr {
    threads: [u32; 3],
    emit_ir: bool,
}

fn parse_kernel_attr(attr: TokenStream, what: &str, fallback_span: Span) -> Result<KernelAttr, Error> {
    let usage = || {
        format!("{what}: write `#[gpu::kernel(threads = 64)]`, `(8, 8)`, `(4, 4, 4)` (with optional `, ir`)")
    };
    check_input(&attr)?;
    let tokens = collect_tokens(attr)?;
    let parts = split_top_level_commas(&tokens);
    let mut found = None;
    let mut emit_ir = false;
    for part in parts {
        let [TokenTree::Ident(key), rest @ ..] = part else {
            return Err(Error::new(part.first().map_or(fallback_span, TokenTree::span), usage()));
        };
        let key_s = key.to_string();
        if key_s == "ir" {
            if let Some(extra) = rest.first() {
                return Err(Error::new(extra.span(), usage()));
            }
            if emit_ir {
                return Err(Error::new(key.span(), format!("{what}: `ir` is given once")));
            }
            emit_ir = true;
            continue;
        }
        let [eq, value] = rest else {
            return Err(Error::new(key.span(), usage()));
        };
        if !is_punct(eq, '=') {
            return Err(Error::new(eq.span(), usage()));
        }
        if key_s != "threads" {
            return Err(Error::new(key.span(), format!("{what}: supported arguments are `threads` and `ir`")));
        }
        if found.is_some() {
            return Err(Error::new(key.span(), format!("{what}: `threads` is given once")));
        }
        found = Some(value);
    }
    let Some(value) = found else {
        return Err(Error::new(fallback_span, usage()));
    };
    let parse_axis = |tt: &TokenTree| -> Result<u32, Error> {
        match tt {
            TokenTree::Literal(lit) => parse_u32_literal(&lit.to_string()).ok_or_else(|| Error::new(lit.span(), usage())),
            TokenTree::Ident(_) | TokenTree::Punct(_) | TokenTree::Group(_) => Err(Error::new(tt.span(), usage())),
        }
    };
    let mut size = [1u32; 3];
    match value {
        TokenTree::Literal(_) => {
            size = [parse_axis(value)?, 1, 1];
        }
        TokenTree::Group(g) if g.delimiter() == Delimiter::Parenthesis => {
            let inner = collect_tokens(g.stream())?;
            if inner.is_empty() {
                return Err(Error::new(g.span(), usage()));
            }
            let mut axes = size.iter_mut();
            for elem in split_top_level_commas(&inner) {
                let axis = axes.next().ok_or_else(|| Error::new(g.span(), usage()))?;
                let [literal] = elem else {
                    let sp = elem.first().map_or_else(|| g.span(), TokenTree::span);
                    return Err(Error::new(sp, usage()));
                };
                *axis = parse_axis(literal)?;
            }
        }
        TokenTree::Punct(_) | TokenTree::Ident(_) | TokenTree::Group(_) => return Err(Error::new(value.span(), usage())),
    }
    Ok(KernelAttr { threads: size, emit_ir })
}

fn parse_fn(item: TokenStream, attr: &str) -> Result<ParsedFn, Error> {
    check_input(&item)?;
    let tokens = collect_tokens(item)?;
    if tokens.is_empty() {
        return Err(Error::new(Span::call_site(), format!("#[gpu::{attr}] expects a function")));
    }
    let mut rest = tokens.as_slice();
    let _attrs = skip_outer_attrs(&mut rest)?;
    let vis = parse_visibility(&mut rest)?;

    // Function qualifiers before `fn`: `default`, `const`, `async`, `unsafe`, `extern ["ABI"]`.
    let mut async_span: Option<Span> = None;
    while let Some((token, tail)) = rest.split_first() {
        if is_ident(token, "const") || is_ident(token, "unsafe") || is_ident(token, "default") {
            rest = tail;
        } else if is_ident(token, "async") {
            async_span = Some(token.span());
            rest = tail;
        } else if is_ident(token, "extern") {
            rest = tail;
            if let [TokenTree::Literal(_), after_abi @ ..] = tail {
                rest = after_abi;
            }
        } else {
            break;
        }
    }

    let Some((_, after_fn)) = rest.split_first().filter(|(tt, _)| is_ident(tt, "fn")) else {
        let sp = rest.first().map_or_else(Span::call_site, TokenTree::span);
        return Err(Error::new(sp, format!("#[gpu::{attr}] expects a function")));
    };

    let [TokenTree::Ident(name), after_name @ ..] = after_fn else {
        let sp = after_fn.first().map_or_else(Span::call_site, TokenTree::span);
        return Err(Error::new(sp, format!("#[gpu::{attr}] expects a function name")));
    };
    let name = name.clone();
    rest = after_name;

    let what = format!("#[gpu::{attr}] fn {name}");

    if let Some(a_span) = async_span {
        return Err(Error::new(a_span, format!("{what}: an entry point is not async")));
    }

    // Reject generics `<...>` (non-empty). Empty `<>` is allowed (matching `syn`).
    if let Some((lt, tail)) = rest.split_first().filter(|(tt, _)| is_punct(tt, '<')) {
        if let Some((_, after)) = tail.split_first().filter(|(tt, _)| is_punct(tt, '>')) {
            rest = after;
        } else {
            return Err(Error::new(lt.span(), format!("{what}: an entry point is not generic")));
        }
    }

    let [TokenTree::Group(param_group), after_params @ ..] = rest else {
        let sp = rest.first().map_or_else(|| name.span(), TokenTree::span);
        return Err(Error::new(sp, format!("{what}: expected parameter list")));
    };
    if param_group.delimiter() != Delimiter::Parenthesis {
        return Err(Error::new(param_group.span(), format!("{what}: expected parameter list")));
    }
    rest = after_params;

    let param_tokens = collect_tokens(param_group.stream())?;
    let mut params = Vec::new();
    for mut arg in split_top_level_commas(&param_tokens) {
        let _param_attrs = skip_outer_attrs(&mut arg)?;
        let Some(first) = arg.first() else {
            return Err(Error::new(param_group.span(), format!("{what}: expected parameter")));
        };
        if is_ellipsis(arg) {
            return Err(Error::new(first.span(), format!("{what}: an entry point takes no variadic arguments")));
        }
        let parts = split_separator(arg, ':');
        let head = parts.map_or(arg, |(pat, _, _)| pat);
        if head.last().is_some_and(|tt| is_ident(tt, "self")) {
            return Err(Error::new(first.span(), format!("{what}: an entry point takes no `self`")));
        }
        let Some((pat, colon, ty)) = parts else {
            return Err(Error::new(
                first.span(),
                format!("{what}: each parameter is a plain name, which the binding table is keyed by"),
            ));
        };
        if is_ellipsis(ty) {
            return Err(Error::new(colon.span(), format!("{what}: an entry point takes no variadic arguments")));
        }
        if ty.is_empty() {
            return Err(Error::new(colon.span(), format!("{what}: expected parameter type")));
        }
        let ident = extract_plain_param_ident(pat, &what)?;
        let param_name = ident.to_string();
        // Entry slot constants share a scope with the generated metadata and
        // Result patterns. A constant in a pattern would shadow the binding.
        let plain = param_name.strip_prefix("r#").unwrap_or(&param_name);
        if attr != "helper" && matches!(plain, "PARAMS" | "NAMES" | "KINDS" | "ENTRY" | "__gpu_value" | "__gpu_error") {
            return Err(Error::new(ident.span(), format!("{what}: `{plain}` is reserved for binding metadata")));
        }
        let ty = collect_tokens(ty.iter().cloned())?;
        push_parsed(&mut params, ParsedParam { name: param_name, ident, ty }, colon.span())?;
    }

    // Parse optional return type `-> RetTy` and check for `where`.
    let mut ret_ty = Vec::new();
    if matches!(rest, [dash, gt, ..] if is_joint_punct(dash, '-') && is_punct(gt, '>')) {
        rest = rest.get(2..).ok_or_else(|| Error::new(name.span(), "expected return type"))?;
        while let Some((tt, tail)) = rest.split_first() {
            if is_ident(tt, "where") {
                return Err(Error::new(tt.span(), format!("{what}: an entry point is not generic")));
            }
            if matches!(tt, TokenTree::Group(g) if g.delimiter() == Delimiter::Brace) {
                break;
            }
            push_parsed(&mut ret_ty, tt.clone(), tt.span())?;
            rest = tail;
        }
        if ret_ty.is_empty() {
            return Err(Error::new(name.span(), format!("{what}: expected return type after `->`")));
        }
    } else {
        if let Some(tt) = rest.first().filter(|tt| is_ident(tt, "where")) {
            return Err(Error::new(tt.span(), format!("{what}: an entry point is not generic")));
        }
        if matches!(attr, "kernel" | "helper") {
            let mut g = Group::new(Delimiter::Parenthesis, TokenStream::new());
            g.set_span(name.span());
            push_parsed(&mut ret_ty, TokenTree::Group(g), name.span())?;
        } else {
            return Err(Error::new(
                name.span(),
                format!("{what}: an entry point returns its varyings (vertex) or its colour (fragment)"),
            ));
        }
    }

    // Ensure there is a function body `{ ... }`.
    let body_stream = match rest.first() {
        Some(TokenTree::Group(g)) if g.delimiter() == Delimiter::Brace => g.stream(),
        Some(TokenTree::Group(_) | TokenTree::Punct(_) | TokenTree::Ident(_) | TokenTree::Literal(_)) | None => {
            let sp = rest.first().map_or_else(|| name.span(), TokenTree::span);
            return Err(Error::new(sp, format!("{what}: expected function body")));
        }
    };

    Ok(ParsedFn { vis, name, params, ret_ty, body_stream })
}

fn extract_plain_param_ident(pat: &[TokenTree], what: &str) -> Result<Ident, Error> {
    let err = |sp: Span| {
        Error::new(sp, format!("{what}: each parameter is a plain name, which the binding table is keyed by"))
    };
    let id = match pat {
        [TokenTree::Ident(id)] => id.clone(),
        [TokenTree::Ident(kw), TokenTree::Ident(id)] if kw.to_string() == "mut" => id.clone(),
        [..] => {
            let sp = pat.first().map_or_else(Span::call_site, TokenTree::span);
            return Err(err(sp));
        }
    };
    if id.to_string() == "_" {
        return Err(err(id.span()));
    }
    Ok(id)
}

/// Complete a generated const-only `match ::gpu::...(...)`. Only the compiler
/// evaluates the diagnostic arm. Runtime callers receive the original Result.
fn push_const_arms(out: &mut TokenStream, span: Span) {
    let mut arms = TokenStream::new();
    for (variant, binding) in [("Ok", "__gpu_value"), ("Err", "__gpu_error")] {
        push_path(&mut arms, &["core", "result", "Result", variant], span);
        let mut pattern = TokenStream::new();
        push_ident(&mut pattern, binding, span);
        push_group(&mut arms, Delimiter::Parenthesis, pattern, span);
        push_punct(&mut arms, '=', Spacing::Joint, span);
        push_punct(&mut arms, '>', Spacing::Alone, span);
        if variant == "Ok" {
            push_ident(&mut arms, binding, span);
        } else {
            push_path(&mut arms, &["core", "panic"], span);
            push_punct(&mut arms, '!', Spacing::Alone, span);
            let mut message = TokenStream::new();
            push_lit_str(&mut message, "{}", span);
            push_punct(&mut message, ',', Spacing::Alone, span);
            push_ident(&mut message, binding, span);
            push_group(&mut arms, Delimiter::Parenthesis, message, span);
        }
        push_punct(&mut arms, ',', Spacing::Alone, span);
    }
    push_group(out, Delimiter::Brace, arms, span);
}

// Resolve signature types in the original scope, including relative paths,
// const arguments and imports with local names. Alias the pointee of a
// resource so the alias itself needs no elided reference lifetime.
fn entry_type_name(entry: &str, index: usize) -> String {
    format!("__Gpu{index}For{entry}")
}

fn entry_type(
    out: &mut TokenStream,
    entry: &str,
    index: usize,
    ty: &[TokenTree],
    span: Span,
) -> TokenStream {
    let name = entry_type_name(entry, index);
    push_ident(out, "type", span);
    push_ident(out, &name, span);
    push_punct(out, '=', Spacing::Alone, span);
    push_tokens(out, ty);
    push_punct(out, ';', Spacing::Alone, span);
    let mut path = TokenStream::new();
    push_ident(&mut path, "super", span);
    push_colon2(&mut path, span);
    push_ident(&mut path, &name, span);
    path
}

fn emit_entry(
    original: TokenStream,
    f: ParsedFn,
    stage: TokenStream,
    emit_ir: bool,
    is_vertex: bool,
) -> TokenStream {
    let mut out = original;
    let span = f.name.span();
    let name_s = f.name.to_string();
    let entry = name_s.strip_prefix("r#").unwrap_or(&name_s);
    let mut bindings = TokenStream::new();
    let n = f.params.len();

    // #[doc = "..."]
    let doc = format!("`{name_s}`'s binding table, from its signature (`gpu::layout`).");
    push_doc_attr(&mut out, &doc, span);

    // <vis> mod <name> { ... }
    push_tokens(&mut out, &f.vis);
    push_ident(&mut out, "mod", span);
    out.extend([TokenTree::Ident(f.name.clone())]);

    let mut body = TokenStream::new();

    // const NAMES: [&str; N] = ["a", "b", ...];
    push_ident(&mut body, "const", span);
    push_ident(&mut body, "NAMES", span);
    push_punct(&mut body, ':', Spacing::Alone, span);
    let mut names_ty = TokenStream::new();
    push_punct(&mut names_ty, '&', Spacing::Alone, span);
    push_ident(&mut names_ty, "str", span);
    push_punct(&mut names_ty, ';', Spacing::Alone, span);
    push_lit_usize(&mut names_ty, n, span);
    push_group(&mut body, Delimiter::Bracket, names_ty, span);
    push_punct(&mut body, '=', Spacing::Alone, span);
    let mut names_arr = TokenStream::new();
    for p in &f.params {
        push_lit_str(&mut names_arr, &p.name, p.ident.span());
        push_punct(&mut names_arr, ',', Spacing::Alone, p.ident.span());
    }
    push_group(&mut body, Delimiter::Bracket, names_arr, span);
    push_punct(&mut body, ';', Spacing::Alone, span);

    // const KINDS: [::gpu::Kind; N] = [<T0 as ::gpu::Param>::KIND, ...];
    push_ident(&mut body, "const", span);
    push_ident(&mut body, "KINDS", span);
    push_punct(&mut body, ':', Spacing::Alone, span);
    let mut kinds_ty = TokenStream::new();
    push_path(&mut kinds_ty, &["gpu", "Kind"], span);
    push_punct(&mut kinds_ty, ';', Spacing::Alone, span);
    push_lit_usize(&mut kinds_ty, n, span);
    push_group(&mut body, Delimiter::Bracket, kinds_ty, span);
    push_punct(&mut body, '=', Spacing::Alone, span);
    let mut kinds_arr = TokenStream::new();
    for (i, p) in f.params.iter().enumerate() {
        let pspan = p.ident.span();
        push_punct(&mut kinds_arr, '<', Spacing::Alone, pspan);
        let ty = if let Some(pointee) = strip_shared_ref(&p.ty) {
            push_punct(&mut kinds_arr, '&', Spacing::Alone, pspan);
            pointee
        } else {
            &p.ty
        };
        kinds_arr.extend(entry_type(&mut bindings, entry, i, ty, pspan));
        push_ident(&mut kinds_arr, "as", pspan);
        push_path(&mut kinds_arr, &["gpu", "Param"], pspan);
        push_punct(&mut kinds_arr, '>', Spacing::Alone, pspan);
        push_colon2(&mut kinds_arr, pspan);
        push_ident(&mut kinds_arr, "KIND", pspan);
        push_punct(&mut kinds_arr, ',', Spacing::Alone, pspan);
    }
    push_group(&mut body, Delimiter::Bracket, kinds_arr, span);
    push_punct(&mut body, ';', Spacing::Alone, span);

    // pub const PARAMS: [::gpu::ParamDesc; N] = match ::gpu::layout(NAMES, KINDS) { ... };
    push_doc_attr(&mut body, "Each parameter's name, kind and slot.", span);
    push_ident(&mut body, "pub", span);
    push_ident(&mut body, "const", span);
    push_ident(&mut body, "PARAMS", span);
    push_punct(&mut body, ':', Spacing::Alone, span);
    let mut params_ty = TokenStream::new();
    push_path(&mut params_ty, &["gpu", "ParamDesc"], span);
    push_punct(&mut params_ty, ';', Spacing::Alone, span);
    push_lit_usize(&mut params_ty, n, span);
    push_group(&mut body, Delimiter::Bracket, params_ty, span);
    push_punct(&mut body, '=', Spacing::Alone, span);
    push_ident(&mut body, "match", span);
    push_path(&mut body, &["gpu", "layout"], span);
    let mut layout_args = TokenStream::new();
    push_ident(&mut layout_args, "NAMES", span);
    push_punct(&mut layout_args, ',', Spacing::Alone, span);
    push_ident(&mut layout_args, "KINDS", span);
    push_group(&mut body, Delimiter::Parenthesis, layout_args, span);
    push_const_arms(&mut body, span);
    push_punct(&mut body, ';', Spacing::Alone, span);

    // pub const ENTRY: ::gpu::EntryDesc = ::gpu::EntryDesc { ... };
    push_doc_attr(&mut body, "The entry point as its signature describes it.", span);
    push_ident(&mut body, "pub", span);
    push_ident(&mut body, "const", span);
    push_ident(&mut body, "ENTRY", span);
    push_punct(&mut body, ':', Spacing::Alone, span);
    push_path(&mut body, &["gpu", "EntryDesc"], span);
    push_punct(&mut body, '=', Spacing::Alone, span);
    push_path(&mut body, &["gpu", "EntryDesc"], span);
    let mut entry_fields = TokenStream::new();
    // name: #name_s,
    push_ident(&mut entry_fields, "name", span);
    push_punct(&mut entry_fields, ':', Spacing::Alone, span);
    push_lit_str(&mut entry_fields, &name_s, span);
    push_punct(&mut entry_fields, ',', Spacing::Alone, span);
    // stage: #stage,
    push_ident(&mut entry_fields, "stage", span);
    push_punct(&mut entry_fields, ':', Spacing::Alone, span);
    entry_fields.extend(stage);
    push_punct(&mut entry_fields, ',', Spacing::Alone, span);
    // params: &PARAMS,
    push_ident(&mut entry_fields, "params", span);
    push_punct(&mut entry_fields, ':', Spacing::Alone, span);
    push_punct(&mut entry_fields, '&', Spacing::Alone, span);
    push_ident(&mut entry_fields, "PARAMS", span);
    push_punct(&mut entry_fields, ',', Spacing::Alone, span);
    // out: <#ret as ::gpu::Output>::OUT,
    push_ident(&mut entry_fields, "out", span);
    push_punct(&mut entry_fields, ':', Spacing::Alone, span);
    push_punct(&mut entry_fields, '<', Spacing::Alone, span);
    entry_fields.extend(entry_type(&mut bindings, entry, n, &f.ret_ty, span));
    push_ident(&mut entry_fields, "as", span);
    push_path(&mut entry_fields, &["gpu", "Output"], span);
    push_punct(&mut entry_fields, '>', Spacing::Alone, span);
    push_colon2(&mut entry_fields, span);
    push_ident(&mut entry_fields, "OUT", span);
    push_punct(&mut entry_fields, ',', Spacing::Alone, span);
    // sizes: ::gpu::sizes_slot(&PARAMS),
    push_ident(&mut entry_fields, "sizes", span);
    push_punct(&mut entry_fields, ':', Spacing::Alone, span);
    push_path(&mut entry_fields, &["gpu", "sizes_slot"], span);
    let mut sizes_arg = TokenStream::new();
    push_punct(&mut sizes_arg, '&', Spacing::Alone, span);
    push_ident(&mut sizes_arg, "PARAMS", span);
    push_group(&mut entry_fields, Delimiter::Parenthesis, sizes_arg, span);
    push_punct(&mut entry_fields, ',', Spacing::Alone, span);

    push_group(&mut body, Delimiter::Brace, entry_fields, span);
    push_punct(&mut body, ';', Spacing::Alone, span);

    // const _: () = match ::gpu::check(&ENTRY) { ... };
    push_ident(&mut body, "const", span);
    push_ident(&mut body, "_", span);
    push_punct(&mut body, ':', Spacing::Alone, span);
    push_group(&mut body, Delimiter::Parenthesis, TokenStream::new(), span);
    push_punct(&mut body, '=', Spacing::Alone, span);
    push_ident(&mut body, "match", span);
    push_path(&mut body, &["gpu", "check"], span);
    let mut check_arg = TokenStream::new();
    push_punct(&mut check_arg, '&', Spacing::Alone, span);
    push_ident(&mut check_arg, "ENTRY", span);
    push_group(&mut body, Delimiter::Parenthesis, check_arg, span);
    push_const_arms(&mut body, span);
    push_punct(&mut body, ';', Spacing::Alone, span);

    // Per-parameter `pub const <id>: ::gpu::Slot = PARAMS[i].slot;`
    for (i, p) in f.params.iter().enumerate() {
        let pspan = p.ident.span();
        let pdoc = format!("Where `{name_s}`'s parameter `{}` is bound.", p.name);
        push_doc_attr(&mut body, &pdoc, pspan);
        push_ident(&mut body, "pub", pspan);
        push_ident(&mut body, "const", pspan);
        body.extend([TokenTree::Ident(p.ident.clone())]);
        push_punct(&mut body, ':', Spacing::Alone, pspan);
        push_path(&mut body, &["gpu", "Slot"], pspan);
        push_punct(&mut body, '=', Spacing::Alone, pspan);
        push_ident(&mut body, "PARAMS", pspan);
        let mut idx = TokenStream::new();
        push_lit_usize(&mut idx, i, pspan);
        push_group(&mut body, Delimiter::Bracket, idx, pspan);
        push_punct(&mut body, '.', Spacing::Alone, pspan);
        push_ident(&mut body, "slot", pspan);
        push_punct(&mut body, ';', Spacing::Alone, pspan);
    }

    // Companion `pub mod typed { pub const <param>: ::gpu::TypedSlot<Elem, Access> = ...; }`
    push_doc_attr(&mut body, "Statically typed resource binding slots (`gpu::TypedSlot<T, Access>`).", span);
    push_ident(&mut body, "pub", span);
    push_ident(&mut body, "mod", span);
    push_ident(&mut body, "typed", span);
    let mut typed_body = TokenStream::new();
    for (i, p) in f.params.iter().enumerate() {
        if strip_shared_ref(&p.ty).is_none() {
            continue;
        }
        let pspan = p.ident.span();
        let mut pointee = TokenStream::new();
        push_ident(&mut pointee, "super", pspan);
        push_colon2(&mut pointee, pspan);
        push_ident(&mut pointee, "super", pspan);
        push_colon2(&mut pointee, pspan);
        push_ident(&mut pointee, &entry_type_name(entry, i), pspan);
        push_doc_attr(&mut typed_body, "Statically typed resource binding slot.", pspan);
        push_ident(&mut typed_body, "pub", pspan);
        push_ident(&mut typed_body, "const", pspan);
        typed_body.extend([TokenTree::Ident(p.ident.clone())]);
        push_punct(&mut typed_body, ':', Spacing::Alone, pspan);
        push_path(&mut typed_body, &["gpu", "TypedSlot"], pspan);
        push_punct(&mut typed_body, '<', Spacing::Alone, pspan);
        // <Pointee as ::gpu::ResourceParam>::Elem
        push_punct(&mut typed_body, '<', Spacing::Alone, pspan);
        typed_body.extend(pointee.clone());
        push_ident(&mut typed_body, "as", pspan);
        push_path(&mut typed_body, &["gpu", "ResourceParam"], pspan);
        push_punct(&mut typed_body, '>', Spacing::Alone, pspan);
        push_colon2(&mut typed_body, pspan);
        push_ident(&mut typed_body, "Elem", pspan);
        push_punct(&mut typed_body, ',', Spacing::Alone, pspan);
        // <Pointee as ::gpu::ResourceParam>::Access
        push_punct(&mut typed_body, '<', Spacing::Alone, pspan);
        typed_body.extend(pointee);
        push_ident(&mut typed_body, "as", pspan);
        push_path(&mut typed_body, &["gpu", "ResourceParam"], pspan);
        push_punct(&mut typed_body, '>', Spacing::Alone, pspan);
        push_colon2(&mut typed_body, pspan);
        push_ident(&mut typed_body, "Access", pspan);
        push_punct(&mut typed_body, '>', Spacing::Alone, pspan);
        push_punct(&mut typed_body, '=', Spacing::Alone, pspan);
        // ::gpu::TypedSlot::new(super::PARAMS[i].slot);
        push_path(&mut typed_body, &["gpu", "TypedSlot", "new"], pspan);
        let mut new_arg = TokenStream::new();
        push_ident(&mut new_arg, "super", pspan);
        push_colon2(&mut new_arg, pspan);
        push_ident(&mut new_arg, "PARAMS", pspan);
        let mut idx = TokenStream::new();
        push_lit_usize(&mut idx, i, pspan);
        push_group(&mut new_arg, Delimiter::Bracket, idx, pspan);
        push_punct(&mut new_arg, '.', Spacing::Alone, pspan);
        push_ident(&mut new_arg, "slot", pspan);
        push_group(&mut typed_body, Delimiter::Parenthesis, new_arg, pspan);
        push_punct(&mut typed_body, ';', Spacing::Alone, pspan);
    }
    push_group(&mut body, Delimiter::Brace, typed_body, span);

    if emit_ir {
        match ir::emit_ir_body_const(
            &mut bindings,
            entry,
            f.body_stream,
            is_vertex.then_some(name_s.as_str()),
            span,
        ) {
            Ok(ir) => body.extend(ir),
            Err(message) => return Error::new(span, message).into_tokens(),
        }
    }

    push_group(&mut out, Delimiter::Brace, body, span);
    out.extend(bindings);
    out
}

/// If `ty` is a shared reference (`&T` or `&'a T`, excluding `&mut T`), returns the pointee tokens.
fn strip_shared_ref(ty: &[TokenTree]) -> Option<&[TokenTree]> {
    let (_, rest) = ty.split_first().filter(|(tt, _)| is_punct(tt, '&'))?;
    let pointee = match rest {
        [tick, TokenTree::Ident(_), tail @ ..] if is_punct(tick, '\'') => tail,
        [..] => rest,
    };
    (!is_ident(pointee.first()?, "mut")).then_some(pointee)
}

// ---------------------------------------------------------------------------
// Derive input parser & #[derive(gpu::Varyings)] / #[derive(gpu::Pod)]
// ---------------------------------------------------------------------------

struct ParsedField {
    ident: Option<Ident>,
    ty: Vec<TokenTree>,
}

enum StructFields {
    Named(Vec<ParsedField>),
    Unnamed(Vec<ParsedField>),
    Unit,
}

struct ParsedStruct {
    attrs: Vec<Group>,
    is_struct: bool,
    name: Ident,
    generic_span: Option<Span>,
    fields: StructFields,
}

fn parse_derive_input(input: TokenStream, derive_name: &str) -> Result<ParsedStruct, Error> {
    check_input(&input)?;
    let tokens = collect_tokens(input)?;
    if tokens.is_empty() {
        return Err(Error::new(Span::call_site(), format!("#[derive(gpu::{derive_name})] expects a type definition")));
    }
    let mut rest = tokens.as_slice();
    let attrs = skip_outer_attrs(&mut rest)?;
    let _vis = parse_visibility(&mut rest)?;
    let Some((kind, after_kind)) = rest.split_first() else {
        return Err(Error::new(Span::call_site(), format!("#[derive(gpu::{derive_name})] expects a struct")));
    };
    let is_struct = is_ident(kind, "struct");
    if !is_struct && !is_ident(kind, "enum") && !is_ident(kind, "union") {
        let sp = kind.span();
        return Err(Error::new(sp, format!("#[derive(gpu::{derive_name})] expects a struct")));
    }

    let [TokenTree::Ident(name), after_name @ ..] = after_kind else {
        let sp = after_kind.first().map_or_else(Span::call_site, TokenTree::span);
        return Err(Error::new(sp, format!("#[derive(gpu::{derive_name})] expects a type name")));
    };
    let name = name.clone();
    rest = match after_name {
        [lt, gt, tail @ ..] if is_punct(lt, '<') && is_punct(gt, '>') => tail,
        [..] => after_name,
    };
    // All three derives reject generics before consuming fields.
    let mut generic_span = rest.first().filter(|tt| is_punct(tt, '<') || is_ident(tt, "where")).map(TokenTree::span);
    if !is_struct || generic_span.is_some() {
        return Ok(ParsedStruct { attrs, is_struct, name, generic_span, fields: StructFields::Unit });
    }

    let fields = match rest.first() {
        Some(TokenTree::Group(g)) if g.delimiter() == Delimiter::Brace => {
            let inner = collect_tokens(g.stream())?;
            let mut parsed = Vec::new();
            for mut raw in split_top_level_commas(&inner) {
                let _fattrs = skip_outer_attrs(&mut raw)?;
                let _fvis = parse_visibility(&mut raw)?;
                let [TokenTree::Ident(fid), after_id @ ..] = raw else {
                    let sp = raw.first().map_or_else(|| g.span(), TokenTree::span);
                    return Err(Error::new(sp, format!("#[derive(gpu::{derive_name})] {name}: expected field name")));
                };
                let Some((_, ty)) = after_id.split_first().filter(|(tt, _)| is_punct(tt, ':')) else {
                    let sp = after_id.first().map_or_else(|| fid.span(), TokenTree::span);
                    return Err(Error::new(sp, format!("#[derive(gpu::{derive_name})] {name}: expected `:` after field `{fid}`")));
                };
                if ty.is_empty() {
                    return Err(Error::new(fid.span(), format!("#[derive(gpu::{derive_name})] {name}: expected type for field `{fid}`")));
                }
                let ty = collect_tokens(ty.iter().cloned())?;
                push_parsed(&mut parsed, ParsedField { ident: Some(fid.clone()), ty }, fid.span())?;
            }
            StructFields::Named(parsed)
        }
        Some(TokenTree::Group(g)) if g.delimiter() == Delimiter::Parenthesis => {
            let inner = collect_tokens(g.stream())?;
            let mut parsed = Vec::new();
            for mut raw in split_top_level_commas(&inner) {
                let _fattrs = skip_outer_attrs(&mut raw)?;
                let _fvis = parse_visibility(&mut raw)?;
                if raw.is_empty() {
                    return Err(Error::new(g.span(), format!("#[derive(gpu::{derive_name})] {name}: expected field type")));
                }
                let ty = collect_tokens(raw.iter().cloned())?;
                push_parsed(&mut parsed, ParsedField { ident: None, ty }, g.span())?;
            }
            // Check for `where` after tuple fields.
            if let Some(tt) = rest.get(1).filter(|tt| is_ident(tt, "where")) {
                generic_span = Some(tt.span());
            }
            StructFields::Unnamed(parsed)
        }
        Some(tt) if is_punct(tt, ';') => StructFields::Unit,
        Some(TokenTree::Group(_) | TokenTree::Punct(_) | TokenTree::Ident(_) | TokenTree::Literal(_)) | None => {
            let sp = rest.first().map_or_else(|| name.span(), TokenTree::span);
            return Err(Error::new(sp, format!("#[derive(gpu::{derive_name})] {name}: expected struct fields")));
        }
    };

    Ok(ParsedStruct { attrs, is_struct: true, name, generic_span, fields })
}

fn expand_varyings(input: TokenStream) -> Result<TokenStream, Error> {
    let s = parse_derive_input(input, "Varyings")?;
    let name = &s.name;
    let span = name.span();
    if let Some(gspan) = s.generic_span {
        return Err(Error::new(gspan, format!("#[derive(gpu::Varyings)] {name}: not generic")));
    }
    if !s.is_struct {
        return Err(Error::new(span, format!("#[derive(gpu::Varyings)] {name}: a struct with named fields")));
    }
    let StructFields::Named(fields) = &s.fields else {
        return Err(Error::new(span, format!("#[derive(gpu::Varyings)] {name}: a struct with named fields")));
    };
    let n = fields.len();
    let mut out = TokenStream::new();

    // impl ::gpu::Varyings for #name {
    //     const FIELDS: &'static [::gpu::Field] =
    //         &match ::gpu::layout_fields::<#n>(names, kinds) { ... };
    // }
    push_ident(&mut out, "impl", span);
    push_path(&mut out, &["gpu", "Varyings"], span);
    push_ident(&mut out, "for", span);
    out.extend([TokenTree::Ident(name.clone())]);
    let mut vbody = TokenStream::new();
    push_ident(&mut vbody, "const", span);
    push_ident(&mut vbody, "FIELDS", span);
    push_punct(&mut vbody, ':', Spacing::Alone, span);
    push_punct(&mut vbody, '&', Spacing::Alone, span);
    push_punct(&mut vbody, '\'', Spacing::Joint, span);
    push_ident(&mut vbody, "static", span);
    let mut field_slice = TokenStream::new();
    push_path(&mut field_slice, &["gpu", "Field"], span);
    push_group(&mut vbody, Delimiter::Bracket, field_slice, span);
    push_punct(&mut vbody, '=', Spacing::Alone, span);
    push_punct(&mut vbody, '&', Spacing::Alone, span);
    push_ident(&mut vbody, "match", span);
    push_path(&mut vbody, &["gpu", "layout_fields"], span);
    push_colon2(&mut vbody, span);
    push_punct(&mut vbody, '<', Spacing::Alone, span);
    push_lit_usize(&mut vbody, n, span);
    push_punct(&mut vbody, '>', Spacing::Alone, span);
    let mut call_args = TokenStream::new();
    let mut names_arr = TokenStream::new();
    let mut kinds_arr = TokenStream::new();
    for f in fields {
        let fid = f.ident.as_ref().ok_or_else(|| Error::new(span, "expected a named varying field"))?;
        let fspan = fid.span();
        push_lit_str(&mut names_arr, &fid.to_string(), fspan);
        push_punct(&mut names_arr, ',', Spacing::Alone, fspan);

        push_punct(&mut kinds_arr, '<', Spacing::Alone, fspan);
        push_tokens(&mut kinds_arr, &f.ty);
        push_ident(&mut kinds_arr, "as", fspan);
        push_path(&mut kinds_arr, &["gpu", "Varying"], fspan);
        push_punct(&mut kinds_arr, '>', Spacing::Alone, fspan);
        push_colon2(&mut kinds_arr, fspan);
        push_ident(&mut kinds_arr, "KIND", fspan);
        push_punct(&mut kinds_arr, ',', Spacing::Alone, fspan);
    }
    push_group(&mut call_args, Delimiter::Bracket, names_arr, span);
    push_punct(&mut call_args, ',', Spacing::Alone, span);
    push_group(&mut call_args, Delimiter::Bracket, kinds_arr, span);
    push_group(&mut vbody, Delimiter::Parenthesis, call_args, span);
    push_const_arms(&mut vbody, span);
    push_punct(&mut vbody, ';', Spacing::Alone, span);
    push_group(&mut out, Delimiter::Brace, vbody, span);

    // impl ::gpu::Param for #name {
    //     const KIND: ::gpu::Kind = ::gpu::Kind::Varyings(<#name as ::gpu::Varyings>::FIELDS);
    // }
    push_ident(&mut out, "impl", span);
    push_path(&mut out, &["gpu", "Param"], span);
    push_ident(&mut out, "for", span);
    out.extend([TokenTree::Ident(name.clone())]);
    let mut pbody = TokenStream::new();
    push_ident(&mut pbody, "const", span);
    push_ident(&mut pbody, "KIND", span);
    push_punct(&mut pbody, ':', Spacing::Alone, span);
    push_path(&mut pbody, &["gpu", "Kind"], span);
    push_punct(&mut pbody, '=', Spacing::Alone, span);
    push_path(&mut pbody, &["gpu", "Kind", "Varyings"], span);
    let mut vfields = TokenStream::new();
    push_varyings_fields_expr(&mut vfields, name, span);
    push_group(&mut pbody, Delimiter::Parenthesis, vfields, span);
    push_punct(&mut pbody, ';', Spacing::Alone, span);
    push_group(&mut out, Delimiter::Brace, pbody, span);

    // impl ::gpu::Output for #name {
    //     const OUT: ::gpu::Out = ::gpu::Out::Varyings(<#name as ::gpu::Varyings>::FIELDS);
    // }
    push_ident(&mut out, "impl", span);
    push_path(&mut out, &["gpu", "Output"], span);
    push_ident(&mut out, "for", span);
    out.extend([TokenTree::Ident(name.clone())]);
    let mut obody = TokenStream::new();
    push_ident(&mut obody, "const", span);
    push_ident(&mut obody, "OUT", span);
    push_punct(&mut obody, ':', Spacing::Alone, span);
    push_path(&mut obody, &["gpu", "Out"], span);
    push_punct(&mut obody, '=', Spacing::Alone, span);
    push_path(&mut obody, &["gpu", "Out", "Varyings"], span);
    let mut ofields = TokenStream::new();
    push_varyings_fields_expr(&mut ofields, name, span);
    push_group(&mut obody, Delimiter::Parenthesis, ofields, span);
    push_punct(&mut obody, ';', Spacing::Alone, span);
    push_group(&mut out, Delimiter::Brace, obody, span);

    Ok(out)
}

fn push_varyings_fields_expr(out: &mut TokenStream, name: &Ident, span: Span) {
    push_punct(out, '<', Spacing::Alone, span);
    out.extend([TokenTree::Ident(name.clone())]);
    push_ident(out, "as", span);
    push_path(out, &["gpu", "Varyings"], span);
    push_punct(out, '>', Spacing::Alone, span);
    push_colon2(out, span);
    push_ident(out, "FIELDS", span);
}

// Accept only an explicit stable layout. Alignment can increase tail padding,
// so Pod still checks the complete size after applying the representation.
fn supported_repr(attrs: &[Group], allow_transparent: bool) -> Result<bool, Error> {
    let mut c = false;
    let mut transparent = false;
    let mut aligned = false;
    for attr in attrs {
        let tokens = collect_tokens(attr.stream())?;
        let [key, TokenTree::Group(args)] = tokens.as_slice() else { continue };
        if !is_ident(key, "repr") || args.delimiter() != Delimiter::Parenthesis {
            continue;
        }
        let inner = collect_tokens(args.stream())?;
        for part in split_top_level_commas(&inner) {
            match part {
                [kind] if is_ident(kind, "C") => c = true,
                [kind] if is_ident(kind, "transparent") => transparent = true,
                [kind, TokenTree::Group(value)]
                    if is_ident(kind, "align") && value.delimiter() == Delimiter::Parenthesis =>
                {
                    aligned = true;
                }
                [..] => return Ok(false),
            }
        }
    }
    Ok((c && !transparent) || (allow_transparent && transparent && !c && !aligned))
}

fn expand_pod(input: TokenStream) -> Result<TokenStream, Error> {
    let s = parse_derive_input(input, "Pod")?;
    let name = &s.name;
    let span = name.span();
    if let Some(gspan) = s.generic_span {
        return Err(Error::new(gspan, format!("#[derive(gpu::Pod)] {name}: not generic")));
    }
    if !supported_repr(&s.attrs, true)? {
        return Err(Error::new(
            span,
            format!("#[derive(gpu::Pod)] {name}: expected #[repr(C)] (optionally aligned) or #[repr(transparent)]"),
        ));
    }
    if !s.is_struct {
        return Err(Error::new(span, format!("#[derive(gpu::Pod)] {name}: a struct")));
    }
    let fields: &[ParsedField] = match &s.fields {
        StructFields::Named(fs) | StructFields::Unnamed(fs) => fs,
        StructFields::Unit => &[],
    };
    let padding = format!("#[derive(gpu::Pod)] {name}: has padding, which the host would write as garbage");

    let mut out = TokenStream::new();

    // Infer T from the actual field. Re-emitting a type macro could expand it
    // differently and prove Pod and the size of an unrelated type.
    // const _: () = {
    //     const fn pod<S, T: ::gpu::Pod>(_: fn(&S) -> &T) -> usize { size_of::<T>() }
    //     assert!(size_of::<Name>() == 0 + pod(|s: &Name| &s.field) + ...);
    // };
    push_ident(&mut out, "const", span);
    push_ident(&mut out, "_", span);
    push_punct(&mut out, ':', Spacing::Alone, span);
    push_group(&mut out, Delimiter::Parenthesis, TokenStream::new(), span);
    push_punct(&mut out, '=', Spacing::Alone, span);

    let mut block = TokenStream::new();
    if !fields.is_empty() {
        // A default expression containing `<<` can look like an opening
        // generic to the comma splitter. Require the compiler to confirm
        // coverage even for a missing ZST, which the size sum cannot see.
        // let _: fn(Name) = |Name { field: _, ... }| {};
        push_ident(&mut block, "let", span);
        push_ident(&mut block, "_", span);
        push_punct(&mut block, ':', Spacing::Alone, span);
        push_ident(&mut block, "fn", span);
        let mut ty = TokenStream::new();
        ty.extend([TokenTree::Ident(name.clone())]);
        push_group(&mut block, Delimiter::Parenthesis, ty, span);
        push_punct(&mut block, '=', Spacing::Alone, span);
        push_punct(&mut block, '|', Spacing::Alone, span);
        block.extend([TokenTree::Ident(name.clone())]);
        let mut pattern = TokenStream::new();
        for (index, field) in fields.iter().enumerate() {
            match &field.ident {
                Some(id) => pattern.extend([TokenTree::Ident(id.clone())]),
                None => push_lit_usize(&mut pattern, index, span),
            }
            push_punct(&mut pattern, ':', Spacing::Alone, span);
            push_ident(&mut pattern, "_", span);
            push_punct(&mut pattern, ',', Spacing::Alone, span);
        }
        push_group(&mut block, Delimiter::Brace, pattern, span);
        push_punct(&mut block, '|', Spacing::Alone, span);
        push_group(&mut block, Delimiter::Brace, TokenStream::new(), span);
        push_punct(&mut block, ';', Spacing::Alone, span);

        push_ident(&mut block, "const", span);
        push_ident(&mut block, "fn", span);
        push_ident(&mut block, "pod", span);
        push_punct(&mut block, '<', Spacing::Alone, span);
        push_ident(&mut block, "S", span);
        push_punct(&mut block, ',', Spacing::Alone, span);
        push_ident(&mut block, "T", span);
        push_punct(&mut block, ':', Spacing::Alone, span);
        push_path(&mut block, &["gpu", "Pod"], span);
        push_punct(&mut block, '>', Spacing::Alone, span);
        let mut param = TokenStream::new();
        push_ident(&mut param, "_", span);
        push_punct(&mut param, ':', Spacing::Alone, span);
        push_ident(&mut param, "fn", span);
        let mut arg = TokenStream::new();
        push_punct(&mut arg, '&', Spacing::Alone, span);
        push_ident(&mut arg, "S", span);
        push_group(&mut param, Delimiter::Parenthesis, arg, span);
        push_punct(&mut param, '-', Spacing::Joint, span);
        push_punct(&mut param, '>', Spacing::Alone, span);
        push_punct(&mut param, '&', Spacing::Alone, span);
        push_ident(&mut param, "T", span);
        push_group(&mut block, Delimiter::Parenthesis, param, span);
        push_punct(&mut block, '-', Spacing::Joint, span);
        push_punct(&mut block, '>', Spacing::Alone, span);
        push_path(&mut block, &["core", "primitive", "usize"], span);
        let mut body = TokenStream::new();
        push_path(&mut body, &["core", "mem", "size_of"], span);
        push_colon2(&mut body, span);
        push_punct(&mut body, '<', Spacing::Alone, span);
        push_ident(&mut body, "T", span);
        push_punct(&mut body, '>', Spacing::Alone, span);
        push_group(&mut body, Delimiter::Parenthesis, TokenStream::new(), span);
        push_group(&mut block, Delimiter::Brace, body, span);
    }

    // ::core::assert!(::core::mem::size_of::<#name>() == 0 + ..., #padding);
    push_path(&mut block, &["core", "assert"], span);
    push_punct(&mut block, '!', Spacing::Alone, span);
    let mut assert_args = TokenStream::new();
    push_path(&mut assert_args, &["core", "mem", "size_of"], span);
    push_colon2(&mut assert_args, span);
    push_punct(&mut assert_args, '<', Spacing::Alone, span);
    assert_args.extend([TokenTree::Ident(name.clone())]);
    push_punct(&mut assert_args, '>', Spacing::Alone, span);
    push_group(&mut assert_args, Delimiter::Parenthesis, TokenStream::new(), span);
    push_punct(&mut assert_args, '=', Spacing::Joint, span);
    push_punct(&mut assert_args, '=', Spacing::Alone, span);
    push_lit_usize(&mut assert_args, 0, span);
    for (index, field) in fields.iter().enumerate() {
        push_punct(&mut assert_args, '+', Spacing::Alone, span);
        push_ident(&mut assert_args, "pod", span);
        let mut projection = TokenStream::new();
        push_punct(&mut projection, '|', Spacing::Alone, span);
        push_ident(&mut projection, "__gpu_value", span);
        push_punct(&mut projection, ':', Spacing::Alone, span);
        push_punct(&mut projection, '&', Spacing::Alone, span);
        projection.extend([TokenTree::Ident(name.clone())]);
        push_punct(&mut projection, '|', Spacing::Alone, span);
        push_punct(&mut projection, '&', Spacing::Alone, span);
        push_ident(&mut projection, "__gpu_value", span);
        push_punct(&mut projection, '.', Spacing::Alone, span);
        match &field.ident {
            Some(id) => projection.extend([TokenTree::Ident(id.clone())]),
            None => push_lit_usize(&mut projection, index, span),
        }
        push_group(&mut assert_args, Delimiter::Parenthesis, projection, span);
    }
    push_punct(&mut assert_args, ',', Spacing::Alone, span);
    push_lit_str(&mut assert_args, &padding, span);
    push_group(&mut block, Delimiter::Parenthesis, assert_args, span);
    push_punct(&mut block, ';', Spacing::Alone, span);

    push_group(&mut out, Delimiter::Brace, block, span);
    push_punct(&mut out, ';', Spacing::Alone, span);

    // SAFETY: Only concrete C or transparent structs reach this impl.
    // The exhaustive pattern and field projections require Pod for every
    // field, so all bit patterns are valid. Equality with the sum of their
    // sizes excludes both interior and trailing padding, including for ZSTs.
    push_ident(&mut out, "unsafe", span);
    push_ident(&mut out, "impl", span);
    push_path(&mut out, &["gpu", "Pod"], span);
    push_ident(&mut out, "for", span);
    out.extend([TokenTree::Ident(name.clone())]);
    push_group(&mut out, Delimiter::Brace, TokenStream::new(), span);

    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::parse_u32_literal;

    #[test]
    fn parses_decimal_u32_literals() {
        assert_eq!(parse_u32_literal("64"), Some(64));
        assert_eq!(parse_u32_literal("1_024"), Some(1024));
        assert_eq!(parse_u32_literal("8u32"), Some(8));
        assert_eq!(parse_u32_literal("0"), Some(0));
        assert_eq!(parse_u32_literal("4294967295"), Some(u32::MAX));
        assert_eq!(parse_u32_literal("4294967296"), None);
        assert_eq!(parse_u32_literal("0x10"), None);
        assert_eq!(parse_u32_literal("8i32"), None);
        assert_eq!(parse_u32_literal("1.5"), None);
        assert_eq!(parse_u32_literal("_"), None);
        assert_eq!(parse_u32_literal(""), None);
    }
}
