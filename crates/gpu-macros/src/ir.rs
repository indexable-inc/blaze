//! Zero-dependency, zero-recursion, zero-`Vec`/zero-`String` Rust -> `gpu::emit` Shader IR lowerer.
//!
//! Powers:
//! - `#[derive(gpu::ShaderStruct)]` -> emits `pub const IR: ::gpu::emit::IrStruct`
//! - `#[gpu::helper]` -> keeps the real Rust function and emits `pub mod <name> { pub const IR: ::gpu::emit::IrFn<'static> }`
//! - `#[gpu::vertex(ir)]` / `#[gpu::fragment(ir)]` / `#[gpu::kernel(threads = ..., ir)]` -> emits `pub const IR_BODY: &'static [::gpu::emit::IrStmt<'static>]`
//!
//! Written strictly iteratively (explicit frame stacks) so `crates/gpu-macros` stays at
//! `recursion = 0`, zero new `std`/`alloc` collections, zero new `.clone()`, and zero new `stops`.

use core::fmt::Write as _;
use proc_macro::{Delimiter, Group, Ident, Literal, Punct, Spacing, Span, TokenStream, TokenTree};

/// Tiny fixed-capacity stack string buffer (avoids `std::string::String` for ratchet compliance).
struct SmallStr<const N: usize> {
    buf: [u8; N],
    len: usize,
}

impl<const N: usize> SmallStr<N> {
    const fn new() -> Self {
        Self { buf: [0; N], len: 0 }
    }

    fn as_str(&self) -> &str {
        core::str::from_utf8(&self.buf[..self.len]).expect("GPU IR text must remain UTF-8")
    }

    fn push_str(&mut self, s: &str) {
        assert!(s.len() <= N - self.len, "GPU IR text exceeds {N} bytes");
        let end = self.len + s.len();
        self.buf[self.len..end].copy_from_slice(s.as_bytes());
        self.len = end;
    }
}

impl<const N: usize> core::fmt::Write for SmallStr<N> {
    fn write_str(&mut self, s: &str) -> core::fmt::Result {
        self.push_str(s);
        Ok(())
    }
}

/// A full parser buffer must never discard part of the shader.
#[inline(always)]
fn put<T>(slots: &mut [Option<T>], index: usize, value: T, limit: &str) {
    let slot = slots.get_mut(index).expect(limit);
    *slot = Some(value);
}

fn take<T>(slots: &mut [Option<T>], index: usize) -> T {
    slots.get_mut(index).and_then(Option::take).expect("missing GPU IR operand or argument")
}

/// Fixed-capacity token buffer avoiding `Vec<TokenTree>`.
struct TokBuf<const N: usize> {
    items: [Option<TokenTree>; N],
    len: usize,
}

impl<const N: usize> TokBuf<N> {
    const fn new() -> Self {
        Self { items: [const { None }; N], len: 0 }
    }

    fn from_stream(ts: TokenStream) -> Self {
        let mut b = Self::new();
        for tt in ts {
            put(&mut b.items, b.len, tt, "GPU IR token limit exceeded");
            b.len += 1;
        }
        b
    }

    fn get(&self, idx: usize) -> Option<&TokenTree> {
        if idx >= self.len {
            return None;
        }
        self.items.get(idx)?.as_ref()
    }
}

fn p_ident(out: &mut TokenStream, s: &str, span: Span) {
    out.extend([TokenTree::Ident(Ident::new(s, span))]);
}

fn p_punct(out: &mut TokenStream, c: char, sp: Spacing, span: Span) {
    let mut p = Punct::new(c, sp);
    p.set_span(span);
    out.extend([TokenTree::Punct(p)]);
}

fn p_colon2(out: &mut TokenStream, span: Span) {
    p_punct(out, ':', Spacing::Joint, span);
    p_punct(out, ':', Spacing::Alone, span);
}

fn p_path(out: &mut TokenStream, segs: &[&str], span: Span) {
    for seg in segs {
        p_colon2(out, span);
        p_ident(out, seg, span);
    }
}

fn p_str(out: &mut TokenStream, s: &str, span: Span) {
    let mut lit = Literal::string(s);
    lit.set_span(span);
    out.extend([TokenTree::Literal(lit)]);
}

fn p_group(out: &mut TokenStream, delim: Delimiter, inner: TokenStream, span: Span) {
    let mut g = Group::new(delim, inner);
    g.set_span(span);
    out.extend([TokenTree::Group(g)]);
}

fn p_ref(out: &mut TokenStream, inner: TokenStream, span: Span) {
    p_punct(out, '&', Spacing::Alone, span);
    out.extend(inner);
}

fn is_id(tt: Option<&TokenTree>, name: &str) -> bool {
    matches!(tt, Some(TokenTree::Ident(id)) if id_eq(id, name))
}

fn id_eq(id: &Ident, name: &str) -> bool {
    let mut tmp = SmallStr::<64>::new();
    let _ = write!(tmp, "{id}");
    tmp.as_str() == name
}

fn is_p(tt: Option<&TokenTree>, ch: char) -> bool {
    matches!(tt, Some(TokenTree::Punct(p)) if p.as_char() == ch)
}

fn is_jp(tt: Option<&TokenTree>, ch: char) -> bool {
    matches!(tt, Some(TokenTree::Punct(p)) if p.as_char() == ch && p.spacing() == Spacing::Joint)
}

fn map_ir_ty(name: &str, span: Span) -> TokenStream {
    let mut ts = TokenStream::new();
    let variant = match name {
        "bool" => "Bool",
        "f32" => "F32",
        "i32" => "I32",
        "u32" => "U32",
        "Vec2" => "Vec2",
        "Vec3" => "Vec3",
        "Vec4" => "Vec4",
        "UVec2" => "UVec2",
        "UVec3" => "UVec3",
        "UVec4" => "UVec4",
        "IVec2" => "IVec2",
        "IVec3" => "IVec3",
        "IVec4" => "IVec4",
        "Mat2" => "Mat2",
        "Mat3" => "Mat3",
        "Mat4" => "Mat4",
        "" | "()" => "Void",
        other => {
            p_path(&mut ts, &["gpu", "emit", "IrTy", "Struct"], span);
            let mut inner = TokenStream::new();
            p_str(&mut inner, other, span);
            p_group(&mut ts, Delimiter::Parenthesis, inner, span);
            return ts;
        }
    };
    p_path(&mut ts, &["gpu", "emit", "IrTy", variant], span);
    ts
}

fn compile_error_ts(msg: &str, span: Span) -> TokenStream {
    let mut out = TokenStream::new();
    p_path(&mut out, &["core", "compile_error"], span);
    p_punct(&mut out, '!', Spacing::Alone, span);
    let mut inner = TokenStream::new();
    p_str(&mut inner, msg, span);
    p_group(&mut out, Delimiter::Parenthesis, inner, span);
    p_punct(&mut out, ';', Spacing::Alone, span);
    out
}

fn parse_dec_u32(raw: &str) -> Option<u32> {
    let s = raw
        .strip_suffix("usize")
        .or_else(|| raw.strip_suffix("u32"))
        .unwrap_or(raw);
    if s.is_empty() {
        return None;
    }
    let mut val: u32 = 0;
    let mut saw_digit = false;
    for b in s.bytes() {
        if b == b'_' {
            continue;
        }
        if !b.is_ascii_digit() {
            return None;
        }
        saw_digit = true;
        val = val.checked_mul(10)?.checked_add(u32::from(b - b'0'))?;
    }
    saw_digit.then_some(val)
}

/// Iteratively lower a field type slice (supporting plain types, paths, and nested `[T; N]`
/// fixed-size arrays) into a `::gpu::emit::IrTy` expression. Never silently drops unknown syntax.
fn lower_field_ir_ty<const N: usize>(
    toks: &TokBuf<N>,
    start: usize,
    end: usize,
    span: Span,
) -> Result<TokenStream, SmallStr<128>> {
    let mut init_stream = TokenStream::new();
    let mut idx = start;
    while idx < end {
        if let Some(tt) = toks.get(idx) {
            reemit_tt(&mut init_stream, tt);
        }
        idx += 1;
    }
    let mut cur = TokBuf::<64>::from_stream(init_stream);
    let mut arr_lens: [Option<TokenStream>; 8] = [const { None }; 8];
    let mut depth: usize = 0;

    loop {
        if cur.len == 0 {
            let mut e = SmallStr::<128>::new();
            e.push_str("missing field type");
            return Err(e);
        }
        if cur.len == 1 {
            if let Some(TokenTree::Group(g)) = cur.get(0) {
                if g.delimiter() == Delimiter::Bracket {
                    if depth >= 8 {
                        let mut e = SmallStr::<128>::new();
                        e.push_str("fixed array nesting exceeds max depth 8");
                        return Err(e);
                    }
                    let inner = TokBuf::<64>::from_stream(g.stream());
                    let mut semi_pos: Option<usize> = None;
                    let mut k = 0usize;
                    while k < inner.len {
                        if is_p(inner.get(k), ';') {
                            semi_pos = Some(k);
                            break;
                        }
                        k += 1;
                    }
                    let Some(semi) = semi_pos else {
                        let mut e = SmallStr::<128>::new();
                        e.push_str("expected fixed-size array `[T; N]` (missing `; N`)");
                        return Err(e);
                    };
                    if semi == 0 || semi + 1 >= inner.len {
                        let mut e = SmallStr::<128>::new();
                        e.push_str("expected fixed-size array `[T; N]` with element type and length");
                        return Err(e);
                    }
                    let len_count = inner.len - (semi + 1);
                    let mut len_ts = TokenStream::new();
                    if len_count == 1 {
                        if let Some(TokenTree::Literal(lit)) = inner.get(semi + 1) {
                            let mut ls = SmallStr::<64>::new();
                            let _ = write!(ls, "{lit}");
                            if let Some(n) = parse_dec_u32(ls.as_str()) {
                                let mut ulit = Literal::u32_unsuffixed(n);
                                ulit.set_span(lit.span());
                                len_ts.extend([TokenTree::Literal(ulit)]);
                            } else {
                                if let Some(tt) = inner.get(semi + 1) {
                                    reemit_tt(&mut len_ts, tt);
                                }
                                p_ident(&mut len_ts, "as", span);
                                p_ident(&mut len_ts, "u32", span);
                            }
                        } else if let Some(tt) = inner.get(semi + 1) {
                            reemit_tt(&mut len_ts, tt);
                            p_ident(&mut len_ts, "as", span);
                            p_ident(&mut len_ts, "u32", span);
                        }
                    } else {
                        let mut expr_inner = TokenStream::new();
                        let mut m = semi + 1;
                        while m < inner.len {
                            if let Some(tt) = inner.get(m) {
                                reemit_tt(&mut expr_inner, tt);
                            }
                            m += 1;
                        }
                        p_group(&mut len_ts, Delimiter::Parenthesis, expr_inner, span);
                        p_ident(&mut len_ts, "as", span);
                        p_ident(&mut len_ts, "u32", span);
                    }
                    if let Some(slot) = arr_lens.get_mut(depth) {
                        *slot = Some(len_ts);
                        depth += 1;
                    }
                    let mut elem_stream = TokenStream::new();
                    let mut m = 0usize;
                    while m < semi {
                        if let Some(tt) = inner.get(m) {
                            reemit_tt(&mut elem_stream, tt);
                        }
                        m += 1;
                    }
                    cur = TokBuf::<64>::from_stream(elem_stream);
                    continue;
                }
                let mut e = SmallStr::<128>::new();
                e.push_str("unsupported grouped field type in ShaderStruct (expected scalar, vector, matrix, struct, or `[T; N]`)");
                return Err(e);
            }
        }

        // Expect a plain identifier or `::`-separated path.
        let mut ty_str = SmallStr::<64>::new();
        let mut k = 0usize;
        while k < cur.len {
            match cur.get(k) {
                Some(TokenTree::Ident(tid)) => {
                    ty_str = SmallStr::new();
                    let _ = write!(ty_str, "{tid}");
                }
                Some(TokenTree::Punct(p)) if p.as_char() == ':' => {}
                Some(TokenTree::Group(_) | TokenTree::Literal(_) | TokenTree::Punct(_)) | None => {
                    let mut e = SmallStr::<128>::new();
                    e.push_str("unsupported field type syntax in ShaderStruct (expected scalar, vector, matrix, struct, or `[T; N]`)");
                    return Err(e);
                }
            }
            k += 1;
        }
        if ty_str.as_str().is_empty() {
            let mut e = SmallStr::<128>::new();
            e.push_str("missing type identifier in ShaderStruct field");
            return Err(e);
        }

        let mut ty_ts = map_ir_ty(ty_str.as_str(), span);
        while depth > 0 {
            depth -= 1;
            if let Some(len_ts) = arr_lens.get_mut(depth).and_then(Option::take) {
                let mut wrapped = TokenStream::new();
                p_path(&mut wrapped, &["gpu", "emit", "IrTy", "Array"], span);
                let mut args = TokenStream::new();
                p_ref(&mut args, ty_ts, span);
                p_punct(&mut args, ',', Spacing::Alone, span);
                args.extend(len_ts);
                p_group(&mut wrapped, Delimiter::Parenthesis, args, span);
                ty_ts = wrapped;
            }
        }
        return Ok(ty_ts);
    }
}

/// Emit `impl Name { pub const IR: ::gpu::emit::IrStruct = ...; }` for `#[derive(gpu::ShaderStruct)]`.
pub(crate) fn expand_shader_struct(input: TokenStream) -> TokenStream {
    let toks = TokBuf::<512>::from_stream(input);
    let mut pos = 0usize;
    let mut name: Option<Ident> = None;
    let mut fields_group: Option<Group> = None;

    while pos < toks.len {
        if let Some(TokenTree::Ident(id)) = toks.get(pos) {
            if id_eq(id, "struct") {
                if let Some(TokenTree::Ident(n)) = toks.get(pos + 1) {
                    let mut ns = SmallStr::<64>::new();
                    let _ = write!(ns, "{n}");
                    name = Some(Ident::new(ns.as_str(), n.span()));
                }
                let mut k = pos + 2;
                while k < toks.len {
                    if let Some(TokenTree::Group(g)) = toks.get(k) {
                        if g.delimiter() == Delimiter::Brace {
                            fields_group = Some(Group::new(Delimiter::Brace, g.stream()));
                            break;
                        }
                    }
                    k += 1;
                }
                break;
            }
        }
        pos += 1;
    }

    let Some(name_id) = name else {
        return compile_error_ts("#[derive(gpu::ShaderStruct)] requires a struct with named fields", Span::call_site());
    };
    let span = name_id.span();
    let mut name_str = SmallStr::<64>::new();
    let _ = write!(name_str, "{name_id}");

    let Some(fg) = fields_group else {
        let mut msg = SmallStr::<128>::new();
        let _ = write!(msg, "#[derive(gpu::ShaderStruct)] {}: requires named struct fields", name_str.as_str());
        return compile_error_ts(msg.as_str(), span);
    };

    let mut fields_arr = TokenStream::new();
    let ftoks = TokBuf::<512>::from_stream(fg.stream());
    let mut i = 0usize;
    while i < ftoks.len {
        // Skip attributes `#[...]` and `pub`
        if is_p(ftoks.get(i), '#') {
            i += 2;
            continue;
        }
        if is_id(ftoks.get(i), "pub") {
            i += 1;
            if matches!(ftoks.get(i), Some(TokenTree::Group(g)) if g.delimiter() == Delimiter::Parenthesis) {
                i += 1;
            }
            continue;
        }
        if let Some(TokenTree::Ident(fname)) = ftoks.get(i) {
            if is_p(ftoks.get(i + 1), ':') {
                let mut fn_str = SmallStr::<64>::new();
                let _ = write!(fn_str, "{fname}");
                let mut j = i + 2;
                while j < ftoks.len && !is_p(ftoks.get(j), ',') {
                    j += 1;
                }
                let ty_ts = match lower_field_ir_ty(&ftoks, i + 2, j, fname.span()) {
                    Ok(ts) => ts,
                    Err(reason) => {
                        let mut msg = SmallStr::<1024>::new();
                        let _ = write!(
                            msg,
                            "#[derive(gpu::ShaderStruct)] {}::{}: {}",
                            name_str.as_str(),
                            fn_str.as_str(),
                            reason.as_str()
                        );
                        return compile_error_ts(msg.as_str(), fname.span());
                    }
                };
                p_path(&mut fields_arr, &["gpu", "emit", "IrField"], fname.span());
                let mut body = TokenStream::new();
                p_ident(&mut body, "name", fname.span());
                p_punct(&mut body, ':', Spacing::Alone, fname.span());
                p_str(&mut body, fn_str.as_str(), fname.span());
                p_punct(&mut body, ',', Spacing::Alone, fname.span());
                p_ident(&mut body, "ty", fname.span());
                p_punct(&mut body, ':', Spacing::Alone, fname.span());
                body.extend(ty_ts);
                p_group(&mut fields_arr, Delimiter::Brace, body, fname.span());
                p_punct(&mut fields_arr, ',', Spacing::Alone, fname.span());
                i = j + 1;
                continue;
            }
        }
        i += 1;
    }

    let mut out = TokenStream::new();
    p_ident(&mut out, "impl", span);
    out.extend([TokenTree::Ident(name_id)]);
    let mut impl_body = TokenStream::new();
    p_ident(&mut impl_body, "pub", span);
    p_ident(&mut impl_body, "const", span);
    p_ident(&mut impl_body, "IR", span);
    p_punct(&mut impl_body, ':', Spacing::Alone, span);
    p_path(&mut impl_body, &["gpu", "emit", "IrStruct"], span);
    p_punct(&mut impl_body, '=', Spacing::Alone, span);
    p_path(&mut impl_body, &["gpu", "emit", "IrStruct"], span);
    let mut st = TokenStream::new();
    p_ident(&mut st, "name", span);
    p_punct(&mut st, ':', Spacing::Alone, span);
    p_str(&mut st, name_str.as_str(), span);
    p_punct(&mut st, ',', Spacing::Alone, span);
    p_ident(&mut st, "fields", span);
    p_punct(&mut st, ':', Spacing::Alone, span);
    p_punct(&mut st, '&', Spacing::Alone, span);
    p_group(&mut st, Delimiter::Bracket, fields_arr, span);
    p_group(&mut impl_body, Delimiter::Brace, st, span);
    p_punct(&mut impl_body, ';', Spacing::Alone, span);
    p_group(&mut out, Delimiter::Brace, impl_body, span);
    out
}

/// Emit `pub const IR_BODY: &'static [::gpu::emit::IrStmt<'static>] = &[...];` for an entry body.
pub(crate) fn emit_ir_body_const(
    body_stream: TokenStream,
    vertex_fn_name: Option<&str>,
    span: Span,
) -> TokenStream {
    let mut vs_out = SmallStr::<80>::new();
    let vs_ref = match vertex_fn_name {
        Some(n) => {
            let _ = write!(vs_out, "{n}_out");
            Some(vs_out.as_str())
        }
        None => None,
    };
    let lowered = lower_block(body_stream, vs_ref, true, span);
    let mut out = TokenStream::new();
    p_ident(&mut out, "pub", span);
    p_ident(&mut out, "const", span);
    p_ident(&mut out, "IR_BODY", span);
    p_punct(&mut out, ':', Spacing::Alone, span);
    p_punct(&mut out, '&', Spacing::Alone, span);
    p_punct(&mut out, '\'', Spacing::Joint, span);
    p_ident(&mut out, "static", span);
    let mut slice_ty = TokenStream::new();
    p_path(&mut slice_ty, &["gpu", "emit", "IrStmt"], span);
    p_punct(&mut slice_ty, '<', Spacing::Alone, span);
    p_punct(&mut slice_ty, '\'', Spacing::Joint, span);
    p_ident(&mut slice_ty, "static", span);
    p_punct(&mut slice_ty, '>', Spacing::Alone, span);
    p_group(&mut out, Delimiter::Bracket, slice_ty, span);
    p_punct(&mut out, '=', Spacing::Alone, span);
    p_punct(&mut out, '&', Spacing::Alone, span);
    p_group(&mut out, Delimiter::Bracket, lowered, span);
    p_punct(&mut out, ';', Spacing::Alone, span);
    out
}

/// Emit `#[gpu::helper]` companion module `pub mod <name> { pub const IR: ::gpu::emit::IrFn<'static> = ...; }`.
pub(crate) fn expand_helper(item: TokenStream) -> TokenStream {
    let mut out = TokenStream::new();
    let toks = TokBuf::<512>::from_stream(item);
    // Re-emit original function verbatim AND find fn name, params, ret, body.
    let mut fn_pos = 0usize;
    let mut i = 0usize;
    while i < toks.len {
        if let Some(tt) = toks.get(i) {
            // Re-emit without `.clone()` via TokenTree match:
            reemit_tt(&mut out, tt);
            if is_id(Some(tt), "fn") && fn_pos == 0 {
                fn_pos = i;
            }
        }
        i += 1;
    }

    let Some(TokenTree::Ident(name_id)) = toks.get(fn_pos + 1) else {
        return out;
    };
    let span = name_id.span();
    let mut fn_name = SmallStr::<64>::new();
    let _ = write!(fn_name, "{name_id}");

    let mut params_ts = TokenStream::new();
    if let Some(TokenTree::Group(pg)) = toks.get(fn_pos + 2) {
        let ptoks = TokBuf::<128>::from_stream(pg.stream());
        let mut k = 0usize;
        while k < ptoks.len {
            if let Some(TokenTree::Ident(pid)) = ptoks.get(k) {
                if is_p(ptoks.get(k + 1), ':') {
                    let mut pname = SmallStr::<64>::new();
                    let _ = write!(pname, "{pid}");
                    let mut ty_name = SmallStr::<64>::new();
                    let mut j = k + 2;
                    while j < ptoks.len && !is_p(ptoks.get(j), ',') {
                        if let Some(TokenTree::Ident(tid)) = ptoks.get(j) {
                            ty_name = SmallStr::new();
                            let _ = write!(ty_name, "{tid}");
                        }
                        j += 1;
                    }
                    p_path(&mut params_ts, &["gpu", "emit", "IrFnParam"], pid.span());
                    let mut pbody = TokenStream::new();
                    p_ident(&mut pbody, "name", pid.span());
                    p_punct(&mut pbody, ':', Spacing::Alone, pid.span());
                    p_str(&mut pbody, pname.as_str(), pid.span());
                    p_punct(&mut pbody, ',', Spacing::Alone, pid.span());
                    p_ident(&mut pbody, "ty", pid.span());
                    p_punct(&mut pbody, ':', Spacing::Alone, pid.span());
                    pbody.extend(map_ir_ty(ty_name.as_str(), pid.span()));
                    p_group(&mut params_ts, Delimiter::Brace, pbody, pid.span());
                    p_punct(&mut params_ts, ',', Spacing::Alone, pid.span());
                    k = j + 1;
                    continue;
                }
            }
            k += 1;
        }
    }

    let mut ret_ty = SmallStr::<64>::new();
    let mut body_stream = TokenStream::new();
    let mut k = fn_pos + 3;
    while k < toks.len {
        if let Some(TokenTree::Group(g)) = toks.get(k) {
            if g.delimiter() == Delimiter::Brace {
                body_stream = g.stream();
                break;
            }
        }
        if let Some(TokenTree::Ident(tid)) = toks.get(k) {
            ret_ty = SmallStr::new();
            let _ = write!(ret_ty, "{tid}");
        }
        k += 1;
    }

    let lowered = lower_block(body_stream, None, true, span);

    p_ident(&mut out, "pub", span);
    p_ident(&mut out, "mod", span);
    p_ident(&mut out, fn_name.as_str(), span);

    let mut mbody = TokenStream::new();
    p_ident(&mut mbody, "pub", span);
    p_ident(&mut mbody, "const", span);
    p_ident(&mut mbody, "IR", span);
    p_punct(&mut mbody, ':', Spacing::Alone, span);
    p_path(&mut mbody, &["gpu", "emit", "IrFn"], span);
    p_punct(&mut mbody, '<', Spacing::Alone, span);
    p_punct(&mut mbody, '\'', Spacing::Joint, span);
    p_ident(&mut mbody, "static", span);
    p_punct(&mut mbody, '>', Spacing::Alone, span);
    p_punct(&mut mbody, '=', Spacing::Alone, span);
    p_path(&mut mbody, &["gpu", "emit", "IrFn"], span);
    let mut fbody = TokenStream::new();
    p_ident(&mut fbody, "name", span);
    p_punct(&mut fbody, ':', Spacing::Alone, span);
    p_str(&mut fbody, fn_name.as_str(), span);
    p_punct(&mut fbody, ',', Spacing::Alone, span);
    p_ident(&mut fbody, "params", span);
    p_punct(&mut fbody, ':', Spacing::Alone, span);
    p_punct(&mut fbody, '&', Spacing::Alone, span);
    p_group(&mut fbody, Delimiter::Bracket, params_ts, span);
    p_punct(&mut fbody, ',', Spacing::Alone, span);
    p_ident(&mut fbody, "ret", span);
    p_punct(&mut fbody, ':', Spacing::Alone, span);
    fbody.extend(map_ir_ty(ret_ty.as_str(), span));
    p_punct(&mut fbody, ',', Spacing::Alone, span);
    p_ident(&mut fbody, "body", span);
    p_punct(&mut fbody, ':', Spacing::Alone, span);
    p_punct(&mut fbody, '&', Spacing::Alone, span);
    p_group(&mut fbody, Delimiter::Bracket, lowered, span);
    p_group(&mut mbody, Delimiter::Brace, fbody, span);
    p_punct(&mut mbody, ';', Spacing::Alone, span);

    p_group(&mut out, Delimiter::Brace, mbody, span);
    out
}

fn reemit_tt(out: &mut TokenStream, tt: &TokenTree) {
    match tt {
        TokenTree::Ident(id) => {
            let mut s = SmallStr::<64>::new();
            let _ = write!(s, "{id}");
            out.extend([TokenTree::Ident(Ident::new(s.as_str(), id.span()))]);
        }
        TokenTree::Punct(p) => {
            let mut np = Punct::new(p.as_char(), p.spacing());
            np.set_span(p.span());
            out.extend([TokenTree::Punct(np)]);
        }
        TokenTree::Literal(lit) => {
            let mut s = SmallStr::<128>::new();
            let _ = write!(s, "{lit}");
            out.extend(s.as_str().parse::<TokenStream>().expect("invalid GPU IR literal"));
        }
        TokenTree::Group(g) => {
            let mut ng = Group::new(g.delimiter(), g.stream());
            ng.set_span(g.span());
            out.extend([TokenTree::Group(ng)]);
        }
    }
}

// =============================================================================
// Iterative Block & Statement Lowerer (Zero Recursion!)
// =============================================================================

enum BlockParent {
    Root,
    Inline,
    IfThen {
        cond: TokenStream,
        else_stream: Option<TokenStream>,
        span: Span,
    },
    IfElse {
        cond: TokenStream,
        then_body: TokenStream,
        span: Span,
    },
    While {
        cond: TokenStream,
        span: Span,
    },
    ForRange {
        var: SmallStr<64>,
        start: TokenStream,
        end: TokenStream,
        span: Span,
    },
    Match {
        scrut_var: SmallStr<64>,
        cur_cond: Option<TokenStream>,
        arms: [Option<(Option<TokenStream>, TokenStream)>; 16],
        arm_count: usize,
        remaining: TokenStream,
        span: Span,
    },
}

struct BlockFrame {
    toks: TokBuf<8192>,
    pos: usize,
    out: TokenStream,
    is_fn_root: bool,
    parent: BlockParent,
}

/// At an '=' token, return the width of the adjacent operator on the left and its IR
/// operation. Comparisons are not assignments. Joint punctuation on the right may
/// just be a unary operator, as in x=-y.
fn assignment_op(before: Option<char>, prev: Option<char>, eq_next: bool) -> Option<(usize, Option<&'static str>)> {
    if eq_next {
        return None;
    }
    let op = match prev {
        Some('<') if before == Some('<') => return Some((2, Some("Shl"))),
        Some('>') if before == Some('>') => return Some((2, Some("Shr"))),
        Some('=' | '!' | '<' | '>') => return None,
        Some('+') => "Add",
        Some('-') => "Sub",
        Some('*') => "Mul",
        Some('/') => "Div",
        Some('%') => "Rem",
        Some('|') => "BitOr",
        Some('&') => "BitAnd",
        Some('^') => "BitXor",
        Some(_) | None => return Some((0, None)),
    };
    Some((1, Some(op)))
}

fn lower_block(
    root_stream: TokenStream,
    vertex_out_struct: Option<&str>,
    is_fn_root: bool,
    root_span: Span,
) -> TokenStream {
    let mut stack: [Option<BlockFrame>; 12] = [const { None }; 12];
    stack[0] = Some(BlockFrame {
        toks: TokBuf::from_stream(root_stream),
        pos: 0,
        out: TokenStream::new(),
        is_fn_root,
        parent: BlockParent::Root,
    });
    let mut top: usize = 0;
    let mut match_counter: u32 = 0;

    loop {
        let finished = match stack.get(top).and_then(Option::as_ref) {
            Some(f) => f.pos >= f.toks.len,
            None => return TokenStream::new(),
        };

        if finished {
            let Some(frame) = stack.get_mut(top).and_then(Option::take) else {
                return TokenStream::new();
            };
            match frame.parent {
                BlockParent::Root => return frame.out,
                BlockParent::Inline => {
                    top = top.saturating_sub(1);
                    if let Some(parent_f) = stack.get_mut(top).and_then(Option::as_mut) {
                        parent_f.out.extend(frame.out);
                    }
                }
                BlockParent::IfThen { cond, else_stream, span } => {
                    if let Some(es) = else_stream {
                        if let Some(slot) = stack.get_mut(top) {
                            *slot = Some(BlockFrame {
                                toks: TokBuf::from_stream(es),
                                pos: 0,
                                out: TokenStream::new(),
                                is_fn_root: false,
                                parent: BlockParent::IfElse { cond, then_body: frame.out, span },
                            });
                            continue;
                        }
                    }
                    top = top.saturating_sub(1);
                    if let Some(parent_f) = stack.get_mut(top).and_then(Option::as_mut) {
                        emit_if_stmt(&mut parent_f.out, cond, frame.out, TokenStream::new(), span);
                    }
                }
                BlockParent::IfElse { cond, then_body, span } => {
                    top = top.saturating_sub(1);
                    if let Some(parent_f) = stack.get_mut(top).and_then(Option::as_mut) {
                        emit_if_stmt(&mut parent_f.out, cond, then_body, frame.out, span);
                    }
                }
                BlockParent::While { cond, span } => {
                    top = top.saturating_sub(1);
                    if let Some(parent_f) = stack.get_mut(top).and_then(Option::as_mut) {
                        emit_while_stmt(&mut parent_f.out, cond, frame.out, span);
                    }
                }
                BlockParent::ForRange { var, start, end, span } => {
                    top = top.saturating_sub(1);
                    if let Some(parent_f) = stack.get_mut(top).and_then(Option::as_mut) {
                        emit_for_stmt(&mut parent_f.out, var.as_str(), start, end, frame.out, span);
                    }
                }
                BlockParent::Match { scrut_var, cur_cond, mut arms, mut arm_count, remaining, span } => {
                    put(&mut arms, arm_count, (cur_cond, frame.out), "GPU IR match arm limit exceeded");
                    arm_count += 1;
                    if !remaining.is_empty() {
                        if let Some((next_cond, next_body, next_rest)) =
                            next_match_arm(remaining, scrut_var.as_str(), span)
                        {
                            if let Some(slot) = stack.get_mut(top) {
                                *slot = Some(BlockFrame {
                                    toks: TokBuf::from_stream(next_body),
                                    pos: 0,
                                    out: TokenStream::new(),
                                    is_fn_root: false,
                                    parent: BlockParent::Match {
                                        scrut_var,
                                        cur_cond: next_cond,
                                        arms,
                                        arm_count,
                                        remaining: next_rest,
                                        span,
                                    },
                                });
                                continue;
                            }
                        }
                    }
                    let mut acc = TokenStream::new();
                    let mut k = arm_count;
                    while k > 0 {
                        k -= 1;
                        if let Some((cond_opt, body_ts)) = arms.get_mut(k).and_then(Option::take) {
                            match cond_opt {
                                None => {
                                    acc = body_ts;
                                }
                                Some(cond_ts) => {
                                    let mut wrapped = TokenStream::new();
                                    emit_if_stmt(&mut wrapped, cond_ts, body_ts, acc, span);
                                    acc = wrapped;
                                }
                            }
                        }
                    }
                    top = top.saturating_sub(1);
                    if let Some(parent_f) = stack.get_mut(top).and_then(Option::as_mut) {
                        parent_f.out.extend(acc);
                    }
                }
            }
            continue;
        }

        // Process next statement in stack[top]
        let mut push_frame: Option<BlockFrame> = None;
        if let Some(f) = stack.get_mut(top).and_then(Option::as_mut) {
            let p = f.pos;
            if is_p(f.toks.get(p), ';') {
                f.pos += 1;
                continue;
            }
            // `let [mut] name [: Ty] = expr;` (including `let mut name [: [T; N]] = workgroup_shared[::<T, N>]();`)
            if is_id(f.toks.get(p), "let") {
                let mut cur = p + 1;
                let mutable = is_id(f.toks.get(cur), "mut");
                if mutable {
                    cur += 1;
                }
                let mut var_name = SmallStr::<64>::new();
                let mut sp = root_span;
                if let Some(TokenTree::Ident(id)) = f.toks.get(cur) {
                    let _ = write!(var_name, "{id}");
                    sp = id.span();
                    cur += 1;
                }
                let mut ty_opt: Option<SmallStr<64>> = None;
                let mut ty_start = cur;
                let mut ty_end = cur;
                if is_p(f.toks.get(cur), ':') {
                    cur += 1;
                    ty_start = cur;
                    let mut tname = SmallStr::<64>::new();
                    while cur < f.toks.len && !is_p(f.toks.get(cur), '=') && !is_p(f.toks.get(cur), ';') {
                        if let Some(TokenTree::Ident(tid)) = f.toks.get(cur) {
                            tname = SmallStr::new();
                            let _ = write!(tname, "{tid}");
                        }
                        cur += 1;
                    }
                    ty_end = cur;
                    if !tname.as_str().is_empty() {
                        ty_opt = Some(tname);
                    }
                }
                if is_p(f.toks.get(cur), '=') {
                    cur += 1;
                }
                let expr_start = cur;
                while cur < f.toks.len && !is_p(f.toks.get(cur), ';') {
                    cur += 1;
                }
                if !try_emit_workgroup_shared(
                    &mut f.out,
                    var_name.as_str(),
                    &f.toks,
                    ty_start..ty_end,
                    expr_start..cur,
                    sp,
                ) {
                    let init = lower_expr_range(&f.toks, expr_start, cur, sp);
                    emit_let_stmt(&mut f.out, var_name.as_str(), ty_opt.as_ref().map(SmallStr::as_str), mutable, init, sp);
                }
                f.pos = if cur < f.toks.len { cur + 1 } else { cur };
                continue;
            }
            // `if cond { ... } [else { ... } | else if ...]`
            if is_id(f.toks.get(p), "if") {
                let sp = f.toks.get(p).map_or(root_span, TokenTree::span);
                let mut cur = p + 1;
                while cur < f.toks.len {
                    if matches!(f.toks.get(cur), Some(TokenTree::Group(g)) if g.delimiter() == Delimiter::Brace) {
                        break;
                    }
                    cur += 1;
                }
                let cond = lower_expr_range(&f.toks, p + 1, cur, sp);
                let then_stream = match f.toks.get(cur) {
                    Some(TokenTree::Group(g)) => g.stream(),
                    Some(TokenTree::Ident(_) | TokenTree::Literal(_) | TokenTree::Punct(_)) | None => TokenStream::new(),
                };
                cur += 1;
                let mut else_stream: Option<TokenStream> = None;
                if is_id(f.toks.get(cur), "else") {
                    cur += 1;
                    if let Some(TokenTree::Group(eg)) = f.toks.get(cur) {
                        if eg.delimiter() == Delimiter::Brace {
                            else_stream = Some(eg.stream());
                            cur += 1;
                        }
                    } else if is_id(f.toks.get(cur), "if") {
                        // Collect `if ... { ... } [else ...]` as a sub-block stream!
                        let mut es = TokenStream::new();
                        let start_e = cur;
                        // Scan until after final else brace
                        while cur < f.toks.len {
                            if let Some(tt) = f.toks.get(cur) {
                                reemit_tt(&mut es, tt);
                                if matches!(tt, TokenTree::Group(g) if g.delimiter() == Delimiter::Brace)
                                    && !is_id(f.toks.get(cur + 1), "else")
                                {
                                    cur += 1;
                                    break;
                                }
                            }
                            cur += 1;
                        }
                        if cur > start_e {
                            else_stream = Some(es);
                        }
                    }
                }
                f.pos = cur;
                push_frame = Some(BlockFrame {
                    toks: TokBuf::from_stream(then_stream),
                    pos: 0,
                    out: TokenStream::new(),
                    is_fn_root: false,
                    parent: BlockParent::IfThen { cond, else_stream, span: sp },
                });
            } else if is_id(f.toks.get(p), "while") {
                let sp = f.toks.get(p).map_or(root_span, TokenTree::span);
                let mut cur = p + 1;
                while cur < f.toks.len {
                    if matches!(f.toks.get(cur), Some(TokenTree::Group(g)) if g.delimiter() == Delimiter::Brace) {
                        break;
                    }
                    cur += 1;
                }
                let cond = lower_expr_range(&f.toks, p + 1, cur, sp);
                let body_stream = match f.toks.get(cur) {
                    Some(TokenTree::Group(g)) => g.stream(),
                    Some(TokenTree::Ident(_) | TokenTree::Literal(_) | TokenTree::Punct(_)) | None => TokenStream::new(),
                };
                f.pos = cur + 1;
                push_frame = Some(BlockFrame {
                    toks: TokBuf::from_stream(body_stream),
                    pos: 0,
                    out: TokenStream::new(),
                    is_fn_root: false,
                    parent: BlockParent::While { cond, span: sp },
                });
            } else if is_id(f.toks.get(p), "for") {
                let sp = f.toks.get(p).map_or(root_span, TokenTree::span);
                let mut vname = SmallStr::<64>::new();
                if let Some(TokenTree::Ident(vid)) = f.toks.get(p + 1) {
                    let _ = write!(vname, "{vid}");
                }
                // `for v in start..end { ... }`
                let mut cur = p + 2;
                if is_id(f.toks.get(cur), "in") {
                    cur += 1;
                }
                let start_pos = cur;
                let mut dots = cur;
                while cur < f.toks.len {
                    if is_jp(f.toks.get(cur), '.') && is_p(f.toks.get(cur + 1), '.') {
                        dots = cur;
                        cur += 2;
                        break;
                    }
                    cur += 1;
                }
                let end_start = cur;
                while cur < f.toks.len {
                    if matches!(f.toks.get(cur), Some(TokenTree::Group(g)) if g.delimiter() == Delimiter::Brace) {
                        break;
                    }
                    cur += 1;
                }
                let start_e = lower_expr_range(&f.toks, start_pos, dots, sp);
                let end_e = lower_expr_range(&f.toks, end_start, cur, sp);
                let body_stream = match f.toks.get(cur) {
                    Some(TokenTree::Group(g)) => g.stream(),
                    Some(TokenTree::Ident(_) | TokenTree::Literal(_) | TokenTree::Punct(_)) | None => TokenStream::new(),
                };
                f.pos = cur + 1;
                push_frame = Some(BlockFrame {
                    toks: TokBuf::from_stream(body_stream),
                    pos: 0,
                    out: TokenStream::new(),
                    is_fn_root: false,
                    parent: BlockParent::ForRange { var: vname, start: start_e, end: end_e, span: sp },
                });
            } else if is_id(f.toks.get(p), "match") {
                let sp = f.toks.get(p).map_or(root_span, TokenTree::span);
                let mut cur = p + 1;
                while cur < f.toks.len {
                    if matches!(f.toks.get(cur), Some(TokenTree::Group(g)) if g.delimiter() == Delimiter::Brace) {
                        break;
                    }
                    cur += 1;
                }
                let arms_stream = match f.toks.get(cur) {
                    Some(TokenTree::Group(g)) => g.stream(),
                    Some(TokenTree::Ident(_) | TokenTree::Literal(_) | TokenTree::Punct(_)) | None => TokenStream::new(),
                };
                let next_pos = if is_p(f.toks.get(cur + 1), ';') { cur + 2 } else { cur + 1 };
                let mut scrut_var = SmallStr::<64>::new();
                if let (true, Some(TokenTree::Ident(id))) = (cur == p + 2, f.toks.get(p + 1)) {
                    let _ = write!(scrut_var, "{id}");
                } else {
                    let _ = write!(scrut_var, "_m{match_counter}");
                    match_counter = match_counter.wrapping_add(1);
                    let scrut_expr = lower_expr_range(&f.toks, p + 1, cur, sp);
                    emit_let_stmt(&mut f.out, scrut_var.as_str(), None, false, scrut_expr, sp);
                }
                f.pos = next_pos;
                if let Some((first_cond, first_body, rest)) =
                    next_match_arm(arms_stream, scrut_var.as_str(), sp)
                {
                    push_frame = Some(BlockFrame {
                        toks: TokBuf::from_stream(first_body),
                        pos: 0,
                        out: TokenStream::new(),
                        is_fn_root: false,
                        parent: BlockParent::Match {
                            scrut_var,
                            cur_cond: first_cond,
                            arms: [const { None }; 16],
                            arm_count: 0,
                            remaining: rest,
                            span: sp,
                        },
                    });
                } else {
                    continue;
                }
            } else if is_id(f.toks.get(p), "unsafe")
                && matches!(f.toks.get(p + 1), Some(TokenTree::Group(g)) if g.delimiter() == Delimiter::Brace)
            {
                let body_stream = match f.toks.get(p + 1) {
                    Some(TokenTree::Group(g)) => g.stream(),
                    Some(TokenTree::Ident(_) | TokenTree::Literal(_) | TokenTree::Punct(_)) | None => TokenStream::new(),
                };
                f.pos = p + 2;
                push_frame = Some(BlockFrame {
                    toks: TokBuf::from_stream(body_stream),
                    pos: 0,
                    out: TokenStream::new(),
                    is_fn_root: false,
                    parent: BlockParent::Inline,
                });
            } else if is_id(f.toks.get(p), "break") {
                let sp = f.toks.get(p).map_or(root_span, TokenTree::span);
                p_path(&mut f.out, &["gpu", "emit", "IrStmt", "Break"], sp);
                p_punct(&mut f.out, ',', Spacing::Alone, sp);
                f.pos = if is_p(f.toks.get(p + 1), ';') { p + 2 } else { p + 1 };
                continue;
            } else if is_id(f.toks.get(p), "continue") {
                let sp = f.toks.get(p).map_or(root_span, TokenTree::span);
                p_path(&mut f.out, &["gpu", "emit", "IrStmt", "Continue"], sp);
                p_punct(&mut f.out, ',', Spacing::Alone, sp);
                f.pos = if is_p(f.toks.get(p + 1), ';') { p + 2 } else { p + 1 };
                continue;
            } else if is_id(f.toks.get(p), "return") {
                let sp = f.toks.get(p).map_or(root_span, TokenTree::span);
                let mut cur = p + 1;
                while cur < f.toks.len && !is_p(f.toks.get(cur), ';') {
                    cur += 1;
                }
                emit_return_stmt(&mut f.out, &f.toks, p + 1, cur, vertex_out_struct, sp);
                f.pos = if cur < f.toks.len { cur + 1 } else { cur };
                continue;
            } else {
                // Assignment, compound assignment, discard/barrier call, or trailing return expression.
                let sp = f.toks.get(p).map_or(root_span, TokenTree::span);
                let mut cur = p;
                let mut assign_pos: Option<(usize, usize, Option<&'static str>)> = None;
                while cur < f.toks.len && !is_p(f.toks.get(cur), ';') {
                    if assign_pos.is_none() {
                        if is_p(f.toks.get(cur), '=') {
                            let joint = |i| {
                                if let Some(TokenTree::Punct(punct)) = f.toks.get(i) {
                                    return (punct.spacing() == Spacing::Joint).then_some(punct.as_char());
                                }
                                None
                            };
                            let prev = if cur > p { joint(cur - 1) } else { None };
                            let before = if cur > p + 1 { joint(cur - 2) } else { None };
                            let eq_next = is_jp(f.toks.get(cur), '=') && is_p(f.toks.get(cur + 1), '=');
                            if let Some((width, op)) = assignment_op(before, prev, eq_next) {
                                assign_pos = Some((cur - width, cur + 1, op));
                            }
                        }
                    }
                    cur += 1;
                }
                let has_semi = cur < f.toks.len && is_p(f.toks.get(cur), ';');
                if let Some((ap, rhs_start, op_opt)) = assign_pos {
                    let lhs = lower_expr_range(&f.toks, p, ap, sp);
                    let rhs = lower_expr_range(&f.toks, rhs_start, cur, sp);
                    let val = match op_opt {
                        None => rhs,
                        Some(op_name) => {
                            let lhs2 = lower_expr_range(&f.toks, p, ap, sp);
                            mk_binary(op_name, lhs2, rhs, sp)
                        }
                    };
                    emit_assign_stmt(&mut f.out, lhs, val, sp);
                } else if is_id(f.toks.get(p), "discard") {
                    p_path(&mut f.out, &["gpu", "emit", "IrStmt", "Discard"], sp);
                    p_punct(&mut f.out, ',', Spacing::Alone, sp);
                } else if is_workgroup_barrier_call(&f.toks, p, cur) {
                    p_path(&mut f.out, &["gpu", "emit", "IrStmt", "WorkgroupBarrier"], sp);
                    p_punct(&mut f.out, ',', Spacing::Alone, sp);
                } else if cur == p + 4
                    && matches!(f.toks.get(p), Some(TokenTree::Ident(_)))
                    && is_p(f.toks.get(p + 1), '.')
                    && is_id(f.toks.get(p + 2), "write")
                    && matches!(f.toks.get(p + 3), Some(TokenTree::Group(g)) if g.delimiter() == Delimiter::Parenthesis)
                    && try_emit_raw_out_write(&mut f.out, &f.toks, p, sp)
                {
                    // Emitted `buf[idx] = val;`
                } else if !has_semi && f.is_fn_root {
                    emit_return_stmt(&mut f.out, &f.toks, p, cur, vertex_out_struct, sp);
                } else {
                    let e = lower_expr_range(&f.toks, p, cur, sp);
                    p_path(&mut f.out, &["gpu", "emit", "IrStmt", "Expr"], sp);
                    p_group(&mut f.out, Delimiter::Parenthesis, e, sp);
                    p_punct(&mut f.out, ',', Spacing::Alone, sp);
                }
                f.pos = if has_semi { cur + 1 } else { cur };
                continue;
            }
        }

        if let Some(nf) = push_frame {
            top += 1;
            put(&mut stack, top, nf, "GPU IR nesting limit exceeded");
        }
    }
}

/// Parses one arm (`pat [| pat ...] => { ... } | expr,`) from a `match` body stream, returning
/// `(cond_opt, arm_body_stream, remaining_stream)` where `cond_opt == None` for the `_` wildcard.
fn next_match_arm(
    stream: TokenStream,
    scrut_var: &str,
    span: Span,
) -> Option<(Option<TokenStream>, TokenStream, TokenStream)> {
    let toks = TokBuf::<8192>::from_stream(stream);
    let mut pos = 0usize;
    while pos < toks.len && is_p(toks.get(pos), ',') {
        pos += 1;
    }
    if pos >= toks.len {
        return None;
    }
    let mut arrow = pos;
    let mut found_arrow = false;
    while arrow + 1 < toks.len {
        if is_jp(toks.get(arrow), '=') && is_p(toks.get(arrow + 1), '>') {
            found_arrow = true;
            break;
        }
        arrow += 1;
    }
    if !found_arrow {
        return None;
    }

    let cond_opt = if arrow == pos + 1 && is_id(toks.get(pos), "_") {
        None
    } else {
        let mut combined: Option<TokenStream> = None;
        let mut alt_start = pos;
        let mut k = pos;
        while k <= arrow {
            let at_sep = k == arrow || (is_p(toks.get(k), '|') && !is_jp(toks.get(k), '|'));
            if at_sep {
                if k > alt_start {
                    let alt_expr = lower_expr_range(&toks, alt_start, k, span);
                    let eq_expr = mk_binary("Eq", mk_var(scrut_var, span), alt_expr, span);
                    combined = Some(match combined {
                        None => eq_expr,
                        Some(prev) => mk_binary("Or", prev, eq_expr, span),
                    });
                }
                alt_start = k + 1;
            }
            k += 1;
        }
        combined
    };

    let b_start = arrow + 2;
    let mut arm_body = TokenStream::new();
    let next;
    if let Some(TokenTree::Group(bg)) = toks.get(b_start).filter(|tt| {
        matches!(tt, TokenTree::Group(g) if g.delimiter() == Delimiter::Brace)
    }) {
        arm_body = bg.stream();
        next = if is_p(toks.get(b_start + 1), ',') { b_start + 2 } else { b_start + 1 };
    } else {
        let mut k = b_start;
        while k < toks.len && !is_p(toks.get(k), ',') {
            if let Some(tt) = toks.get(k) {
                reemit_tt(&mut arm_body, tt);
            }
            k += 1;
        }
        next = if k < toks.len { k + 1 } else { k };
    }

    let mut rest = TokenStream::new();
    let mut r = next;
    while r < toks.len {
        if let Some(tt) = toks.get(r) {
            reemit_tt(&mut rest, tt);
        }
        r += 1;
    }

    Some((cond_opt, arm_body, rest))
}

fn is_workgroup_barrier_call<const N: usize>(toks: &TokBuf<N>, start: usize, end: usize) -> bool {
    if end < start + 2 {
        return false;
    }
    let Some(TokenTree::Group(cg)) = toks.get(end - 1) else {
        return false;
    };
    if cg.delimiter() != Delimiter::Parenthesis {
        return false;
    }
    let mut k = start;
    if is_jp(toks.get(k), ':') && is_p(toks.get(k + 1), ':') {
        k += 2;
    }
    let mut last_is_barrier = false;
    while k < end - 1 {
        let Some(TokenTree::Ident(id)) = toks.get(k) else {
            return false;
        };
        last_is_barrier = id_eq(id, "workgroup_barrier");
        k += 1;
        if k < end - 1 {
            if !(is_jp(toks.get(k), ':') && is_p(toks.get(k + 1), ':')) {
                return false;
            }
            k += 2;
        }
    }
    last_is_barrier
}

fn parse_array_len_u32_ts<const N: usize>(
    toks: &TokBuf<N>,
    start: usize,
    end: usize,
    span: Span,
) -> Option<TokenStream> {
    if start >= end {
        return None;
    }
    let len_count = end - start;
    let mut len_ts = TokenStream::new();
    if len_count == 1 {
        if let Some(TokenTree::Literal(lit)) = toks.get(start) {
            let mut ls = SmallStr::<64>::new();
            let _ = write!(ls, "{lit}");
            if let Some(n) = parse_dec_u32(ls.as_str()) {
                let mut ulit = Literal::u32_unsuffixed(n);
                ulit.set_span(lit.span());
                len_ts.extend([TokenTree::Literal(ulit)]);
                return Some(len_ts);
            }
        }
        if let Some(tt) = toks.get(start) {
            reemit_tt(&mut len_ts, tt);
            p_ident(&mut len_ts, "as", span);
            p_ident(&mut len_ts, "u32", span);
            return Some(len_ts);
        }
        return None;
    }
    let mut expr_inner = TokenStream::new();
    let mut m = start;
    while m < end {
        if let Some(tt) = toks.get(m) {
            reemit_tt(&mut expr_inner, tt);
        }
        m += 1;
    }
    p_group(&mut len_ts, Delimiter::Parenthesis, expr_inner, span);
    p_ident(&mut len_ts, "as", span);
    p_ident(&mut len_ts, "u32", span);
    Some(len_ts)
}

/// Recognizes workgroup shared SRAM declarations:
/// - `let mut s_re: [f32; 128] = workgroup_shared();`
/// - `let mut s_re = workgroup_shared::<f32, 128>();`
/// (with optional `gpu::` / `crate::` / `gpu::compute::` path prefix).
/// Emits `::gpu::emit::IrStmt::SharedArray { name, elem_ty, len }`.
fn try_emit_workgroup_shared<const N: usize>(
    out: &mut TokenStream,
    var_name: &str,
    toks: &TokBuf<N>,
    ty: core::ops::Range<usize>,
    expr: core::ops::Range<usize>,
    span: Span,
) -> bool {
    let (ty_start, ty_end) = (ty.start, ty.end);
    let (expr_start, expr_end) = (expr.start, expr.end);
    if var_name.is_empty() || expr_end < expr_start + 2 {
        return false;
    }
    let Some(TokenTree::Group(call_g)) = toks.get(expr_end - 1) else {
        return false;
    };
    if call_g.delimiter() != Delimiter::Parenthesis {
        return false;
    }
    if !call_g.stream().is_empty() {
        return false;
    }

    // Walk leading path segments `[::][path::]*workgroup_shared`
    let mut k = expr_start;
    if is_jp(toks.get(k), ':') && is_p(toks.get(k + 1), ':') {
        k += 2;
    }
    let mut found_ws = false;
    while k < expr_end - 1 {
        let Some(TokenTree::Ident(id)) = toks.get(k) else {
            return false;
        };
        found_ws = id_eq(id, "workgroup_shared");
        k += 1;
        if k < expr_end - 1 {
            if is_jp(toks.get(k), ':') && is_p(toks.get(k + 1), ':') {
                k += 2;
                if found_ws && is_p(toks.get(k), '<') {
                    break;
                }
            } else {
                return false;
            }
        }
    }
    if !found_ws {
        return false;
    }

    // Extract `(elem_ty_name, len_ts)` from either turbofish `::<T, N>` or `: [T; N]`.
    let mut elem_ty_name = SmallStr::<64>::new();
    let mut len_ts_opt: Option<TokenStream> = None;

    if k < expr_end - 1 && is_p(toks.get(k), '<') {
        // Turbofish `<T, N>` ending at `>` right before `()`
        let close_pos = expr_end - 2;
        if !is_p(toks.get(close_pos), '>') || close_pos <= k + 1 {
            return false;
        }
        let mut comma_pos: Option<usize> = None;
        let mut m = k + 1;
        while m < close_pos {
            if is_p(toks.get(m), ',') {
                comma_pos = Some(m);
                break;
            }
            m += 1;
        }
        let Some(cpos) = comma_pos else {
            return false;
        };
        let mut t = k + 1;
        while t < cpos {
            if let Some(TokenTree::Ident(tid)) = toks.get(t) {
                elem_ty_name = SmallStr::new();
                let _ = write!(elem_ty_name, "{tid}");
            }
            t += 1;
        }
        len_ts_opt = parse_array_len_u32_ts(toks, cpos + 1, close_pos, span);
    } else if k == expr_end - 1 && ty_end == ty_start + 1 {
        // Type annotation `: [T; N]`
        let Some(TokenTree::Group(bg)) = toks.get(ty_start) else {
            return false;
        };
        if bg.delimiter() != Delimiter::Bracket {
            return false;
        }
        let inner = TokBuf::<64>::from_stream(bg.stream());
        let mut semi_pos: Option<usize> = None;
        let mut m = 0usize;
        while m < inner.len {
            if is_p(inner.get(m), ';') {
                semi_pos = Some(m);
                break;
            }
            m += 1;
        }
        let Some(spos) = semi_pos else {
            return false;
        };
        let mut t = 0usize;
        while t < spos {
            if let Some(TokenTree::Ident(tid)) = inner.get(t) {
                elem_ty_name = SmallStr::new();
                let _ = write!(elem_ty_name, "{tid}");
            }
            t += 1;
        }
        len_ts_opt = parse_array_len_u32_ts(&inner, spos + 1, inner.len, span);
    } else {
        return false;
    }

    if elem_ty_name.as_str().is_empty() {
        return false;
    }
    let Some(len_ts) = len_ts_opt else {
        return false;
    };

    p_path(out, &["gpu", "emit", "IrStmt", "SharedArray"], span);
    let mut b = TokenStream::new();
    p_ident(&mut b, "name", span);
    p_punct(&mut b, ':', Spacing::Alone, span);
    p_str(&mut b, var_name, span);
    p_punct(&mut b, ',', Spacing::Alone, span);
    p_ident(&mut b, "elem_ty", span);
    p_punct(&mut b, ':', Spacing::Alone, span);
    b.extend(map_ir_ty(elem_ty_name.as_str(), span));
    p_punct(&mut b, ',', Spacing::Alone, span);
    p_ident(&mut b, "len", span);
    p_punct(&mut b, ':', Spacing::Alone, span);
    b.extend(len_ts);
    p_group(out, Delimiter::Brace, b, span);
    p_punct(out, ',', Spacing::Alone, span);
    true
}

fn try_emit_raw_out_write<const N: usize>(
    out: &mut TokenStream,
    toks: &TokBuf<N>,
    p: usize,
    span: Span,
) -> bool {
    let Some(TokenTree::Ident(buf_id)) = toks.get(p) else {
        return false;
    };
    let Some(TokenTree::Group(ag)) = toks.get(p + 3) else {
        return false;
    };
    let atoks = TokBuf::<512>::from_stream(ag.stream());
    // Must not start with `&` (which is `compute::Out::write(&t, val)`, not `RawOut::write(idx, val)`).
    if is_p(atoks.get(0), '&') {
        return false;
    }
    let alen = if atoks.len > 0 && is_p(atoks.get(atoks.len - 1), ',') {
        atoks.len - 1
    } else {
        atoks.len
    };
    let mut comma: Option<usize> = None;
    let mut i = 0usize;
    while i < alen {
        if is_p(atoks.get(i), ',') {
            if comma.is_some() {
                return false;
            }
            comma = Some(i);
        }
        i += 1;
    }
    let Some(cpos) = comma else {
        return false;
    };
    if cpos == 0 || cpos + 1 >= alen {
        return false;
    }
    let mut buf_name = SmallStr::<64>::new();
    let _ = write!(buf_name, "{buf_id}");
    let idx_e = lower_expr_range(&atoks, 0, cpos, span);
    let val_e = lower_expr_range(&atoks, cpos + 1, alen, span);
    let target = mk_index(mk_var(buf_name.as_str(), span), idx_e, span);
    emit_assign_stmt(out, target, val_e, span);
    true
}

fn emit_return_stmt<const N: usize>(
    out: &mut TokenStream,
    toks: &TokBuf<N>,
    start: usize,
    end: usize,
    vertex_out_struct: Option<&str>,
    span: Span,
) {
    if start >= end {
        p_path(out, &["gpu", "emit", "IrStmt", "Return"], span);
        let mut inner = TokenStream::new();
        p_ident(&mut inner, "None", span);
        p_group(out, Delimiter::Parenthesis, inner, span);
        p_punct(out, ',', Spacing::Alone, span);
        return;
    }
    // Vertex struct return: `SlugSiteVaryings { pos: Position(...), uv: ..., ... }`
    if let Some(vs_out) = vertex_out_struct {
        if let (Some(TokenTree::Ident(_)), Some(TokenTree::Group(fg))) = (toks.get(start), toks.get(start + 1)) {
            if fg.delimiter() == Delimiter::Brace {
                let mut init_c = TokenStream::new();
                p_path(&mut init_c, &["gpu", "emit", "IrExpr", "Construct"], span);
                let mut cargs = TokenStream::new();
                cargs.extend(map_ir_ty(vs_out, span));
                p_punct(&mut cargs, ',', Spacing::Alone, span);
                p_punct(&mut cargs, '&', Spacing::Alone, span);
                p_group(&mut cargs, Delimiter::Bracket, TokenStream::new(), span);
                p_group(&mut init_c, Delimiter::Parenthesis, cargs, span);
                emit_let_stmt(out, "_out", Some(vs_out), true, init_c, span);

                let ftoks = TokBuf::<512>::from_stream(fg.stream());
                let mut i = 0usize;
                while i < ftoks.len {
                    if let Some(TokenTree::Ident(fid)) = ftoks.get(i) {
                        let mut fname = SmallStr::<64>::new();
                        let _ = write!(fname, "{fid}");
                        if is_p(ftoks.get(i + 1), ':') && !is_jp(ftoks.get(i + 1), ':') {
                            let mut j = i + 2;
                            while j < ftoks.len && !is_p(ftoks.get(j), ',') {
                                j += 1;
                            }
                            let val = lower_expr_range(&ftoks, i + 2, j, fid.span());
                            let target = mk_field(mk_var("_out", fid.span()), fname.as_str(), fid.span());
                            emit_assign_stmt(out, target, val, fid.span());
                            i = j + 1;
                            continue;
                        }
                        if i + 1 >= ftoks.len || is_p(ftoks.get(i + 1), ',') {
                            let val = mk_var(fname.as_str(), fid.span());
                            let target = mk_field(mk_var("_out", fid.span()), fname.as_str(), fid.span());
                            emit_assign_stmt(out, target, val, fid.span());
                            i += 2;
                            continue;
                        }
                    }
                    i += 1;
                }

                p_path(out, &["gpu", "emit", "IrStmt", "Return"], span);
                let mut inner = TokenStream::new();
                p_ident(&mut inner, "Some", span);
                p_group(&mut inner, Delimiter::Parenthesis, mk_var("_out", span), span);
                p_group(out, Delimiter::Parenthesis, inner, span);
                p_punct(out, ',', Spacing::Alone, span);
                return;
            }
        }
    }

    let expr = lower_expr_range(toks, start, end, span);
    p_path(out, &["gpu", "emit", "IrStmt", "Return"], span);
    let mut inner = TokenStream::new();
    p_ident(&mut inner, "Some", span);
    p_group(&mut inner, Delimiter::Parenthesis, expr, span);
    p_group(out, Delimiter::Parenthesis, inner, span);
    p_punct(out, ',', Spacing::Alone, span);
}

fn emit_let_stmt(
    out: &mut TokenStream,
    name: &str,
    ty: Option<&str>,
    mutable: bool,
    init: TokenStream,
    span: Span,
) {
    p_path(out, &["gpu", "emit", "IrStmt", "Let"], span);
    let mut b = TokenStream::new();
    p_ident(&mut b, "name", span);
    p_punct(&mut b, ':', Spacing::Alone, span);
    p_str(&mut b, name, span);
    p_punct(&mut b, ',', Spacing::Alone, span);
    p_ident(&mut b, "ty", span);
    p_punct(&mut b, ':', Spacing::Alone, span);
    match ty {
        Some(t) => {
            p_ident(&mut b, "Some", span);
            p_group(&mut b, Delimiter::Parenthesis, map_ir_ty(t, span), span);
        }
        None => p_ident(&mut b, "None", span),
    }
    p_punct(&mut b, ',', Spacing::Alone, span);
    p_ident(&mut b, "mutable", span);
    p_punct(&mut b, ':', Spacing::Alone, span);
    p_ident(&mut b, if mutable { "true" } else { "false" }, span);
    p_punct(&mut b, ',', Spacing::Alone, span);
    p_ident(&mut b, "init", span);
    p_punct(&mut b, ':', Spacing::Alone, span);
    b.extend(init);
    p_group(out, Delimiter::Brace, b, span);
    p_punct(out, ',', Spacing::Alone, span);
}

fn emit_assign_stmt(out: &mut TokenStream, target: TokenStream, value: TokenStream, span: Span) {
    p_path(out, &["gpu", "emit", "IrStmt", "Assign"], span);
    let mut b = TokenStream::new();
    p_ident(&mut b, "target", span);
    p_punct(&mut b, ':', Spacing::Alone, span);
    b.extend(target);
    p_punct(&mut b, ',', Spacing::Alone, span);
    p_ident(&mut b, "value", span);
    p_punct(&mut b, ':', Spacing::Alone, span);
    b.extend(value);
    p_group(out, Delimiter::Brace, b, span);
    p_punct(out, ',', Spacing::Alone, span);
}

fn emit_if_stmt(
    out: &mut TokenStream,
    cond: TokenStream,
    then_body: TokenStream,
    else_body: TokenStream,
    span: Span,
) {
    p_path(out, &["gpu", "emit", "IrStmt", "If"], span);
    let mut b = TokenStream::new();
    p_ident(&mut b, "cond", span);
    p_punct(&mut b, ':', Spacing::Alone, span);
    b.extend(cond);
    p_punct(&mut b, ',', Spacing::Alone, span);
    p_ident(&mut b, "then_body", span);
    p_punct(&mut b, ':', Spacing::Alone, span);
    p_punct(&mut b, '&', Spacing::Alone, span);
    p_group(&mut b, Delimiter::Bracket, then_body, span);
    p_punct(&mut b, ',', Spacing::Alone, span);
    p_ident(&mut b, "else_body", span);
    p_punct(&mut b, ':', Spacing::Alone, span);
    p_punct(&mut b, '&', Spacing::Alone, span);
    p_group(&mut b, Delimiter::Bracket, else_body, span);
    p_group(out, Delimiter::Brace, b, span);
    p_punct(out, ',', Spacing::Alone, span);
}

fn emit_while_stmt(out: &mut TokenStream, cond: TokenStream, body: TokenStream, span: Span) {
    p_path(out, &["gpu", "emit", "IrStmt", "While"], span);
    let mut b = TokenStream::new();
    p_ident(&mut b, "cond", span);
    p_punct(&mut b, ':', Spacing::Alone, span);
    b.extend(cond);
    p_punct(&mut b, ',', Spacing::Alone, span);
    p_ident(&mut b, "body", span);
    p_punct(&mut b, ':', Spacing::Alone, span);
    p_punct(&mut b, '&', Spacing::Alone, span);
    p_group(&mut b, Delimiter::Bracket, body, span);
    p_group(out, Delimiter::Brace, b, span);
    p_punct(out, ',', Spacing::Alone, span);
}

fn emit_for_stmt(
    out: &mut TokenStream,
    var: &str,
    start: TokenStream,
    end: TokenStream,
    body: TokenStream,
    span: Span,
) {
    p_path(out, &["gpu", "emit", "IrStmt", "ForRange"], span);
    let mut b = TokenStream::new();
    p_ident(&mut b, "var", span);
    p_punct(&mut b, ':', Spacing::Alone, span);
    p_str(&mut b, var, span);
    p_punct(&mut b, ',', Spacing::Alone, span);
    p_ident(&mut b, "start", span);
    p_punct(&mut b, ':', Spacing::Alone, span);
    b.extend(start);
    p_punct(&mut b, ',', Spacing::Alone, span);
    p_ident(&mut b, "end", span);
    p_punct(&mut b, ':', Spacing::Alone, span);
    b.extend(end);
    p_punct(&mut b, ',', Spacing::Alone, span);
    p_ident(&mut b, "body", span);
    p_punct(&mut b, ':', Spacing::Alone, span);
    p_punct(&mut b, '&', Spacing::Alone, span);
    p_group(&mut b, Delimiter::Bracket, body, span);
    p_group(out, Delimiter::Brace, b, span);
    p_punct(out, ',', Spacing::Alone, span);
}

// =============================================================================
// Iterative Expression Lowerer (Shunting-Yard + Explicit Call/Group Stack)
// =============================================================================

#[derive(Clone, Copy)]
enum Op {
    Unary(&'static str),
    Binary(&'static str, u8),
}

impl Op {
    fn prec(self) -> u8 {
        match self {
            Self::Unary(_) => 11,
            Self::Binary(_, p) => p,
        }
    }
}

enum ExprKind {
    Root,
    Paren,
    Index { base: TokenStream, span: Span },
    Call { callee: SmallStr<64>, args: [Option<TokenStream>; 8], argc: usize, span: Span },
    Method { obj: TokenStream, method: SmallStr<64>, args: [Option<TokenStream>; 8], argc: usize, span: Span },
    SelectCond { then_stream: TokenStream, else_stream: TokenStream, span: Span },
    SelectThen { cond: TokenStream, else_stream: TokenStream, span: Span },
    SelectElse { cond: TokenStream, then_val: TokenStream, span: Span },
    StructLit { ty_name: SmallStr<64>, fields: [Option<TokenStream>; 16], field_count: usize, span: Span },
}

struct ExprFrame {
    toks: TokBuf<512>,
    pos: usize,
    end: usize,
    expect_operand: bool,
    vals: [Option<TokenStream>; 32],
    vlen: usize,
    ops: [Option<Op>; 32],
    olen: usize,
    kind: ExprKind,
    span: Span,
}

impl ExprFrame {
    fn new(toks: TokBuf<512>, pos: usize, end: usize, kind: ExprKind, span: Span) -> Self {
        Self {
            toks,
            pos,
            end,
            expect_operand: true,
            vals: [const { None }; 32],
            vlen: 0,
            ops: [const { None }; 32],
            olen: 0,
            kind,
            span,
        }
    }

    fn push_val(&mut self, v: TokenStream) {
        put(&mut self.vals, self.vlen, v, "GPU IR operand limit exceeded");
        self.vlen += 1;
    }

    fn pop_val(&mut self) -> TokenStream {
        self.vlen = self.vlen.checked_sub(1).expect("missing GPU IR operand");
        take(&mut self.vals, self.vlen)
    }

    fn apply_top_op(&mut self) {
        if self.olen == 0 {
            return;
        }
        self.olen -= 1;
        let op = take(&mut self.ops, self.olen);
        match op {
            Op::Unary(u) => {
                let a = self.pop_val();
                let res = mk_unary(u, a, self.span);
                self.push_val(res);
            }
            Op::Binary(b, _) => {
                let rhs = self.pop_val();
                let lhs = self.pop_val();
                let res = mk_binary(b, lhs, rhs, self.span);
                self.push_val(res);
            }
        }
    }

    fn push_op(&mut self, op: Op) {
        let is_unary = matches!(op, Op::Unary(_));
        if !is_unary {
            while self.olen > 0 {
                let top_prec = self.ops.get(self.olen - 1).and_then(|o| *o).map_or(0, Op::prec);
                if top_prec >= op.prec() {
                    self.apply_top_op();
                } else {
                    break;
                }
            }
        }
        put(&mut self.ops, self.olen, op, "GPU IR operator limit exceeded");
        self.olen += 1;
    }

    fn finish_subexpr(&mut self) -> TokenStream {
        while self.olen > 0 {
            self.apply_top_op();
        }
        self.pop_val()
    }
}

fn require_transparent_projection(index: &str) {
    assert_eq!(index, "0", "GPU IR only supports transparent .0 projections");
}

fn lower_expr_range<const N: usize>(src: &TokBuf<N>, start: usize, end: usize, root_span: Span) -> TokenStream {
    let mut sub = TokenStream::new();
    let mut i = start;
    while i < end {
        if let Some(tt) = src.get(i) {
            reemit_tt(&mut sub, tt);
        }
        i += 1;
    }
    let root_buf = TokBuf::<512>::from_stream(sub);
    let root_len = root_buf.len;

    let mut stack: [Option<ExprFrame>; 20] = [const { None }; 20];
    stack[0] = Some(ExprFrame::new(root_buf, 0, root_len, ExprKind::Root, root_span));
    let mut top: usize = 0;

    loop {
        let done = match stack.get(top).and_then(Option::as_ref) {
            Some(f) => f.pos >= f.end,
            None => panic!("missing GPU IR expression frame"),
        };

        if done {
            let Some(mut f) = stack.get_mut(top).and_then(Option::take) else {
                panic!("missing GPU IR expression frame");
            };
            let has_val = f.vlen > 0 || f.olen > 0;
            let last_val = if has_val { Some(f.finish_subexpr()) } else { None };
            match f.kind {
                ExprKind::SelectCond { then_stream, else_stream, span } => {
                    let cond = last_val.expect("missing GPU IR expression");
                    let buf = TokBuf::<512>::from_stream(then_stream);
                    let blen = buf.len;
                    if let Some(slot) = stack.get_mut(top) {
                        *slot = Some(ExprFrame::new(
                            buf,
                            0,
                            blen,
                            ExprKind::SelectThen { cond, else_stream, span },
                            span,
                        ));
                    }
                    continue;
                }
                ExprKind::SelectThen { cond, else_stream, span } => {
                    let then_val = last_val.expect("missing GPU IR expression");
                    let buf = TokBuf::<512>::from_stream(else_stream);
                    let blen = buf.len;
                    if let Some(slot) = stack.get_mut(top) {
                        *slot = Some(ExprFrame::new(
                            buf,
                            0,
                            blen,
                            ExprKind::SelectElse { cond, then_val, span },
                            span,
                        ));
                    }
                    continue;
                }
                other_kind => {
                    let result = match other_kind {
                        ExprKind::Root | ExprKind::Paren => {
                            last_val.expect("missing GPU IR expression")
                        }
                        ExprKind::Index { base, span } => {
                            let idx_e = last_val.expect("missing GPU IR expression");
                            mk_index(base, idx_e, span)
                        }
                        ExprKind::Call { callee, mut args, mut argc, span } => {
                            if let Some(lv) = last_val {
                                put(&mut args, argc, lv, "GPU IR argument or field limit exceeded");
                                argc += 1;
                            }
                            finalize_call(callee.as_str(), &mut args, argc, span)
                        }
                        ExprKind::Method { obj, method, mut args, mut argc, span } => {
                            if let Some(lv) = last_val {
                                put(&mut args, argc, lv, "GPU IR argument or field limit exceeded");
                                argc += 1;
                            }
                            finalize_method(obj, method.as_str(), &mut args, argc, span)
                        }
                        ExprKind::SelectElse { cond, then_val, span } => {
                            let else_val = last_val.expect("missing GPU IR expression");
                            mk_select(cond, then_val, else_val, span)
                        }
                        ExprKind::StructLit { ty_name, mut fields, mut field_count, span } => {
                            if let Some(lv) = last_val {
                                put(&mut fields, field_count, lv, "GPU IR argument or field limit exceeded");
                                field_count += 1;
                            }
                            mk_struct_construct(ty_name.as_str(), &mut fields, field_count, span)
                        }
                        ExprKind::SelectCond { .. } | ExprKind::SelectThen { .. } => {
                            unreachable!("select frame handled above")
                        }
                    };
                    if top == 0 {
                        return result;
                    }
                    top -= 1;
                    if let Some(parent) = stack.get_mut(top).and_then(Option::as_mut) {
                        parent.push_val(result);
                        parent.expect_operand = false;
                    }
                    continue;
                }
            }
        }

        let mut next_frame: Option<ExprFrame> = None;
        if let Some(f) = stack.get_mut(top).and_then(Option::as_mut) {
            let p = f.pos;
            let sp = f.toks.get(p).map_or(f.span, TokenTree::span);

            // Comma separator inside Call / Method / StructLit argument lists
            if is_p(f.toks.get(p), ',') {
                let arg = f.finish_subexpr();
                match &mut f.kind {
                    ExprKind::Call { args, argc, .. } | ExprKind::Method { args, argc, .. } => {
                        put(args, *argc, arg, "GPU IR argument or field limit exceeded");
                        *argc += 1;
                    }
                    ExprKind::StructLit { fields, field_count, .. } => {
                        put(fields, *field_count, arg, "GPU IR argument or field limit exceeded");
                        *field_count += 1;
                    }
                    ExprKind::Root | ExprKind::Paren | ExprKind::Index { .. }
                    | ExprKind::SelectCond { .. } | ExprKind::SelectThen { .. }
                    | ExprKind::SelectElse { .. } => panic!("GPU IR does not support tuple expressions"),
                }
                f.expect_operand = true;
                f.pos = p + 1;
                continue;
            }

            if f.expect_operand {
                // Unary `-`, `!`, `~`
                if is_p(f.toks.get(p), '-') {
                    f.push_op(Op::Unary("Neg"));
                    f.pos = p + 1;
                    continue;
                }
                if is_p(f.toks.get(p), '!') {
                    f.push_op(Op::Unary("Not"));
                    f.pos = p + 1;
                    continue;
                }
                // Ternary `if cond { a } else { b }` (or chained `else if`) -> `IrExpr::Select`
                if is_id(f.toks.get(p), "if") {
                    let mut cur = p + 1;
                    let mut cond_stream = TokenStream::new();
                    while cur < f.end {
                        if matches!(f.toks.get(cur), Some(TokenTree::Group(g)) if g.delimiter() == Delimiter::Brace) {
                            break;
                        }
                        if let Some(tt) = f.toks.get(cur) {
                            reemit_tt(&mut cond_stream, tt);
                        }
                        cur += 1;
                    }
                    let then_stream = match f.toks.get(cur) {
                        Some(TokenTree::Group(g)) if g.delimiter() == Delimiter::Brace => g.stream(),
                        Some(TokenTree::Group(_) | TokenTree::Ident(_) | TokenTree::Literal(_) | TokenTree::Punct(_)) | None => TokenStream::new(),
                    };
                    if cur < f.end {
                        cur += 1;
                    }
                    let mut else_stream = TokenStream::new();
                    if cur < f.end && is_id(f.toks.get(cur), "else") {
                        cur += 1;
                        if let Some(TokenTree::Group(eg)) = f.toks.get(cur).filter(|tt| {
                            matches!(tt, TokenTree::Group(g) if g.delimiter() == Delimiter::Brace)
                        }) {
                            else_stream = eg.stream();
                            cur += 1;
                        } else if cur < f.end && is_id(f.toks.get(cur), "if") {
                            while cur < f.end {
                                if let Some(tt) = f.toks.get(cur) {
                                    reemit_tt(&mut else_stream, tt);
                                    if matches!(tt, TokenTree::Group(g) if g.delimiter() == Delimiter::Brace)
                                        && !(cur + 1 < f.end && is_id(f.toks.get(cur + 1), "else"))
                                    {
                                        cur += 1;
                                        break;
                                    }
                                }
                                cur += 1;
                            }
                        }
                    }
                    let cond_buf = TokBuf::<512>::from_stream(cond_stream);
                    let clen = cond_buf.len;
                    f.pos = cur;
                    next_frame = Some(ExprFrame::new(
                        cond_buf,
                        0,
                        clen,
                        ExprKind::SelectCond { then_stream, else_stream, span: sp },
                        sp,
                    ));
                } else if let Some(TokenTree::Group(g)) = f.toks.get(p) {
                    if g.delimiter() == Delimiter::Parenthesis {
                        let buf = TokBuf::<512>::from_stream(g.stream());
                        let blen = buf.len;
                        f.pos = p + 1;
                        next_frame = Some(ExprFrame::new(buf, 0, blen, ExprKind::Paren, sp));
                    } else {
                        f.pos = p + 1;
                    }
                } else if let Some(TokenTree::Literal(lit)) = f.toks.get(p) {
                    let mut ls = SmallStr::<64>::new();
                    let _ = write!(ls, "{lit}");
                    f.push_val(lower_literal(ls.as_str(), sp));
                    f.expect_operand = false;
                    f.pos = p + 1;
                } else if let Some(TokenTree::Ident(id)) = f.toks.get(p) {
                    let mut name = SmallStr::<64>::new();
                    let _ = write!(name, "{id}");
                    // Handle path `Vec4::splat(...)` or `gpu::math::foo(...)`
                    let mut cur = p + 1;
                    while is_jp(f.toks.get(cur), ':') && is_p(f.toks.get(cur + 1), ':') {
                        if let Some(TokenTree::Ident(seg)) = f.toks.get(cur + 2) {
                            let mut combined = SmallStr::<64>::new();
                            let _ = write!(combined, "{}::{}", name.as_str(), seg);
                            name = combined;
                            cur += 3;
                        } else {
                            break;
                        }
                    }
                    if name.as_str() == "true" {
                        f.push_val(mk_lit_bool(true, sp));
                        f.expect_operand = false;
                        f.pos = cur;
                    } else if name.as_str() == "false" {
                        f.push_val(mk_lit_bool(false, sp));
                        f.expect_operand = false;
                        f.pos = cur;
                    } else if name.as_str() == "FRAC_PI_2" || name.as_str().ends_with("::FRAC_PI_2") {
                        f.push_val(mk_lit_f32(core::f32::consts::FRAC_PI_2, sp));
                        f.expect_operand = false;
                        f.pos = cur;
                    } else if name.as_str() == "TAU" || name.as_str().ends_with("::TAU") {
                        f.push_val(mk_lit_f32(core::f32::consts::TAU, sp));
                        f.expect_operand = false;
                        f.pos = cur;
                    } else if let Some(TokenTree::Group(cg)) = f.toks.get(cur) {
                        if cg.delimiter() == Delimiter::Parenthesis {
                            let buf = TokBuf::<512>::from_stream(cg.stream());
                            let blen = buf.len;
                            f.pos = cur + 1;
                            next_frame = Some(ExprFrame::new(
                                buf,
                                0,
                                blen,
                                ExprKind::Call { callee: name, args: [const { None }; 8], argc: 0, span: sp },
                                sp,
                            ));
                        } else if cg.delimiter() == Delimiter::Brace && name.as_str() == "unsafe" {
                            let buf = TokBuf::<512>::from_stream(cg.stream());
                            let blen = buf.len;
                            f.pos = cur + 1;
                            next_frame = Some(ExprFrame::new(buf, 0, blen, ExprKind::Paren, sp));
                        } else if cg.delimiter() == Delimiter::Brace && !is_non_struct_keyword(name.as_str()) {
                            let short = name.as_str().rsplit("::").next().unwrap_or(name.as_str());
                            let mut ty_name = SmallStr::<64>::new();
                            ty_name.push_str(short);
                            let args_stream = extract_struct_lit_args(cg.stream(), sp);
                            let buf = TokBuf::<512>::from_stream(args_stream);
                            let blen = buf.len;
                            f.pos = cur + 1;
                            next_frame = Some(ExprFrame::new(
                                buf,
                                0,
                                blen,
                                ExprKind::StructLit {
                                    ty_name,
                                    fields: [const { None }; 16],
                                    field_count: 0,
                                    span: sp,
                                },
                                sp,
                            ));
                        } else {
                            f.push_val(mk_var(name.as_str(), sp));
                            f.expect_operand = false;
                            f.pos = cur;
                        }
                    } else {
                        f.push_val(mk_var(name.as_str(), sp));
                        f.expect_operand = false;
                        f.pos = cur;
                    }
                } else {
                    f.pos = p + 1;
                }
            } else {
                // Postfix `.field`, `.method(...)`, `[idx]` or binary operator!
                if is_p(f.toks.get(p), '.') {
                    if let Some(TokenTree::Literal(lit)) = f.toks.get(p + 1) {
                        // `.0` on `Flat<T>` / `Linear<T>` -> transparent unwrap!
                        let mut ls = SmallStr::<16>::new();
                        let _ = write!(ls, "{lit}");
                        require_transparent_projection(ls.as_str());
                        f.pos = p + 2;
                        continue;
                    }
                    if let Some(TokenTree::Ident(mid)) = f.toks.get(p + 1) {
                        let mspan = mid.span();
                        let mut mname = SmallStr::<64>::new();
                        let _ = write!(mname, "{mid}");
                        let mg_stream = match f.toks.get(p + 2) {
                            Some(TokenTree::Group(mg)) if mg.delimiter() == Delimiter::Parenthesis => {
                                Some(mg.stream())
                            }
                            Some(TokenTree::Group(_) | TokenTree::Ident(_) | TokenTree::Literal(_) | TokenTree::Punct(_)) | None => None,
                        };
                        if let Some(ms) = mg_stream {
                            let obj = f.pop_val();
                            let buf = TokBuf::<512>::from_stream(ms);
                            let blen = buf.len;
                            f.pos = p + 3;
                            next_frame = Some(ExprFrame::new(
                                buf,
                                0,
                                blen,
                                ExprKind::Method {
                                    obj,
                                    method: mname,
                                    args: [const { None }; 8],
                                    argc: 0,
                                    span: mspan,
                                },
                                mspan,
                            ));
                        } else {
                            let obj = f.pop_val();
                            f.push_val(mk_field(obj, mname.as_str(), mspan));
                            f.pos = p + 2;
                            continue;
                        }
                    } else {
                        panic!("expected GPU IR field or method after '.'");
                    }
                } else if let Some(ig_stream) = match f.toks.get(p) {
                    Some(TokenTree::Group(ig)) if ig.delimiter() == Delimiter::Bracket => Some(ig.stream()),
                    Some(TokenTree::Group(_) | TokenTree::Ident(_) | TokenTree::Literal(_) | TokenTree::Punct(_)) | None => None,
                } {
                    let base = f.pop_val();
                    let buf = TokBuf::<512>::from_stream(ig_stream);
                    let blen = buf.len;
                    f.pos = p + 1;
                    next_frame = Some(ExprFrame::new(buf, 0, blen, ExprKind::Index { base, span: sp }, sp));
                } else if is_id(f.toks.get(p), "as") {
                    let cast_ty = match f.toks.get(p + 1) {
                        Some(TokenTree::Ident(tid)) => {
                            let mut tname = SmallStr::<32>::new();
                            let _ = write!(tname, "{tid}");
                            Some(tname)
                        }
                        Some(TokenTree::Group(_) | TokenTree::Literal(_) | TokenTree::Punct(_)) | None => None,
                    };
                    if let Some(tname) = cast_ty {
                        while f.olen > 0
                            && matches!(f.ops.get(f.olen - 1), Some(Some(Op::Unary(_))))
                        {
                            f.apply_top_op();
                        }
                        match tname.as_str() {
                            "f32" => {
                                let v = f.pop_val();
                                f.push_val(mk_cast("F32", v, sp));
                            }
                            "u32" => {
                                let v = f.pop_val();
                                f.push_val(mk_cast("U32", v, sp));
                            }
                            "i32" => {
                                let v = f.pop_val();
                                f.push_val(mk_cast("I32", v, sp));
                            }
                            "usize" => {}
                            _ => {}
                        }
                        f.pos = p + 2;
                        continue;
                    }
                    f.pos = p + 1;
                } else if let Some((op_name, prec, step)) = match_binop(&f.toks, p) {
                    f.push_op(Op::Binary(op_name, prec));
                    f.expect_operand = true;
                    f.pos = p + step;
                    continue;
                } else {
                    f.pos = p + 1;
                }
            }
        }

        if let Some(nf) = next_frame {
            top += 1;
            put(&mut stack, top, nf, "GPU IR nesting limit exceeded");
        }
    }
}

fn match_binop<const N: usize>(toks: &TokBuf<N>, p: usize) -> Option<(&'static str, u8, usize)> {
    let t0 = toks.get(p);
    let t1 = toks.get(p + 1);
    if is_jp(t0, '|') && is_p(t1, '|') {
        return Some(("Or", 1, 2));
    }
    if is_jp(t0, '&') && is_p(t1, '&') {
        return Some(("And", 2, 2));
    }
    if is_jp(t0, '=') && is_p(t1, '=') {
        return Some(("Eq", 3, 2));
    }
    if is_jp(t0, '!') && is_p(t1, '=') {
        return Some(("Ne", 3, 2));
    }
    if is_jp(t0, '<') && is_p(t1, '=') {
        return Some(("Le", 3, 2));
    }
    if is_jp(t0, '>') && is_p(t1, '=') {
        return Some(("Ge", 3, 2));
    }
    if is_jp(t0, '<') && is_p(t1, '<') {
        return Some(("Shl", 7, 2));
    }
    if is_jp(t0, '>') && is_p(t1, '>') {
        return Some(("Shr", 7, 2));
    }
    if is_p(t0, '|') {
        return Some(("BitOr", 4, 1));
    }
    if is_p(t0, '^') {
        return Some(("BitXor", 5, 1));
    }
    if is_p(t0, '&') {
        return Some(("BitAnd", 6, 1));
    }
    if is_p(t0, '<') {
        return Some(("Lt", 3, 1));
    }
    if is_p(t0, '>') {
        return Some(("Gt", 3, 1));
    }
    if is_p(t0, '+') {
        return Some(("Add", 8, 1));
    }
    if is_p(t0, '-') {
        return Some(("Sub", 8, 1));
    }
    if is_p(t0, '*') {
        return Some(("Mul", 9, 1));
    }
    if is_p(t0, '/') {
        return Some(("Div", 9, 1));
    }
    if is_p(t0, '%') {
        return Some(("Rem", 9, 1));
    }
    None
}

fn splat_type(callee: &str) -> Option<(&str, usize)> {
    let ty = callee.strip_suffix("::splat")?.rsplit("::").next()?;
    match ty {
        "Vec2" | "UVec2" | "IVec2" => Some((ty, 2)),
        "Vec3" | "UVec3" | "IVec3" => Some((ty, 3)),
        "Vec4" | "UVec4" | "IVec4" => Some((ty, 4)),
        _other => None,
    }
}

fn finalize_call(
    callee: &str,
    args: &mut [Option<TokenStream>; 8],
    argc: usize,
    span: Span,
) -> TokenStream {
    if argc == 1 {
        if let Some((ty, lanes)) = splat_type(callee) {
            return mk_construct(ty, repeat_arg(take(args, 0), lanes, span), span);
        }
    }
    let short = callee.rsplit("::").next().unwrap_or(callee);
    match short {
        "Flat" | "Linear" | "Position" => take(args, 0),
        "at" => {
            let slice = take(args, 0);
            let idx_e = take(args, 1);
            mk_index(slice, idx_e, span)
        }
        "to_f32" => mk_cast("F32", take(args, 0), span),
        "to_u32" => mk_cast("U32", take(args, 0), span),
        "to_i32" => mk_cast("I32", take(args, 0), span),
        "saturate" => {
            let mut list = TokenStream::new();
            list.extend(take(args, 0));
            p_punct(&mut list, ',', Spacing::Alone, span);
            list.extend(mk_lit_f32(0.0, span));
            p_punct(&mut list, ',', Spacing::Alone, span);
            list.extend(mk_lit_f32(1.0, span));
            mk_call("clamp", list, span)
        }
        "select" if argc == 3 => {
            let cond = take(args, 0);
            let then_val = take(args, 1);
            let else_val = take(args, 2);
            mk_select(cond, then_val, else_val, span)
        }
        "atan2" if argc == 2 => {
            let list = join_args(args, argc, span);
            mk_call("atan2", list, span)
        }
        "lerp" => {
            let list = join_args(args, argc, span);
            mk_call("mix", list, span)
        }
        "vec2" => mk_construct("Vec2", join_args(args, argc, span), span),
        "vec3" => mk_construct("Vec3", join_args(args, argc, span), span),
        "vec4" => mk_construct("Vec4", join_args(args, argc, span), span),
        "uvec2" => mk_construct("UVec2", join_args(args, argc, span), span),
        "uvec3" => mk_construct("UVec3", join_args(args, argc, span), span),
        "uvec4" => mk_construct("UVec4", join_args(args, argc, span), span),
        "ivec2" => mk_construct("IVec2", join_args(args, argc, span), span),
        "ivec3" => mk_construct("IVec3", join_args(args, argc, span), span),
        "ivec4" => mk_construct("IVec4", join_args(args, argc, span), span),
        other => mk_call(other, join_args(args, argc, span), span),
    }
}

fn finalize_method(
    obj: TokenStream,
    method: &str,
    args: &mut [Option<TokenStream>; 8],
    argc: usize,
    span: Span,
) -> TokenStream {
    match method {
        "get" => obj,
        "global" if argc == 0 => {
            let name = extract_var_str(&obj);
            mk_thread_coord("ThreadGlobal", name.as_str(), span)
        }
        "local" if argc == 0 => {
            let name = extract_var_str(&obj);
            mk_thread_coord("ThreadLocal", name.as_str(), span)
        }
        "group" if argc == 0 => {
            let name = extract_var_str(&obj);
            mk_thread_coord("ThreadGroup", name.as_str(), span)
        }
        "len" if argc == 0 => {
            let name = extract_var_str(&obj);
            mk_buffer_len(name.as_str(), span)
        }
        "read" if argc == 1 => mk_index(obj, take(args, 0), span),
        "xy" | "zw" | "xyz" | "xz" | "yw" | "yx" | "xx" | "yy" | "zz" | "ww" => mk_field(obj, method, span),
        "rgb" if argc == 0 => mk_field(obj, "xyz", span),
        "as_ivec2" if argc == 0 => mk_cast("IVec2", obj, span),
        "as_vec2" if argc == 0 => mk_cast("Vec2", obj, span),
        "is_finite" if argc == 0 => mk_call("isfinite", obj, span),
        "is_infinite" if argc == 0 => mk_call("isinf", obj, span),
        "sample" if argc == 2 => {
            // `tex.sample(smp, uv)` -> `IrExpr::Sample2d { tex, smp, uv, level: None }`
            let tex_name = extract_var_str(&obj);
            let smp_e = take(args, 0);
            let smp_name = extract_var_str(&smp_e);
            let uv_e = take(args, 1);
            let mut out = TokenStream::new();
            p_path(&mut out, &["gpu", "emit", "IrExpr", "Sample2d"], span);
            let mut b = TokenStream::new();
            p_ident(&mut b, "tex", span);
            p_punct(&mut b, ':', Spacing::Alone, span);
            p_str(&mut b, tex_name.as_str(), span);
            p_punct(&mut b, ',', Spacing::Alone, span);
            p_ident(&mut b, "smp", span);
            p_punct(&mut b, ':', Spacing::Alone, span);
            p_str(&mut b, smp_name.as_str(), span);
            p_punct(&mut b, ',', Spacing::Alone, span);
            p_ident(&mut b, "uv", span);
            p_punct(&mut b, ':', Spacing::Alone, span);
            p_ref(&mut b, uv_e, span);
            p_punct(&mut b, ',', Spacing::Alone, span);
            p_ident(&mut b, "level", span);
            p_punct(&mut b, ':', Spacing::Alone, span);
            p_ident(&mut b, "None", span);
            p_group(&mut out, Delimiter::Brace, b, span);
            out
        }
        "sample_level" => {
            // `tex.sample_level(smp, uv, level)` -> `IrExpr::Sample2d { tex, smp, uv, level: Some(&lvl) }`
            let tex_name = extract_var_str(&obj);
            let smp_e = take(args, 0);
            let smp_name = extract_var_str(&smp_e);
            let uv_e = take(args, 1);
            let lvl_e = take(args, 2);
            let mut out = TokenStream::new();
            p_path(&mut out, &["gpu", "emit", "IrExpr", "Sample2d"], span);
            let mut b = TokenStream::new();
            p_ident(&mut b, "tex", span);
            p_punct(&mut b, ':', Spacing::Alone, span);
            p_str(&mut b, tex_name.as_str(), span);
            p_punct(&mut b, ',', Spacing::Alone, span);
            p_ident(&mut b, "smp", span);
            p_punct(&mut b, ':', Spacing::Alone, span);
            p_str(&mut b, smp_name.as_str(), span);
            p_punct(&mut b, ',', Spacing::Alone, span);
            p_ident(&mut b, "uv", span);
            p_punct(&mut b, ':', Spacing::Alone, span);
            p_ref(&mut b, uv_e, span);
            p_punct(&mut b, ',', Spacing::Alone, span);
            p_ident(&mut b, "level", span);
            p_punct(&mut b, ':', Spacing::Alone, span);
            p_ident(&mut b, "Some", span);
            let mut r = TokenStream::new();
            p_ref(&mut r, lvl_e, span);
            p_group(&mut b, Delimiter::Parenthesis, r, span);
            p_group(&mut out, Delimiter::Brace, b, span);
            out
        }
        "load" if argc == 2 => {
            // `tex.load(coord, level)` -> `IrExpr::Load2d { tex, coord: &coord, level: &level }`
            let tex_name = extract_var_str(&obj);
            let coord_e = take(args, 0);
            let lvl_e = take(args, 1);
            let mut out = TokenStream::new();
            p_path(&mut out, &["gpu", "emit", "IrExpr", "Load2d"], span);
            let mut b = TokenStream::new();
            p_ident(&mut b, "tex", span);
            p_punct(&mut b, ':', Spacing::Alone, span);
            p_str(&mut b, tex_name.as_str(), span);
            p_punct(&mut b, ',', Spacing::Alone, span);
            p_ident(&mut b, "coord", span);
            p_punct(&mut b, ':', Spacing::Alone, span);
            p_ref(&mut b, coord_e, span);
            p_punct(&mut b, ',', Spacing::Alone, span);
            p_ident(&mut b, "level", span);
            p_punct(&mut b, ':', Spacing::Alone, span);
            p_ref(&mut b, lvl_e, span);
            p_group(&mut out, Delimiter::Brace, b, span);
            out
        }
        "load_texel" if argc == 1 => {
            // `tex.load_texel(coord)` -> `IrExpr::LoadTexel2d { tex, coord: &coord }`
            let tex_name = extract_var_str(&obj);
            let coord_e = take(args, 0);
            let mut out = TokenStream::new();
            p_path(&mut out, &["gpu", "emit", "IrExpr", "LoadTexel2d"], span);
            let mut b = TokenStream::new();
            p_ident(&mut b, "tex", span);
            p_punct(&mut b, ':', Spacing::Alone, span);
            p_str(&mut b, tex_name.as_str(), span);
            p_punct(&mut b, ',', Spacing::Alone, span);
            p_ident(&mut b, "coord", span);
            p_punct(&mut b, ':', Spacing::Alone, span);
            p_ref(&mut b, coord_e, span);
            p_group(&mut out, Delimiter::Brace, b, span);
            out
        }
        "store" if argc == 2 => {
            // `tex.store(coord, value)` -> `IrExpr::Store2d { tex, coord: &coord, value: &value }`
            let tex_name = extract_var_str(&obj);
            let coord_e = take(args, 0);
            let val_e = take(args, 1);
            let mut out = TokenStream::new();
            p_path(&mut out, &["gpu", "emit", "IrExpr", "Store2d"], span);
            let mut b = TokenStream::new();
            p_ident(&mut b, "tex", span);
            p_punct(&mut b, ':', Spacing::Alone, span);
            p_str(&mut b, tex_name.as_str(), span);
            p_punct(&mut b, ',', Spacing::Alone, span);
            p_ident(&mut b, "coord", span);
            p_punct(&mut b, ':', Spacing::Alone, span);
            p_ref(&mut b, coord_e, span);
            p_punct(&mut b, ',', Spacing::Alone, span);
            p_ident(&mut b, "value", span);
            p_punct(&mut b, ':', Spacing::Alone, span);
            p_ref(&mut b, val_e, span);
            p_group(&mut out, Delimiter::Brace, b, span);
            out
        }
        "trace_closest" if argc == 5 => {
            mk_trace_expr("TraceClosest", &obj, args, span)
        }
        "trace_occluded" if argc == 5 => {
            mk_trace_expr("TraceOccluded", &obj, args, span)
        }
        "wrapping_mul" if argc == 1 => mk_binary("Mul", obj, take(args, 0), span),
        "wrapping_add" if argc == 1 => mk_binary("Add", obj, take(args, 0), span),
        "wrapping_sub" if argc == 1 => mk_binary("Sub", obj, take(args, 0), span),
        "abs" | "floor" | "ceil" | "round" | "sqrt" | "length" => mk_call(method, obj, span),
        "min" | "max" | "pow" | "dot" | "atan2" => {
            let mut list = obj;
            p_punct(&mut list, ',', Spacing::Alone, span);
            list.extend(take(args, 0));
            mk_call(method, list, span)
        }
        "clamp" => {
            let mut list = obj;
            p_punct(&mut list, ',', Spacing::Alone, span);
            list.extend(take(args, 0));
            p_punct(&mut list, ',', Spacing::Alone, span);
            list.extend(take(args, 1));
            mk_call("clamp", list, span)
        }
        "saturate" => {
            let mut list = obj;
            p_punct(&mut list, ',', Spacing::Alone, span);
            list.extend(mk_lit_f32(0.0, span));
            p_punct(&mut list, ',', Spacing::Alone, span);
            list.extend(mk_lit_f32(1.0, span));
            mk_call("clamp", list, span)
        }
        other => {
            let mut list = obj;
            for i in 0..argc {
                p_punct(&mut list, ',', Spacing::Alone, span);
                list.extend(take(args, i));
            }
            mk_call(other, list, span)
        }
    }
}

fn extract_var_str(expr_ts: &TokenStream) -> SmallStr<64> {
    let mut s = SmallStr::<128>::new();
    let _ = write!(s, "{expr_ts}");
    // `expr_ts` is `::gpu::emit::IrExpr::Var("name")` -> extract inside quotes!
    let raw = s.as_str();
    let mut out = SmallStr::<64>::new();
    if let Some(q0) = raw.find('"') {
        if let Some(rest) = raw.get(q0 + 1..) {
            if let Some(q1) = rest.find('"') {
                if let Some(inner) = rest.get(..q1) {
                    out.push_str(inner);
                }
            }
        }
    }
    out
}

fn mk_trace_expr(
    variant: &str,
    obj: &TokenStream,
    args: &mut [Option<TokenStream>; 8],
    span: Span,
) -> TokenStream {
    let tlas_name = extract_var_str(obj);
    let origin_e = take(args, 0);
    let dir_e = take(args, 1);
    let tmin_e = take(args, 2);
    let tmax_e = take(args, 3);
    let mask_e = take(args, 4);
    let mut out = TokenStream::new();
    p_path(&mut out, &["gpu", "emit", "IrExpr", variant], span);
    let mut b = TokenStream::new();
    p_ident(&mut b, "tlas", span);
    p_punct(&mut b, ':', Spacing::Alone, span);
    p_str(&mut b, tlas_name.as_str(), span);
    p_punct(&mut b, ',', Spacing::Alone, span);
    p_ident(&mut b, "origin", span);
    p_punct(&mut b, ':', Spacing::Alone, span);
    p_ref(&mut b, origin_e, span);
    p_punct(&mut b, ',', Spacing::Alone, span);
    p_ident(&mut b, "dir", span);
    p_punct(&mut b, ':', Spacing::Alone, span);
    p_ref(&mut b, dir_e, span);
    p_punct(&mut b, ',', Spacing::Alone, span);
    p_ident(&mut b, "t_min", span);
    p_punct(&mut b, ':', Spacing::Alone, span);
    p_ref(&mut b, tmin_e, span);
    p_punct(&mut b, ',', Spacing::Alone, span);
    p_ident(&mut b, "t_max", span);
    p_punct(&mut b, ':', Spacing::Alone, span);
    p_ref(&mut b, tmax_e, span);
    p_punct(&mut b, ',', Spacing::Alone, span);
    p_ident(&mut b, "mask", span);
    p_punct(&mut b, ':', Spacing::Alone, span);
    p_ref(&mut b, mask_e, span);
    p_group(&mut out, Delimiter::Brace, b, span);
    out
}

fn repeat_arg(a0: TokenStream, count: usize, span: Span) -> TokenStream {
    // Re-stream through a temporary `Group` so arbitrarily complex `VecN::splat(...)`
    // arguments are duplicated losslessly with exact spans and zero truncation.
    let holder = Group::new(Delimiter::Parenthesis, a0);
    let mut out = holder.stream();
    for _ in 1..count {
        p_punct(&mut out, ',', Spacing::Alone, span);
        out.extend(holder.stream());
    }
    out
}

fn join_args(args: &mut [Option<TokenStream>; 8], argc: usize, span: Span) -> TokenStream {
    let mut out = TokenStream::new();
    for i in 0..argc {
        if i > 0 {
            p_punct(&mut out, ',', Spacing::Alone, span);
        }
        out.extend(take(args, i));
    }
    out
}

fn lower_literal(raw: &str, span: Span) -> TokenStream {
    let mut out = TokenStream::new();
    if raw.ends_with("u32") {
        p_path(&mut out, &["gpu", "emit", "IrExpr", "LitU32"], span);
        if let Ok(lit) = raw.parse::<TokenStream>() {
            p_group(&mut out, Delimiter::Parenthesis, lit, span);
        }
        return out;
    }
    if raw.ends_with("i32") {
        p_path(&mut out, &["gpu", "emit", "IrExpr", "LitI32"], span);
        if let Ok(lit) = raw.parse::<TokenStream>() {
            p_group(&mut out, Delimiter::Parenthesis, lit, span);
        }
        return out;
    }
    let is_radix_int = raw.starts_with("0x")
        || raw.starts_with("0X")
        || raw.starts_with("0b")
        || raw.starts_with("0B")
        || raw.starts_with("0o")
        || raw.starts_with("0O");
    if !is_radix_int && (raw.contains('.') || raw.contains('e') || raw.contains('E') || raw.ends_with("f32")) {
        p_path(&mut out, &["gpu", "emit", "IrExpr", "LitF32"], span);
        if let Ok(lit) = raw.parse::<TokenStream>() {
            p_group(&mut out, Delimiter::Parenthesis, lit, span);
        }
        return out;
    }
    // Plain integer literal defaults to u32 in shader indexing/bitops.
    p_path(&mut out, &["gpu", "emit", "IrExpr", "LitU32"], span);
    if let Ok(lit) = raw.parse::<TokenStream>() {
        p_group(&mut out, Delimiter::Parenthesis, lit, span);
    }
    out
}

fn is_non_struct_keyword(name: &str) -> bool {
    matches!(
        name,
        "if" | "else"
            | "match"
            | "while"
            | "for"
            | "loop"
            | "unsafe"
            | "return"
            | "break"
            | "continue"
            | "let"
            | "mut"
            | "in"
            | "as"
    )
}

/// Extracts comma-separated field value expressions from a struct literal body
/// (`{ f1: e1, f2: e2, f3 }`), stripping leading `field:` labels and preserving shorthand `f3`.
fn extract_struct_lit_args(stream: TokenStream, span: Span) -> TokenStream {
    let toks = TokBuf::<512>::from_stream(stream);
    let mut out = TokenStream::new();
    let mut emitted_any = false;
    let mut i = 0usize;
    while i < toks.len {
        while i < toks.len && is_p(toks.get(i), ',') {
            i += 1;
        }
        if i >= toks.len {
            break;
        }
        let start = i;
        while i < toks.len && !is_p(toks.get(i), ',') {
            i += 1;
        }
        let end = i;
        if end <= start {
            continue;
        }
        let val_start = if start + 1 < end
            && matches!(toks.get(start), Some(TokenTree::Ident(_)))
            && is_p(toks.get(start + 1), ':')
            && !is_jp(toks.get(start + 1), ':')
        {
            start + 2
        } else {
            start
        };
        if emitted_any {
            p_punct(&mut out, ',', Spacing::Alone, span);
        }
        emitted_any = true;
        let mut k = val_start;
        while k < end {
            if let Some(tt) = toks.get(k) {
                reemit_tt(&mut out, tt);
            }
            k += 1;
        }
    }
    out
}

fn mk_select(cond: TokenStream, then_val: TokenStream, else_val: TokenStream, span: Span) -> TokenStream {
    let mut out = TokenStream::new();
    p_path(&mut out, &["gpu", "emit", "IrExpr", "Select"], span);
    let mut b = TokenStream::new();
    p_ident(&mut b, "cond", span);
    p_punct(&mut b, ':', Spacing::Alone, span);
    p_ref(&mut b, cond, span);
    p_punct(&mut b, ',', Spacing::Alone, span);
    p_ident(&mut b, "then_val", span);
    p_punct(&mut b, ':', Spacing::Alone, span);
    p_ref(&mut b, then_val, span);
    p_punct(&mut b, ',', Spacing::Alone, span);
    p_ident(&mut b, "else_val", span);
    p_punct(&mut b, ':', Spacing::Alone, span);
    p_ref(&mut b, else_val, span);
    p_group(&mut out, Delimiter::Brace, b, span);
    out
}

fn mk_struct_construct(
    ty_name: &str,
    fields: &mut [Option<TokenStream>; 16],
    field_count: usize,
    span: Span,
) -> TokenStream {
    let mut args = TokenStream::new();
    for i in 0..field_count {
        if i > 0 {
            p_punct(&mut args, ',', Spacing::Alone, span);
        }
        args.extend(take(fields, i));
    }
    let mut out = TokenStream::new();
    p_path(&mut out, &["gpu", "emit", "IrExpr", "Construct"], span);
    let mut inner = TokenStream::new();
    p_path(&mut inner, &["gpu", "emit", "IrTy", "Struct"], span);
    let mut sname = TokenStream::new();
    p_str(&mut sname, ty_name, span);
    p_group(&mut inner, Delimiter::Parenthesis, sname, span);
    p_punct(&mut inner, ',', Spacing::Alone, span);
    p_punct(&mut inner, '&', Spacing::Alone, span);
    p_group(&mut inner, Delimiter::Bracket, args, span);
    p_group(&mut out, Delimiter::Parenthesis, inner, span);
    out
}

fn mk_lit_f32(v: f32, span: Span) -> TokenStream {
    let mut out = TokenStream::new();
    p_path(&mut out, &["gpu", "emit", "IrExpr", "LitF32"], span);
    let mut inner = TokenStream::new();
    let mut lit = Literal::f32_suffixed(v);
    lit.set_span(span);
    inner.extend([TokenTree::Literal(lit)]);
    p_group(&mut out, Delimiter::Parenthesis, inner, span);
    out
}

fn mk_lit_bool(v: bool, span: Span) -> TokenStream {
    let mut out = TokenStream::new();
    p_path(&mut out, &["gpu", "emit", "IrExpr", "LitBool"], span);
    let mut inner = TokenStream::new();
    p_ident(&mut inner, if v { "true" } else { "false" }, span);
    p_group(&mut out, Delimiter::Parenthesis, inner, span);
    out
}

fn mk_var(name: &str, span: Span) -> TokenStream {
    let mut out = TokenStream::new();
    p_path(&mut out, &["gpu", "emit", "IrExpr", "Var"], span);
    let mut inner = TokenStream::new();
    p_str(&mut inner, name, span);
    p_group(&mut out, Delimiter::Parenthesis, inner, span);
    out
}

fn mk_field(base: TokenStream, field: &str, span: Span) -> TokenStream {
    let mut out = TokenStream::new();
    p_path(&mut out, &["gpu", "emit", "IrExpr", "Field"], span);
    let mut inner = TokenStream::new();
    p_ref(&mut inner, base, span);
    p_punct(&mut inner, ',', Spacing::Alone, span);
    p_str(&mut inner, field, span);
    p_group(&mut out, Delimiter::Parenthesis, inner, span);
    out
}

fn mk_index(base: TokenStream, index: TokenStream, span: Span) -> TokenStream {
    let mut out = TokenStream::new();
    p_path(&mut out, &["gpu", "emit", "IrExpr", "Index"], span);
    let mut inner = TokenStream::new();
    p_ref(&mut inner, base, span);
    p_punct(&mut inner, ',', Spacing::Alone, span);
    p_ref(&mut inner, index, span);
    p_group(&mut out, Delimiter::Parenthesis, inner, span);
    out
}

fn mk_unary(op: &str, a: TokenStream, span: Span) -> TokenStream {
    let mut out = TokenStream::new();
    p_path(&mut out, &["gpu", "emit", "IrExpr", "Unary"], span);
    let mut inner = TokenStream::new();
    p_path(&mut inner, &["gpu", "emit", "IrUnaryOp", op], span);
    p_punct(&mut inner, ',', Spacing::Alone, span);
    p_ref(&mut inner, a, span);
    p_group(&mut out, Delimiter::Parenthesis, inner, span);
    out
}

fn mk_binary(op: &str, lhs: TokenStream, rhs: TokenStream, span: Span) -> TokenStream {
    let mut out = TokenStream::new();
    p_path(&mut out, &["gpu", "emit", "IrExpr", "Binary"], span);
    let mut inner = TokenStream::new();
    p_path(&mut inner, &["gpu", "emit", "IrBinOp", op], span);
    p_punct(&mut inner, ',', Spacing::Alone, span);
    p_ref(&mut inner, lhs, span);
    p_punct(&mut inner, ',', Spacing::Alone, span);
    p_ref(&mut inner, rhs, span);
    p_group(&mut out, Delimiter::Parenthesis, inner, span);
    out
}

fn mk_call(name: &str, args: TokenStream, span: Span) -> TokenStream {
    let mut out = TokenStream::new();
    p_path(&mut out, &["gpu", "emit", "IrExpr", "Call"], span);
    let mut inner = TokenStream::new();
    p_str(&mut inner, name, span);
    p_punct(&mut inner, ',', Spacing::Alone, span);
    p_punct(&mut inner, '&', Spacing::Alone, span);
    p_group(&mut inner, Delimiter::Bracket, args, span);
    p_group(&mut out, Delimiter::Parenthesis, inner, span);
    out
}

fn mk_construct(ty_variant: &str, args: TokenStream, span: Span) -> TokenStream {
    let mut out = TokenStream::new();
    p_path(&mut out, &["gpu", "emit", "IrExpr", "Construct"], span);
    let mut inner = TokenStream::new();
    p_path(&mut inner, &["gpu", "emit", "IrTy", ty_variant], span);
    p_punct(&mut inner, ',', Spacing::Alone, span);
    p_punct(&mut inner, '&', Spacing::Alone, span);
    p_group(&mut inner, Delimiter::Bracket, args, span);
    p_group(&mut out, Delimiter::Parenthesis, inner, span);
    out
}

fn mk_cast(ty_variant: &str, a: TokenStream, span: Span) -> TokenStream {
    let mut out = TokenStream::new();
    p_path(&mut out, &["gpu", "emit", "IrExpr", "Cast"], span);
    let mut inner = TokenStream::new();
    p_path(&mut inner, &["gpu", "emit", "IrTy", ty_variant], span);
    p_punct(&mut inner, ',', Spacing::Alone, span);
    p_ref(&mut inner, a, span);
    p_group(&mut out, Delimiter::Parenthesis, inner, span);
    out
}

fn mk_thread_coord(variant: &str, param: &str, span: Span) -> TokenStream {
    let mut out = TokenStream::new();
    p_path(&mut out, &["gpu", "emit", "IrExpr", variant], span);
    let mut inner = TokenStream::new();
    p_str(&mut inner, param, span);
    p_group(&mut out, Delimiter::Parenthesis, inner, span);
    out
}

fn mk_buffer_len(param: &str, span: Span) -> TokenStream {
    let mut out = TokenStream::new();
    p_path(&mut out, &["gpu", "emit", "IrExpr", "BufferLen"], span);
    let mut inner = TokenStream::new();
    p_str(&mut inner, param, span);
    p_group(&mut out, Delimiter::Parenthesis, inner, span);
    out
}

#[cfg(test)]
mod tests {
    use super::{SmallStr, assignment_op, put, require_transparent_projection, splat_type, take};

    #[test]
    #[should_panic(expected = "GPU IR text exceeds")]
    fn identifiers_cannot_alias_after_a_common_prefix() {
        let mut name = SmallStr::<4>::new();
        name.push_str("ab");
        name.push_str("cd");
        assert_eq!(name.as_str(), "abcd");
        name.push_str("e");
    }

    #[test]
    #[should_panic(expected = "transparent .0")]
    fn tuple_projection_cannot_stall_the_expression_cursor() {
        require_transparent_projection("0");
        require_transparent_projection("1");
    }

    #[test]
    #[should_panic(expected = "nesting limit")]
    fn overflowing_a_frame_stack_cannot_drop_the_child() {
        let mut frames = [None; 2];
        put(&mut frames, 0, 1, "nesting limit");
        put(&mut frames, 1, 2, "nesting limit");
        assert_eq!(frames, [Some(1), Some(2)]);
        put(&mut frames, 2, 3, "nesting limit");
    }

    #[test]
    #[should_panic(expected = "missing GPU IR operand or argument")]
    fn consuming_an_argument_twice_cannot_manufacture_zero() {
        let mut args = [Some(42)];
        assert_eq!(take(&mut args, 0), 42);
        take(&mut args, 0);
    }

    #[test]
    fn assignment_consumes_the_full_operator_without_matching_comparisons() {
        assert_eq!(assignment_op(None, Some('%'), false), Some((1, Some("Rem"))));
        assert_eq!(assignment_op(Some('<'), Some('<'), false), Some((2, Some("Shl"))));
        assert_eq!(assignment_op(Some('>'), Some('>'), false), Some((2, Some("Shr"))));
        assert_eq!(assignment_op(None, None, false), Some((0, None)));
        assert_eq!(assignment_op(None, None, true), None);
        for prev in ['=', '!', '<', '>'] {
            assert_eq!(assignment_op(None, Some(prev), false), None);
        }
    }

    #[test]
    fn splat_matches_the_exact_vector_type_after_qualification() {
        assert_eq!(splat_type("gpu::IVec3::splat"), Some(("IVec3", 3)));
        assert_eq!(splat_type("IVec2::splat"), Some(("IVec2", 2)));
        assert_eq!(splat_type("gpu::UVec4::splat"), Some(("UVec4", 4)));
        assert_eq!(splat_type("Vec3::splat"), Some(("Vec3", 3)));
        assert_eq!(splat_type("Vec3Other::splat"), None);
    }
}
