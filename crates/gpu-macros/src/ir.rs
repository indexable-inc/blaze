//! Zero-dependency, iterative Rust -> `gpu::emit` Shader IR lowerer.
//!
//! Powers:
//! - `#[derive(gpu::ShaderStruct)]` -> emits `pub const IR: ::gpu::emit::IrStruct`
//! - `#[gpu::helper]` -> keeps the real Rust function and emits `pub mod <name> { pub const IR: ::gpu::emit::IrFn<'static> }`
//! - `#[gpu::vertex(ir)]` / `#[gpu::fragment(ir)]` / `#[gpu::kernel(threads = ..., ir)]` -> emits `pub const IR_BODY: &'static [::gpu::emit::IrStmt<'static>]`
//!
//! ShaderStruct shares the derive parser with Pod. Expression lowering uses explicit frame stacks.

use core::fmt::Write as _;
use proc_macro::{Delimiter, Group, Ident, Literal, Punct, Spacing, Span, TokenStream, TokenTree};

type IrResult<T> = Result<T, &'static str>;

/// Bounded UTF-8 scratch space. A failed write invalidates the whole expansion.
struct SmallStr<const N: usize> {
    buf: [u8; N],
    len: usize,
}

impl<const N: usize> SmallStr<N> {
    const fn new() -> Self {
        Self { buf: [0; N], len: 0 }
    }

    fn as_str(&self) -> IrResult<&str> {
        let bytes = self.buf.get(..self.len).ok_or("invalid GPU IR text length")?;
        match core::str::from_utf8(bytes) {
            Ok(text) => Ok(text),
            Err(error) if error.error_len().is_none() => Err("incomplete GPU IR UTF-8 sequence"),
            Err(_) => Err("invalid GPU IR text"),
        }
    }

    fn append(&mut self, args: core::fmt::Arguments<'_>) -> IrResult<()> {
        match self.write_fmt(args) {
            Ok(()) => Ok(()),
            Err(core::fmt::Error) => Err("GPU IR text limit exceeded"),
        }
    }
}

impl<const N: usize> core::fmt::Write for SmallStr<N> {
    fn write_str(&mut self, s: &str) -> core::fmt::Result {
        let end = self.len.checked_add(s.len()).ok_or(core::fmt::Error)?;
        let dest = self.buf.get_mut(self.len..end).ok_or(core::fmt::Error)?;
        dest.copy_from_slice(s.as_bytes());
        self.len = end;
        Ok(())
    }
}

fn put<T>(slots: &mut [Option<T>], index: usize, value: T, limit: &'static str) -> IrResult<()> {
    let slot = slots.get_mut(index).ok_or(limit)?;
    *slot = Some(value);
    Ok(())
}

fn take<T>(slots: &mut [Option<T>], index: usize) -> IrResult<T> {
    slots.get_mut(index).and_then(Option::take).ok_or("missing GPU IR operand or argument")
}

fn parent_frame<'a, T>(stack: &'a mut [Option<T>], top: &mut usize) -> IrResult<&'a mut T> {
    *top = (*top).checked_sub(1).ok_or("missing GPU IR parent frame")?;
    stack.get_mut(*top).and_then(Option::as_mut).ok_or("missing GPU IR parent frame")
}

/// Keep the token limit, but don't reserve 8192 token slots on the macro
/// thread's stack for each of twelve possible nested blocks.
struct TokBuf<const N: usize> {
    items: Vec<TokenTree>,
    len: usize,
}

impl<const N: usize> TokBuf<N> {
    fn from_stream(ts: TokenStream) -> IrResult<Self> {
        let mut items = Vec::new();
        for tt in ts {
            if items.len() == N {
                return Err("GPU IR token limit exceeded");
            }
            if let Err(_) = items.try_reserve(1) {
                return Err("cannot allocate GPU IR tokens");
            }
            items.push(tt);
        }
        Ok(Self { len: items.len(), items })
    }

    fn get(&self, idx: usize) -> Option<&TokenTree> {
        self.items.get(idx)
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
    // Only compare against fixed short keywords here.
    let mut tmp = SmallStr::<64>::new();
    write!(tmp, "{id}").is_ok() && tmp.as_str() == Ok(name)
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

fn emit(result: IrResult<TokenStream>, span: Span) -> TokenStream {
    match result {
        Ok(tokens) => tokens,
        Err(message) => super::Error::new(span, message).into_tokens(),
    }
}

/// Iteratively lower a field type slice (supporting plain types, paths, and nested `[T; N]`
/// fixed-size arrays) into a `::gpu::emit::IrTy` expression. Never silently drops unknown syntax.
fn lower_field_ir_ty(
    ty: TokenStream,
    span: Span,
) -> IrResult<TokenStream> {
    let mut cur = TokBuf::<64>::from_stream(ty)?;
    let mut arr_lens: [Option<TokenStream>; 8] = [const { None }; 8];
    let mut depth: usize = 0;

    loop {
        if cur.len == 0 {
            return Err("missing field type");
        }
        if cur.len == 1 {
            if let Some(TokenTree::Group(g)) = cur.get(0) {
                if g.delimiter() == Delimiter::Bracket {
                    if depth >= 8 {
                        return Err("fixed array nesting exceeds max depth 8");
                    }
                    let inner = TokBuf::<64>::from_stream(g.stream())?;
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
                        return Err("expected fixed-size array `[T; N]` (missing `; N`)");
                    };
                    if semi == 0 || semi + 1 >= inner.len {
                        return Err("expected fixed-size array `[T; N]` with element type and length");
                    }
                    let len = parse_array_len_u32_ts(&inner, semi + 1, inner.len, span)?
                        .ok_or("invalid array length")?;
                    put(&mut arr_lens, depth, len, "fixed array nesting exceeds max depth 8")?;
                    depth += 1;
                    let mut elem_stream = TokenStream::new();
                    let mut m = 0usize;
                    while m < semi {
                        if let Some(tt) = inner.get(m) {
                            elem_stream.extend([tt.clone()]);
                        }
                        m += 1;
                    }
                    cur = TokBuf::<64>::from_stream(elem_stream)?;
                    continue;
                }
                return Err("unsupported grouped field type in ShaderStruct (expected scalar, vector, matrix, struct, or `[T; N]`)");
            }
        }

        // Expect a plain identifier or `::`-separated path.
        let mut ty_str = SmallStr::<64>::new();
        let mut k = 0usize;
        while k < cur.len {
            match cur.get(k) {
                Some(TokenTree::Ident(tid)) => {
                    ty_str = SmallStr::new();
                    ty_str.append(format_args!("{tid}"))?;
                }
                Some(TokenTree::Punct(p)) if p.as_char() == ':' => {}
                Some(TokenTree::Group(_) | TokenTree::Literal(_) | TokenTree::Punct(_)) | None => {
                    return Err("unsupported field type syntax in ShaderStruct (expected scalar, vector, matrix, struct, or `[T; N]`)");
                }
            }
            k += 1;
        }
        if ty_str.as_str()?.is_empty() {
            return Err("missing type identifier in ShaderStruct field");
        }

        let mut ty_ts = map_ir_ty(ty_str.as_str()?, span);
        while depth > 0 {
            depth -= 1;
            let len_ts = take(&mut arr_lens, depth)?;
            let mut wrapped = TokenStream::new();
            p_path(&mut wrapped, &["gpu", "emit", "IrTy", "Array"], span);
            let mut args = TokenStream::new();
            p_ref(&mut args, ty_ts, span);
            p_punct(&mut args, ',', Spacing::Alone, span);
            args.extend(len_ts);
            p_group(&mut wrapped, Delimiter::Parenthesis, args, span);
            ty_ts = wrapped;
        }
        return Ok(ty_ts);
    }
}

/// Emit `impl Name { pub const IR: ::gpu::emit::IrStruct = ...; }` for `#[derive(gpu::ShaderStruct)]`.
pub(crate) fn expand_shader_struct(input: TokenStream) -> TokenStream {
    match super::parse_derive_input(input, "ShaderStruct").and_then(shader_struct) {
        Ok(tokens) => tokens,
        Err(error) => error.into_tokens(),
    }
}

fn shader_struct(parsed: super::ParsedStruct) -> Result<TokenStream, super::Error> {
    let name_id = parsed.name;
    let span = name_id.span();
    let error = |message: &str| super::Error::new(span, message);
    let mut name_str = SmallStr::<64>::new();
    name_str.append(format_args!("{name_id}")).map_err(error)?;
    if parsed.generic_span.is_some() || !super::supported_repr(&parsed.attrs, false)? {
        return Err(error("#[derive(gpu::ShaderStruct)] requires a non-generic #[repr(C)] struct"));
    }
    let super::StructFields::Named(fields) = parsed.fields else {
        return Err(error("#[derive(gpu::ShaderStruct)] requires a struct with named fields"));
    };

    let mut fields_arr = TokenStream::new();
    for field in fields {
        let Some(fname) = field.ident else {
            return Err(error("missing ShaderStruct field name"));
        };
        let field_error = |reason: &str| super::Error::new(
            fname.span(),
            format!("#[derive(gpu::ShaderStruct)] {name_id}::{fname}: {reason}"),
        );
        let mut fn_str = SmallStr::<64>::new();
        fn_str.append(format_args!("{fname}")).map_err(field_error)?;
        let ty_ts = lower_field_ir_ty(field.ty.into_iter().collect(), fname.span()).map_err(field_error)?;
        p_path(&mut fields_arr, &["gpu", "emit", "IrField"], fname.span());
        let mut body = TokenStream::new();
        p_ident(&mut body, "name", fname.span());
        p_punct(&mut body, ':', Spacing::Alone, fname.span());
        p_str(&mut body, fn_str.as_str().map_err(field_error)?, fname.span());
        p_punct(&mut body, ',', Spacing::Alone, fname.span());
        p_ident(&mut body, "ty", fname.span());
        p_punct(&mut body, ':', Spacing::Alone, fname.span());
        body.extend(ty_ts);
        p_group(&mut fields_arr, Delimiter::Brace, body, fname.span());
        p_punct(&mut fields_arr, ',', Spacing::Alone, fname.span());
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
    p_str(&mut st, name_str.as_str().map_err(error)?, span);
    p_punct(&mut st, ',', Spacing::Alone, span);
    p_ident(&mut st, "fields", span);
    p_punct(&mut st, ':', Spacing::Alone, span);
    p_punct(&mut st, '&', Spacing::Alone, span);
    p_group(&mut st, Delimiter::Bracket, fields_arr, span);
    p_group(&mut impl_body, Delimiter::Brace, st, span);
    p_punct(&mut impl_body, ';', Spacing::Alone, span);
    p_group(&mut out, Delimiter::Brace, impl_body, span);
    Ok(out)
}

/// Emit `pub const IR_BODY: &'static [::gpu::emit::IrStmt<'static>] = &[...];` for an entry body.
pub(crate) fn emit_ir_body_const(
    bindings: &mut TokenStream,
    entry: &str,
    body_stream: TokenStream,
    vertex_fn_name: Option<&str>,
    span: Span,
) -> IrResult<TokenStream> {
    let mut vs_out = SmallStr::<80>::new();
    let vs_ref = match vertex_fn_name {
        Some(n) => {
            vs_out.append(format_args!("{n}_out"))?;
            Some(vs_out.as_str()?)
        }
        None => None,
    };
    let lowered = lower_block(body_stream, vs_ref, true, span)?;
    let mut out = TokenStream::new();
    p_ident(&mut out, "pub", span);
    p_ident(&mut out, "const", span);
    p_ident(&mut out, "IR_BODY", span);
    let mut annotation = TokenStream::new();
    p_punct(&mut annotation, ':', Spacing::Alone, span);
    p_punct(&mut annotation, '&', Spacing::Alone, span);
    p_punct(&mut annotation, '\'', Spacing::Joint, span);
    p_ident(&mut annotation, "static", span);
    let mut slice_ty = TokenStream::new();
    p_path(&mut slice_ty, &["gpu", "emit", "IrStmt"], span);
    p_punct(&mut slice_ty, '<', Spacing::Alone, span);
    p_punct(&mut slice_ty, '\'', Spacing::Joint, span);
    p_ident(&mut slice_ty, "static", span);
    p_punct(&mut slice_ty, '>', Spacing::Alone, span);
    p_group(&mut annotation, Delimiter::Bracket, slice_ty, span);
    p_punct(&mut annotation, '=', Spacing::Alone, span);
    // Shared array lengths can refer to constants in the shader's scope.
    let binding = format!("__gpu_entry_ir_{entry}");
    p_ident(bindings, "const", span);
    p_ident(bindings, &binding, span);
    bindings.extend(annotation.clone());
    p_punct(bindings, '&', Spacing::Alone, span);
    p_group(bindings, Delimiter::Bracket, lowered, span);
    p_punct(bindings, ';', Spacing::Alone, span);
    out.extend(annotation);
    p_ident(&mut out, "super", span);
    p_colon2(&mut out, span);
    p_ident(&mut out, &binding, span);
    p_punct(&mut out, ';', Spacing::Alone, span);
    Ok(out)
}

/// Emit `#[gpu::helper]` companion module `pub mod <name> { pub const IR: ::gpu::emit::IrFn<'static> = ...; }`.
pub(crate) fn expand_helper(item: TokenStream, parsed: super::ParsedFn) -> TokenStream {
    let span = parsed.name.span();
    emit(helper(item, parsed), span)
}

fn helper(mut out: TokenStream, parsed: super::ParsedFn) -> IrResult<TokenStream> {
    let name_id = parsed.name;
    let span = name_id.span();
    let mut fn_name = SmallStr::<64>::new();
    fn_name.append(format_args!("{name_id}"))?;

    // A scan for the last identifier silently turned array parameters into
    // Void and references into by-value parameters. Lower the entire type.
    let mut params_ts = TokenStream::new();
    let has_array = parsed.params.iter().flat_map(|p| p.ty.iter()).chain(parsed.ret_ty.iter())
        .any(|token| matches!(token, TokenTree::Group(g) if g.delimiter() == Delimiter::Bracket));
    for param in parsed.params {
        let sp = param.ident.span();
        let ty = lower_field_ir_ty(param.ty.into_iter().collect(), sp)?;
        p_path(&mut params_ts, &["gpu", "emit", "IrFnParam"], sp);
        let mut pbody = TokenStream::new();
        p_ident(&mut pbody, "name", sp);
        p_punct(&mut pbody, ':', Spacing::Alone, sp);
        p_str(&mut pbody, &param.name, sp);
        p_punct(&mut pbody, ',', Spacing::Alone, sp);
        p_ident(&mut pbody, "ty", sp);
        p_punct(&mut pbody, ':', Spacing::Alone, sp);
        pbody.extend(ty);
        p_group(&mut params_ts, Delimiter::Brace, pbody, sp);
        p_punct(&mut params_ts, ',', Spacing::Alone, sp);
    }

    let ret_ty = match parsed.ret_ty.as_slice() {
        [TokenTree::Group(g)] if g.delimiter() == Delimiter::Parenthesis && g.stream().is_empty() => {
            map_ir_ty("()", span)
        }
        tokens => lower_field_ir_ty(tokens.iter().cloned().collect(), span)?,
    };
    let lowered = lower_block(parsed.body_stream, None, true, span)?;

    let mut mbody = TokenStream::new();
    p_ident(&mut mbody, "pub", span);
    p_ident(&mut mbody, "const", span);
    p_ident(&mut mbody, "IR", span);
    let mut annotation = TokenStream::new();
    p_punct(&mut annotation, ':', Spacing::Alone, span);
    p_path(&mut annotation, &["gpu", "emit", "IrFn"], span);
    p_punct(&mut annotation, '<', Spacing::Alone, span);
    p_punct(&mut annotation, '\'', Spacing::Joint, span);
    p_ident(&mut annotation, "static", span);
    p_punct(&mut annotation, '>', Spacing::Alone, span);
    p_punct(&mut annotation, '=', Spacing::Alone, span);
    mbody.extend(annotation.clone());
    let mut fbody = TokenStream::new();
    p_ident(&mut fbody, "name", span);
    p_punct(&mut fbody, ':', Spacing::Alone, span);
    p_str(&mut fbody, fn_name.as_str()?, span);
    p_punct(&mut fbody, ',', Spacing::Alone, span);
    p_ident(&mut fbody, "params", span);
    p_punct(&mut fbody, ':', Spacing::Alone, span);
    p_punct(&mut fbody, '&', Spacing::Alone, span);
    p_group(&mut fbody, Delimiter::Bracket, params_ts, span);
    p_punct(&mut fbody, ',', Spacing::Alone, span);
    p_ident(&mut fbody, "ret", span);
    p_punct(&mut fbody, ':', Spacing::Alone, span);
    fbody.extend(ret_ty);
    p_punct(&mut fbody, ',', Spacing::Alone, span);
    p_ident(&mut fbody, "body", span);
    p_punct(&mut fbody, ':', Spacing::Alone, span);
    p_punct(&mut fbody, '&', Spacing::Alone, span);
    p_group(&mut fbody, Delimiter::Bracket, lowered, span);
    // Keep length expressions in the function's scope. A glob import in
    // the companion module cannot preserve self:: or super:: paths.
    if has_array {
        let name = fn_name.as_str()?;
        let binding = format!("__gpu_helper_ir_{}", name.strip_prefix("r#").unwrap_or(name));
        p_ident(&mut out, "const", span);
        p_ident(&mut out, &binding, span);
        out.extend(annotation);
        p_path(&mut out, &["gpu", "emit", "IrFn"], span);
        p_group(&mut out, Delimiter::Brace, fbody, span);
        p_punct(&mut out, ';', Spacing::Alone, span);
        p_ident(&mut mbody, "super", span);
        p_colon2(&mut mbody, span);
        p_ident(&mut mbody, &binding, span);
    } else {
        p_path(&mut mbody, &["gpu", "emit", "IrFn"], span);
        p_group(&mut mbody, Delimiter::Brace, fbody, span);
    }
    p_punct(&mut mbody, ';', Spacing::Alone, span);

    p_ident(&mut out, "pub", span);
    p_ident(&mut out, "mod", span);
    out.extend([TokenTree::Ident(name_id)]);
    p_group(&mut out, Delimiter::Brace, mbody, span);
    Ok(out)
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
) -> IrResult<TokenStream> {
    let mut stack: [Option<BlockFrame>; 12] = [const { None }; 12];
    let root = BlockFrame {
        toks: TokBuf::from_stream(root_stream)?,
        pos: 0,
        out: TokenStream::new(),
        is_fn_root,
        parent: BlockParent::Root,
    };
    put(&mut stack, 0, root, "missing GPU IR block root")?;
    let mut top: usize = 0;
    let mut match_counter: u32 = 0;

    loop {
        let finished = match stack.get(top).and_then(Option::as_ref) {
            Some(f) => f.pos >= f.toks.len,
            None => return Err("missing GPU IR block frame"),
        };

        if finished {
            let Some(frame) = stack.get_mut(top).and_then(Option::take) else {
                return Err("missing GPU IR block frame");
            };
            match frame.parent {
                BlockParent::Root => return Ok(frame.out),
                BlockParent::Inline => {
                    let parent_f = parent_frame(&mut stack, &mut top)?;
                    parent_f.out.extend(frame.out);
                }
                BlockParent::IfThen { cond, else_stream, span } => {
                    if let Some(es) = else_stream {
                        let slot = stack.get_mut(top).ok_or("missing GPU IR frame")?;
                        *slot = Some(BlockFrame {
                            toks: TokBuf::from_stream(es)?,
                            pos: 0,
                            out: TokenStream::new(),
                            is_fn_root: false,
                            parent: BlockParent::IfElse { cond, then_body: frame.out, span },
                        });
                        continue;
                    }
                    let parent_f = parent_frame(&mut stack, &mut top)?;
                    emit_if_stmt(&mut parent_f.out, cond, frame.out, TokenStream::new(), span);
                }
                BlockParent::IfElse { cond, then_body, span } => {
                    let parent_f = parent_frame(&mut stack, &mut top)?;
                    emit_if_stmt(&mut parent_f.out, cond, then_body, frame.out, span);
                }
                BlockParent::While { cond, span } => {
                    let parent_f = parent_frame(&mut stack, &mut top)?;
                    emit_while_stmt(&mut parent_f.out, cond, frame.out, span);
                }
                BlockParent::ForRange { var, start, end, span } => {
                    let parent_f = parent_frame(&mut stack, &mut top)?;
                    emit_for_stmt(&mut parent_f.out, var.as_str()?, start, end, frame.out, span);
                }
                BlockParent::Match { scrut_var, cur_cond, mut arms, mut arm_count, remaining, span } => {
                    put(&mut arms, arm_count, (cur_cond, frame.out), "GPU IR match arm limit exceeded")?;
                    arm_count += 1;
                    if !remaining.is_empty() {
                        if let Some((next_cond, next_body, next_rest)) =
                            next_match_arm(remaining, scrut_var.as_str()?, span)?
                        {
                            let slot = stack.get_mut(top).ok_or("missing GPU IR frame")?;
                            *slot = Some(BlockFrame {
                                toks: TokBuf::from_stream(next_body)?,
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
                    let mut acc = TokenStream::new();
                    let mut k = arm_count;
                    while k > 0 {
                        k -= 1;
                        let (cond_opt, body_ts) = take(&mut arms, k)?;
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
                    let parent_f = parent_frame(&mut stack, &mut top)?;
                    parent_f.out.extend(acc);
                }
            }
            continue;
        }

        // Process the top frame’s next statement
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
                    var_name.append(format_args!("{id}"))?;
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
                            tname.append(format_args!("{tid}"))?;
                        }
                        cur += 1;
                    }
                    ty_end = cur;
                    if !tname.as_str()?.is_empty() {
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
                    var_name.as_str()?,
                    &f.toks,
                    ty_start..ty_end,
                    expr_start..cur,
                    sp,
                )? {
                    let init = lower_expr_range(&f.toks, expr_start, cur, sp)?;
                    emit_let_stmt(&mut f.out, var_name.as_str()?, ty_opt.as_ref().map(SmallStr::as_str).transpose()?, mutable, init, sp);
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
                let cond = lower_expr_range(&f.toks, p + 1, cur, sp)?;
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
                                es.extend([tt.clone()]);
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
                    toks: TokBuf::from_stream(then_stream)?,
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
                let cond = lower_expr_range(&f.toks, p + 1, cur, sp)?;
                let body_stream = match f.toks.get(cur) {
                    Some(TokenTree::Group(g)) => g.stream(),
                    Some(TokenTree::Ident(_) | TokenTree::Literal(_) | TokenTree::Punct(_)) | None => TokenStream::new(),
                };
                f.pos = cur + 1;
                push_frame = Some(BlockFrame {
                    toks: TokBuf::from_stream(body_stream)?,
                    pos: 0,
                    out: TokenStream::new(),
                    is_fn_root: false,
                    parent: BlockParent::While { cond, span: sp },
                });
            } else if is_id(f.toks.get(p), "for") {
                let sp = f.toks.get(p).map_or(root_span, TokenTree::span);
                let mut vname = SmallStr::<64>::new();
                if let Some(TokenTree::Ident(vid)) = f.toks.get(p + 1) {
                    vname.append(format_args!("{vid}"))?;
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
                        if is_p(f.toks.get(cur + 2), '=') {
                            return Err("GPU IR for loops require an exclusive range");
                        }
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
                let start_e = lower_expr_range(&f.toks, start_pos, dots, sp)?;
                let end_e = lower_expr_range(&f.toks, end_start, cur, sp)?;
                let body_stream = match f.toks.get(cur) {
                    Some(TokenTree::Group(g)) => g.stream(),
                    Some(TokenTree::Ident(_) | TokenTree::Literal(_) | TokenTree::Punct(_)) | None => TokenStream::new(),
                };
                f.pos = cur + 1;
                push_frame = Some(BlockFrame {
                    toks: TokBuf::from_stream(body_stream)?,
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
                    scrut_var.append(format_args!("{id}"))?;
                } else {
                    scrut_var.append(format_args!("_m{match_counter}"))?;
                    match_counter = match_counter.checked_add(1).ok_or("GPU IR match counter overflow")?;
                    let scrut_expr = lower_expr_range(&f.toks, p + 1, cur, sp)?;
                    emit_let_stmt(&mut f.out, scrut_var.as_str()?, None, false, scrut_expr, sp);
                }
                f.pos = next_pos;
                if let Some((first_cond, first_body, rest)) =
                    next_match_arm(arms_stream, scrut_var.as_str()?, sp)?
                {
                    push_frame = Some(BlockFrame {
                        toks: TokBuf::from_stream(first_body)?,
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
                    toks: TokBuf::from_stream(body_stream)?,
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
                emit_return_stmt(&mut f.out, &f.toks, p + 1, cur, vertex_out_struct, sp)?;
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
                                assign_pos = Some((cur.checked_sub(width).ok_or("invalid GPU IR assignment")?, cur + 1, op));
                            }
                        }
                    }
                    cur += 1;
                }
                let has_semi = cur < f.toks.len && is_p(f.toks.get(cur), ';');
                if let Some((ap, rhs_start, op_opt)) = assign_pos {
                    let lhs = lower_expr_range(&f.toks, p, ap, sp)?;
                    let rhs = lower_expr_range(&f.toks, rhs_start, cur, sp)?;
                    let val = match op_opt {
                        None => rhs,
                        Some(op_name) => {
                            check_literal_rhs(op_name, &f.toks, rhs_start, cur, 0)?;
                            let lhs2 = lower_expr_range(&f.toks, p, ap, sp)?;
                            mk_binary(op_name, lhs2, rhs, sp)
                        }
                    };
                    emit_assign_stmt(&mut f.out, lhs, val, sp);
                } else if cur == p + 2 && is_id(f.toks.get(p), "discard")
                    && matches!(f.toks.get(p + 1), Some(TokenTree::Group(g))
                        if g.delimiter() == Delimiter::Parenthesis && g.stream().is_empty())
                {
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
                    && try_emit_raw_out_write(&mut f.out, &f.toks, p, sp)?
                {
                    // Emitted `buf[idx] = val;`
                } else if !has_semi && f.is_fn_root {
                    emit_return_stmt(&mut f.out, &f.toks, p, cur, vertex_out_struct, sp)?;
                } else {
                    let e = lower_expr_range(&f.toks, p, cur, sp)?;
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
            put(&mut stack, top, nf, "GPU IR nesting limit exceeded")?;
        }
    }
}

/// Parses one arm (`pat [| pat ...] => { ... } | expr,`) from a `match` body stream, returning
/// `(cond_opt, arm_body_stream, remaining_stream)` where `cond_opt == None` for the `_` wildcard.
fn next_match_arm(
    stream: TokenStream,
    scrut_var: &str,
    span: Span,
) -> IrResult<Option<(Option<TokenStream>, TokenStream, TokenStream)>> {
    let toks = TokBuf::<8192>::from_stream(stream)?;
    let mut pos = 0usize;
    while pos < toks.len && is_p(toks.get(pos), ',') {
        pos += 1;
    }
    if pos >= toks.len {
        return Ok(None);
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
        return Err("expected match arm arrow");
    }

    let cond_opt = if arrow == pos + 1 && is_id(toks.get(pos), "_") {
        None
    } else {
        // Each occupied level represents 2^level alternatives. Merge equal
        // runs left-to-right so a flat pattern cannot produce thousands of
        // nested token groups. Fourteen slots cover the 8192-token limit.
        let mut levels: [Option<TokenStream>; 14] = [const { None }; 14];
        let mut alt_start = pos;
        let mut k = pos;
        while k <= arrow {
            let at_sep = k == arrow || (is_p(toks.get(k), '|') && !is_jp(toks.get(k), '|'));
            if at_sep {
                if k > alt_start {
                    let alt_expr = lower_expr_range(&toks, alt_start, k, span)?;
                    let mut run = mk_binary("Eq", mk_var(scrut_var, span), alt_expr, span);
                    let mut level = 0;
                    loop {
                        let slot = levels.get_mut(level).ok_or("too many GPU IR match alternatives")?;
                        let Some(left) = slot.take() else {
                            *slot = Some(run);
                            break;
                        };
                        run = mk_binary("Or", left, run, span);
                        level += 1;
                    }
                }
                alt_start = k + 1;
            }
            k += 1;
        }
        let combined = levels.into_iter().flatten().reduce(|right, left| mk_binary("Or", left, right, span));
        Some(combined.ok_or("expected GPU IR match pattern")?)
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
                arm_body.extend([tt.clone()]);
            }
            k += 1;
        }
        next = if k < toks.len { k + 1 } else { k };
    }

    let mut rest = TokenStream::new();
    let mut r = next;
    while r < toks.len {
        if let Some(tt) = toks.get(r) {
            rest.extend([tt.clone()]);
        }
        r += 1;
    }

    Ok(Some((cond_opt, arm_body, rest)))
}

fn is_workgroup_barrier_call<const N: usize>(toks: &TokBuf<N>, start: usize, end: usize) -> bool {
    if end < start + 2 {
        return false;
    }
    let Some(TokenTree::Group(cg)) = toks.get(end - 1) else {
        return false;
    };
    if cg.delimiter() != Delimiter::Parenthesis || !cg.stream().is_empty() {
        return false;
    }
    let mut k = start;
    if is_jp(toks.get(k), ':') && is_p(toks.get(k + 1), ':') {
        k += 2;
    }
    while k < end - 1 {
        let Some(TokenTree::Ident(id)) = toks.get(k) else {
            return false;
        };
        k += 1;
        if k == end - 1 {
            return id_eq(id, "workgroup_barrier");
        }
        if !(is_jp(toks.get(k), ':') && is_p(toks.get(k + 1), ':')) {
            return false;
        }
        k += 2;
        // The SPMD API also spells the barrier Uniform::<()>::workgroup_barrier().
        if id_eq(id, "Uniform") && is_p(toks.get(k), '<') {
            if !matches!(toks.get(k + 1), Some(TokenTree::Group(g))
                if g.delimiter() == Delimiter::Parenthesis && g.stream().is_empty())
                || !is_p(toks.get(k + 2), '>')
                || !is_jp(toks.get(k + 3), ':')
                || !is_p(toks.get(k + 4), ':')
            {
                return false;
            }
            k += 5;
        }
    }
    false
}

fn parse_array_len_u32_ts<const N: usize>(
    toks: &TokBuf<N>,
    start: usize,
    end: usize,
    span: Span,
) -> IrResult<Option<TokenStream>> {
    if start >= end {
        return Ok(None);
    }
    let expr = toks.items.get(start..end).ok_or("invalid GPU array length range")?;
    // Parse only fixed scaffolding. Splice the caller's original expression tokens
    // unchanged, including their hygiene and raw identifiers.
    let Ok(mut checked) = "let __gpu_len: ::core::primitive::usize =".parse::<TokenStream>() else {
        return Err("cannot emit GPU array length binding");
    };
    checked.extend(expr.iter().cloned());
    // TryFrom is not const. Validate the bit width before taking the low bytes.
    // A 16-bit usize provides only the first two bytes.
    let Ok(narrow) = "
        ;
        ::core::assert!(__gpu_len > 0 && __gpu_len.ilog2() < 32);
        let [__gpu_a, __gpu_b, __gpu_high @ ..] = __gpu_len.to_le_bytes();
        let [__gpu_c, __gpu_d] = if let [__gpu_x, __gpu_y, ..] = __gpu_high.as_slice() {
            [*__gpu_x, *__gpu_y]
        } else {
            [0, 0]
        };
        ::core::primitive::u32::from_le_bytes([__gpu_a, __gpu_b, __gpu_c, __gpu_d])
    ".parse::<TokenStream>() else {
        return Err("cannot emit checked GPU array length");
    };
    checked.extend(narrow);
    let mut len_ts = TokenStream::new();
    p_group(&mut len_ts, Delimiter::Brace, checked, span);
    Ok(Some(len_ts))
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
) -> IrResult<bool> {
    let (ty_start, ty_end) = (ty.start, ty.end);
    let (expr_start, expr_end) = (expr.start, expr.end);
    if var_name.is_empty() || expr_end < expr_start + 2 {
        return Ok(false);
    }
    let Some(TokenTree::Group(call_g)) = toks.get(expr_end - 1) else {
        return Ok(false);
    };
    if call_g.delimiter() != Delimiter::Parenthesis {
        return Ok(false);
    }
    if !call_g.stream().is_empty() {
        return Ok(false);
    }

    // Walk leading path segments `[::][path::]*workgroup_shared`
    let mut k = expr_start;
    if is_jp(toks.get(k), ':') && is_p(toks.get(k + 1), ':') {
        k += 2;
    }
    let mut found_ws = false;
    while k < expr_end - 1 {
        let Some(TokenTree::Ident(id)) = toks.get(k) else {
            return Ok(false);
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
                return Ok(false);
            }
        }
    }
    if !found_ws {
        return Ok(false);
    }

    // Extract `(elem_ty_name, len_ts)` from either turbofish `::<T, N>` or `: [T; N]`.
    let mut elem_ty_name = SmallStr::<64>::new();
    let len_ts_opt;

    if k < expr_end - 1 && is_p(toks.get(k), '<') {
        // Turbofish `<T, N>` ending at `>` right before `()`
        let close_pos = expr_end - 2;
        if !is_p(toks.get(close_pos), '>') || close_pos <= k + 1 {
            return Ok(false);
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
            return Ok(false);
        };
        let mut t = k + 1;
        while t < cpos {
            if let Some(TokenTree::Ident(tid)) = toks.get(t) {
                elem_ty_name = SmallStr::new();
                elem_ty_name.append(format_args!("{tid}"))?;
            }
            t += 1;
        }
        // A trailing generic separator is not part of the length expression.
        let len_end = if is_p(toks.get(close_pos - 1), ',') { close_pos - 1 } else { close_pos };
        len_ts_opt = parse_array_len_u32_ts(toks, cpos + 1, len_end, span)?;
    } else if k == expr_end - 1 && ty_end == ty_start + 1 {
        // Type annotation `: [T; N]`
        let Some(TokenTree::Group(bg)) = toks.get(ty_start) else {
            return Ok(false);
        };
        if bg.delimiter() != Delimiter::Bracket {
            return Ok(false);
        }
        let inner = TokBuf::<64>::from_stream(bg.stream())?;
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
            return Ok(false);
        };
        let mut t = 0usize;
        while t < spos {
            if let Some(TokenTree::Ident(tid)) = inner.get(t) {
                elem_ty_name = SmallStr::new();
                elem_ty_name.append(format_args!("{tid}"))?;
            }
            t += 1;
        }
        len_ts_opt = parse_array_len_u32_ts(&inner, spos + 1, inner.len, span)?;
    } else {
        return Ok(false);
    }

    if elem_ty_name.as_str()?.is_empty() {
        return Ok(false);
    }
    let Some(len_ts) = len_ts_opt else {
        return Ok(false);
    };

    p_path(out, &["gpu", "emit", "IrStmt", "SharedArray"], span);
    let mut b = TokenStream::new();
    p_ident(&mut b, "name", span);
    p_punct(&mut b, ':', Spacing::Alone, span);
    p_str(&mut b, var_name, span);
    p_punct(&mut b, ',', Spacing::Alone, span);
    p_ident(&mut b, "elem_ty", span);
    p_punct(&mut b, ':', Spacing::Alone, span);
    b.extend(map_ir_ty(elem_ty_name.as_str()?, span));
    p_punct(&mut b, ',', Spacing::Alone, span);
    p_ident(&mut b, "len", span);
    p_punct(&mut b, ':', Spacing::Alone, span);
    b.extend(len_ts);
    p_group(out, Delimiter::Brace, b, span);
    p_punct(out, ',', Spacing::Alone, span);
    Ok(true)
}

fn try_emit_raw_out_write<const N: usize>(
    out: &mut TokenStream,
    toks: &TokBuf<N>,
    p: usize,
    span: Span,
) -> IrResult<bool> {
    let Some(TokenTree::Ident(buf_id)) = toks.get(p) else {
        return Ok(false);
    };
    let Some(TokenTree::Group(ag)) = toks.get(p + 3) else {
        return Ok(false);
    };
    let atoks = TokBuf::<512>::from_stream(ag.stream())?;
    // Must not start with `&` (which is `compute::Out::write(&t, val)`, not `RawOut::write(idx, val)`).
    if is_p(atoks.get(0), '&') {
        return Ok(false);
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
                return Ok(false);
            }
            comma = Some(i);
        }
        i += 1;
    }
    let Some(cpos) = comma else {
        return Ok(false);
    };
    if cpos == 0 || cpos + 1 >= alen {
        return Ok(false);
    }
    let mut buf_name = SmallStr::<64>::new();
    buf_name.append(format_args!("{buf_id}"))?;
    let idx_e = lower_expr_range(&atoks, 0, cpos, span)?;
    let val_e = lower_expr_range(&atoks, cpos + 1, alen, span)?;
    let target = mk_index(mk_var(buf_name.as_str()?, span), idx_e, span);
    emit_assign_stmt(out, target, val_e, span);
    Ok(true)
}

fn emit_return_stmt<const N: usize>(
    out: &mut TokenStream,
    toks: &TokBuf<N>,
    start: usize,
    end: usize,
    vertex_out_struct: Option<&str>,
    span: Span,
) -> IrResult<()> {
    if start >= end {
        p_path(out, &["gpu", "emit", "IrStmt", "Return"], span);
        let mut inner = TokenStream::new();
        p_path(&mut inner, &["core", "option", "Option", "None"], span);
        p_group(out, Delimiter::Parenthesis, inner, span);
        p_punct(out, ',', Spacing::Alone, span);
        return Ok(());
    }
    // Vertex struct return: `SlugSiteVaryings { pos: Position(...), uv: ..., ... }`
    if let Some(vs_out) = vertex_out_struct {
        if let (Some(TokenTree::Ident(_)), Some(TokenTree::Group(fg))) = (toks.get(start), toks.get(start + 1)) {
            if start + 2 == end && fg.delimiter() == Delimiter::Brace {
                let mut init_c = TokenStream::new();
                p_path(&mut init_c, &["gpu", "emit", "IrExpr", "Construct"], span);
                let mut cargs = TokenStream::new();
                cargs.extend(map_ir_ty(vs_out, span));
                p_punct(&mut cargs, ',', Spacing::Alone, span);
                p_punct(&mut cargs, '&', Spacing::Alone, span);
                p_group(&mut cargs, Delimiter::Bracket, TokenStream::new(), span);
                p_group(&mut init_c, Delimiter::Parenthesis, cargs, span);
                emit_let_stmt(out, "_out", Some(vs_out), true, init_c, span);

                let ftoks = TokBuf::<512>::from_stream(fg.stream())?;
                let mut i = 0usize;
                while i < ftoks.len {
                    if let Some(TokenTree::Ident(fid)) = ftoks.get(i) {
                        let mut fname = SmallStr::<64>::new();
                        fname.append(format_args!("{fid}"))?;
                        if is_p(ftoks.get(i + 1), ':') && !is_jp(ftoks.get(i + 1), ':') {
                            let mut j = i + 2;
                            while j < ftoks.len && !is_p(ftoks.get(j), ',') {
                                j += 1;
                            }
                            let val = lower_expr_range(&ftoks, i + 2, j, fid.span())?;
                            let target = mk_field(mk_var("_out", fid.span()), fname.as_str()?, fid.span());
                            emit_assign_stmt(out, target, val, fid.span());
                            i = j + 1;
                            continue;
                        }
                        if i + 1 >= ftoks.len || is_p(ftoks.get(i + 1), ',') {
                            let val = mk_var(fname.as_str()?, fid.span());
                            let target = mk_field(mk_var("_out", fid.span()), fname.as_str()?, fid.span());
                            emit_assign_stmt(out, target, val, fid.span());
                            i += 2;
                            continue;
                        }
                    }
                    return Err("expected named GPU vertex fields without struct update syntax");
                }

                p_path(out, &["gpu", "emit", "IrStmt", "Return"], span);
                let mut inner = TokenStream::new();
                p_path(&mut inner, &["core", "option", "Option", "Some"], span);
                p_group(&mut inner, Delimiter::Parenthesis, mk_var("_out", span), span);
                p_group(out, Delimiter::Parenthesis, inner, span);
                p_punct(out, ',', Spacing::Alone, span);
                return Ok(());
            }
        }
    }

    let expr = lower_expr_range(toks, start, end, span)?;
    p_path(out, &["gpu", "emit", "IrStmt", "Return"], span);
    let mut inner = TokenStream::new();
    p_path(&mut inner, &["core", "option", "Option", "Some"], span);
    p_group(&mut inner, Delimiter::Parenthesis, expr, span);
    p_group(out, Delimiter::Parenthesis, inner, span);
    p_punct(out, ',', Spacing::Alone, span);
    Ok(())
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
            p_path(&mut b, &["core", "option", "Option", "Some"], span);
            p_group(&mut b, Delimiter::Parenthesis, map_ir_ty(t, span), span);
        }
        None => p_path(&mut b, &["core", "option", "Option", "None"], span),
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

    fn push_val(&mut self, v: TokenStream) -> IrResult<()> {
        put(&mut self.vals, self.vlen, v, "GPU IR operand limit exceeded")?;
        self.vlen += 1;
        Ok(())
    }

    fn pop_val(&mut self) -> IrResult<TokenStream> {
        self.vlen = self.vlen.checked_sub(1).ok_or("missing GPU IR operand")?;
        take(&mut self.vals, self.vlen)
    }

    fn apply_top_op(&mut self) -> IrResult<()> {
        if self.olen == 0 {
            return Err("missing GPU IR operator");
        }
        self.olen -= 1;
        let op = take(&mut self.ops, self.olen)?;
        match op {
            Op::Unary(u) => {
                let a = self.pop_val()?;
                let res = mk_unary(u, a, self.span);
                self.push_val(res)?;
            }
            Op::Binary(b, _) => {
                let rhs = self.pop_val()?;
                let lhs = self.pop_val()?;
                let res = mk_binary(b, lhs, rhs, self.span);
                self.push_val(res)?;
            }
        }
        Ok(())
    }

    fn push_op(&mut self, op: Op) -> IrResult<()> {
        let is_unary = matches!(op, Op::Unary(_));
        if !is_unary {
            while self.olen > 0 {
                let op_slot = self.ops.get(self.olen - 1).and_then(|o| *o);
                let top_prec = op_slot.ok_or("missing GPU IR operator")?.prec();
                if top_prec >= op.prec() {
                    self.apply_top_op()?;
                } else {
                    break;
                }
            }
        }
        put(&mut self.ops, self.olen, op, "GPU IR operator limit exceeded")?;
        self.olen += 1;
        Ok(())
    }

    fn finish_subexpr(&mut self) -> IrResult<TokenStream> {
        while self.olen > 0 {
            self.apply_top_op()?;
        }
        self.pop_val()
    }
}

fn require_transparent_projection(index: &str) -> IrResult<()> {
    if index != "0" {
        return Err("GPU IR only supports transparent .0 projections");
    }
    Ok(())
}

fn lower_expr_range<const N: usize>(src: &TokBuf<N>, start: usize, end: usize, root_span: Span) -> IrResult<TokenStream> {
    let tokens = src.items.get(start..end).ok_or("invalid GPU IR expression range")?;
    let root_buf = TokBuf::<512>::from_stream(tokens.iter().cloned().collect())?;
    let root_len = root_buf.len;

    let mut stack: [Option<ExprFrame>; 20] = [const { None }; 20];
    let root = ExprFrame::new(root_buf, 0, root_len, ExprKind::Root, root_span);
    put(&mut stack, 0, root, "missing GPU IR expression root")?;
    let mut top: usize = 0;
    // The frame bound alone doesn't bound the depth of generated IR.
    // Postfix chains and left-associative operators nest even in flat input.
    let mut steps = 1024usize;
    loop {
        steps = steps.checked_sub(1).ok_or("GPU IR expression work limit exceeded")?;
        let done = match stack.get(top).and_then(Option::as_ref) {
            Some(f) => f.pos >= f.end,
            None => return Err("missing GPU IR expression frame"),
        };

        if done {
            let Some(mut f) = stack.get_mut(top).and_then(Option::take) else {
                return Err("missing GPU IR expression frame");
            };
            let has_val = f.vlen > 0 || f.olen > 0;
            let last_val = if has_val { Some(f.finish_subexpr()?) } else { None };
            let result = match f.kind {
                ExprKind::SelectCond { then_stream, else_stream, span } => {
                    let cond = last_val.ok_or("missing GPU IR expression")?;
                    let buf = TokBuf::<512>::from_stream(then_stream)?;
                    let blen = buf.len;
                    let slot = stack.get_mut(top).ok_or("missing GPU IR frame")?;
                    *slot = Some(ExprFrame::new(
                        buf,
                        0,
                        blen,
                        ExprKind::SelectThen { cond, else_stream, span },
                        span,
                    ));
                    continue;
                }
                ExprKind::SelectThen { cond, else_stream, span } => {
                    let then_val = last_val.ok_or("missing GPU IR expression")?;
                    let buf = TokBuf::<512>::from_stream(else_stream)?;
                    let blen = buf.len;
                    let slot = stack.get_mut(top).ok_or("missing GPU IR frame")?;
                    *slot = Some(ExprFrame::new(
                        buf,
                        0,
                        blen,
                        ExprKind::SelectElse { cond, then_val, span },
                        span,
                    ));
                    continue;
                }
                ExprKind::Root | ExprKind::Paren => {
                    last_val.ok_or("missing GPU IR expression")?
                }
                ExprKind::Index { base, span } => {
                    let idx_e = last_val.ok_or("missing GPU IR expression")?;
                    mk_index(base, idx_e, span)
                }
                ExprKind::Call { callee, mut args, mut argc, span } => {
                    if let Some(lv) = last_val {
                        put(&mut args, argc, lv, "GPU IR argument or field limit exceeded")?;
                        argc += 1;
                    }
                    let expr = finalize_call(callee.as_str()?, &mut args, argc, span)?;
                    if args.iter().any(Option::is_some) {
                        return Err("unexpected extra GPU IR argument");
                    }
                    expr
                }
                ExprKind::Method { obj, method, mut args, mut argc, span } => {
                    if let Some(lv) = last_val {
                        put(&mut args, argc, lv, "GPU IR argument or field limit exceeded")?;
                        argc += 1;
                    }
                    let expr = finalize_method(obj, method.as_str()?, &mut args, argc, span)?;
                    if args.iter().any(Option::is_some) {
                        return Err("unexpected extra GPU IR argument");
                    }
                    expr
                }
                ExprKind::SelectElse { cond, then_val, span } => {
                    let else_val = last_val.ok_or("missing GPU IR expression")?;
                    mk_select(cond, then_val, else_val, span)
                }
                ExprKind::StructLit { ty_name, mut fields, mut field_count, span } => {
                    if let Some(lv) = last_val {
                        put(&mut fields, field_count, lv, "GPU IR argument or field limit exceeded")?;
                        field_count += 1;
                    }
                    mk_struct_construct(ty_name.as_str()?, &mut fields, field_count, span)?
                }
            };
            if top == 0 {
                return Ok(result);
            }
            let parent = parent_frame(&mut stack, &mut top)?;
            parent.push_val(result)?;
            parent.expect_operand = false;
            continue;
        }

        let mut next_frame: Option<ExprFrame> = None;
        if let Some(f) = stack.get_mut(top).and_then(Option::as_mut) {
            let p = f.pos;
            let sp = f.toks.get(p).map_or(f.span, TokenTree::span);

            // Comma separator inside Call / Method / StructLit argument lists
            if is_p(f.toks.get(p), ',') {
                let arg = f.finish_subexpr()?;
                match &mut f.kind {
                    ExprKind::Call { args, argc, .. } | ExprKind::Method { args, argc, .. } => {
                        put(args, *argc, arg, "GPU IR argument or field limit exceeded")?;
                        *argc += 1;
                    }
                    ExprKind::StructLit { fields, field_count, .. } => {
                        put(fields, *field_count, arg, "GPU IR argument or field limit exceeded")?;
                        *field_count += 1;
                    }
                    ExprKind::Root | ExprKind::Paren | ExprKind::Index { .. }
                    | ExprKind::SelectCond { .. } | ExprKind::SelectThen { .. }
                    | ExprKind::SelectElse { .. } => return Err("GPU IR does not support tuple expressions"),
                }
                f.expect_operand = true;
                f.pos = p + 1;
                continue;
            }

            if f.expect_operand {
                // Unary `-`, `!`, `~`
                if is_p(f.toks.get(p), '-') {
                    f.push_op(Op::Unary("Neg"))?;
                    f.pos = p + 1;
                    continue;
                }
                if is_p(f.toks.get(p), '!') {
                    f.push_op(Op::Unary("Not"))?;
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
                            cond_stream.extend([tt.clone()]);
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
                                    else_stream.extend([tt.clone()]);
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
                    let cond_buf = TokBuf::<512>::from_stream(cond_stream)?;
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
                        let buf = TokBuf::<512>::from_stream(g.stream())?;
                        let blen = buf.len;
                        f.pos = p + 1;
                        next_frame = Some(ExprFrame::new(buf, 0, blen, ExprKind::Paren, sp));
                    } else {
                        f.pos = p + 1;
                    }
                } else if let Some(TokenTree::Literal(lit)) = f.toks.get(p) {
                    let mut ls = SmallStr::<64>::new();
                    ls.append(format_args!("{lit}"))?;
                    let raw = ls.as_str()?;
                    // Keep the sign inside LitI32 so -2147483648i32 does not
                    // require a separately representable positive operand.
                    let negate = f.olen > 0
                        && matches!(f.ops.get(f.olen - 1), Some(Some(Op::Unary("Neg"))))
                        && !is_p(f.toks.get(p + 1), '.')
                        && !matches!(f.toks.get(p + 1), Some(TokenTree::Group(_)))
                        && !is_float_literal(raw);
                    if negate {
                        f.olen -= 1;
                        take(&mut f.ops, f.olen)?;
                    }
                    let expr = lower_literal(lit, raw, negate, sp);
                    f.push_val(expr)?;
                    f.expect_operand = false;
                    f.pos = p + 1;
                } else if let Some(TokenTree::Ident(id)) = f.toks.get(p) {
                    let mut name = SmallStr::<64>::new();
                    name.append(format_args!("{id}"))?;
                    // Handle path `Vec4::splat(...)` or `gpu::math::foo(...)`
                    let mut cur = p + 1;
                    while is_jp(f.toks.get(cur), ':') && is_p(f.toks.get(cur + 1), ':') {
                        if let Some(TokenTree::Ident(seg)) = f.toks.get(cur + 2) {
                            let mut combined = SmallStr::<64>::new();
                            combined.append(format_args!("{}::{}", name.as_str()?, seg))?;
                            name = combined;
                            cur += 3;
                        } else {
                            break;
                        }
                    }
                    if name.as_str()? == "true" {
                        f.push_val(mk_lit_bool(true, sp))?;
                        f.expect_operand = false;
                        f.pos = cur;
                    } else if name.as_str()? == "false" {
                        f.push_val(mk_lit_bool(false, sp))?;
                        f.expect_operand = false;
                        f.pos = cur;
                    } else if name.as_str()? == "FRAC_PI_2" || name.as_str()?.ends_with("::FRAC_PI_2") {
                        f.push_val(mk_lit_f32(core::f32::consts::FRAC_PI_2, sp))?;
                        f.expect_operand = false;
                        f.pos = cur;
                    } else if name.as_str()? == "TAU" || name.as_str()?.ends_with("::TAU") {
                        f.push_val(mk_lit_f32(core::f32::consts::TAU, sp))?;
                        f.expect_operand = false;
                        f.pos = cur;
                    } else if let Some(TokenTree::Group(cg)) = f.toks.get(cur) {
                        if cg.delimiter() == Delimiter::Parenthesis {
                            let buf = TokBuf::<512>::from_stream(cg.stream())?;
                            let blen = buf.len;
                            f.pos = cur + 1;
                            next_frame = Some(ExprFrame::new(
                                buf,
                                0,
                                blen,
                                ExprKind::Call { callee: name, args: [const { None }; 8], argc: 0, span: sp },
                                sp,
                            ));
                        } else if cg.delimiter() == Delimiter::Brace && name.as_str()? == "unsafe" {
                            let buf = TokBuf::<512>::from_stream(cg.stream())?;
                            let blen = buf.len;
                            f.pos = cur + 1;
                            next_frame = Some(ExprFrame::new(buf, 0, blen, ExprKind::Paren, sp));
                        } else if cg.delimiter() == Delimiter::Brace && !is_non_struct_keyword(name.as_str()?) {
                            let short = name.as_str()?.rsplit("::").next().unwrap_or(name.as_str()?);
                            let mut ty_name = SmallStr::<64>::new();
                            if let Err(core::fmt::Error) = ty_name.write_str(short) {
                                return Err("GPU IR type name too long");
                            }
                            let args_stream = extract_struct_lit_args(cg.stream(), sp)?;
                            let buf = TokBuf::<512>::from_stream(args_stream)?;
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
                            f.push_val(mk_var(name.as_str()?, sp))?;
                            f.expect_operand = false;
                            f.pos = cur;
                        }
                    } else {
                        f.push_val(mk_var(name.as_str()?, sp))?;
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
                        ls.append(format_args!("{lit}"))?;
                        require_transparent_projection(ls.as_str()?)?;
                        f.pos = p + 2;
                        continue;
                    }
                    if let Some(TokenTree::Ident(mid)) = f.toks.get(p + 1) {
                        let mspan = mid.span();
                        let mut mname = SmallStr::<64>::new();
                        mname.append(format_args!("{mid}"))?;
                        let mg_stream = match f.toks.get(p + 2) {
                            Some(TokenTree::Group(mg)) if mg.delimiter() == Delimiter::Parenthesis => {
                                Some(mg.stream())
                            }
                            Some(TokenTree::Group(_) | TokenTree::Ident(_) | TokenTree::Literal(_) | TokenTree::Punct(_)) | None => None,
                        };
                        if let Some(ms) = mg_stream {
                            let obj = f.pop_val()?;
                            let buf = TokBuf::<512>::from_stream(ms)?;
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
                            let obj = f.pop_val()?;
                            f.push_val(mk_field(obj, mname.as_str()?, mspan))?;
                            f.pos = p + 2;
                            continue;
                        }
                    } else {
                        return Err("expected GPU IR field or method after '.'");
                    }
                } else if let Some(ig_stream) = match f.toks.get(p) {
                    Some(TokenTree::Group(ig)) if ig.delimiter() == Delimiter::Bracket => Some(ig.stream()),
                    Some(TokenTree::Group(_) | TokenTree::Ident(_) | TokenTree::Literal(_) | TokenTree::Punct(_)) | None => None,
                } {
                    let base = f.pop_val()?;
                    let buf = TokBuf::<512>::from_stream(ig_stream)?;
                    let blen = buf.len;
                    f.pos = p + 1;
                    next_frame = Some(ExprFrame::new(buf, 0, blen, ExprKind::Index { base, span: sp }, sp));
                } else if is_id(f.toks.get(p), "as") {
                    let cast_ty = match f.toks.get(p + 1) {
                        Some(TokenTree::Ident(tid)) => {
                            let mut tname = SmallStr::<32>::new();
                            tname.append(format_args!("{tid}"))?;
                            Some(tname)
                        }
                        Some(TokenTree::Group(_) | TokenTree::Literal(_) | TokenTree::Punct(_)) | None => None,
                    };
                    if let Some(tname) = cast_ty {
                        while f.olen > 0
                            && matches!(f.ops.get(f.olen - 1), Some(Some(Op::Unary(_))))
                        {
                            f.apply_top_op()?;
                        }
                        match tname.as_str()? {
                            "f32" => {
                                let v = f.pop_val()?;
                                f.push_val(mk_cast("F32", v, sp))?;
                            }
                            "u32" => {
                                let v = f.pop_val()?;
                                f.push_val(mk_cast("U32", v, sp))?;
                            }
                            "i32" => {
                                let v = f.pop_val()?;
                                f.push_val(mk_cast("I32", v, sp))?;
                            }
                            "usize" => {}
                            _ => return Err("unsupported GPU IR cast target"),
                        }
                        f.pos = p + 2;
                        continue;
                    }
                    return Err("missing GPU IR cast target");
                } else if let Some((op_name, prec, step)) = match_binop(&f.toks, p) {
                    check_literal_rhs(op_name, &f.toks, p + step, f.end, prec)?;
                    f.push_op(Op::Binary(op_name, prec))?;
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
            put(&mut stack, top, nf, "GPU IR nesting limit exceeded")?;
        }
    }
}

// Check only complete literal operands. For example, 32 in x << 32 - n
// is not itself a shift count. Compound assignments pass precedence zero.
fn check_literal_rhs<const N: usize>(
    op: &str,
    toks: &TokBuf<N>,
    start: usize,
    end: usize,
    prec: u8,
) -> IrResult<()> {
    if !matches!(op, "Div" | "Rem" | "Shl" | "Shr") {
        return Ok(());
    }
    let negative = is_p(toks.get(start), '-');
    let index = start + usize::from(negative);
    let Some(TokenTree::Literal(lit)) = toks.get(index) else { return Ok(()) };
    let next = index + 1;
    if next < end && !is_p(toks.get(next), ',')
        && !matches!(match_binop(toks, next), Some((_, priority, _)) if priority <= prec)
    {
        return Ok(());
    }
    let mut raw = SmallStr::<64>::new();
    raw.append(format_args!("{lit}"))?;
    check_integer_operand(op, raw.as_str()?, negative)
}

fn check_integer_operand(op: &str, raw: &str, negative: bool) -> IrResult<()> {
    if is_float_literal(raw) {
        return Ok(());
    }
    let digits = raw.strip_suffix("i32").or_else(|| raw.strip_suffix("u32")).unwrap_or(raw);
    let (radix, digits) = if let Some(hex) = digits.strip_prefix("0x") {
        (16, hex)
    } else if let Some(octal) = digits.strip_prefix("0o") {
        (8, octal)
    } else if let Some(binary) = digits.strip_prefix("0b") {
        (2, binary)
    } else {
        (10, digits)
    };
    let Ok(value) = u32::from_str_radix(&digits.replace('_', ""), radix) else {
        return Err("expected a 32-bit integer GPU IR operand");
    };
    match op {
        "Div" | "Rem" if value == 0 => Err("GPU IR integer division or remainder by zero"),
        "Shl" | "Shr" if value >= 32 || (negative && value != 0) => Err("GPU IR shift count must be in 0..32"),
        _ => Ok(()),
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
) -> IrResult<TokenStream> {
    if argc == 1 {
        // GPU indices stay u32 when the host widens them for slice indexing.
        if matches!(callee, "crate::usize_from_u32" | "gpu::math::to_usize") {
            return take(args, 0);
        }
        if let Some((ty, lanes)) = splat_type(callee) {
            return Ok(mk_construct(ty, repeat_arg(take(args, 0)?, lanes, span), span));
        }
    }
    let short = callee.rsplit("::").next().unwrap_or(callee);
    Ok(match short {
        "Flat" | "Linear" | "Position" => take(args, 0)?,
        "at" => {
            let slice = take(args, 0)?;
            let idx_e = take(args, 1)?;
            mk_index(slice, idx_e, span)
        }
        "to_f32" => mk_cast("F32", take(args, 0)?, span),
        "to_u32" => mk_cast("U32", take(args, 0)?, span),
        "to_i32" => mk_cast("I32", take(args, 0)?, span),
        "saturate" => {
            let mut list = TokenStream::new();
            list.extend(take(args, 0)?);
            p_punct(&mut list, ',', Spacing::Alone, span);
            list.extend(mk_lit_f32(0.0, span));
            p_punct(&mut list, ',', Spacing::Alone, span);
            list.extend(mk_lit_f32(1.0, span));
            mk_call("clamp", list, span)
        }
        "select" if argc == 3 => {
            let cond = take(args, 0)?;
            let then_val = take(args, 1)?;
            let else_val = take(args, 2)?;
            mk_select(cond, then_val, else_val, span)
        }
        "atan2" if argc == 2 => {
            let list = join_args(args, argc, span)?;
            mk_call("atan2", list, span)
        }
        "lerp" => {
            let list = join_args(args, argc, span)?;
            mk_call("mix", list, span)
        }
        "vec2" => mk_construct("Vec2", join_args(args, argc, span)?, span),
        "vec3" => mk_construct("Vec3", join_args(args, argc, span)?, span),
        "vec4" => mk_construct("Vec4", join_args(args, argc, span)?, span),
        "uvec2" => mk_construct("UVec2", join_args(args, argc, span)?, span),
        "uvec3" => mk_construct("UVec3", join_args(args, argc, span)?, span),
        "uvec4" => mk_construct("UVec4", join_args(args, argc, span)?, span),
        "ivec2" => mk_construct("IVec2", join_args(args, argc, span)?, span),
        "ivec3" => mk_construct("IVec3", join_args(args, argc, span)?, span),
        "ivec4" => mk_construct("IVec4", join_args(args, argc, span)?, span),
        other => mk_call(other, join_args(args, argc, span)?, span),
    })
}

fn finalize_method(
    obj: TokenStream,
    method: &str,
    args: &mut [Option<TokenStream>; 8],
    argc: usize,
    span: Span,
) -> IrResult<TokenStream> {
    Ok(match method {
        "get" => obj,
        "global" if argc == 0 => {
            mk_named_expr("ThreadGlobal", resource_name(&obj)?, span)
        }
        "local" if argc == 0 => {
            mk_named_expr("ThreadLocal", resource_name(&obj)?, span)
        }
        "group" if argc == 0 => {
            mk_named_expr("ThreadGroup", resource_name(&obj)?, span)
        }
        "len" if argc == 0 => {
            mk_named_expr("BufferLen", resource_name(&obj)?, span)
        }
        "read" if argc == 1 => mk_index(obj, take(args, 0)?, span),
        "xy" | "zw" | "xyz" | "xz" | "yw" | "yx" | "xx" | "yy" | "zz" | "ww" => mk_field(obj, method, span),
        "rgb" if argc == 0 => mk_field(obj, "xyz", span),
        "as_ivec2" if argc == 0 => mk_cast("IVec2", obj, span),
        "as_vec2" if argc == 0 => mk_cast("Vec2", obj, span),
        "is_finite" if argc == 0 => mk_call("isfinite", obj, span),
        "is_infinite" if argc == 0 => mk_call("isinf", obj, span),
        "sample" if argc == 2 => {
            // `tex.sample(smp, uv)` -> `IrExpr::Sample2d { tex, smp, uv, level: None }`
            let tex_name = resource_name(&obj)?;
            let smp_e = take(args, 0)?;
            let smp_name = resource_name(&smp_e)?;
            let uv_e = take(args, 1)?;
            let mut out = TokenStream::new();
            p_path(&mut out, &["gpu", "emit", "IrExpr", "Sample2d"], span);
            let mut b = TokenStream::new();
            p_ident(&mut b, "tex", span);
            p_punct(&mut b, ':', Spacing::Alone, span);
            b.extend(tex_name);
            p_punct(&mut b, ',', Spacing::Alone, span);
            p_ident(&mut b, "smp", span);
            p_punct(&mut b, ':', Spacing::Alone, span);
            b.extend(smp_name);
            p_punct(&mut b, ',', Spacing::Alone, span);
            p_ident(&mut b, "uv", span);
            p_punct(&mut b, ':', Spacing::Alone, span);
            p_ref(&mut b, uv_e, span);
            p_punct(&mut b, ',', Spacing::Alone, span);
            p_ident(&mut b, "level", span);
            p_punct(&mut b, ':', Spacing::Alone, span);
            p_path(&mut b, &["core", "option", "Option", "None"], span);
            p_group(&mut out, Delimiter::Brace, b, span);
            out
        }
        "sample_level" => {
            // `tex.sample_level(smp, uv, level)` -> `IrExpr::Sample2d { tex, smp, uv, level: Some(&lvl) }`
            let tex_name = resource_name(&obj)?;
            let smp_e = take(args, 0)?;
            let smp_name = resource_name(&smp_e)?;
            let uv_e = take(args, 1)?;
            let lvl_e = take(args, 2)?;
            let mut out = TokenStream::new();
            p_path(&mut out, &["gpu", "emit", "IrExpr", "Sample2d"], span);
            let mut b = TokenStream::new();
            p_ident(&mut b, "tex", span);
            p_punct(&mut b, ':', Spacing::Alone, span);
            b.extend(tex_name);
            p_punct(&mut b, ',', Spacing::Alone, span);
            p_ident(&mut b, "smp", span);
            p_punct(&mut b, ':', Spacing::Alone, span);
            b.extend(smp_name);
            p_punct(&mut b, ',', Spacing::Alone, span);
            p_ident(&mut b, "uv", span);
            p_punct(&mut b, ':', Spacing::Alone, span);
            p_ref(&mut b, uv_e, span);
            p_punct(&mut b, ',', Spacing::Alone, span);
            p_ident(&mut b, "level", span);
            p_punct(&mut b, ':', Spacing::Alone, span);
            p_path(&mut b, &["core", "option", "Option", "Some"], span);
            let mut r = TokenStream::new();
            p_ref(&mut r, lvl_e, span);
            p_group(&mut b, Delimiter::Parenthesis, r, span);
            p_group(&mut out, Delimiter::Brace, b, span);
            out
        }
        "load" if argc == 2 => {
            // `tex.load(coord, level)` -> `IrExpr::Load2d { tex, coord: &coord, level: &level }`
            let tex_name = resource_name(&obj)?;
            let coord_e = take(args, 0)?;
            let lvl_e = take(args, 1)?;
            let mut out = TokenStream::new();
            p_path(&mut out, &["gpu", "emit", "IrExpr", "Load2d"], span);
            let mut b = TokenStream::new();
            p_ident(&mut b, "tex", span);
            p_punct(&mut b, ':', Spacing::Alone, span);
            b.extend(tex_name);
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
            let tex_name = resource_name(&obj)?;
            let coord_e = take(args, 0)?;
            let mut out = TokenStream::new();
            p_path(&mut out, &["gpu", "emit", "IrExpr", "LoadTexel2d"], span);
            let mut b = TokenStream::new();
            p_ident(&mut b, "tex", span);
            p_punct(&mut b, ':', Spacing::Alone, span);
            b.extend(tex_name);
            p_punct(&mut b, ',', Spacing::Alone, span);
            p_ident(&mut b, "coord", span);
            p_punct(&mut b, ':', Spacing::Alone, span);
            p_ref(&mut b, coord_e, span);
            p_group(&mut out, Delimiter::Brace, b, span);
            out
        }
        "store" if argc == 2 => {
            // `tex.store(coord, value)` -> `IrExpr::Store2d { tex, coord: &coord, value: &value }`
            let tex_name = resource_name(&obj)?;
            let coord_e = take(args, 0)?;
            let val_e = take(args, 1)?;
            let mut out = TokenStream::new();
            p_path(&mut out, &["gpu", "emit", "IrExpr", "Store2d"], span);
            let mut b = TokenStream::new();
            p_ident(&mut b, "tex", span);
            p_punct(&mut b, ':', Spacing::Alone, span);
            b.extend(tex_name);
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
            mk_trace_expr("TraceClosest", &obj, args, span)?
        }
        "trace_occluded" if argc == 5 => {
            mk_trace_expr("TraceOccluded", &obj, args, span)?
        }
        "wrapping_mul" if argc == 1 => mk_binary("Mul", obj, take(args, 0)?, span),
        "wrapping_add" if argc == 1 => mk_binary("Add", obj, take(args, 0)?, span),
        "wrapping_sub" if argc == 1 => mk_binary("Sub", obj, take(args, 0)?, span),
        "abs" | "floor" | "ceil" | "round" | "sqrt" | "length" => mk_call(method, obj, span),
        "min" | "max" | "pow" | "dot" | "atan2" => {
            let mut list = obj;
            p_punct(&mut list, ',', Spacing::Alone, span);
            list.extend(take(args, 0)?);
            mk_call(method, list, span)
        }
        "clamp" => {
            let mut list = obj;
            p_punct(&mut list, ',', Spacing::Alone, span);
            list.extend(take(args, 0)?);
            p_punct(&mut list, ',', Spacing::Alone, span);
            list.extend(take(args, 1)?);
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
                list.extend(take(args, i)?);
            }
            mk_call(other, list, span)
        }
    })
}

/// Recover only the literal from our own IrExpr::Var(name) token shape.
/// Formatting the entire expression would recurse through arbitrary groups.
fn resource_name(expr: &TokenStream) -> IrResult<TokenStream> {
    let mut tokens = expr.clone().into_iter();
    while let Some(tt) = tokens.next() {
        if is_id(Some(&tt), "Var") {
            if let Some(TokenTree::Group(group)) = tokens.next() {
                if group.delimiter() == Delimiter::Parenthesis && tokens.next().is_none() {
                    return Ok(group.stream());
                }
            }
            break;
        }
    }
    Err("expected GPU IR resource variable")
}

fn mk_trace_expr(
    variant: &str,
    obj: &TokenStream,
    args: &mut [Option<TokenStream>; 8],
    span: Span,
) -> IrResult<TokenStream> {
    let tlas_name = resource_name(obj)?;
    let origin_e = take(args, 0)?;
    let dir_e = take(args, 1)?;
    let tmin_e = take(args, 2)?;
    let tmax_e = take(args, 3)?;
    let mask_e = take(args, 4)?;
    let mut out = TokenStream::new();
    p_path(&mut out, &["gpu", "emit", "IrExpr", variant], span);
    let mut b = TokenStream::new();
    p_ident(&mut b, "tlas", span);
    p_punct(&mut b, ':', Spacing::Alone, span);
    b.extend(tlas_name);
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
    Ok(out)
}

fn repeat_arg(mut arg: TokenStream, count: usize, span: Span) -> TokenStream {
    // IrExpr is Copy. Emit [arg; count] to avoid exponential token growth
    // for nested splats while preserving the argument's original spans.
    p_punct(&mut arg, ';', Spacing::Alone, span);
    super::push_lit_usize(&mut arg, count, span);
    arg
}

fn join_args(args: &mut [Option<TokenStream>; 8], argc: usize, span: Span) -> IrResult<TokenStream> {
    let mut out = TokenStream::new();
    for i in 0..argc {
        if i > 0 {
            p_punct(&mut out, ',', Spacing::Alone, span);
        }
        out.extend(take(args, i)?);
    }
    Ok(out)
}

fn is_float_literal(raw: &str) -> bool {
    let is_radix_int = raw.starts_with("0x")
        || raw.starts_with("0X")
        || raw.starts_with("0b")
        || raw.starts_with("0B")
        || raw.starts_with("0o")
        || raw.starts_with("0O");
    !is_radix_int && (raw.contains('.') || raw.contains('e') || raw.contains('E') || raw.ends_with("f32"))
}

fn lower_literal(lit: &Literal, raw: &str, negate: bool, span: Span) -> TokenStream {
    let variant = if negate || raw.ends_with("i32") {
        "LitI32"
    } else if is_float_literal(raw) {
        "LitF32"
    } else {
        // Plain integer literal defaults to u32 in shader indexing/bitops.
        "LitU32"
    };
    let mut out = TokenStream::new();
    p_path(&mut out, &["gpu", "emit", "IrExpr", variant], span);
    let mut inner = TokenStream::new();
    if negate {
        p_punct(&mut inner, '-', Spacing::Alone, span);
    }
    inner.extend([TokenTree::Literal(lit.clone())]);
    p_group(&mut out, Delimiter::Parenthesis, inner, span);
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
fn extract_struct_lit_args(stream: TokenStream, span: Span) -> IrResult<TokenStream> {
    let toks = TokBuf::<512>::from_stream(stream)?;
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
                out.extend([tt.clone()]);
            }
            k += 1;
        }
    }
    Ok(out)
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
) -> IrResult<TokenStream> {
    let mut args = TokenStream::new();
    for i in 0..field_count {
        if i > 0 {
            p_punct(&mut args, ',', Spacing::Alone, span);
        }
        args.extend(take(fields, i)?);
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
    Ok(out)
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

fn mk_named_expr(variant: &str, name: TokenStream, span: Span) -> TokenStream {
    let mut out = TokenStream::new();
    p_path(&mut out, &["gpu", "emit", "IrExpr", variant], span);
    p_group(&mut out, Delimiter::Parenthesis, name, span);
    out
}

#[cfg(test)]
mod tests {
    use core::fmt::Write as _;
    use super::{SmallStr, assignment_op, check_integer_operand, put, require_transparent_projection, splat_type, take};

    #[test]
    fn literal_operand_bounds_respect_radix_and_float_zero() {
        assert!(check_integer_operand("Shl", "0x1f_u32", false).is_ok());
        assert!(check_integer_operand("Shr", "0b10_0000", false).is_err());
        assert!(check_integer_operand("Shl", "1i32", true).is_err());
        assert!(check_integer_operand("Div", "0i32", true).is_err());
        assert!(check_integer_operand("Rem", "0o0", false).is_err());
        assert!(check_integer_operand("Div", "0.0f32", true).is_ok());
        assert!(check_integer_operand("Div", "0e0", false).is_ok());
    }

    #[test]
    fn identifiers_cannot_alias_after_a_common_prefix() {
        let mut name = SmallStr::<4>::new();
        assert!(name.write_str("ab").is_ok());
        assert!(name.write_str("cd").is_ok());
        assert_eq!(name.as_str(), Ok("abcd"));
        assert!(name.write_str("é").is_err());
    }

    #[test]
    fn tuple_projection_cannot_stall_the_expression_cursor() {
        assert!(require_transparent_projection("0").is_ok());
        assert!(require_transparent_projection("1").is_err());
    }

    #[test]
    fn overflowing_a_frame_stack_cannot_drop_the_child() {
        let mut frames = [None; 2];
        assert!(put(&mut frames, 0, 1, "nesting limit").is_ok());
        assert!(put(&mut frames, 1, 2, "nesting limit").is_ok());
        assert_eq!(frames, [Some(1), Some(2)]);
        assert!(put(&mut frames, 2, 3, "nesting limit").is_err());
    }

    #[test]
    fn consuming_an_argument_twice_cannot_manufacture_zero() {
        let mut args = [Some(42)];
        assert_eq!(take(&mut args, 0), Ok(42));
        assert!(take(&mut args, 0).is_err());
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
