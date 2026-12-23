//! Idiomatic, deterministic ES2024 JavaScript emitter over [`VerifiedSafeTree`] + [`ModuleInfo`].
//!
//! Features:
//! - Direct 1-to-1 Blaze -> ES2024 lowering (zero WASM glue, zero bloated runtime).
//! - Tree-shaken 1-line runtime helpers emitted ONLY when actually referenced.
//! - `.do` / `.await` -> native JS `await` + automatic `async` function marking.
//! - `using (...)` -> Cloudflare Worker `env` destructuring + `export default { async fetch(req, env, ctx) { ... } }`.
//! - Structural records (`{ ok: true, count: 42 }`) -> plain JS object literals.
//! - Enums / `Option` / `Result` -> `{ tag: "...", ... }` discriminated unions + `switch (x.tag)`.
//! - `Result` / `Option` `?` propagation -> hoisted early-return checks (safe with `await`).
//! - `format!("...", args...)` -> native ES2024 template literals `` `...${arg}...` ``.
//! - Cloudflare Edge primitives (`Request`, `Response`, `Headers`, `URL`, `R2Bucket`, `EdgeCache`, `Crypto`).
//!
//! Zero `unsafe`, zero `core::fmt`, zero `as` casts, zero ambient state.

#![blaze::sans_io]

use blaze_own::cap::{String, Vec};
use blaze_own::{Alloc, LinearGuard};
use blaze_text::{Put, Writes};
use edition::Edition;
use parser::{LexedStr, SyntaxKind};

use crate::analysis::{FnInfo, ModuleInfo, ReturnWrapper, VariantPayload};
use crate::cst::{Cst, NodeId};
use crate::types::{
    BoundedSink, last_path_segment, seg_ident_name, write_js_char, write_js_ident, write_js_string_escaped,
};
use crate::{EdgeBindingKind, JsCompileLimits, JsEmitError, TextSink, push_owned, scoped};

/// Tree-shaken bitset of 1-line runtime helpers emitted only when referenced.
#[derive(Clone, Copy, Default, Debug)]
struct HelperFlags {
    opt: bool,
    strip_prefix: bool,
    strip_suffix: bool,
    unwrap_or: bool,
    with_header: bool,
    sha256_hex: bool,
    sha256_bytes: bool,
    const_time_eq: bool,
}

impl HelperFlags {
    fn any(self) -> bool {
        self.opt
            || self.strip_prefix
            || self.strip_suffix
            || self.unwrap_or
            || self.with_header
            || self.sha256_hex
            || self.sha256_bytes
            || self.const_time_eq
    }
}

/// Destination for a lowered expression or block.
enum Target<'a> {
    /// Expression value discarded (statement position).
    Discard,
    /// Value returned from the enclosing function (`return ...;`).
    Return,
    /// Value assigned to an existing mutable JS variable (`<var> = ...;`).
    Assign(&'a str),
}

/// Per-function lowering context (capabilities, return wrapper, temp counter).
struct FnCtx<'a, 'src> {
    cst: &'a Cst<'src>,
    module: &'a ModuleInfo<'src>,
    limits: JsCompileLimits,
    helpers: &'a mut HelperFlags,
    has_env: bool,
    ret_wrapper: ReturnWrapper,
    current_fn: Option<&'a FnInfo<'src>>,
    temp_counter: u32,
}

impl<'a, 'src> FnCtx<'a, 'src> {
    fn child_depth(&self, depth: u32) -> Result<u32, JsEmitError> {
        depth.checked_add(1).ok_or(JsEmitError::DepthExceeded {
            depth,
            limit: self.limits.max_depth,
        })
    }

    fn indent_by(&self, level: usize, extra: usize) -> Result<usize, JsEmitError> {
        level.checked_add(extra).ok_or(JsEmitError::OutputLimitExceeded {
            limit: self.limits.max_output_bytes,
        })
    }

    fn next_temp(&mut self, prefix: &str) -> Result<String, JsEmitError> using alloc: Alloc<'_> {
        let id = self.temp_counter;
        self.temp_counter = self.temp_counter.saturating_add(1);
        let mut s = scoped(String::new());
        s.try_push_str(prefix)?;
        TextSink::write(&mut s, alloc, |sink| { let _ = sink.int(id); })?;
        Ok(LinearGuard::dismiss(s))
    }

    fn is_request_param(&self, ident: &str) -> bool {
        matches!(self.current_fn, Some(f) if f.requests.contains(ident))
    }

    fn using_binding_kind(&self, ident: &str) -> Option<EdgeBindingKind> {
        self.current_fn.and_then(|f| f.bindings.get(ident).copied())
    }
}

pub(crate) fn emit_js<'src>(
    cst: &Cst<'src>,
    module: &ModuleInfo<'src>,
    limits: JsCompileLimits,
) -> Result<String, JsEmitError> using alloc: Alloc<'_> {
    let mut helpers = HelperFlags::default();
    let mut body = scoped(String::new());

    // 1. Emit top-level `const` declarations.
    for c in module.consts.as_slice() {
        let mut prelude = scoped(String::new());
        let mut ctx = FnCtx {
            cst,
            module,
            limits,
            helpers: &mut helpers,
            has_env: false,
            ret_wrapper: ReturnWrapper::Plain,
            current_fn: None,
            temp_counter: 0,
        };
        let mut val_buf = scoped(String::new());
        if let Some(expr) = c.value_expr {
            emit_expr(&mut ctx, expr, &mut val_buf, &mut prelude, 0, 0)?;
        } else {
            val_buf.try_push_str("undefined")?;
        }
        let mut writer = TextSink::new(&mut body, alloc);
        let mut sink = BoundedSink::new(&mut writer, limits.max_output_bytes);
        if !prelude.is_empty() {
            sink.put_str(prelude.as_str());
        }
        if c.is_pub {
            sink.put_str("export ");
        }
        sink.put_str("const ");
        write_js_ident(&mut sink, c.name);
        sink.put_str(" = ");
        sink.put_str(val_buf.as_str());
        sink.put_str(";\n\n");
        let body_limit = sink.check();
        writer.status?;
        body_limit?;
    }

    // 2. Emit non-worker helper & exported functions.
    for f in module.functions.as_slice() {
        if f.is_worker_fetch {
            continue;
        }
        let mut ctx = FnCtx {
            cst,
            module,
            limits,
            helpers: &mut helpers,
            has_env: !f.using_params.is_empty(),
            ret_wrapper: f.ret_wrapper,
            current_fn: Some(f),
            temp_counter: 0,
        };
        emit_fn_decl(&mut ctx, f, &mut body)?;
    }

    // 3. Emit Cloudflare Worker `export default { async fetch(req, env, ctx) { ... } };`.
    for f in module.functions.as_slice() {
        if !f.is_worker_fetch {
            continue;
        }
        let mut ctx = FnCtx {
            cst,
            module,
            limits,
            helpers: &mut helpers,
            has_env: !f.using_params.is_empty(),
            ret_wrapper: f.ret_wrapper,
            current_fn: Some(f),
            temp_counter: 0,
        };
        emit_worker_fetch(&mut ctx, f, &mut body)?;
    }

    // Assemble final output: header + tree-shaken helpers + body.
    let mut final_js = scoped(String::new());
    let mut writer = TextSink::new(&mut final_js, alloc);
    let mut out = BoundedSink::new(&mut writer, limits.max_output_bytes);
    out.put_str("// Generated by blaze-js (deterministic ES2024)\n");
    if helpers.any() {
        out.put_byte(b'\n');
        emit_helpers(&mut out, helpers);
    }
    if !body.is_empty() {
        out.put_byte(b'\n');
        out.put_str(body.as_str());
    }
    let output_limit = out.check();
    writer.status?;
    output_limit?;
    Ok(LinearGuard::dismiss(final_js))
}

fn emit_helpers<P: Put + ?Sized>(out: &mut P, h: HelperFlags) {
    if h.opt {
        out.put_str(
            "const __opt = (v) => (v == null ? { tag: \"None\" } : { tag: \"Some\", value: v });\n",
        );
    }
    if h.strip_prefix {
        out.put_str(
            "const __stripPrefix = (s, p) => (s.startsWith(p) ? { tag: \"Some\", value: s.slice(p.length) } : { tag: \"None\" });\n",
        );
    }
    if h.strip_suffix {
        out.put_str(
            "const __stripSuffix = (s, p) => (s.endsWith(p) ? { tag: \"Some\", value: s.slice(0, s.length - p.length) } : { tag: \"None\" });\n",
        );
    }
    if h.unwrap_or {
        out.put_str(
            "const __unwrapOr = (v, d) => (v.tag === \"Some\" || v.tag === \"Ok\" ? v.value : d);\n",
        );
    }
    if h.with_header {
        out.put_str(
            "const __withHeader = (res, k, v) => { const h = new Headers(res.headers); h.set(k, v); return new Response(res.body, { status: res.status, statusText: res.statusText, headers: h }); };\n",
        );
    }
    if h.sha256_hex {
        out.put_str(
            "const __sha256Hex = async (data) => { const bytes = typeof data === \"string\" ? new TextEncoder().encode(data) : data; const buf = await crypto.subtle.digest(\"SHA-256\", bytes); return Array.from(new Uint8Array(buf), (b) => b.toString(16).padStart(2, \"0\")).join(\"\"); };\n",
        );
    }
    if h.sha256_bytes {
        out.put_str(
            "const __sha256Bytes = async (data) => { const bytes = typeof data === \"string\" ? new TextEncoder().encode(data) : data; return new Uint8Array(await crypto.subtle.digest(\"SHA-256\", bytes)); };\n",
        );
    }
    if h.const_time_eq {
        out.put_str(
            "const __constTimeEq = (a, b) => { if (a.length !== b.length) return false; let diff = 0; for (let i = 0; i < a.length; i++) diff |= a.charCodeAt(i) ^ b.charCodeAt(i); return diff === 0; };\n",
        );
    }
}

fn emit_fn_decl<'src>(
    ctx: &mut FnCtx<'_, 'src>,
    f: &FnInfo<'src>,
    out: &mut String,
) -> Result<(), JsEmitError> using alloc: Alloc<'_> {
    if f.is_pub {
        out.try_push_str("export ")?;
    }
    if f.is_async {
        out.try_push_str("async ")?;
    }
    out.try_push_str("function ")?;
    TextSink::write(out, alloc, |sink| write_js_ident(sink, f.name))?;
    out.try_push_str("(")?;
    let mut first = true;
    for p in f.params.as_slice() {
        if !first {
            out.try_push_str(", ")?;
        }
        first = false;
        TextSink::write(out, alloc, |sink| write_js_ident(sink, p.name))?;
    }
    if !f.using_params.is_empty() {
        if !first {
            out.try_push_str(", ")?;
        }
        out.try_push_str("env")?;
    }
    out.try_push_str(") {\n")?;
    emit_using_destructure(f, out, 1)?;
    if let Some(body) = f.body {
        let target = if f.ret_type.is_some() {
            Target::Return
        } else {
            Target::Discard
        };
        emit_block_contents(ctx, body, out, 1, target, 0)?;
    }
    out.try_push_str("}\n\n")?;
    if out.len() > ctx.limits.max_output_bytes {
        return Err(JsEmitError::OutputLimitExceeded {
            limit: ctx.limits.max_output_bytes,
        });
    }
    Ok(())
}

fn emit_worker_fetch<'src>(
    ctx: &mut FnCtx<'_, 'src>,
    f: &FnInfo<'src>,
    out: &mut String,
) -> Result<(), JsEmitError> using alloc: Alloc<'_> {
    let req_name = f.params.first().map(|p| p.name).unwrap_or("req");
    out.try_push_str("export default {\n  ")?;
    if f.is_async {
        out.try_push_str("async ")?;
    }
    out.try_push_str("fetch(")?;
    TextSink::write(out, alloc, |sink| write_js_ident(sink, req_name))?;
    out.try_push_str(", env, ctx) {\n")?;
    emit_using_destructure(f, out, 2)?;
    if let Some(body) = f.body {
        emit_block_contents(ctx, body, out, 2, Target::Return, 0)?;
    }
    out.try_push_str("  },\n};\n")?;
    if out.len() > ctx.limits.max_output_bytes {
        return Err(JsEmitError::OutputLimitExceeded {
            limit: ctx.limits.max_output_bytes,
        });
    }
    Ok(())
}

fn emit_using_destructure<'src>(
    f: &FnInfo<'src>,
    out: &mut String,
    indent: usize,
) -> Result<(), JsEmitError> using alloc: Alloc<'_> {
    if f.using_params.is_empty() {
        return Ok(());
    }
    push_indent(out, indent)?;
    out.try_push_str("const { ")?;
    let mut first = true;
    for u in f.using_params.as_slice() {
        if !first {
            out.try_push_str(", ")?;
        }
        first = false;
        TextSink::write(out, alloc, |sink| write_js_ident(sink, u.name))?;
    }
    out.try_push_str(" } = env;\n")?;
    Ok(())
}

fn emit_block_contents<'src>(
    ctx: &mut FnCtx<'_, 'src>,
    block: NodeId,
    out: &mut String,
    indent: usize,
    target: Target<'_>,
    depth: u32,
) -> Result<(), JsEmitError> using alloc: Alloc<'_> {
    if depth > ctx.limits.max_depth {
        return Err(JsEmitError::DepthExceeded {
            depth,
            limit: ctx.limits.max_depth,
        });
    }
    let child_depth = ctx.child_depth(depth)?;
    let Some(stmt_list) = ctx.cst.child_of_kind(block, SyntaxKind::STMT_LIST) else {
        return Ok(());
    };

    // Collect statements and optional tail expression.
    let mut items = scoped(Vec::new());
    for child in ctx.cst.children(stmt_list) {
        let kind = ctx.cst.kind(child);
        if matches!(kind, SyntaxKind::L_CURLY | SyntaxKind::R_CURLY) {
            continue;
        }
        items.try_push(child).map_err(|r| r.why)?;
    }

    let mut statements = items.as_slice().iter().peekable();
    while let Some(&item) = statements.next() {
        let is_last = statements.peek().is_none();
        let kind = ctx.cst.kind(item);

        if is_last && is_expr_node(kind) {
            // Tail expression of the block (no trailing semicolon).
            emit_expr_into_target(ctx, item, out, indent, target, child_depth)?;
            return Ok(());
        }

        if kind == SyntaxKind::LET_STMT {
            emit_let_stmt(ctx, item, out, indent, child_depth)?;
        } else if kind == SyntaxKind::EXPR_STMT {
            if let Some(expr) = first_expr_child(ctx.cst, item) {
                let has_semi = ctx.cst.has_child_kind(item, SyntaxKind::SEMICOLON);
                if is_last && !has_semi {
                    emit_expr_into_target(ctx, expr, out, indent, target, child_depth)?;
                    return Ok(());
                }
                emit_expr_into_target(ctx, expr, out, indent, Target::Discard, child_depth)?;
            }
        } else if kind == SyntaxKind::CONST {
            // Local const inside block.
            if let Some(name_node) = ctx.cst.child_of_kind(item, SyntaxKind::NAME) {
                let mut val_expr = None;
                let mut saw_eq = false;
                for c in ctx.cst.children(item) {
                    if ctx.cst.kind(c) == SyntaxKind::EQ {
                        saw_eq = true;
                        continue;
                    }
                    if saw_eq && is_expr_node(ctx.cst.kind(c)) {
                        val_expr = Some(c);
                        break;
                    }
                }
                let mut prelude = scoped(String::new());
                let mut val_buf = scoped(String::new());
                if let Some(e) = val_expr {
                    emit_expr(ctx, e, &mut val_buf, &mut prelude, indent, child_depth)?;
                } else {
                    val_buf.try_push_str("undefined")?;
                }
                out.try_push_str(prelude.as_str())?;
                push_indent(out, indent)?;
                out.try_push_str("const ")?;
                TextSink::write(out, alloc, |sink| write_js_ident(sink, ctx.cst.trimmed_text(name_node)))?;
                out.try_push_str(" = ")?;
                out.try_push_str(val_buf.as_str())?;
                out.try_push_str(";\n")?;
            }
        } else if is_expr_node(kind) {
            emit_expr_into_target(ctx, item, out, indent, Target::Discard, child_depth)?;
        }
    }

    Ok(())
}

fn emit_let_stmt<'src>(
    ctx: &mut FnCtx<'_, 'src>,
    stmt: NodeId,
    out: &mut String,
    indent: usize,
    depth: u32,
) -> Result<(), JsEmitError> using alloc: Alloc<'_> {
    let child_depth = ctx.child_depth(depth)?;
    let inner_indent = ctx.indent_by(indent, 1)?;
    let mut pat = None;
    let mut init = None;
    let mut let_else = None;
    let mut saw_eq = false;

    for child in ctx.cst.children(stmt) {
        let kind = ctx.cst.kind(child);
        if kind == SyntaxKind::EQ {
            saw_eq = true;
            continue;
        }
        if kind == SyntaxKind::LET_ELSE {
            let_else = Some(child);
            continue;
        }
        if !saw_eq && pat.is_none() && is_pat_node(kind) {
            pat = Some(child);
        } else if saw_eq && init.is_none() && is_expr_node(kind) {
            init = Some(child);
        }
    }

    let Some(pat_node) = pat else {
        return Ok(());
    };

    // Handle `let PAT = EXPR else { ... };`
    if let Some(else_node) = let_else {
        let Some(init_expr) = init else {
            return Ok(());
        };
        let mut prelude = scoped(String::new());
        let mut init_buf = scoped(String::new());
        emit_expr(ctx, init_expr, &mut init_buf, &mut prelude, indent, child_depth)?;
        out.try_push_str(prelude.as_str())?;

        let tmp = scoped(ctx.next_temp("__letelse_")?);
        push_indent(out, indent)?;
        out.try_push_str("const ")?;
        out.try_push_str(tmp.as_str())?;
        out.try_push_str(" = ")?;
        out.try_push_str(init_buf.as_str())?;
        out.try_push_str(";\n")?;

        let mut cond = scoped(String::new());
        let mut binds = scoped(String::new());
        emit_pattern_match_check(ctx, pat_node, tmp.as_str(), &mut cond, &mut binds, indent)?;

        push_indent(out, indent)?;
        out.try_push_str("if (!(")?;
        out.try_push_str(cond.as_str())?;
        out.try_push_str(")) {\n")?;
        if let Some(else_blk) = ctx.cst.child_of_kind(else_node, SyntaxKind::BLOCK_EXPR) {
            emit_block_contents(ctx, else_blk, out, inner_indent, Target::Discard, child_depth)?;
        }
        push_indent(out, indent)?;
        out.try_push_str("}\n")?;
        out.try_push_str(binds.as_str())?;
        return Ok(());
    }

    // Optimize `let x = match ...;` and `let x = if ...;` with direct variable assignment
    // (zero IIFE overhead, full `await` and `return` support inside branches!).
    if let Some(init_expr) = init {
        let init_kind = ctx.cst.kind(init_expr);
        if ctx.cst.kind(pat_node) == SyntaxKind::IDENT_PAT
            && matches!(init_kind, SyntaxKind::MATCH_EXPR | SyntaxKind::IF_EXPR)
        {
            if let Some(ident) = ident_pat_name(ctx.cst, pat_node) {
                let mut js_name = scoped(String::new());
                TextSink::write(&mut js_name, alloc, |sink| write_js_ident(sink, ident))?;
                push_indent(out, indent)?;
                out.try_push_str("let ")?;
                out.try_push_str(js_name.as_str())?;
                out.try_push_str(";\n")?;
                emit_expr_into_target(
                    ctx,
                    init_expr,
                    out,
                    indent,
                    Target::Assign(js_name.as_str()),
                    child_depth,
                )?;
                return Ok(());
            }
        }
    }

    let is_mut = pat_has_mut(ctx.cst, pat_node);
    let mut prelude = scoped(String::new());
    let mut init_buf = scoped(String::new());
    if let Some(init_expr) = init {
        emit_expr(ctx, init_expr, &mut init_buf, &mut prelude, indent, child_depth)?;
    }

    out.try_push_str(prelude.as_str())?;
    push_indent(out, indent)?;
    if ctx.cst.kind(pat_node) == SyntaxKind::WILDCARD_PAT {
        if !init_buf.is_empty() {
            out.try_push_str(init_buf.as_str())?;
            out.try_push_str(";\n")?;
        }
        return Ok(());
    }

    out.try_push_str(if is_mut || init.is_none() { "let " } else { "const " })?;
    emit_binding_pattern(ctx.cst, pat_node, out)?;
    if !init_buf.is_empty() {
        out.try_push_str(" = ")?;
        out.try_push_str(init_buf.as_str())?;
    }
    out.try_push_str(";\n")?;
    Ok(())
}

fn emit_expr_into_target<'src>(
    ctx: &mut FnCtx<'_, 'src>,
    expr: NodeId,
    out: &mut String,
    indent: usize,
    target: Target<'_>,
    depth: u32,
) -> Result<(), JsEmitError> using alloc: Alloc<'_> {
    if depth > ctx.limits.max_depth {
        return Err(JsEmitError::DepthExceeded {
            depth,
            limit: ctx.limits.max_depth,
        });
    }
    let child_depth = ctx.child_depth(depth)?;
    let inner_indent = ctx.indent_by(indent, 1)?;

    let kind = ctx.cst.kind(expr);
    if kind == SyntaxKind::IF_EXPR {
        emit_if_stmt(ctx, expr, out, indent, target, child_depth)?;
        return Ok(());
    } else if kind == SyntaxKind::MATCH_EXPR {
        emit_match_stmt(ctx, expr, out, indent, target, child_depth)?;
        return Ok(());
    } else if kind == SyntaxKind::BLOCK_EXPR {
        emit_block_contents(ctx, expr, out, indent, target, child_depth)?;
        return Ok(());
    } else if kind == SyntaxKind::RETURN_EXPR {
        let inner = first_expr_child(ctx.cst, expr);
        if let Some(e) = inner {
            // Push `return` into `match` / `if` cleanly!
            if matches!(ctx.cst.kind(e), SyntaxKind::MATCH_EXPR | SyntaxKind::IF_EXPR) {
                emit_expr_into_target(ctx, e, out, indent, Target::Return, child_depth)?;
                return Ok(());
            }
            let mut prelude = scoped(String::new());
            let mut buf = scoped(String::new());
            emit_expr(ctx, e, &mut buf, &mut prelude, indent, child_depth)?;
            out.try_push_str(prelude.as_str())?;
            push_indent(out, indent)?;
            out.try_push_str("return ")?;
            out.try_push_str(buf.as_str())?;
            out.try_push_str(";\n")?;
        } else {
            push_indent(out, indent)?;
            out.try_push_str("return;\n")?;
        }
        return Ok(());
    } else if kind == SyntaxKind::FOR_EXPR {
        emit_for_stmt(ctx, expr, out, indent, child_depth)?;
        return Ok(());
    } else if kind == SyntaxKind::WHILE_EXPR {
        emit_while_stmt(ctx, expr, out, indent, child_depth)?;
        return Ok(());
    } else if kind == SyntaxKind::LOOP_EXPR {
        push_indent(out, indent)?;
        out.try_push_str("while (true) {\n")?;
        if let Some(blk) = ctx.cst.child_of_kind(expr, SyntaxKind::BLOCK_EXPR) {
            emit_block_contents(ctx, blk, out, inner_indent, Target::Discard, child_depth)?;
        }
        push_indent(out, indent)?;
        out.try_push_str("}\n")?;
        return Ok(());
    } else if kind == SyntaxKind::BREAK_EXPR {
        push_indent(out, indent)?;
        out.try_push_str("break;\n")?;
        return Ok(());
    } else if kind == SyntaxKind::CONTINUE_EXPR {
        push_indent(out, indent)?;
        out.try_push_str("continue;\n")?;
        return Ok(());
    }

    let mut prelude = scoped(String::new());
    let mut buf = scoped(String::new());
    emit_expr(ctx, expr, &mut buf, &mut prelude, indent, child_depth)?;
    out.try_push_str(prelude.as_str())?;

    push_indent(out, indent)?;
    match target {
        Target::Discard => {
            out.try_push_str(buf.as_str())?;
            out.try_push_str(";\n")?;
        }
        Target::Return => {
            out.try_push_str("return ")?;
            out.try_push_str(buf.as_str())?;
            out.try_push_str(";\n")?;
        }
        Target::Assign(var) => {
            out.try_push_str(var)?;
            out.try_push_str(" = ")?;
            out.try_push_str(buf.as_str())?;
            out.try_push_str(";\n")?;
        }
    }
    Ok(())
}

fn emit_if_stmt<'src>(
    ctx: &mut FnCtx<'_, 'src>,
    if_node: NodeId,
    out: &mut String,
    indent: usize,
    target: Target<'_>,
    depth: u32,
) -> Result<(), JsEmitError> using alloc: Alloc<'_> {
    let child_depth = ctx.child_depth(depth)?;
    let inner_indent = ctx.indent_by(indent, 1)?;
    let mut cond_node = None;
    let mut then_blk = None;
    let mut else_branch = None;
    let mut saw_else = false;

    for child in ctx.cst.children(if_node) {
        let kind = ctx.cst.kind(child);
        if kind == SyntaxKind::IF_KW {
            continue;
        }
        if kind == SyntaxKind::ELSE_KW {
            saw_else = true;
            continue;
        }
        if !saw_else {
            if cond_node.is_none() && is_expr_node(kind) {
                cond_node = Some(child);
            } else if then_blk.is_none() && kind == SyntaxKind::BLOCK_EXPR {
                then_blk = Some(child);
            }
        } else if else_branch.is_none() {
            else_branch = Some(child);
        }
    }

    let Some(cond) = cond_node else {
        return Ok(());
    };

    // Handle `if let PAT = EXPR { ... } else { ... }`.
    if ctx.cst.kind(cond) == SyntaxKind::LET_EXPR {
        let mut pat = None;
        let mut rhs = None;
        let mut saw_eq = false;
        for c in ctx.cst.children(cond) {
            let k = ctx.cst.kind(c);
            if k == SyntaxKind::EQ {
                saw_eq = true;
                continue;
            }
            if !saw_eq && pat.is_none() && is_pat_node(k) {
                pat = Some(c);
            } else if saw_eq && rhs.is_none() && is_expr_node(k) {
                rhs = Some(c);
            }
        }
        if let (Some(pat_node), Some(rhs_expr)) = (pat, rhs) {
            let mut prelude = scoped(String::new());
            let mut rhs_buf = scoped(String::new());
            emit_expr(ctx, rhs_expr, &mut rhs_buf, &mut prelude, indent, child_depth)?;
            out.try_push_str(prelude.as_str())?;

            let tmp = scoped(ctx.next_temp("__iflet_")?);
            push_indent(out, indent)?;
            out.try_push_str("const ")?;
            out.try_push_str(tmp.as_str())?;
            out.try_push_str(" = ")?;
            out.try_push_str(rhs_buf.as_str())?;
            out.try_push_str(";\n")?;

            let mut check = scoped(String::new());
            let mut binds = scoped(String::new());
            emit_pattern_match_check(
                ctx,
                pat_node,
                tmp.as_str(),
                &mut check,
                &mut binds,
                inner_indent,
            )?;

            push_indent(out, indent)?;
            out.try_push_str("if (")?;
            out.try_push_str(check.as_str())?;
            out.try_push_str(") {\n")?;
            out.try_push_str(binds.as_str())?;
            if let Some(tb) = then_blk {
                emit_block_contents(ctx, tb, out, inner_indent, target_copy(&target), child_depth)?;
            }
            if let Some(eb) = else_branch {
                push_indent(out, indent)?;
                out.try_push_str("} else {\n")?;
                if ctx.cst.kind(eb) == SyntaxKind::IF_EXPR {
                    emit_if_stmt(ctx, eb, out, inner_indent, target, child_depth)?;
                } else {
                    emit_block_contents(ctx, eb, out, inner_indent, target, child_depth)?;
                }
            }
            push_indent(out, indent)?;
            out.try_push_str("}\n")?;
            return Ok(());
        }
    }

    let mut prelude = scoped(String::new());
    let mut cond_buf = scoped(String::new());
    emit_expr(ctx, cond, &mut cond_buf, &mut prelude, indent, child_depth)?;
    out.try_push_str(prelude.as_str())?;

    push_indent(out, indent)?;
    out.try_push_str("if (")?;
    out.try_push_str(cond_buf.as_str())?;
    out.try_push_str(") {\n")?;
    if let Some(tb) = then_blk {
        emit_block_contents(ctx, tb, out, inner_indent, target_copy(&target), child_depth)?;
    }
    if let Some(eb) = else_branch {
        if ctx.cst.kind(eb) == SyntaxKind::IF_EXPR && !if_is_let(ctx.cst, eb) {
            push_indent(out, indent)?;
            out.try_push_str("} else ")?;
            let mut else_if_buf = scoped(String::new());
            emit_if_stmt(ctx, eb, &mut else_if_buf, indent, target, child_depth)?;
            out.try_push_str(else_if_buf.as_str().trim_start())?;
            return Ok(());
        }
        push_indent(out, indent)?;
        out.try_push_str("} else {\n")?;
        if ctx.cst.kind(eb) == SyntaxKind::IF_EXPR {
            emit_if_stmt(ctx, eb, out, inner_indent, target, child_depth)?;
        } else {
            emit_block_contents(ctx, eb, out, inner_indent, target, child_depth)?;
        }
    }
    push_indent(out, indent)?;
    out.try_push_str("}\n")?;
    Ok(())
}

fn if_is_let(cst: &Cst<'_>, if_node: NodeId) -> bool {
    for child in cst.children(if_node) {
        let kind = cst.kind(child);
        if kind == SyntaxKind::IF_KW {
            continue;
        }
        return kind == SyntaxKind::LET_EXPR;
    }
    false
}

fn target_copy<'a>(t: &'a Target<'a>) -> Target<'a> {
    match t {
        Target::Discard => Target::Discard,
        Target::Return => Target::Return,
        Target::Assign(s) => Target::Assign(s),
    }
}

fn emit_match_stmt<'src>(
    ctx: &mut FnCtx<'_, 'src>,
    match_node: NodeId,
    out: &mut String,
    indent: usize,
    target: Target<'_>,
    depth: u32,
) -> Result<(), JsEmitError> using alloc: Alloc<'_> {
    let child_depth = ctx.child_depth(depth)?;
    let inner_indent = ctx.indent_by(indent, 1)?;
    let arm_indent = ctx.indent_by(indent, 2)?;
    let mut scrutinee = None;
    let mut arm_list = None;
    for child in ctx.cst.children(match_node) {
        let kind = ctx.cst.kind(child);
        if kind == SyntaxKind::MATCH_KW {
            continue;
        }
        if kind == SyntaxKind::MATCH_ARM_LIST {
            arm_list = Some(child);
        } else if scrutinee.is_none() && is_expr_node(kind) {
            scrutinee = Some(child);
        }
    }
    let (Some(scrut_expr), Some(arms_node)) = (scrutinee, arm_list) else {
        return Ok(());
    };

    let mut prelude = scoped(String::new());
    let mut scrut_buf = scoped(String::new());
    emit_expr(ctx, scrut_expr, &mut scrut_buf, &mut prelude, indent, child_depth)?;
    out.try_push_str(prelude.as_str())?;

    let tmp = scoped(ctx.next_temp("__match_")?);
    push_indent(out, indent)?;
    out.try_push_str("const ")?;
    out.try_push_str(tmp.as_str())?;
    out.try_push_str(" = ")?;
    out.try_push_str(scrut_buf.as_str())?;
    out.try_push_str(";\n")?;

    let mut arms = scoped(Vec::new());
    for child in ctx.cst.children(arms_node) {
        if ctx.cst.kind(child) == SyntaxKind::MATCH_ARM {
            arms.try_push(child).map_err(|r| r.why)?;
        }
    }

    // Decide between clean `switch (__match_N.tag)` (enum discriminated unions),
    // clean `switch (__match_N)` (scalar literals), or general `if / else if / else`.
    let can_switch_tag = !arms.is_empty() && all_arms_switchable_tag(ctx, arms.as_slice());
    let can_switch_lit = !can_switch_tag
        && !arms.is_empty()
        && all_arms_switchable_literal(ctx, arms.as_slice());

    if can_switch_tag {
        push_indent(out, indent)?;
        out.try_push_str("switch (")?;
        out.try_push_str(tmp.as_str())?;
        out.try_push_str(".tag) {\n")?;

        for &arm in arms.as_slice() {
            let (Some(pat), _, Some(body_expr)) = split_match_arm(ctx.cst, arm) else {
                continue;
            };
            if is_wildcard_or_catchall_pat(ctx, pat) {
                push_indent(out, inner_indent)?;
                out.try_push_str("default: {\n")?;
                if ctx.cst.kind(pat) == SyntaxKind::IDENT_PAT {
                    if let Some(ident) = ident_pat_name(ctx.cst, pat) {
                        push_indent(out, arm_indent)?;
                        out.try_push_str("const ")?;
                        TextSink::write(out, alloc, |sink| write_js_ident(sink, ident))?;
                        out.try_push_str(" = ")?;
                        out.try_push_str(tmp.as_str())?;
                        out.try_push_str(";\n")?;
                    }
                }
            } else {
                let tag = extract_variant_tag(ctx, pat).unwrap_or("Unknown");
                push_indent(out, inner_indent)?;
                out.try_push_str("case \"")?;
                out.try_push_str(tag)?;
                out.try_push_str("\": {\n")?;
                emit_variant_bindings(ctx, pat, tmp.as_str(), out, arm_indent)?;
            }
            emit_expr_into_target(
                ctx,
                body_expr,
                out,
                arm_indent,
                target_copy(&target),
                child_depth,
            )?;
            if !matches!(target, Target::Return) {
                push_indent(out, arm_indent)?;
                out.try_push_str("break;\n")?;
            }
            push_indent(out, inner_indent)?;
            out.try_push_str("}\n")?;
        }

        push_indent(out, indent)?;
        out.try_push_str("}\n")?;
        return Ok(());
    }

    if can_switch_lit {
        push_indent(out, indent)?;
        out.try_push_str("switch (")?;
        out.try_push_str(tmp.as_str())?;
        out.try_push_str(") {\n")?;

        for &arm in arms.as_slice() {
            let (Some(pat), _, Some(body_expr)) = split_match_arm(ctx.cst, arm) else {
                continue;
            };
            if is_wildcard_or_catchall_pat(ctx, pat) {
                push_indent(out, inner_indent)?;
                out.try_push_str("default: {\n")?;
                if ctx.cst.kind(pat) == SyntaxKind::IDENT_PAT {
                    if let Some(ident) = ident_pat_name(ctx.cst, pat) {
                        push_indent(out, arm_indent)?;
                        out.try_push_str("const ")?;
                        TextSink::write(out, alloc, |sink| write_js_ident(sink, ident))?;
                        out.try_push_str(" = ")?;
                        out.try_push_str(tmp.as_str())?;
                        out.try_push_str(";\n")?;
                    }
                }
            } else if ctx.cst.kind(pat) == SyntaxKind::OR_PAT {
                let mut sub_pats = scoped(Vec::new());
                for c in ctx.cst.children(pat) {
                    if is_pat_node(ctx.cst.kind(c)) {
                        sub_pats.try_push(c).map_err(|r| r.why)?;
                    }
                }
                let last_idx = sub_pats.len().saturating_sub(1);
                for (i, &sp) in sub_pats.as_slice().iter().enumerate() {
                    push_indent(out, inner_indent)?;
                    out.try_push_str("case ")?;
                    emit_literal_pat(ctx.cst, sp, out)?;
                    if i == last_idx {
                        out.try_push_str(": {\n")?;
                    } else {
                        out.try_push_str(":\n")?;
                    }
                }
            } else {
                push_indent(out, inner_indent)?;
                out.try_push_str("case ")?;
                emit_literal_pat(ctx.cst, pat, out)?;
                out.try_push_str(": {\n")?;
            }
            emit_expr_into_target(
                ctx,
                body_expr,
                out,
                arm_indent,
                target_copy(&target),
                child_depth,
            )?;
            if !matches!(target, Target::Return) {
                push_indent(out, arm_indent)?;
                out.try_push_str("break;\n")?;
            }
            push_indent(out, inner_indent)?;
            out.try_push_str("}\n")?;
        }

        push_indent(out, indent)?;
        out.try_push_str("}\n")?;
        return Ok(());
    }

    // Bind the pattern before evaluating its guard. A failed guard falls through to
    // the next arm, while a successful arm leaves the labelled block.
    push_indent(out, indent)?;
    out.try_push_str(tmp.as_str())?;
    out.try_push_str(": {\n")?;
    for &arm in arms.as_slice() {
        let (Some(pat), guard, Some(body_expr)) = split_match_arm(ctx.cst, arm) else {
            return Err(JsEmitError::ParseError { byte_offset: ctx.cst.start_byte(arm) });
        };
        let mut cond = scoped(String::new());
        let mut binds = scoped(String::new());
        emit_pattern_match_check(ctx, pat, tmp.as_str(), &mut cond, &mut binds, arm_indent)?;
        push_indent(out, inner_indent)?;
        out.try_push_str("if (")?;
        out.try_push_str(cond.as_str())?;
        out.try_push_str(") {\n")?;
        out.try_push_str(binds.as_str())?;

        let mut body_indent = arm_indent;
        if let Some(g_node) = guard {
            let g_expr = first_expr_child(ctx.cst, g_node).ok_or(JsEmitError::ParseError {
                byte_offset: ctx.cst.start_byte(g_node),
            })?;
            let mut g_buf = scoped(String::new());
            emit_expr(ctx, g_expr, &mut g_buf, out, body_indent, child_depth)?;
            push_indent(out, body_indent)?;
            out.try_push_str("if (")?;
            out.try_push_str(g_buf.as_str())?;
            out.try_push_str(") {\n")?;
            body_indent = ctx.indent_by(body_indent, 1)?;
        }
        emit_expr_into_target(ctx, body_expr, out, body_indent, target_copy(&target), child_depth)?;
        push_indent(out, body_indent)?;
        out.try_push_str("break ")?;
        out.try_push_str(tmp.as_str())?;
        out.try_push_str(";\n")?;
        if guard.is_some() {
            push_indent(out, arm_indent)?;
            out.try_push_str("}\n")?;
        }
        push_indent(out, inner_indent)?;
        out.try_push_str("}\n")?;
    }
    push_indent(out, indent)?;
    out.try_push_str("}\n")?;
    Ok(())
}

fn split_match_arm(cst: &Cst<'_>, arm: NodeId) -> (Option<NodeId>, Option<NodeId>, Option<NodeId>) {
    let mut pat = None;
    let mut guard = None;
    let mut expr = None;
    let mut saw_arrow = false;
    for child in cst.children(arm) {
        let kind = cst.kind(child);
        if kind == SyntaxKind::FAT_ARROW {
            saw_arrow = true;
            continue;
        }
        if !saw_arrow {
            if kind == SyntaxKind::MATCH_GUARD {
                guard = Some(child);
            } else if pat.is_none() && is_pat_node(kind) {
                pat = Some(child);
            }
        } else if expr.is_none() && is_expr_node(kind) {
            expr = Some(child);
        }
    }
    (pat, guard, expr)
}

fn all_arms_switchable_tag(ctx: &FnCtx<'_, '_>, arms: &[NodeId]) -> bool {
    let mut saw_variant = false;
    for &arm in arms {
        let (Some(pat), guard, _) = split_match_arm(ctx.cst, arm) else {
            return false;
        };
        if guard.is_some() {
            return false;
        }
        if is_wildcard_or_catchall_pat(ctx, pat) {
            continue;
        }
        if extract_variant_tag(ctx, pat).is_some() {
            saw_variant = true;
            continue;
        }
        return false;
    }
    saw_variant
}

fn all_arms_switchable_literal(ctx: &FnCtx<'_, '_>, arms: &[NodeId]) -> bool {
    let mut saw_lit = false;
    for &arm in arms {
        let (Some(pat), guard, _) = split_match_arm(ctx.cst, arm) else {
            return false;
        };
        if guard.is_some() {
            return false;
        }
        if is_wildcard_or_catchall_pat(ctx, pat) {
            continue;
        }
        if is_literal_pat_or_or_lit(ctx.cst, pat) {
            saw_lit = true;
            continue;
        }
        return false;
    }
    saw_lit
}

fn is_literal_pat_or_or_lit(cst: &Cst<'_>, pat: NodeId) -> bool {
    let kind = cst.kind(pat);
    if kind == SyntaxKind::LITERAL_PAT {
        true
    } else if kind == SyntaxKind::OR_PAT {
        let mut any = false;
        for c in cst.children(pat) {
            if is_pat_node(cst.kind(c)) {
                any = true;
                if cst.kind(c) != SyntaxKind::LITERAL_PAT {
                    return false;
                }
            }
        }
        any
    } else {
        false
    }
}

fn is_wildcard_or_catchall_pat(ctx: &FnCtx<'_, '_>, pat: NodeId) -> bool {
    let kind = ctx.cst.kind(pat);
    if kind == SyntaxKind::WILDCARD_PAT {
        true
    } else if kind == SyntaxKind::IDENT_PAT {
        if let Some(name) = ident_pat_name(ctx.cst, pat) {
            // `None` or a unit enum variant is NOT a catchall binding!
            if name == "None" || ctx.module.find_variant(None, name).is_some() {
                return false;
            }
            return true;
        }
        false
    } else {
        false
    }
}

fn extract_variant_tag<'src>(ctx: &FnCtx<'_, 'src>, pat: NodeId) -> Option<&'src str> {
    let kind = ctx.cst.kind(pat);
    if matches!(kind, SyntaxKind::TUPLE_STRUCT_PAT | SyntaxKind::RECORD_PAT) {
        let path = ctx.cst.child_of_kind(pat, SyntaxKind::PATH)?;
        let seg = last_path_segment(ctx.cst, path)?;
        Some(seg_ident_name(ctx.cst, seg))
    } else if kind == SyntaxKind::PATH_PAT {
        let path = ctx.cst.child_of_kind(pat, SyntaxKind::PATH)?;
        let seg = last_path_segment(ctx.cst, path)?;
        let name = seg_ident_name(ctx.cst, seg);
        if name == "None"
            || ctx.module.find_variant(None, name).is_some()
            || ctx.cst.trimmed_text(path).contains("::")
        {
            return Some(name);
        }
        None
    } else if kind == SyntaxKind::IDENT_PAT {
        let name = ident_pat_name(ctx.cst, pat)?;
        if name == "None" || ctx.module.find_variant(None, name).is_some() {
            return Some(name);
        }
        None
    } else {
        None
    }
}

fn emit_variant_bindings<'src>(
    ctx: &FnCtx<'_, 'src>,
    pat: NodeId,
    scrut: &str,
    out: &mut String,
    indent: usize,
) -> Result<(), JsEmitError> using alloc: Alloc<'_> {
    let kind = ctx.cst.kind(pat);
    if kind == SyntaxKind::TUPLE_STRUCT_PAT {
        let tag = extract_variant_tag(ctx, pat).unwrap_or("");
        let mut sub_pats = scoped(Vec::new());
        for child in ctx.cst.children(pat) {
            let k = ctx.cst.kind(child);
            if k != SyntaxKind::PATH && is_pat_node(k) {
                sub_pats.try_push(child).map_err(|r| r.why)?;
            }
        }
        if let &[p] = sub_pats.as_slice() {
            if ctx.cst.kind(p) != SyntaxKind::WILDCARD_PAT {
                push_indent(out, indent)?;
                out.try_push_str("const ")?;
                emit_binding_pattern(ctx.cst, p, out)?;
                out.try_push_str(" = ")?;
                out.try_push_str(scrut)?;
                if tag == "Err" {
                    out.try_push_str(".error;\n")?;
                } else {
                    out.try_push_str(".value;\n")?;
                }
            }
        } else {
            for (i, &p) in sub_pats.as_slice().iter().enumerate() {
                if ctx.cst.kind(p) == SyntaxKind::WILDCARD_PAT {
                    continue;
                }
                push_indent(out, indent)?;
                out.try_push_str("const ")?;
                emit_binding_pattern(ctx.cst, p, out)?;
                out.try_push_str(" = ")?;
                out.try_push_str(scrut)?;
                out.try_push_str("._")?;
                TextSink::write(out, alloc, |sink| { let _ = sink.int(i); })?;
                out.try_push_str(";\n")?;
            }
        }
    } else if kind == SyntaxKind::RECORD_PAT {
        if let Some(flist) = ctx.cst.child_of_kind(pat, SyntaxKind::RECORD_PAT_FIELD_LIST) {
            let mut fields = scoped(Vec::new());
            for f in ctx.cst.children(flist) {
                if ctx.cst.kind(f) == SyntaxKind::RECORD_PAT_FIELD {
                    fields.try_push(f).map_err(|r| r.why)?;
                }
            }
            if !fields.is_empty() {
                push_indent(out, indent)?;
                out.try_push_str("const { ")?;
                let mut first = true;
                for &f in fields.as_slice() {
                    if !first {
                        out.try_push_str(", ")?;
                    }
                    first = false;
                    if let Some(nr) = ctx.cst.child_of_kind(f, SyntaxKind::NAME_REF) {
                        TextSink::write(out, alloc, |sink| write_js_ident(sink, ctx.cst.trimmed_text(nr)))?;
                        if let Some(sub) = first_pat_child(ctx.cst, f) {
                            out.try_push_str(": ")?;
                            emit_binding_pattern(ctx.cst, sub, out)?;
                        }
                    } else if let Some(sub) = first_pat_child(ctx.cst, f) {
                        emit_binding_pattern(ctx.cst, sub, out)?;
                    }
                }
                out.try_push_str(" } = ")?;
                out.try_push_str(scrut)?;
                out.try_push_str(";\n")?;
            }
        }
    }
    Ok(())
}

fn emit_pattern_match_check<'src>(
    ctx: &FnCtx<'_, 'src>,
    pat: NodeId,
    scrut: &str,
    cond_out: &mut String,
    binds_out: &mut String,
    indent: usize,
) -> Result<(), JsEmitError> using alloc: Alloc<'_> {
    let kind = ctx.cst.kind(pat);
    if kind == SyntaxKind::WILDCARD_PAT {
        cond_out.try_push_str("true")?;
    } else if kind == SyntaxKind::IDENT_PAT {
        if let Some(tag) = extract_variant_tag(ctx, pat) {
            cond_out.try_push_str(scrut)?;
            cond_out.try_push_str(".tag === \"")?;
            cond_out.try_push_str(tag)?;
            cond_out.try_push_str("\"")?;
        } else {
            cond_out.try_push_str("true")?;
            if let Some(name) = ident_pat_name(ctx.cst, pat) {
                push_indent(binds_out, indent)?;
                binds_out.try_push_str("const ")?;
                TextSink::write(binds_out, alloc, |sink| write_js_ident(sink, name))?;
                binds_out.try_push_str(" = ")?;
                binds_out.try_push_str(scrut)?;
                binds_out.try_push_str(";\n")?;
            }
        }
    } else if kind == SyntaxKind::LITERAL_PAT {
        cond_out.try_push_str(scrut)?;
        cond_out.try_push_str(" === ")?;
        emit_literal_pat(ctx.cst, pat, cond_out)?;
    } else if kind == SyntaxKind::OR_PAT {
        cond_out.try_push_str("(")?;
        let mut first = true;
        for c in ctx.cst.children(pat) {
            if is_pat_node(ctx.cst.kind(c)) {
                if !first {
                    cond_out.try_push_str(" || ")?;
                }
                first = false;
                let mut sub_cond = scoped(String::new());
                let mut sub_binds = scoped(String::new());
                emit_pattern_match_check(
                    ctx,
                    c,
                    scrut,
                    &mut sub_cond,
                    &mut sub_binds,
                    indent,
                )?;
                if !sub_binds.is_empty() {
                    return Err(JsEmitError::UnsupportedSyntax {
                        kind,
                        byte_offset: ctx.cst.start_byte(c),
                    });
                }
                cond_out.try_push_str("(")?;
                cond_out.try_push_str(sub_cond.as_str())?;
                cond_out.try_push_str(")")?;
            }
        }
        cond_out.try_push_str(")")?;
    } else if kind == SyntaxKind::TUPLE_PAT {
        let mut wrote = false;
        let fields = ctx.cst.children(pat).filter(|&c| is_pat_node(ctx.cst.kind(c)));
        for (idx, c) in fields.enumerate() {
            let mut elem_scrut = scoped(String::new());
            elem_scrut.try_push_str(scrut)?;
            elem_scrut.try_push_str("[")?;
            TextSink::write(&mut elem_scrut, alloc, |sink| { let _ = sink.int(idx); })?;
            elem_scrut.try_push_str("]")?;
            let mut sub_cond = scoped(String::new());
            emit_pattern_match_check(
                ctx,
                c,
                elem_scrut.as_str(),
                &mut sub_cond,
                binds_out,
                indent,
            )?;
            if sub_cond.as_str() != "true" {
                if wrote {
                    cond_out.try_push_str(" && ")?;
                }
                wrote = true;
                cond_out.try_push_str(sub_cond.as_str())?;
            }
        }
        if !wrote {
            cond_out.try_push_str("true")?;
        }
    } else if matches!(kind, SyntaxKind::TUPLE_STRUCT_PAT | SyntaxKind::RECORD_PAT | SyntaxKind::PATH_PAT) {
        if let Some(tag) = extract_variant_tag(ctx, pat) {
            cond_out.try_push_str(scrut)?;
            cond_out.try_push_str(".tag === \"")?;
            cond_out.try_push_str(tag)?;
            cond_out.try_push_str("\"")?;
            emit_variant_bindings(ctx, pat, scrut, binds_out, indent)?;
        } else {
            return Err(JsEmitError::UnsupportedSyntax { kind, byte_offset: ctx.cst.start_byte(pat) });
        }
    } else {
        return Err(JsEmitError::UnsupportedSyntax { kind, byte_offset: ctx.cst.start_byte(pat) });
    }
    Ok(())
}

fn emit_for_stmt<'src>(
    ctx: &mut FnCtx<'_, 'src>,
    for_node: NodeId,
    out: &mut String,
    indent: usize,
    depth: u32,
) -> Result<(), JsEmitError> using alloc: Alloc<'_> {
    let child_depth = ctx.child_depth(depth)?;
    let inner_indent = ctx.indent_by(indent, 1)?;
    let mut pat = None;
    let mut iter_expr = None;
    let mut body = None;
    let mut saw_in = false;

    for child in ctx.cst.children(for_node) {
        let kind = ctx.cst.kind(child);
        if kind == SyntaxKind::IN_KW {
            saw_in = true;
            continue;
        }
        if !saw_in && pat.is_none() && is_pat_node(kind) {
            pat = Some(child);
        } else if saw_in && iter_expr.is_none() && is_expr_node(kind) {
            iter_expr = Some(child);
        } else if kind == SyntaxKind::BLOCK_EXPR {
            body = Some(child);
        }
    }

    let (Some(pat_node), Some(iter_node)) = (pat, iter_expr) else {
        return Ok(());
    };

    // Fast native `for (let i = start; i < end; i++)` for range expressions `start..end` / `start..=end`.
    if ctx.cst.kind(iter_node) == SyntaxKind::RANGE_EXPR
        && ctx.cst.kind(pat_node) == SyntaxKind::IDENT_PAT
    {
        let mut start_e = None;
        let mut end_e = None;
        let mut inclusive = false;
        let mut saw_dots = false;
        for c in ctx.cst.children(iter_node) {
            let k = ctx.cst.kind(c);
            if k == SyntaxKind::DOT2 {
                saw_dots = true;
                continue;
            }
            if k == SyntaxKind::DOT2EQ {
                saw_dots = true;
                inclusive = true;
                continue;
            }
            if !saw_dots && is_expr_node(k) {
                start_e = Some(c);
            } else if saw_dots && is_expr_node(k) {
                end_e = Some(c);
            }
        }
        if let (Some(se), Some(ee), Some(var_name)) =
            (start_e, end_e, ident_pat_name(ctx.cst, pat_node))
        {
            let mut prelude = scoped(String::new());
            let mut s_buf = scoped(String::new());
            let mut e_buf = scoped(String::new());
            emit_expr(ctx, se, &mut s_buf, &mut prelude, indent, child_depth)?;
            emit_expr(ctx, ee, &mut e_buf, &mut prelude, indent, child_depth)?;
            out.try_push_str(prelude.as_str())?;

            push_indent(out, indent)?;
            out.try_push_str("for (let ")?;
            TextSink::write(out, alloc, |sink| write_js_ident(sink, var_name))?;
            out.try_push_str(" = ")?;
            out.try_push_str(s_buf.as_str())?;
            out.try_push_str("; ")?;
            TextSink::write(out, alloc, |sink| write_js_ident(sink, var_name))?;
            out.try_push_str(if inclusive { " <= " } else { " < " })?;
            out.try_push_str(e_buf.as_str())?;
            out.try_push_str("; ")?;
            TextSink::write(out, alloc, |sink| write_js_ident(sink, var_name))?;
            out.try_push_str("++) {\n")?;
            if let Some(blk) = body {
                emit_block_contents(ctx, blk, out, inner_indent, Target::Discard, child_depth)?;
            }
            push_indent(out, indent)?;
            out.try_push_str("}\n")?;
            return Ok(());
        }
    }

    let mut prelude = scoped(String::new());
    let mut iter_buf = scoped(String::new());
    emit_expr(ctx, iter_node, &mut iter_buf, &mut prelude, indent, child_depth)?;
    out.try_push_str(prelude.as_str())?;

    push_indent(out, indent)?;
    out.try_push_str("for (const ")?;
    emit_binding_pattern(ctx.cst, pat_node, out)?;
    out.try_push_str(" of ")?;
    out.try_push_str(iter_buf.as_str())?;
    out.try_push_str(") {\n")?;
    if let Some(blk) = body {
        emit_block_contents(ctx, blk, out, inner_indent, Target::Discard, child_depth)?;
    }
    push_indent(out, indent)?;
    out.try_push_str("}\n")?;
    Ok(())
}

fn emit_while_stmt<'src>(
    ctx: &mut FnCtx<'_, 'src>,
    while_node: NodeId,
    out: &mut String,
    indent: usize,
    depth: u32,
) -> Result<(), JsEmitError> using alloc: Alloc<'_> {
    let child_depth = ctx.child_depth(depth)?;
    let inner_indent = ctx.indent_by(indent, 1)?;
    let mut cond = None;
    let mut body = None;
    for child in ctx.cst.children(while_node) {
        let kind = ctx.cst.kind(child);
        if kind == SyntaxKind::WHILE_KW {
            continue;
        }
        if cond.is_none() && is_expr_node(kind) {
            cond = Some(child);
        } else if kind == SyntaxKind::BLOCK_EXPR {
            body = Some(child);
        }
    }
    let Some(cond_expr) = cond else {
        return Ok(());
    };
    let mut prelude = scoped(String::new());
    let mut cond_buf = scoped(String::new());
    emit_expr(ctx, cond_expr, &mut cond_buf, &mut prelude, inner_indent, child_depth)?;
    push_indent(out, indent)?;
    if prelude.is_empty() {
        out.try_push_str("while (")?;
        out.try_push_str(cond_buf.as_str())?;
        out.try_push_str(") {\n")?;
    } else {
        // Recompute the entire condition on every iteration, including after continue.
        out.try_push_str("while (true) {\n")?;
        out.try_push_str(prelude.as_str())?;
        push_indent(out, inner_indent)?;
        out.try_push_str("if (!(")?;
        out.try_push_str(cond_buf.as_str())?;
        out.try_push_str(")) break;\n")?;
    }
    if let Some(blk) = body {
        emit_block_contents(ctx, blk, out, inner_indent, Target::Discard, child_depth)?;
    }
    push_indent(out, indent)?;
    out.try_push_str("}\n")?;
    Ok(())
}

fn emit_expr<'src>(
    ctx: &mut FnCtx<'_, 'src>,
    expr: NodeId,
    out: &mut String,
    prelude: &mut String,
    indent: usize,
    depth: u32,
) -> Result<(), JsEmitError> using alloc: Alloc<'_> {
    if depth > ctx.limits.max_depth {
        return Err(JsEmitError::DepthExceeded {
            depth,
            limit: ctx.limits.max_depth,
        });
    }
    let child_depth = ctx.child_depth(depth)?;
    let inner_indent = ctx.indent_by(indent, 1)?;

    use parser::SyntaxKind::*;
    let kind = ctx.cst.kind(expr);
    match kind {
        SyntaxKind::LITERAL => {
            emit_literal(ctx.cst, expr, out)?;
        }
        SyntaxKind::PATH_EXPR => {
            emit_path_expr(ctx, expr, out)?;
        }
        SyntaxKind::PAREN_EXPR => {
            out.try_push_str("(")?;
            if let Some(inner) = first_expr_child(ctx.cst, expr) {
                emit_expr(ctx, inner, out, prelude, indent, child_depth)?;
            }
            out.try_push_str(")")?;
        }
        SyntaxKind::TUPLE_EXPR => {
            let mut elems = scoped(Vec::new());
            for child in ctx.cst.children(expr) {
                if is_expr_node(ctx.cst.kind(child)) {
                    elems.try_push(child).map_err(|r| r.why)?;
                }
            }
            if elems.is_empty() {
                out.try_push_str("undefined")?;
            } else {
                out.try_push_str("[")?;
                for (i, &e) in elems.as_slice().iter().enumerate() {
                    if i > 0 {
                        out.try_push_str(", ")?;
                    }
                    emit_expr(ctx, e, out, prelude, indent, child_depth)?;
                }
                out.try_push_str("]")?;
            }
        }
        SyntaxKind::ARRAY_EXPR => {
            emit_array_expr(ctx, expr, out, prelude, indent, child_depth)?;
        }
        SyntaxKind::RECORD_EXPR => {
            emit_record_expr(ctx, expr, out, prelude, indent, child_depth)?;
        }
        SyntaxKind::DO_EXPR | SyntaxKind::AWAIT_EXPR => {
            if let Some(inner) = first_expr_child(ctx.cst, expr) {
                let wrap_opt = is_nullable_edge_async_call(ctx, inner);
                if wrap_opt {
                    ctx.helpers.opt = true;
                    out.try_push_str("__opt(")?;
                }
                out.try_push_str("await ")?;
                emit_expr_raw_edge_call(ctx, inner, out, prelude, indent, child_depth)?;
                if wrap_opt {
                    out.try_push_str(")")?;
                }
            }
        }
        SyntaxKind::TRY_EXPR => {
            if let Some(inner) = first_expr_child(ctx.cst, expr) {
                let mut inner_buf = scoped(String::new());
                emit_expr(ctx, inner, &mut inner_buf, prelude, indent, child_depth)?;
                let tmp = scoped(ctx.next_temp("__try_")?);
                push_indent(prelude, indent)?;
                prelude.try_push_str("const ")?;
                prelude.try_push_str(tmp.as_str())?;
                prelude.try_push_str(" = ")?;
                prelude.try_push_str(inner_buf.as_str())?;
                prelude.try_push_str(";\n")?;

                push_indent(prelude, indent)?;
                match ctx.ret_wrapper {
                    ReturnWrapper::Option => {
                        prelude.try_push_str("if (")?;
                        prelude.try_push_str(tmp.as_str())?;
                        prelude.try_push_str(".tag === \"None\") return ")?;
                        prelude.try_push_str(tmp.as_str())?;
                        prelude.try_push_str(";\n")?;
                    }
                    ReturnWrapper::Result | ReturnWrapper::Plain => {
                        prelude.try_push_str("if (")?;
                        prelude.try_push_str(tmp.as_str())?;
                        prelude.try_push_str(".tag === \"Err\") return ")?;
                        prelude.try_push_str(tmp.as_str())?;
                        prelude.try_push_str(";\n")?;
                    }
                }
                out.try_push_str(tmp.as_str())?;
                out.try_push_str(".value")?;
            }
        }
        SyntaxKind::CALL_EXPR => {
            emit_call_expr(ctx, expr, out, prelude, indent, child_depth)?;
        }
        SyntaxKind::METHOD_CALL_EXPR => {
            emit_method_call_expr(ctx, expr, out, prelude, indent, child_depth, false)?;
        }
        SyntaxKind::FIELD_EXPR => {
            let mut base = None;
            let mut field_tok = None;
            for c in ctx.cst.children(expr) {
                let k = ctx.cst.kind(c);
                if base.is_none() && is_expr_node(k) {
                    base = Some(c);
                } else if matches!(k, SyntaxKind::NAME_REF | SyntaxKind::INT_NUMBER) {
                    field_tok = Some(c);
                }
            }
            if let Some(b) = base {
                emit_expr(ctx, b, out, prelude, indent, child_depth)?;
            }
            if let Some(f) = field_tok {
                let ft = ctx.cst.trimmed_text(f);
                if ctx.cst.kind(f) == SyntaxKind::INT_NUMBER
                    || ft.bytes().all(|b| b.is_ascii_digit())
                {
                    out.try_push_str("[")?;
                    out.try_push_str(ft)?;
                    out.try_push_str("]")?;
                } else {
                    out.try_push_str(".")?;
                    TextSink::write(out, alloc, |sink| write_js_ident(sink, ft))?;
                }
            }
        }
        SyntaxKind::INDEX_EXPR => {
            let mut exprs = scoped(Vec::new());
            for c in ctx.cst.children(expr) {
                if is_expr_node(ctx.cst.kind(c)) {
                    exprs.try_push(c).map_err(|r| r.why)?;
                }
            }
            if let &[base, index, ..] = exprs.as_slice() {
                emit_expr(ctx, base, out, prelude, indent, child_depth)?;
                out.try_push_str("[")?;
                emit_expr(ctx, index, out, prelude, indent, child_depth)?;
                out.try_push_str("]")?;
            }
        }
        SyntaxKind::BIN_EXPR => {
            emit_bin_expr(ctx, expr, out, prelude, indent, child_depth)?;
        }
        SyntaxKind::PREFIX_EXPR => {
            let mut op = None;
            let mut inner = None;
            for c in ctx.cst.children(expr) {
                let k = ctx.cst.kind(c);
                if is_expr_node(k) {
                    inner = Some(c);
                } else if matches!(k, SyntaxKind::BANG | SyntaxKind::MINUS | SyntaxKind::STAR) {
                    op = Some(k);
                }
            }
            if let Some(i) = inner {
                if op == Some(SyntaxKind::BANG) {
                    out.try_push_str("!")?;
                } else if op == Some(SyntaxKind::MINUS) {
                    out.try_push_str("-")?;
                }
                // Safe deref `*x` is transparent in JS.
                emit_expr(ctx, i, out, prelude, indent, child_depth)?;
            }
        }
        SyntaxKind::REF_EXPR => {
            // `&x` / `&mut x` / `&uniq x` are transparent pass-through in JS.
            if let Some(inner) = first_expr_child(ctx.cst, expr) {
                emit_expr(ctx, inner, out, prelude, indent, child_depth)?;
            }
        }
        SyntaxKind::CAST_EXPR => {
            // Safe numeric cast (raw pointer casts were already rejected by `safety.rs`).
            if let Some(inner) = first_expr_child(ctx.cst, expr) {
                emit_expr(ctx, inner, out, prelude, indent, child_depth)?;
            }
        }
        SyntaxKind::CLOSURE_EXPR => {
            emit_closure_expr(ctx, expr, out, indent, child_depth)?;
        }
        SyntaxKind::MACRO_EXPR => {
            emit_macro_expr(ctx, expr, out, prelude, indent, child_depth)?;
        }
        SyntaxKind::IF_EXPR => {
            // Expression-position `if`: use crisp ternary if simple, else hoist into prelude!
            if try_emit_simple_ternary_if(ctx, expr, out, prelude, indent, child_depth)? {
                return Ok(());
            }
            let tmp = scoped(ctx.next_temp("__if_")?);
            push_indent(prelude, indent)?;
            prelude.try_push_str("let ")?;
            prelude.try_push_str(tmp.as_str())?;
            prelude.try_push_str(";\n")?;
            emit_if_stmt(
                ctx,
                expr,
                prelude,
                indent,
                Target::Assign(tmp.as_str()),
                child_depth,
            )?;
            out.try_push_str(tmp.as_str())?;
        }
        SyntaxKind::MATCH_EXPR => {
            // Expression-position `match`: hoist temp into prelude (supports `await` & `return`!).
            let tmp = scoped(ctx.next_temp("__match_val_")?);
            push_indent(prelude, indent)?;
            prelude.try_push_str("let ")?;
            prelude.try_push_str(tmp.as_str())?;
            prelude.try_push_str(";\n")?;
            emit_match_stmt(
                ctx,
                expr,
                prelude,
                indent,
                Target::Assign(tmp.as_str()),
                child_depth,
            )?;
            out.try_push_str(tmp.as_str())?;
        }
        SyntaxKind::BLOCK_EXPR => {
            // Single-expression block `{ expr }` unwraps cleanly; multi-statement block hoists.
            if let Some(single) = block_single_tail_expr(ctx.cst, expr) {
                emit_expr(ctx, single, out, prelude, indent, child_depth)?;
            } else {
                let tmp = scoped(ctx.next_temp("__blk_")?);
                push_indent(prelude, indent)?;
                prelude.try_push_str("let ")?;
                prelude.try_push_str(tmp.as_str())?;
                prelude.try_push_str(";\n")?;
                push_indent(prelude, indent)?;
                prelude.try_push_str("{\n")?;
                emit_block_contents(
                    ctx,
                    expr,
                    prelude,
                    inner_indent,
                    Target::Assign(tmp.as_str()),
                    child_depth,
                )?;
                push_indent(prelude, indent)?;
                prelude.try_push_str("}\n")?;
                out.try_push_str(tmp.as_str())?;
            }
        }
        TOMBSTONE | EOF | DOLLAR | SEMICOLON | COMMA | L_PAREN | R_PAREN | L_CURLY | R_CURLY
        | L_BRACK | R_BRACK | L_ANGLE | R_ANGLE | AT | POUND | TILDE | QUESTION | AMP | PIPE
        | PLUS | STAR | SLASH | CARET | PERCENT | UNDERSCORE | DOT | DOT2 | DOT3 | DOT2EQ
        | COLON | COLON2 | EQ | EQ2 | FAT_ARROW | BANG | NEQ | MINUS | THIN_ARROW | LTEQ
        | GTEQ | PLUSEQ | MINUSEQ | PIPEEQ | AMPEQ | CARETEQ | SLASHEQ | STAREQ | PERCENTEQ
        | AMP2 | PIPE2 | SHL | SHR | SHLEQ | SHREQ | SELF_TYPE_KW | ABSTRACT_KW | AS_KW
        | BECOME_KW | BOX_KW | BREAK_KW | CONST_KW | CONTINUE_KW | CRATE_KW | DO_KW | ELSE_KW
        | ENUM_KW | EXTERN_KW | FALSE_KW | FINAL_KW | FN_KW | FOR_KW | IF_KW | IMPL_KW | IN_KW
        | LET_KW | LOOP_KW | MACRO_KW | MATCH_KW | MOD_KW | MOVE_KW | MUT_KW | OVERRIDE_KW
        | PRIV_KW | PUB_KW | REF_KW | RETURN_KW | SELF_KW | STATIC_KW | STRUCT_KW | SUPER_KW
        | TRAIT_KW | TRUE_KW | TYPE_KW | TYPEOF_KW | UNSAFE_KW | UNSIZED_KW | USE_KW
        | VIRTUAL_KW | WHERE_KW | WHILE_KW | YIELD_KW | ASM_KW | ASYNC_KW | ATT_SYNTAX_KW
        | AUTO_KW | AWAIT_KW | BIKESHED_KW | BUILTIN_KW | CFG_ATTR_KW | CFG_KW | CLOBBER_ABI_KW
        | DEFAULT_KW | DEREF_KW | DYN_KW | FORMAT_ARGS_KW | GEN_KW | GLOBAL_ASM_KW
        | INCLUDE_BYTES_KW | INLATEOUT_KW | INOUT_KW | IS_KW | LABEL_KW | LATEOUT_KW
        | MACRO_RULES_KW | MAY_UNWIND_KW | NAKED_ASM_KW | NOMEM_KW | NORETURN_KW | NOSTACK_KW
        | NULL_KW | OFFSET_OF_KW | OPTIONS_KW | OUT_KW | PATTERN_TYPE_KW | PIN_KW
        | PRESERVES_FLAGS_KW | PURE_KW | RAW_KW | READONLY_KW | SAFE_KW | SYM_KW | TRY_KW
        | UNION_KW | YEET_KW | BYTE | BYTE_STRING | CHAR | C_STRING | FLOAT_NUMBER | INT_NUMBER
        | STRING | COMMENT | ERROR | FRONTMATTER | IDENT | INNER_DOC_COMMENT | LIFETIME_IDENT
        | NEWLINE | OUTER_DOC_COMMENT | SHEBANG | WHITESPACE | ABI | ARG_LIST | ARRAY_TYPE
        | ASM_CLOBBER_ABI | ASM_CONST | ASM_DIR_SPEC | ASM_EXPR | ASM_LABEL | ASM_OPERAND_EXPR
        | ASM_OPERAND_NAMED | ASM_OPTION | ASM_OPTIONS | ASM_REG_OPERAND | ASM_REG_SPEC | ASM_SYM
        | ASSOC_ITEM_LIST | ASSOC_TYPE_ARG | ATTR | BECOME_EXPR | BOX_PAT | BREAK_EXPR | CFG_ATOM
        | CFG_ATTR_META | CFG_COMPOSITE | CFG_META | CFG_PRED_EXPR | CFG_PRED_PAT | CONST
        | CONST_ARG | CONST_BLOCK_PAT | CONST_PARAM | CONTINUE_EXPR | DEREF_PAT | DOC_COMMENT
        | DYN_TRAIT_TYPE | ENUM | EXPR_STMT | EXTERN_BLOCK | EXTERN_CRATE | EXTERN_ITEM_LIST
        | FN | FN_PTR_TYPE | FORMAT_ARGS_ARG | FORMAT_ARGS_EXPR | FOR_BINDER | FOR_EXPR | FOR_TYPE
        | GENERIC_ARG_LIST | GENERIC_PARAM_LIST | GUARD_PAT | IDENT_PAT | IMPL | IMPL_RESTRICTION
        | IMPL_TRAIT_TYPE | INCLUDE_BYTES_EXPR | INFER_TYPE | ITEM_LIST | KEY_VALUE_META | LABEL
        | LET_ELSE | LET_EXPR | LET_STMT | LIFETIME | LIFETIME_ARG | LIFETIME_PARAM | LITERAL_PAT
        | LOOP_EXPR | MACRO_CALL | MACRO_DEF | MACRO_ITEMS | MACRO_PAT | MACRO_RULES | MACRO_STMTS
        | MACRO_TYPE | MATCH_ARM | MATCH_ARM_LIST | MATCH_GUARD | MODULE | MUT_RESTRICTION | NAME
        | NAME_REF | NEVER_TYPE | NOT_NULL | OFFSET_OF_EXPR | OR_PAT | PARAM | PARAM_LIST
        | PARENTHESIZED_ARG_LIST | PAREN_PAT | PAREN_TYPE | PATH | PATH_META | PATH_PAT
        | PATH_SEGMENT | PATH_TYPE | PATTERN_TYPE | PTR_TYPE | RANGE_EXPR | RANGE_PAT
        | RECORD_EXPR_FIELD | RECORD_EXPR_FIELD_LIST | RECORD_FIELD | RECORD_FIELD_LIST
        | RECORD_PAT | RECORD_PAT_FIELD | RECORD_PAT_FIELD_LIST | REF_PAT | REF_TYPE | RENAME
        | REST_PAT | RETURN_EXPR | RETURN_TYPE_SYNTAX | RET_TYPE | SELF_PARAM | SLICE_PAT
        | SLICE_TYPE | SOURCE_FILE | STATIC | STMT_LIST | STRUCT | TOKEN_TREE | TOKEN_TREE_META
        | TRAIT | TRY_BLOCK_MODIFIER | TUPLE_FIELD | TUPLE_FIELD_LIST | TUPLE_PAT | TUPLE_STRUCT_PAT
        | TUPLE_TYPE | TYPE_ALIAS | TYPE_ANCHOR | TYPE_ARG | TYPE_BOUND | TYPE_BOUND_LIST
        | TYPE_PARAM | UNDERSCORE_EXPR | UNION | UNSAFE_META | USE | USE_BOUND_GENERIC_ARGS
        | USE_TREE | USE_TREE_LIST | VARIANT | VARIANT_LIST | VISIBILITY | VISIBILITY_INNER
        | WHERE_CLAUSE | WHERE_PRED | WHILE_EXPR | WILDCARD_PAT | YEET_EXPR | YIELD_EXPR
        | UNWRAP_BINDER_KW | WRAP_BINDER_KW | UNSAFE_BINDER_CAST_EXPR | UNSAFE_BINDER_TYPE
        | DECREASES_KW | ENSURES_KW | INVARIANT_KW | RECOMMENDS_KW | REQUIRES_KW | SPEC_CLAUSE
        | UNIQ_KW | UNION_TYPE | RECORD_TYPE | LAZY_BODY | INLINE_KW | DEFER_EXPR | DEFER_KW
        | USING_CLAUSE | USING_PARAM | WITH_EXPR | WITH_BINDING | REGION_STMT | IN_REGION_TYPE
        | USING_KW | WITH_KW | REGION_KW | COMPTIME_KW | MACHINE_KW | STATE_KW | ON_KW
        | EFFECT_ROW | REFINED_TYPE | MACHINE_DEF | MACHINE_STATE | MACHINE_TRANSITION
        | REGEX_STRING | REGEX_PAT | QUESTION_COLON | PIPE_GT | BY_KW | ERRDEFER_KW | ERRDEFER_EXPR
        | IMPL_DELEGATE | F_STRING | SPEC_KW | PROOF_KW | GHOST_KW | __LAST => {
            return Err(JsEmitError::UnsupportedSyntax {
                kind,
                byte_offset: ctx.cst.start_byte(expr),
            });
        }
    }
    Ok(())
}

fn try_emit_simple_ternary_if<'src>(
    ctx: &mut FnCtx<'_, 'src>,
    if_node: NodeId,
    out: &mut String,
    prelude: &mut String,
    indent: usize,
    depth: u32,
) -> Result<bool, JsEmitError> using alloc: Alloc<'_> {
    let child_depth = ctx.child_depth(depth)?;
    if if_is_let(ctx.cst, if_node) {
        return Ok(false);
    }
    let mut cond = None;
    let mut then_blk = None;
    let mut else_node = None;
    let mut saw_else = false;
    for child in ctx.cst.children(if_node) {
        let kind = ctx.cst.kind(child);
        if kind == SyntaxKind::IF_KW {
            continue;
        }
        if kind == SyntaxKind::ELSE_KW {
            saw_else = true;
            continue;
        }
        if !saw_else {
            if cond.is_none() && is_expr_node(kind) {
                cond = Some(child);
            } else if then_blk.is_none() && kind == SyntaxKind::BLOCK_EXPR {
                then_blk = Some(child);
            }
        } else if else_node.is_none() {
            else_node = Some(child);
        }
    }
    let (Some(c), Some(tb), Some(eb)) = (cond, then_blk, else_node) else {
        return Ok(false);
    };
    if ctx.cst.kind(eb) != SyntaxKind::BLOCK_EXPR {
        return Ok(false);
    }
    let (Some(t_expr), Some(e_expr)) = (
        block_single_tail_expr(ctx.cst, tb),
        block_single_tail_expr(ctx.cst, eb),
    ) else {
        return Ok(false);
    };
    // Only leaves are guaranteed not to hoist statements from an untaken branch.
    for branch in [t_expr, e_expr] {
        if !matches!(ctx.cst.kind(branch), SyntaxKind::LITERAL | SyntaxKind::PATH_EXPR) {
            return Ok(false);
        }
    }

    let mut c_buf = scoped(String::new());
    let mut t_buf = scoped(String::new());
    let mut e_buf = scoped(String::new());
    emit_expr(ctx, c, &mut c_buf, prelude, indent, child_depth)?;
    emit_expr(ctx, t_expr, &mut t_buf, prelude, indent, child_depth)?;
    emit_expr(ctx, e_expr, &mut e_buf, prelude, indent, child_depth)?;

    out.try_push_str("(")?;
    out.try_push_str(c_buf.as_str())?;
    out.try_push_str(" ? ")?;
    out.try_push_str(t_buf.as_str())?;
    out.try_push_str(" : ")?;
    out.try_push_str(e_buf.as_str())?;
    out.try_push_str(")")?;
    Ok(true)
}

fn block_single_tail_expr(cst: &Cst<'_>, block: NodeId) -> Option<NodeId> {
    let stmt_list = cst.child_of_kind(block, SyntaxKind::STMT_LIST)?;
    let mut found = None;
    for child in cst.children(stmt_list) {
        let k = cst.kind(child);
        if matches!(k, SyntaxKind::L_CURLY | SyntaxKind::R_CURLY) {
            continue;
        }
        if found.is_some() {
            return None;
        }
        if is_expr_node(k) {
            found = Some(child);
        } else {
            return None;
        }
    }
    found
}

fn emit_array_expr<'src>(
    ctx: &mut FnCtx<'_, 'src>,
    expr: NodeId,
    out: &mut String,
    prelude: &mut String,
    indent: usize,
    depth: u32,
) -> Result<(), JsEmitError> using alloc: Alloc<'_> {
    let child_depth = ctx.child_depth(depth)?;
    let mut is_repeat = false;
    let mut elems = scoped(Vec::new());
    for c in ctx.cst.children(expr) {
        let k = ctx.cst.kind(c);
        if k == SyntaxKind::SEMICOLON {
            is_repeat = true;
        } else if is_expr_node(k) {
            elems.try_push(c).map_err(|r| r.why)?;
        }
    }
    if let (true, &[value, count]) = (is_repeat, elems.as_slice()) {
        let mut val_buf = scoped(String::new());
        let mut len_buf = scoped(String::new());
        emit_expr(ctx, value, &mut val_buf, prelude, indent, child_depth)?;
        emit_expr(ctx, count, &mut len_buf, prelude, indent, child_depth)?;
        out.try_push_str("Array.from({ length: ")?;
        out.try_push_str(len_buf.as_str())?;
        out.try_push_str(" }, () => ")?;
        out.try_push_str(val_buf.as_str())?;
        out.try_push_str(")")?;
        return Ok(());
    }
    out.try_push_str("[")?;
    for (i, &e) in elems.as_slice().iter().enumerate() {
        if i > 0 {
            out.try_push_str(", ")?;
        }
        emit_expr(ctx, e, out, prelude, indent, child_depth)?;
    }
    out.try_push_str("]")?;
    Ok(())
}

fn emit_record_expr<'src>(
    ctx: &mut FnCtx<'_, 'src>,
    expr: NodeId,
    out: &mut String,
    prelude: &mut String,
    indent: usize,
    depth: u32,
) -> Result<(), JsEmitError> using alloc: Alloc<'_> {
    let child_depth = ctx.child_depth(depth)?;
    // Check if this is an enum record variant constructor (e.g., `Route::Resolve { name }`).
    let mut variant_tag: Option<&'src str> = None;
    if let Some(path) = ctx.cst.child_of_kind(expr, SyntaxKind::PATH) {
        let path_text = ctx.cst.trimmed_text(path);
        if let Some(seg) = last_path_segment(ctx.cst, path) {
            let last = seg_ident_name(ctx.cst, seg);
            let enum_hint = path_text.split("::").next();
            if path_text.contains("::") {
                if let Some(eh) = enum_hint {
                    if ctx.module.find_variant(Some(eh.trim()), last).is_some()
                        || ctx.module.is_enum_name(eh.trim())
                    {
                        variant_tag = Some(last);
                    }
                }
            } else if ctx.module.find_variant(None, last).is_some() {
                variant_tag = Some(last);
            }
        }
    }

    out.try_push_str("{ ")?;
    let mut first = true;
    if let Some(tag) = variant_tag {
        out.try_push_str("tag: \"")?;
        out.try_push_str(tag)?;
        out.try_push_str("\"")?;
        first = false;
    }

    if let Some(flist) = ctx.cst.child_of_kind(expr, SyntaxKind::RECORD_EXPR_FIELD_LIST) {
        let mut saw_spread = false;
        for child in ctx.cst.children(flist) {
            let k = ctx.cst.kind(child);
            if k == SyntaxKind::DOT2 {
                saw_spread = true;
                continue;
            }
            if saw_spread && is_expr_node(k) {
                saw_spread = false;
                if !first {
                    out.try_push_str(", ")?;
                }
                first = false;
                out.try_push_str("...")?;
                emit_expr(ctx, child, out, prelude, indent, child_depth)?;
                continue;
            }
            if k != SyntaxKind::RECORD_EXPR_FIELD {
                continue;
            }
            if !first {
                out.try_push_str(", ")?;
            }
            first = false;

            let name_ref = ctx.cst.child_of_kind(child, SyntaxKind::NAME_REF);
            let val_expr = first_expr_child(ctx.cst, child);

            match (name_ref, val_expr) {
                (Some(nr), Some(ve)) => {
                    let fname = ctx.cst.trimmed_text(nr);
                    let mut vbuf = scoped(String::new());
                    emit_expr(ctx, ve, &mut vbuf, prelude, indent, child_depth)?;
                    let mut escaped_fname = scoped(String::new());
                    TextSink::write(&mut escaped_fname, alloc, |sink| write_js_ident(sink, fname))?;
                    // A bare __proto__: value changes the object's prototype.
                    if escaped_fname.as_str() == "__proto__" {
                        out.try_push_str("[\"__proto__\"]: ")?;
                        out.try_push_str(vbuf.as_str())?;
                    } else if escaped_fname.as_str() == vbuf.as_str() {
                        out.try_push_str(escaped_fname.as_str())?;
                    } else {
                        out.try_push_str(escaped_fname.as_str())?;
                        out.try_push_str(": ")?;
                        out.try_push_str(vbuf.as_str())?;
                    }
                }
                (None, Some(ve)) => {
                    // Shorthand field `{ ok, count }` -> `{ ok, count }`.
                    emit_expr(ctx, ve, out, prelude, indent, child_depth)?;
                }
                (Some(nr), None) => {
                    TextSink::write(out, alloc, |sink| write_js_ident(sink, ctx.cst.trimmed_text(nr)))?;
                }
                (None, None) => {}
            }
        }
    }

    if first {
        // Empty `{}`: strip trailing space cleanly.
        if let Some(prefix) = out.as_str().strip_suffix(' ') {
            let end = prefix.len();
            out.truncate(end);
        }
        out.try_push_str("}")?;
    } else {
        out.try_push_str(" }")?;
    }
    Ok(())
}

fn emit_path_expr<'src>(
    ctx: &FnCtx<'_, 'src>,
    expr: NodeId,
    out: &mut String,
) -> Result<(), JsEmitError> using alloc: Alloc<'_> {
    let text = ctx.cst.trimmed_text(expr);
    if text == "None" || text == "Option::None" {
        out.try_push_str("{ tag: \"None\" }")?;
        return Ok(());
    }
    if let Some(path) = ctx.cst.child_of_kind(expr, SyntaxKind::PATH) {
        if let Some(seg) = last_path_segment(ctx.cst, path) {
            let last = seg_ident_name(ctx.cst, seg);
            if text.contains("::") {
                let head = text.split("::").next().unwrap_or("").trim();
                if ctx.module.find_variant(Some(head), last).is_some()
                    || ctx.module.is_enum_name(head)
                {
                    out.try_push_str("{ tag: \"")?;
                    out.try_push_str(last)?;
                    out.try_push_str("\" }")?;
                    return Ok(());
                }
            } else if let Some(v) = ctx.module.find_variant(None, last) {
                if v.payload == VariantPayload::Unit {
                    out.try_push_str("{ tag: \"")?;
                    out.try_push_str(last)?;
                    out.try_push_str("\" }")?;
                    return Ok(());
                }
            }
            TextSink::write(out, alloc, |sink| write_js_ident(sink, last))?;
            return Ok(());
        }
    }
    Err(JsEmitError::UnsupportedSyntax {
        kind: SyntaxKind::PATH_EXPR,
        byte_offset: ctx.cst.start_byte(expr),
    })
}

/// Every item is a linear string. Keep the partially lowered list guarded through all exits.
fn argument_buffers<'a>() -> LinearGuard<Vec<String>, impl FnOnce(Vec<String>)>
using alloc: Alloc<'a> {
    LinearGuard::new(Vec::<String>::new(), move |args| args.drop_with_alloc_elems(alloc))
}

fn emit_call_expr<'src>(
    ctx: &mut FnCtx<'_, 'src>,
    expr: NodeId,
    out: &mut String,
    prelude: &mut String,
    indent: usize,
    depth: u32,
) -> Result<(), JsEmitError> using alloc: Alloc<'_> {
    let child_depth = ctx.child_depth(depth)?;
    let mut callee = None;
    let mut arg_list = None;
    for c in ctx.cst.children(expr) {
        let k = ctx.cst.kind(c);
        if k == SyntaxKind::ARG_LIST {
            arg_list = Some(c);
        } else if callee.is_none() && is_expr_node(k) {
            callee = Some(c);
        }
    }
    let Some(callee_node) = callee else {
        return Ok(());
    };

    let mut lowered_args = argument_buffers();
    if let Some(al) = arg_list {
        for c in ctx.cst.children(al) {
            if is_expr_node(ctx.cst.kind(c)) {
                let mut abuf = scoped(String::new());
                emit_expr(ctx, c, &mut abuf, prelude, indent, child_depth)?;
                push_owned(&mut lowered_args, LinearGuard::dismiss(abuf))?;
            }
        }
    }

    if ctx.cst.kind(callee_node) == SyntaxKind::PATH_EXPR {
        let path_text = ctx.cst.trimmed_text(callee_node);

        // Built-in Option/Result constructors.
        match path_text {
            "Some" | "Option::Some" => {
                out.try_push_str("{ tag: \"Some\", value: ")?;
                out.try_push_str(arg_or(&lowered_args, 0, "undefined"))?;
                out.try_push_str(" }")?;
                return Ok(());
            }
            "Ok" | "Result::Ok" => {
                out.try_push_str("{ tag: \"Ok\", value: ")?;
                out.try_push_str(arg_or(&lowered_args, 0, "undefined"))?;
                out.try_push_str(" }")?;
                return Ok(());
            }
            "Err" | "Result::Err" => {
                out.try_push_str("{ tag: \"Err\", error: ")?;
                out.try_push_str(arg_or(&lowered_args, 0, "undefined"))?;
                out.try_push_str(" }")?;
                return Ok(());
            }
            // Cloudflare Edge Web Standards `Response::*` constructors.
            "Response::ok" => {
                out.try_push_str("new Response(")?;
                out.try_push_str(arg_or(&lowered_args, 0, "\"\""))?;
                out.try_push_str(", { status: 200 })")?;
                return Ok(());
            }
            "Response::text" => {
                out.try_push_str("new Response(")?;
                out.try_push_str(arg_or(&lowered_args, 0, "\"\""))?;
                out.try_push_str(", { status: 200, headers: { \"content-type\": \"text/plain; charset=utf-8\" } })")?;
                return Ok(());
            }
            "Response::json" => {
                out.try_push_str("Response.json(")?;
                out.try_push_str(arg_or(&lowered_args, 0, "null"))?;
                out.try_push_str(")")?;
                return Ok(());
            }
            "Response::json_status" => {
                out.try_push_str("Response.json(")?;
                out.try_push_str(arg_or(&lowered_args, 1, "null"))?;
                out.try_push_str(", { status: ")?;
                out.try_push_str(arg_or(&lowered_args, 0, "200"))?;
                out.try_push_str(" })")?;
                return Ok(());
            }
            "Response::bytes" => {
                out.try_push_str("new Response(")?;
                out.try_push_str(arg_or(&lowered_args, 0, "new Uint8Array()"))?;
                out.try_push_str(", { status: 200, headers: { \"content-type\": \"application/octet-stream\" } })")?;
                return Ok(());
            }
            "Response::status" => {
                if let [status, body, ..] = lowered_args.as_slice() {
                    out.try_push_str("new Response(")?;
                    out.try_push_str(body.as_str())?;
                    out.try_push_str(", { status: ")?;
                    out.try_push_str(status.as_str())?;
                    out.try_push_str(" })")?;
                } else {
                    out.try_push_str("new Response(null, { status: ")?;
                    out.try_push_str(arg_or(&lowered_args, 0, "200"))?;
                    out.try_push_str(" })")?;
                }
                return Ok(());
            }
            "Response::not_found" => {
                out.try_push_str("new Response(\"Not Found\", { status: 404 })")?;
                return Ok(());
            }
            "Response::unauthorized" => {
                out.try_push_str("new Response(\"Unauthorized\", { status: 401 })")?;
                return Ok(());
            }
            "Response::bad_request" => {
                out.try_push_str("new Response(")?;
                out.try_push_str(arg_or(&lowered_args, 0, "\"Bad Request\""))?;
                out.try_push_str(", { status: 400 })")?;
                return Ok(());
            }
            "Response::method_not_allowed" => {
                out.try_push_str("new Response(\"Method Not Allowed\", { status: 405 })")?;
                return Ok(());
            }
            "Headers::new" => {
                out.try_push_str("new Headers()")?;
                return Ok(());
            }
            "URL::new" | "URL::parse" => {
                out.try_push_str("new URL(")?;
                out.try_push_str(arg_or(&lowered_args, 0, "\"\""))?;
                out.try_push_str(")")?;
                return Ok(());
            }
            "Crypto::sha256" => {
                ctx.helpers.sha256_hex = true;
                out.try_push_str("__sha256Hex(")?;
                out.try_push_str(arg_or(&lowered_args, 0, "new Uint8Array()"))?;
                out.try_push_str(")")?;
                return Ok(());
            }
            "Crypto::sha256_bytes" => {
                ctx.helpers.sha256_bytes = true;
                out.try_push_str("__sha256Bytes(")?;
                out.try_push_str(arg_or(&lowered_args, 0, "new Uint8Array()"))?;
                out.try_push_str(")")?;
                return Ok(());
            }
            "Crypto::constant_time_eq" => {
                ctx.helpers.const_time_eq = true;
                out.try_push_str("__constTimeEq(")?;
                out.try_push_str(arg_or(&lowered_args, 0, "\"\""))?;
                out.try_push_str(", ")?;
                out.try_push_str(arg_or(&lowered_args, 1, "\"\""))?;
                out.try_push_str(")")?;
                return Ok(());
            }
            "Vec::new" => {
                out.try_push_str("[]")?;
                return Ok(());
            }
            "String::from" => {
                out.try_push_str("String(")?;
                out.try_push_str(arg_or(&lowered_args, 0, "\"\""))?;
                out.try_push_str(")")?;
                return Ok(());
            }
            _ => {}
        }

        // User enum tuple variant constructor (e.g., `MyEnum::Msg(x)` or `MyEnum::Pair(a, b)`).
        if let Some(path) = ctx.cst.child_of_kind(callee_node, SyntaxKind::PATH) {
            if let Some(seg) = last_path_segment(ctx.cst, path) {
                let last = seg_ident_name(ctx.cst, seg);
                let enum_hint = if path_text.contains("::") {
                    path_text.split("::").next().map(|s| s.trim())
                } else {
                    None
                };
                if let Some(vinfo) = ctx.module.find_variant(enum_hint, last) {
                    out.try_push_str("{ tag: \"")?;
                    out.try_push_str(vinfo.variant_name)?;
                    out.try_push_str("\"")?;
                    if let [value] = lowered_args.as_slice() {
                        out.try_push_str(", value: ")?;
                        out.try_push_str(value.as_str())?;
                    } else {
                        for (i, a) in lowered_args.as_slice().iter().enumerate() {
                            out.try_push_str(", _")?;
                            TextSink::write(out, alloc, |sink| { let _ = sink.int(i); })?;
                            out.try_push_str(": ")?;
                            out.try_push_str(a.as_str())?;
                        }
                    }
                    out.try_push_str(" }")?;
                    return Ok(());
                }
            }
        }

        // Check if callee is a module function with `using (...)` -> auto-thread `env`!
        let needs_env = ctx
            .module
            .find_fn(path_text)
            .map(|target_fn| !target_fn.using_params.is_empty())
            .unwrap_or(false);

        let callee_name = ctx.cst.child_of_kind(callee_node, SyntaxKind::PATH)
            .and_then(|path| last_path_segment(ctx.cst, path))
            .and_then(|seg| ctx.cst.child_of_kind(seg, SyntaxKind::NAME_REF))
            .ok_or(JsEmitError::UnsupportedSyntax {
                kind: SyntaxKind::PATH_EXPR,
                byte_offset: ctx.cst.start_byte(callee_node),
            })?;
        TextSink::write(out, alloc, |sink| write_js_ident(sink, ctx.cst.trimmed_text(callee_name)))?;
        out.try_push_str("(")?;
        let mut first = true;
        for a in lowered_args.as_slice() {
            if !first {
                out.try_push_str(", ")?;
            }
            first = false;
            out.try_push_str(a.as_str())?;
        }
        if needs_env && ctx.has_env {
            if !first {
                out.try_push_str(", ")?;
            }
            out.try_push_str("env")?;
        }
        out.try_push_str(")")?;
        return Ok(());
    }

    // General callable expression (e.g., closure call `f(x)`).
    emit_expr(ctx, callee_node, out, prelude, indent, child_depth)?;
    out.try_push_str("(")?;
    for (i, a) in lowered_args.as_slice().iter().enumerate() {
        if i > 0 {
            out.try_push_str(", ")?;
        }
        out.try_push_str(a.as_str())?;
    }
    out.try_push_str(")")?;
    Ok(())
}

fn is_nullable_edge_async_call(ctx: &FnCtx<'_, '_>, expr: NodeId) -> bool {
    if ctx.cst.kind(expr) != SyntaxKind::METHOD_CALL_EXPR {
        return false;
    }
    let Some(recv) = first_expr_child(ctx.cst, expr) else {
        return false;
    };
    let Some(name_ref) = ctx.cst.child_of_kind(expr, SyntaxKind::NAME_REF) else {
        return false;
    };
    let method_raw = ctx.cst.trimmed_text(name_ref);
    let method = method_raw.strip_prefix("r#").unwrap_or(method_raw);
    if ctx.cst.kind(recv) == SyntaxKind::PATH_EXPR {
        let recv_name = ctx.cst.trimmed_text(recv);
        if let Some(kind) = ctx.using_binding_kind(recv_name) {
            return match kind {
                EdgeBindingKind::R2Bucket => matches!(method, "get" | "head"),
                EdgeBindingKind::EdgeCache => matches!(method, "match" | "get"),
                EdgeBindingKind::KvNamespace => method == "get",
                EdgeBindingKind::EdgeSecret
                | EdgeBindingKind::D1Database
                | EdgeBindingKind::DurableObjectNamespace
                | EdgeBindingKind::Fetcher
                | EdgeBindingKind::Queue
                | EdgeBindingKind::Custom => false,
            };
        }
    }
    false
}

fn emit_expr_raw_edge_call<'src>(
    ctx: &mut FnCtx<'_, 'src>,
    expr: NodeId,
    out: &mut String,
    prelude: &mut String,
    indent: usize,
    depth: u32,
) -> Result<(), JsEmitError> using alloc: Alloc<'_> {
    let child_depth = ctx.child_depth(depth)?;
    if ctx.cst.kind(expr) == SyntaxKind::METHOD_CALL_EXPR {
        return emit_method_call_expr(ctx, expr, out, prelude, indent, child_depth, true);
    }
    emit_expr(ctx, expr, out, prelude, indent, child_depth)
}

fn emit_method_call_expr<'src>(
    ctx: &mut FnCtx<'_, 'src>,
    expr: NodeId,
    out: &mut String,
    prelude: &mut String,
    indent: usize,
    depth: u32,
    inside_await: bool,
) -> Result<(), JsEmitError> using alloc: Alloc<'_> {
    let child_depth = ctx.child_depth(depth)?;
    let mut recv = None;
    let mut name_ref = None;
    let mut arg_list = None;
    for c in ctx.cst.children(expr) {
        let k = ctx.cst.kind(c);
        if recv.is_none() && is_expr_node(k) {
            recv = Some(c);
        } else if k == SyntaxKind::NAME_REF && name_ref.is_none() {
            name_ref = Some(c);
        } else if k == SyntaxKind::ARG_LIST {
            arg_list = Some(c);
        }
    }
    let (Some(recv_node), Some(method_node)) = (recv, name_ref) else {
        return Ok(());
    };
    let method_raw = ctx.cst.trimmed_text(method_node);
    let method = method_raw.strip_prefix("r#").unwrap_or(method_raw);

    let mut recv_buf = scoped(String::new());
    emit_expr(ctx, recv_node, &mut recv_buf, prelude, indent, child_depth)?;

    let mut lowered_args = argument_buffers();
    if let Some(al) = arg_list {
        for c in ctx.cst.children(al) {
            if is_expr_node(ctx.cst.kind(c)) {
                let mut abuf = scoped(String::new());
                emit_expr(ctx, c, &mut abuf, prelude, indent, child_depth)?;
                push_owned(&mut lowered_args, LinearGuard::dismiss(abuf))?;
            }
        }
    }

    let recv_is_request = ctx.cst.kind(recv_node) == SyntaxKind::PATH_EXPR
        && ctx.is_request_param(ctx.cst.trimmed_text(recv_node));
    let recv_is_edge_cache = ctx.cst.kind(recv_node) == SyntaxKind::PATH_EXPR
        && ctx.using_binding_kind(ctx.cst.trimmed_text(recv_node))
            == Some(EdgeBindingKind::EdgeCache);

    // `EdgeCache::get(req)` -> Web Standards `Cache.prototype.match(req)`
    if recv_is_edge_cache && method == "get" {
        out.try_push_str(recv_buf.as_str())?;
        out.try_push_str(".match(")?;
        for (i, a) in lowered_args.as_slice().iter().enumerate() {
            if i > 0 {
                out.try_push_str(", ")?;
            }
            out.try_push_str(a.as_str())?;
        }
        out.try_push_str(")")?;
        return Ok(());
    }

    // Standard Rust / Blaze / Web Standards idiomatic method lowerings.
    match method {
        "len" if lowered_args.is_empty() => {
            out.try_push_str(recv_buf.as_str())?;
            out.try_push_str(".length")?;
            return Ok(());
        }
        "is_empty" if lowered_args.is_empty() => {
            out.try_push_str("(")?;
            out.try_push_str(recv_buf.as_str())?;
            out.try_push_str(".length === 0)")?;
            return Ok(());
        }
        "starts_with" => {
            out.try_push_str(recv_buf.as_str())?;
            out.try_push_str(".startsWith(")?;
            out.try_push_str(arg_or(&lowered_args, 0, "\"\""))?;
            out.try_push_str(")")?;
            return Ok(());
        }
        "ends_with" => {
            out.try_push_str(recv_buf.as_str())?;
            out.try_push_str(".endsWith(")?;
            out.try_push_str(arg_or(&lowered_args, 0, "\"\""))?;
            out.try_push_str(")")?;
            return Ok(());
        }
        "contains" => {
            out.try_push_str(recv_buf.as_str())?;
            out.try_push_str(".includes(")?;
            out.try_push_str(arg_or(&lowered_args, 0, "\"\""))?;
            out.try_push_str(")")?;
            return Ok(());
        }
        "strip_prefix" => {
            ctx.helpers.strip_prefix = true;
            out.try_push_str("__stripPrefix(")?;
            out.try_push_str(recv_buf.as_str())?;
            out.try_push_str(", ")?;
            out.try_push_str(arg_or(&lowered_args, 0, "\"\""))?;
            out.try_push_str(")")?;
            return Ok(());
        }
        "strip_suffix" => {
            ctx.helpers.strip_suffix = true;
            out.try_push_str("__stripSuffix(")?;
            out.try_push_str(recv_buf.as_str())?;
            out.try_push_str(", ")?;
            out.try_push_str(arg_or(&lowered_args, 0, "\"\""))?;
            out.try_push_str(")")?;
            return Ok(());
        }
        "to_lowercase" if lowered_args.is_empty() => {
            out.try_push_str(recv_buf.as_str())?;
            out.try_push_str(".toLowerCase()")?;
            return Ok(());
        }
        "to_uppercase" if lowered_args.is_empty() => {
            out.try_push_str(recv_buf.as_str())?;
            out.try_push_str(".toUpperCase()")?;
            return Ok(());
        }
        "as_str" if lowered_args.is_empty() => {
            out.try_push_str(recv_buf.as_str())?;
            return Ok(());
        }
        "as_bytes" if lowered_args.is_empty() => {
            out.try_push_str("new TextEncoder().encode(")?;
            out.try_push_str(recv_buf.as_str())?;
            out.try_push_str(")")?;
            return Ok(());
        }
        "to_string" | "to_owned" if lowered_args.is_empty() => {
            out.try_push_str("String(")?;
            out.try_push_str(recv_buf.as_str())?;
            out.try_push_str(")")?;
            return Ok(());
        }
        "unwrap_or" => {
            ctx.helpers.unwrap_or = true;
            out.try_push_str("__unwrapOr(")?;
            out.try_push_str(recv_buf.as_str())?;
            out.try_push_str(", ")?;
            out.try_push_str(arg_or(&lowered_args, 0, "undefined"))?;
            out.try_push_str(")")?;
            return Ok(());
        }
        "is_some" if lowered_args.is_empty() => {
            out.try_push_str("(")?;
            out.try_push_str(recv_buf.as_str())?;
            out.try_push_str(".tag === \"Some\")")?;
            return Ok(());
        }
        "is_none" if lowered_args.is_empty() => {
            out.try_push_str("(")?;
            out.try_push_str(recv_buf.as_str())?;
            out.try_push_str(".tag === \"None\")")?;
            return Ok(());
        }
        "is_ok" if lowered_args.is_empty() => {
            out.try_push_str("(")?;
            out.try_push_str(recv_buf.as_str())?;
            out.try_push_str(".tag === \"Ok\")")?;
            return Ok(());
        }
        "is_err" if lowered_args.is_empty() => {
            out.try_push_str("(")?;
            out.try_push_str(recv_buf.as_str())?;
            out.try_push_str(".tag === \"Err\")")?;
            return Ok(());
        }
        // Cloudflare Edge Web Standards getters & Response helpers.
        "with_header" if lowered_args.len() == 2 => {
            ctx.helpers.with_header = true;
            out.try_push_str("__withHeader(")?;
            out.try_push_str(recv_buf.as_str())?;
            out.try_push_str(", ")?;
            out.try_push_str(lowered_args.as_slice().get(0)
                .ok_or(JsEmitError::ParseError { byte_offset: ctx.cst.start_byte(expr) })?.as_str())?;
            out.try_push_str(", ")?;
            out.try_push_str(lowered_args.as_slice().get(1)
                .ok_or(JsEmitError::ParseError { byte_offset: ctx.cst.start_byte(expr) })?.as_str())?;
            out.try_push_str(")")?;
            return Ok(());
        }
        "header" if lowered_args.len() == 1 => {
            ctx.helpers.opt = true;
            out.try_push_str("__opt(")?;
            out.try_push_str(recv_buf.as_str())?;
            out.try_push_str(".headers.get(")?;
            out.try_push_str(lowered_args.as_slice().get(0)
                .ok_or(JsEmitError::ParseError { byte_offset: ctx.cst.start_byte(expr) })?.as_str())?;
            out.try_push_str("))")?;
            return Ok(());
        }
        "headers" | "method" | "url" | "status" | "body" | "size" | "etag" | "origin" | "host"
        | "search"
            if lowered_args.is_empty() =>
        {
            out.try_push_str(recv_buf.as_str())?;
            out.try_push_str(".")?;
            out.try_push_str(method)?;
            return Ok(());
        }
        "http_etag" if lowered_args.is_empty() => {
            out.try_push_str(recv_buf.as_str())?;
            out.try_push_str(".httpEtag")?;
            return Ok(());
        }
        "path" | "pathname" if lowered_args.is_empty() => {
            if recv_is_request {
                out.try_push_str("new URL(")?;
                out.try_push_str(recv_buf.as_str())?;
                out.try_push_str(".url).pathname")?;
            } else {
                out.try_push_str(recv_buf.as_str())?;
                out.try_push_str(".pathname")?;
            }
            return Ok(());
        }
        "search_param" if lowered_args.len() == 1 => {
            ctx.helpers.opt = true;
            out.try_push_str("__opt(")?;
            out.try_push_str(recv_buf.as_str())?;
            out.try_push_str(".searchParams.get(")?;
            out.try_push_str(lowered_args.as_slice().get(0)
                .ok_or(JsEmitError::ParseError { byte_offset: ctx.cst.start_byte(expr) })?.as_str())?;
            out.try_push_str("))")?;
            return Ok(());
        }
        "array_buffer" if lowered_args.is_empty() => {
            out.try_push_str(recv_buf.as_str())?;
            out.try_push_str(".arrayBuffer()")?;
            return Ok(());
        }
        "get" if !inside_await && recv_buf.as_str().ends_with(".headers") => {
            ctx.helpers.opt = true;
            out.try_push_str("__opt(")?;
            out.try_push_str(recv_buf.as_str())?;
            out.try_push_str(".get(")?;
            out.try_push_str(arg_or(&lowered_args, 0, "\"\""))?;
            out.try_push_str("))")?;
            return Ok(());
        }
        _ => {}
    }

    // Default method call: `recv.method(arg0, arg1, ...)`
    out.try_push_str(recv_buf.as_str())?;
    out.try_push_str(".")?;
    // Note: JS allows keywords as property names (e.g. `cache.match(req)`, `r2.delete(key)`),
    // so emit raw method identifier without `$` prefix!
    out.try_push_str(method.strip_prefix("r#").unwrap_or(method))?;
    out.try_push_str("(")?;
    for (i, a) in lowered_args.as_slice().iter().enumerate() {
        if i > 0 {
            out.try_push_str(", ")?;
        }
        out.try_push_str(a.as_str())?;
    }
    out.try_push_str(")")?;
    Ok(())
}

fn emit_bin_expr<'src>(
    ctx: &mut FnCtx<'_, 'src>,
    expr: NodeId,
    out: &mut String,
    prelude: &mut String,
    indent: usize,
    depth: u32,
) -> Result<(), JsEmitError> using alloc: Alloc<'_> {
    let child_depth = ctx.child_depth(depth)?;
    let inner_indent = ctx.indent_by(indent, 1)?;
    let mut lhs = None;
    let mut op = None;
    let mut rhs = None;
    for c in ctx.cst.children(expr) {
        let k = ctx.cst.kind(c);
        if is_expr_node(k) {
            if lhs.is_none() {
                lhs = Some(c);
            } else if rhs.is_none() {
                rhs = Some(c);
            }
        } else if op.is_none() {
            op = js_bin_op(k);
        }
    }
    let (Some(l), Some(op_text), Some(r)) = (lhs, op, rhs) else {
        return Err(JsEmitError::UnsupportedSyntax {
            kind: SyntaxKind::BIN_EXPR,
            byte_offset: ctx.cst.start_byte(expr),
        });
    };
    if matches!(op_text, "&&" | "||") {
        let mut left = scoped(String::new());
        let mut right = scoped(String::new());
        let mut conditional = scoped(String::new());
        emit_expr(ctx, l, &mut left, prelude, indent, child_depth)?;
        emit_expr(ctx, r, &mut right, &mut conditional, inner_indent, child_depth)?;
        if conditional.is_empty() {
            out.try_push_str(left.as_str())?;
            out.try_push_str(" ")?;
            out.try_push_str(op_text)?;
            out.try_push_str(" ")?;
            out.try_push_str(right.as_str())?;
        } else {
            let tmp = scoped(ctx.next_temp("$condition_")?);
            push_indent(prelude, indent)?;
            prelude.try_push_str("let ")?;
            prelude.try_push_str(tmp.as_str())?;
            prelude.try_push_str(" = ")?;
            prelude.try_push_str(left.as_str())?;
            prelude.try_push_str(";\n")?;
            push_indent(prelude, indent)?;
            prelude.try_push_str(if op_text == "&&" { "if (" } else { "if (!" })?;
            prelude.try_push_str(tmp.as_str())?;
            prelude.try_push_str(") {\n")?;
            prelude.try_push_str(conditional.as_str())?;
            push_indent(prelude, inner_indent)?;
            prelude.try_push_str(tmp.as_str())?;
            prelude.try_push_str(" = ")?;
            prelude.try_push_str(right.as_str())?;
            prelude.try_push_str(";\n")?;
            push_indent(prelude, indent)?;
            prelude.try_push_str("}\n")?;
            out.try_push_str(tmp.as_str())?;
        }
        return Ok(());
    }
    emit_expr(ctx, l, out, prelude, indent, child_depth)?;
    out.try_push_str(" ")?;
    out.try_push_str(op_text)?;
    out.try_push_str(" ")?;
    emit_expr(ctx, r, out, prelude, indent, child_depth)?;
    Ok(())
}

fn emit_closure_expr<'src>(
    ctx: &mut FnCtx<'_, 'src>,
    expr: NodeId,
    out: &mut String,
    indent: usize,
    depth: u32,
) -> Result<(), JsEmitError> using alloc: Alloc<'_> {
    let child_depth = ctx.child_depth(depth)?;
    let inner_indent = ctx.indent_by(indent, 1)?;
    let is_async = ctx.cst.has_child_kind(expr, SyntaxKind::ASYNC_KW)
        || crate::analysis::subtree_contains_suspension(ctx.cst, expr)?;
    if is_async {
        out.try_push_str("async ")?;
    }
    out.try_push_str("(")?;
    if let Some(plist) = ctx.cst.child_of_kind(expr, SyntaxKind::PARAM_LIST) {
        let mut first = true;
        for p in ctx.cst.children(plist) {
            if ctx.cst.kind(p) != SyntaxKind::PARAM {
                continue;
            }
            if !first {
                out.try_push_str(", ")?;
            }
            first = false;
            if let Some(pat) = first_pat_child(ctx.cst, p) {
                emit_binding_pattern(ctx.cst, pat, out)?;
            } else {
                out.try_push_str("_")?;
            }
        }
    }
    out.try_push_str(") => ")?;

    let body = last_expr_child(ctx.cst, expr);
    if let Some(b) = body {
        if ctx.cst.kind(b) == SyntaxKind::BLOCK_EXPR {
            out.try_push_str("{\n")?;
            emit_block_contents(ctx, b, out, inner_indent, Target::Return, child_depth)?;
            push_indent(out, indent)?;
            out.try_push_str("}")?;
        } else {
            let mut inner_pre = scoped(String::new());
            let mut inner_buf = scoped(String::new());
            emit_expr(ctx, b, &mut inner_buf, &mut inner_pre, inner_indent, child_depth)?;
            if inner_pre.is_empty() {
                out.try_push_str(inner_buf.as_str())?;
            } else {
                out.try_push_str("{\n")?;
                out.try_push_str(inner_pre.as_str())?;
                push_indent(out, inner_indent)?;
                out.try_push_str("return ")?;
                out.try_push_str(inner_buf.as_str())?;
                out.try_push_str(";\n")?;
                push_indent(out, indent)?;
                out.try_push_str("}")?;
            }
        }
    } else {
        out.try_push_str("undefined")?;
    }
    Ok(())
}

fn emit_macro_expr<'src>(
    ctx: &mut FnCtx<'_, 'src>,
    expr: NodeId,
    out: &mut String,
    prelude: &mut String,
    indent: usize,
    depth: u32,
) -> Result<(), JsEmitError> using alloc: Alloc<'_> {
    let child_depth = ctx.child_depth(depth)?;
    let Some(call) = ctx.cst.child_of_kind(expr, SyntaxKind::MACRO_CALL) else {
        return Err(JsEmitError::UnsupportedSyntax {
            kind: SyntaxKind::MACRO_EXPR,
            byte_offset: ctx.cst.start_byte(expr),
        });
    };
    let Some(path) = ctx.cst.child_of_kind(call, SyntaxKind::PATH) else {
        return Err(JsEmitError::UnsupportedSyntax {
            kind: SyntaxKind::MACRO_CALL,
            byte_offset: ctx.cst.start_byte(call),
        });
    };
    let segment = last_path_segment(ctx.cst, path)
        .ok_or(JsEmitError::ParseError { byte_offset: ctx.cst.start_byte(path) })?;
    let name = seg_ident_name(ctx.cst, segment);
    let last_name = name.strip_prefix("r#").unwrap_or(name);
    let tt = ctx.cst.child_of_kind(call, SyntaxKind::TOKEN_TREE)
        .ok_or(JsEmitError::ParseError { byte_offset: ctx.cst.start_byte(call) })?;

    match last_name {
        "format" => emit_format_template_literal(ctx, tt, out, prelude, indent, child_depth),
        "vec" => {
            out.try_push_str("[")?;
            emit_comma_separated_raw_exprs(ctx, tt, out, prelude, indent, child_depth)?;
            out.try_push_str("]")?;
            Ok(())
        }
        "panic" | "todo" | "unimplemented" => {
            let msg = strip_outer_delims(ctx.cst.trimmed_text(tt)).trim();
            out.try_push_str("(() => { throw new Error(")?;
            if msg.is_empty() {
                out.try_push_str("\"panic\"")?;
            } else {
                emit_format_template_literal(ctx, tt, out, prelude, indent, child_depth)?;
            }
            out.try_push_str("); })()")?;
            Ok(())
        }
        _ => Err(JsEmitError::UnsupportedSyntax {
            kind: SyntaxKind::MACRO_CALL,
            byte_offset: ctx.cst.start_byte(call),
        }),
    }
}

/// Lowers `format!("cas/{}/meta/{name}", hash)` into a clean ES2024 template literal
/// `` `cas/${hash}/meta/${name}` ``!
fn emit_format_template_literal<'src>(
    ctx: &mut FnCtx<'_, 'src>,
    tt_node: NodeId,
    out: &mut String,
    prelude: &mut String,
    indent: usize,
    depth: u32,
) -> Result<(), JsEmitError> using alloc: Alloc<'_> {
    let child_depth = ctx.child_depth(depth)?;
    let raw = strip_outer_delims(ctx.cst.trimmed_text(tt_node)).trim();
    let mut parts = scoped(Vec::new());
    split_top_level_commas(raw, &mut parts, ctx.cst.start_byte(tt_node))?;
    let byte_offset = ctx.cst.start_byte(tt_node);
    let (format, arguments) = parts.as_slice().split_first()
        .ok_or(JsEmitError::ParseError { byte_offset })?;
    let fmt_str_raw = format.trim();
    if !matches!(
        LexedStr::single_token(Edition::Edition2024, fmt_str_raw),
        Some((SyntaxKind::STRING, None))
    ) {
        return Err(JsEmitError::UnsupportedSyntax { kind: SyntaxKind::TOKEN_TREE, byte_offset });
    }
    let decoded = scoped(decode_string(fmt_str_raw, byte_offset)?);
    let fmt_inner = decoded.as_str();

    // Lower positional arguments as JS expressions by parsing each arg slice with Blaze's parser!
    let mut lowered_args = argument_buffers();
    for argument in arguments {
        let arg_src = argument.trim();
        if !arg_src.is_empty() {
            let lowered = lower_inline_expr_fragment(ctx, arg_src, prelude, indent, child_depth)?;
            push_owned(&mut lowered_args, lowered)?;
        }
    }

    out.try_push_str("`")?;
    let mut rest = fmt_inner;
    let mut positional = lowered_args.as_slice().iter();
    while let Some(ch) = rest.chars().next() {
        rest = rest.strip_prefix(ch).ok_or(JsEmitError::ParseError { byte_offset })?;
        if ch == '{' {
            if let Some(tail) = rest.strip_prefix('{') {
                out.try_push_str("{")?;
                rest = tail;
                continue;
            }
            if let Some((spec, tail)) = rest.split_once('}') {
                let name_part = match spec.split_once(':') {
                    Some((name, "")) => name.trim(),
                    Some(_) => return Err(JsEmitError::UnsupportedSyntax {
                        kind: SyntaxKind::TOKEN_TREE,
                        byte_offset,
                    }),
                    None => spec.trim(),
                };
                out.try_push_str("${")?;
                if name_part.is_empty() {
                    if let Some(arg) = positional.next() {
                        out.try_push_str(arg.as_str())?;
                    } else {
                        return Err(JsEmitError::ParseError { byte_offset });
                    }
                } else if matches!(
                    LexedStr::single_token(Edition::Edition2024, name_part),
                    Some((SyntaxKind::IDENT, None))
                ) {
                    TextSink::write(out, alloc, |sink| write_js_ident(sink, name_part))?;
                } else {
                    return Err(JsEmitError::UnsupportedSyntax {
                        kind: SyntaxKind::TOKEN_TREE,
                        byte_offset,
                    });
                }
                out.try_push_str("}")?;
                rest = tail;
                continue;
            }
            return Err(JsEmitError::ParseError { byte_offset });
        } else if ch == '}' {
            rest = rest.strip_prefix('}').ok_or(JsEmitError::ParseError { byte_offset })?;
            out.try_push_str("}")?;
        } else if ch == '`' {
            out.try_push_str("\\`")?;
        } else if ch == '$' {
            out.try_push_str("\\$")?;
        } else {
            TextSink::write(out, alloc, |sink| write_js_char(sink, ch))?;
        }
    }
    if positional.next().is_some() {
        return Err(JsEmitError::ParseError { byte_offset });
    }
    out.try_push_str("`")?;
    Ok(())
}

fn emit_comma_separated_raw_exprs<'src>(
    ctx: &mut FnCtx<'_, 'src>,
    tt: NodeId,
    out: &mut String,
    prelude: &mut String,
    indent: usize,
    depth: u32,
) -> Result<(), JsEmitError> using alloc: Alloc<'_> {
    let child_depth = ctx.child_depth(depth)?;
    let mut parts = scoped(Vec::new());
    let raw = strip_outer_delims(ctx.cst.trimmed_text(tt));
    split_top_level_commas(raw, &mut parts, ctx.cst.start_byte(tt))?;
    let mut first = true;
    for part in parts.as_slice() {
        let trimmed = part.trim();
        if trimmed.is_empty() {
            continue;
        }
        if !first {
            out.try_push_str(", ")?;
        }
        first = false;
        let lowered = scoped(lower_inline_expr_fragment(ctx, trimmed, prelude, indent, child_depth)?);
        out.try_push_str(lowered.as_str())?;
    }
    Ok(())
}

/// Parses a small expression fragment (from `format!` / `vec!` token trees) using Blaze's own
/// parser inside a synthetic `fn __f() { <frag> }` wrapper, verifying safety before lowering!
fn lower_inline_expr_fragment<'src>(
    ctx: &mut FnCtx<'_, 'src>,
    frag: &str,
    prelude: &mut String,
    indent: usize,
    depth: u32,
) -> Result<String, JsEmitError> using alloc: Alloc<'_> {
    let child_depth = ctx.child_depth(depth)?;
    let mut wrapped = scoped(String::new());
    wrapped.try_push_str("fn __frag() { ")?;
    wrapped.try_push_str(frag)?;
    wrapped.try_push_str(" }")?;

    let sub_cst = scoped(Cst::parse(wrapped.as_str(), ctx.limits)?);
    let safe = crate::safety::verify_safe_for_js(&sub_cst)?;
    let sub_mod = scoped(ModuleInfo::analyze(&safe, ctx.limits)?);
    let mut result = scoped(String::new());
    if let Some(f) = sub_mod.functions.first() {
        if let Some(body) = f.body {
            if let Some(tail) = block_single_tail_expr(&sub_cst, body) {
                let mut sub_ctx = FnCtx {
                    cst: &sub_cst,
                    module: &sub_mod,
                    limits: ctx.limits,
                    helpers: ctx.helpers,
                    has_env: ctx.has_env,
                    ret_wrapper: ctx.ret_wrapper,
                    current_fn: None,
                    temp_counter: ctx.temp_counter,
                };
                emit_expr(&mut sub_ctx, tail, &mut result, prelude, indent, child_depth)?;
                sub_cst.check_reads()?;
                ctx.temp_counter = sub_ctx.temp_counter;
                return Ok(LinearGuard::dismiss(result));
            }
        }
    }
    Err(JsEmitError::UnsupportedSyntax {
        kind: SyntaxKind::TOKEN_TREE,
        byte_offset: 0,
    })
}

fn split_top_level_commas<'a>(
    raw: &'a str,
    out: &mut Vec<&'a str>,
    byte_offset: u32,
) -> Result<(), JsEmitError> using alloc: Alloc<'_> {
    // A comma inside a comment, character or raw string is part of one lexer token.
    let lexed = LexedStr::new(Edition::Edition2024, raw);
    let mut depth = 0usize;
    let mut start = None;
    let mut end = 0usize;
    for i in 0..lexed.len() {
        let kind = lexed.kind(i);
        if kind.is_trivia() {
            continue;
        }
        if kind == SyntaxKind::COMMA && depth == 0 {
            let first = start.take().ok_or(JsEmitError::ParseError { byte_offset })?;
            out.try_push(raw.get(first..end).ok_or(JsEmitError::ParseError { byte_offset })?).map_err(|r| r.why)?;
            continue;
        }
        let range = lexed.text_range(i);
        if start.is_none() {
            start = Some(range.start);
        }
        end = range.end;
        if matches!(kind, SyntaxKind::L_PAREN | SyntaxKind::L_BRACK | SyntaxKind::L_CURLY) {
            depth = depth.checked_add(1).ok_or(JsEmitError::ParseError { byte_offset })?;
        } else if matches!(kind, SyntaxKind::R_PAREN | SyntaxKind::R_BRACK | SyntaxKind::R_CURLY) {
            depth = depth.saturating_sub(1);
        }
    }
    if let Some(first) = start {
        out.try_push(raw.get(first..end).ok_or(JsEmitError::ParseError { byte_offset })?).map_err(|r| r.why)?;
    }
    Ok(())
}

fn strip_outer_delims(s: &str) -> &str {
    for (open, close) in [('(', ')'), ('[', ']'), ('{', '}')] {
        if let Some(inner) = s.strip_prefix(open).and_then(|rest| rest.strip_suffix(close)) {
            return inner;
        }
    }
    s
}

fn unquote_rust_string(s: &str) -> Option<&str> {
    if let Some(rest) = s.strip_prefix('"') {
        return rest.strip_suffix('"');
    }
    // Raw string `r"..."` or `r#"..."#`.
    let (hashes, rest) = s.strip_prefix('r')?.split_once('"')?;
    if !hashes.bytes().all(|b| b == b'#') {
        return None;
    }
    rest.strip_suffix(hashes)?.strip_suffix('"')
}

fn decode_string(raw: &str, byte_offset: u32) -> Result<String, JsEmitError> using alloc: Alloc<'_> {
    let inner = unquote_rust_string(raw).ok_or(JsEmitError::ParseError { byte_offset })?;
    if raw.starts_with('r') {
        return Ok(String::try_from_str(inner)?);
    }
    let mut decoded = scoped(String::try_with_capacity(inner.len().min(4096))?);
    let mut status = Ok(());
    let mut invalid = false;
    parser::unescape::unescape_str(inner, |_, value| match value {
        Ok(ch) => {
            if status.is_ok() {
                status = decoded.try_push(ch);
            }
        }
        Err(err) => invalid |= err.is_fatal(),
    });
    status?;
    if invalid {
        return Err(JsEmitError::ParseError { byte_offset });
    }
    Ok(LinearGuard::dismiss(decoded))
}

fn emit_literal_pat(cst: &Cst<'_>, pat: NodeId, out: &mut String) -> Result<(), JsEmitError>
using alloc: Alloc<'_> {
    let lit = cst.child_of_kind(pat, SyntaxKind::LITERAL).ok_or(JsEmitError::ParseError {
        byte_offset: cst.start_byte(pat),
    })?;
    if cst.has_child_kind(pat, SyntaxKind::MINUS) {
        out.try_push_str("-")?;
    }
    emit_literal(cst, lit, out)
}

fn emit_literal(cst: &Cst<'_>, lit: NodeId, out: &mut String) -> Result<(), JsEmitError>
using alloc: Alloc<'_> {
    let byte_offset = cst.start_byte(lit);
    let token = cst.children(lit).next().ok_or(JsEmitError::ParseError { byte_offset })?;
    let raw = cst.text(token);
    let kind = cst.kind(token);
    if kind == SyntaxKind::STRING {
        let decoded = scoped(decode_string(raw, byte_offset)?);
        TextSink::write(out, alloc, |sink| write_js_string_escaped(sink, decoded.as_str()))?;
    } else if kind == SyntaxKind::CHAR {
        let inner = raw.strip_prefix('\'').and_then(|s| s.strip_suffix('\''))
            .ok_or(JsEmitError::ParseError { byte_offset })?;
        let ch = parser::unescape::unescape_char(inner)
            .map_err(|cause| JsEmitError::InvalidChar { byte_offset, cause })?;
        TextSink::write(out, alloc, |sink| write_js_string_escaped(sink, ch.encode_utf8(&mut [0; 4])))?;
    } else if raw == "true" || raw == "false" {
        out.try_push_str(raw)?;
    } else if matches!(kind, SyntaxKind::INT_NUMBER | SyntaxKind::FLOAT_NUMBER) {
        emit_number(raw, kind, byte_offset, out)?;
    } else {
        return Err(JsEmitError::UnsupportedSyntax { kind, byte_offset });
    }
    Ok(())
}

fn emit_number(
    raw: &str,
    kind: SyntaxKind,
    byte_offset: u32,
    out: &mut String,
) -> Result<(), JsEmitError> using alloc: Alloc<'_> {
    const SUFFIXES: [&str; 14] = [
        "usize", "isize", "u128", "i128", "u64", "i64", "u32", "i32", "u16", "i16", "u8", "i8",
        "f64", "f32",
    ];
    let mut number = raw;
    let mut bigint = false;
    let mut float = kind == SyntaxKind::FLOAT_NUMBER;
    let unsupported = JsEmitError::UnsupportedSyntax { kind, byte_offset };
    let is_hex = raw.starts_with("0x") || raw.starts_with("0X");
    for suf in SUFFIXES {
        if is_hex && matches!(suf, "f32" | "f64") {
            continue;
        }
        if let Some(base) = raw.strip_suffix(suf) {
            number = base;
            bigint = matches!(suf, "u128" | "i128");
            let float_suffix = matches!(suf, "f32" | "f64");
            if float && !float_suffix {
                return Err(unsupported);
            }
            float |= float_suffix;
            break;
        }
    }
    // Rust permits repeated and trailing separators and leading decimal zeros.
    // ES modules reject these spellings, even when the value is unambiguous.
    let (digits, radix) = if is_hex {
        out.try_push_str("0x")?;
        (number.get(2..).ok_or(unsupported)?, 16)
    } else if let Some(octal) = number.strip_prefix("0o") {
        out.try_push_str("0o")?;
        (octal, 8)
    } else if let Some(binary) = number.strip_prefix("0b") {
        out.try_push_str("0b")?;
        (binary, 2)
    } else {
        (number.trim_start_matches(|c| c == '0' || c == '_'), 10)
    };
    let start = out.len();
    if radix == 10 && matches!(digits.chars().next(), None | Some('.' | 'e' | 'E')) {
        out.try_push('0')?;
    }
    for ch in digits.chars().filter(|&c| c != '_') {
        out.try_push(ch)?;
    }
    let normalized = out.as_str().get(start..).ok_or(unsupported)?;
    if float {
        // The lexer can include an arbitrary identifier suffix in a float token.
        if radix != 10 || !matches!(normalized.parse::<f64>(), Ok(n) if n.is_finite()) {
            return Err(unsupported);
        }
        return Ok(());
    }
    // A Number can carry at most 53 significant bits. Never silently round an
    // integer or change a Number binding into a BigInt behind the caller's back.
    let value = u128::from_str_radix(normalized, radix).map_err(|cause| {
        if matches!(cause.kind(), core::num::IntErrorKind::PosOverflow) {
            JsEmitError::IntegerOverflow { byte_offset, radix }
        } else {
            JsEmitError::ParseError { byte_offset }
        }
    })?;
    if !bigint && value.checked_shr(value.trailing_zeros()).is_some_and(|odd| odd >= 1u128 << 53) {
        return Err(unsupported);
    }
    if bigint {
        out.try_push('n')?;
    }
    Ok(())
}

fn emit_binding_pattern(cst: &Cst<'_>, pat: NodeId, out: &mut String) -> Result<(), JsEmitError> using alloc: Alloc<'_> {
    let kind = cst.kind(pat);
    if kind == SyntaxKind::IDENT_PAT {
        if let Some(name) = ident_pat_name(cst, pat) {
            TextSink::write(out, alloc, |sink| write_js_ident(sink, name))?;
        } else {
            out.try_push_str("_")?;
        }
    } else if kind == SyntaxKind::WILDCARD_PAT {
        out.try_push_str("_")?;
    } else if kind == SyntaxKind::TUPLE_PAT {
        out.try_push_str("[")?;
        let mut first = true;
        for c in cst.children(pat) {
            if is_pat_node(cst.kind(c)) {
                if !first {
                    out.try_push_str(", ")?;
                }
                first = false;
                emit_binding_pattern(cst, c, out)?;
            }
        }
        out.try_push_str("]")?;
    } else if kind == SyntaxKind::RECORD_PAT {
        out.try_push_str("{ ")?;
        let mut first = true;
        if let Some(flist) = cst.child_of_kind(pat, SyntaxKind::RECORD_PAT_FIELD_LIST) {
            for f in cst.children(flist) {
                if cst.kind(f) != SyntaxKind::RECORD_PAT_FIELD {
                    continue;
                }
                if !first {
                    out.try_push_str(", ")?;
                }
                first = false;
                if let Some(nr) = cst.child_of_kind(f, SyntaxKind::NAME_REF) {
                    TextSink::write(out, alloc, |sink| write_js_ident(sink, cst.trimmed_text(nr)))?;
                    if let Some(sub) = first_pat_child(cst, f) {
                        out.try_push_str(": ")?;
                        emit_binding_pattern(cst, sub, out)?;
                    }
                } else if let Some(sub) = first_pat_child(cst, f) {
                    emit_binding_pattern(cst, sub, out)?;
                }
            }
        }
        out.try_push_str(" }")?;
    } else {
        out.try_push_str("_")?;
    }
    Ok(())
}

fn ident_pat_name<'src>(cst: &Cst<'src>, pat: NodeId) -> Option<&'src str> {
    if let Some(n) = cst.child_of_kind(pat, SyntaxKind::NAME) {
        return Some(cst.trimmed_text(n));
    }
    None
}

fn pat_has_mut(cst: &Cst<'_>, pat: NodeId) -> bool {
    if cst.has_child_kind(pat, SyntaxKind::MUT_KW) {
        return true;
    }
    for c in cst.children(pat) {
        if is_pat_node(cst.kind(c)) && cst.has_child_kind(c, SyntaxKind::MUT_KW) {
            return true;
        }
    }
    false
}

fn arg_or<'a>(args: &'a [String], idx: usize, default: &'a str) -> &'a str {
    match args.get(idx) {
        Some(s) => s.as_str(),
        None => default,
    }
}

fn push_indent(out: &mut String, level: usize) -> Result<(), JsEmitError> using alloc: Alloc<'_> {
    for _ in 0..level {
        out.try_push_str("  ")?;
    }
    Ok(())
}

fn first_expr_child(cst: &Cst<'_>, parent: NodeId) -> Option<NodeId> {
    for c in cst.children(parent) {
        if is_expr_node(cst.kind(c)) {
            return Some(c);
        }
    }
    None
}

fn last_expr_child(cst: &Cst<'_>, parent: NodeId) -> Option<NodeId> {
    let mut found = None;
    for c in cst.children(parent) {
        if is_expr_node(cst.kind(c)) {
            found = Some(c);
        }
    }
    found
}

fn first_pat_child(cst: &Cst<'_>, parent: NodeId) -> Option<NodeId> {
    for c in cst.children(parent) {
        if is_pat_node(cst.kind(c)) {
            return Some(c);
        }
    }
    None
}

fn is_expr_node(kind: SyntaxKind) -> bool {
    matches!(
        kind,
        SyntaxKind::ARRAY_EXPR
            | SyntaxKind::AWAIT_EXPR
            | SyntaxKind::BIN_EXPR
            | SyntaxKind::BLOCK_EXPR
            | SyntaxKind::BREAK_EXPR
            | SyntaxKind::CALL_EXPR
            | SyntaxKind::CAST_EXPR
            | SyntaxKind::CLOSURE_EXPR
            | SyntaxKind::CONTINUE_EXPR
            | SyntaxKind::DO_EXPR
            | SyntaxKind::FIELD_EXPR
            | SyntaxKind::FOR_EXPR
            | SyntaxKind::IF_EXPR
            | SyntaxKind::INDEX_EXPR
            | SyntaxKind::LET_EXPR
            | SyntaxKind::LITERAL
            | SyntaxKind::LOOP_EXPR
            | SyntaxKind::MACRO_EXPR
            | SyntaxKind::MATCH_EXPR
            | SyntaxKind::METHOD_CALL_EXPR
            | SyntaxKind::PAREN_EXPR
            | SyntaxKind::PATH_EXPR
            | SyntaxKind::PREFIX_EXPR
            | SyntaxKind::RANGE_EXPR
            | SyntaxKind::RECORD_EXPR
            | SyntaxKind::REF_EXPR
            | SyntaxKind::RETURN_EXPR
            | SyntaxKind::TRY_EXPR
            | SyntaxKind::TUPLE_EXPR
            | SyntaxKind::UNDERSCORE_EXPR
            | SyntaxKind::WHILE_EXPR
    )
}

fn is_pat_node(kind: SyntaxKind) -> bool {
    matches!(
        kind,
        SyntaxKind::IDENT_PAT
            | SyntaxKind::LITERAL_PAT
            | SyntaxKind::OR_PAT
            | SyntaxKind::PAREN_PAT
            | SyntaxKind::PATH_PAT
            | SyntaxKind::RANGE_PAT
            | SyntaxKind::RECORD_PAT
            | SyntaxKind::REF_PAT
            | SyntaxKind::REST_PAT
            | SyntaxKind::SLICE_PAT
            | SyntaxKind::TUPLE_PAT
            | SyntaxKind::TUPLE_STRUCT_PAT
            | SyntaxKind::WILDCARD_PAT
    )
}

fn js_bin_op(kind: SyntaxKind) -> Option<&'static str> {
    if kind == SyntaxKind::EQ2 {
        Some("===")
    } else if kind == SyntaxKind::NEQ {
        Some("!==")
    } else if matches!(
        kind,
        SyntaxKind::EQ
            | SyntaxKind::L_ANGLE
            | SyntaxKind::LTEQ
            | SyntaxKind::R_ANGLE
            | SyntaxKind::GTEQ
            | SyntaxKind::AMP2
            | SyntaxKind::PIPE2
            | SyntaxKind::PLUS
            | SyntaxKind::MINUS
            | SyntaxKind::STAR
            | SyntaxKind::SLASH
            | SyntaxKind::PERCENT
            | SyntaxKind::AMP
            | SyntaxKind::PIPE
            | SyntaxKind::CARET
            | SyntaxKind::SHL
            | SyntaxKind::SHR
            | SyntaxKind::PLUSEQ
            | SyntaxKind::MINUSEQ
            | SyntaxKind::STAREQ
            | SyntaxKind::SLASHEQ
            | SyntaxKind::PERCENTEQ
            | SyntaxKind::AMPEQ
            | SyntaxKind::PIPEEQ
            | SyntaxKind::CARETEQ
            | SyntaxKind::SHLEQ
            | SyntaxKind::SHREQ
    ) {
        kind.fixed_text()
    } else {
        None
    }
}
