//! Blaze/Rust type lowering to idiomatic TypeScript types, Cloudflare Edge capability
//! classification, and deterministic ES2024 identifier escaping.
//!
//! Zero `core::fmt`, zero `as` casts, zero ambient state.

#![blaze::sans_io]

use blaze_text::{Put, Writes};
use parser::SyntaxKind;

use crate::cst::{Cst, NodeId};
use crate::{EdgeBindingKind, JsEmitError};

/// Bounded text sink implementing [`blaze_text::Put`] with hard byte-cap enforcement (Rule 18).
pub(crate) struct BoundedSink<'a, P: Put + ?Sized> {
    inner: &'a mut P,
    written: usize,
    limit: usize,
    overflowed: bool,
}

impl<'a, P: Put + ?Sized> BoundedSink<'a, P> {
    #[inline]
    pub(crate) fn new(inner: &'a mut P, limit: usize) -> BoundedSink<'a, P> {
        BoundedSink {
            inner,
            written: 0,
            limit,
            overflowed: false,
        }
    }

    #[inline]
    pub(crate) fn check(&self) -> Result<(), JsEmitError> {
        if self.overflowed {
            Err(JsEmitError::OutputLimitExceeded { limit: self.limit })
        } else {
            Ok(())
        }
    }

    #[inline]
    pub(crate) fn write_indent(&mut self, level: usize) {
        let mut i = 0usize;
        while i < level {
            self.put_str("  ");
            i += 1;
        }
    }
}

impl<P: Put + ?Sized> Put for BoundedSink<'_, P> {
    fn put_str(&mut self, text: &str) {
        if self.overflowed {
            return;
        }
        let next = self.written.saturating_add(text.len());
        if next > self.limit {
            self.overflowed = true;
            return;
        }
        self.inner.put_str(text);
        self.written = next;
    }

    fn put_byte(&mut self, byte: u8) {
        if self.overflowed {
            return;
        }
        let next = self.written.saturating_add(1);
        if next > self.limit {
            self.overflowed = true;
            return;
        }
        self.inner.put_byte(byte);
        self.written = next;
    }
}

/// Deterministic JS identifier escaping.
///
/// Strips Rust `r#` raw-identifier prefixes and prefixes JS reserved keywords with `$` so
/// emitted ES2024 code never collides with JS syntax.
pub(crate) fn write_js_ident<P: Put + ?Sized>(out: &mut P, raw: &str) {
    let ident = match raw.strip_prefix("r#") {
        Some(stripped) => stripped,
        None => raw,
    };
    if is_js_reserved(ident) {
        out.put_byte(b'$');
    }
    out.put_str(ident);
}

/// Writes a JS double-quoted string literal escaping control chars, `\` and `"`.
pub(crate) fn write_js_string_escaped<P: Put + ?Sized>(out: &mut P, text: &str) {
    out.put_byte(b'"');
    for ch in text.chars() {
        match ch {
            '\\' => out.put_str("\\\\"),
            '"' => out.put_str("\\\""),
            '\n' => out.put_str("\\n"),
            '\r' => out.put_str("\\r"),
            '\t' => out.put_str("\\t"),
            '\0' => out.put_str("\\0"),
            c if c.is_control() => {
                out.put_str("\\u{");
                let code: u32 = c.into();
                let _ = out.hex(code);
                out.put_byte(b'}');
            }
            c => {
                let mut buf = [0u8; 4];
                let s = c.encode_utf8(&mut buf);
                out.put_str(s);
            }
        }
    }
    out.put_byte(b'"');
}

/// Returns whether `ident` is an ECMAScript 2024 reserved keyword or strict-mode forbidden binding.
pub(crate) fn is_js_reserved(ident: &str) -> bool {
    matches!(
        ident,
        "arguments"
            | "await"
            | "break"
            | "case"
            | "catch"
            | "class"
            | "const"
            | "continue"
            | "debugger"
            | "default"
            | "delete"
            | "do"
            | "else"
            | "enum"
            | "eval"
            | "export"
            | "extends"
            | "false"
            | "finally"
            | "for"
            | "function"
            | "if"
            | "implements"
            | "import"
            | "in"
            | "instanceof"
            | "interface"
            | "let"
            | "new"
            | "null"
            | "package"
            | "private"
            | "protected"
            | "public"
            | "return"
            | "static"
            | "super"
            | "switch"
            | "this"
            | "throw"
            | "true"
            | "try"
            | "typeof"
            | "var"
            | "void"
            | "while"
            | "with"
            | "yield"
    )
}

/// Classifies a `using (...)` capability Rust type into its Cloudflare Workers binding kind.
pub(crate) fn classify_edge_binding(rust_type_trimmed: &str) -> EdgeBindingKind {
    let base = strip_ref_prefix(rust_type_trimmed);
    let last = base.rsplit("::").next().unwrap_or(base).trim();
    match last {
        "R2Bucket" => EdgeBindingKind::R2Bucket,
        "EdgeCache" | "Cache" => EdgeBindingKind::EdgeCache,
        "EdgeSecret" | "Secret" => EdgeBindingKind::EdgeSecret,
        "KvNamespace" | "KVNamespace" => EdgeBindingKind::KvNamespace,
        "D1Database" => EdgeBindingKind::D1Database,
        "DurableObjectNamespace" => EdgeBindingKind::DurableObjectNamespace,
        "Fetcher" => EdgeBindingKind::Fetcher,
        "Queue" => EdgeBindingKind::Queue,
        _ => EdgeBindingKind::Custom,
    }
}

/// Maps a Cloudflare Edge binding kind to its standard TypeScript Workers runtime type name.
pub(crate) const fn edge_binding_ts_type(kind: EdgeBindingKind) -> Option<&'static str> {
    match kind {
        EdgeBindingKind::R2Bucket => Some("R2Bucket"),
        EdgeBindingKind::EdgeCache => Some("Cache"),
        EdgeBindingKind::EdgeSecret => Some("string"),
        EdgeBindingKind::KvNamespace => Some("KVNamespace"),
        EdgeBindingKind::D1Database => Some("D1Database"),
        EdgeBindingKind::DurableObjectNamespace => Some("DurableObjectNamespace"),
        EdgeBindingKind::Fetcher => Some("Fetcher"),
        EdgeBindingKind::Queue => Some("Queue"),
        EdgeBindingKind::Custom => None,
    }
}

/// Tracks which generic wrapper type aliases (`Option`, `Result`) appear in `.d.ts` output.
#[derive(Clone, Copy, Default, Debug)]
pub(crate) struct TsTypeUsage {
    pub(crate) uses_option: bool,
    pub(crate) uses_result: bool,
}

/// Lowers a Blaze/Rust type CST node into an idiomatic TypeScript type expression.
pub(crate) fn emit_ts_type<P: Put + ?Sized>(
    cst: &Cst<'_>,
    node: NodeId,
    out: &mut P,
    usage: &mut TsTypeUsage,
    depth: u32,
    max_depth: u32,
) -> Result<(), JsEmitError> {
    if depth > max_depth {
        return Err(JsEmitError::DepthExceeded {
            depth,
            limit: max_depth,
        });
    }

    match cst.kind(node) {
        SyntaxKind::REF_TYPE => {
            // `&str` / `&'a str` -> `string`; `&[u8]` -> `Uint8Array`; `&T` -> `T`.
            let inner = last_type_child(cst, node);
            match inner {
                Some(inner_id) => emit_ts_type(cst, inner_id, out, usage, depth + 1, max_depth),
                None => {
                    out.put_str("unknown");
                    Ok(())
                }
            }
        }
        SyntaxKind::PAREN_TYPE => {
            if let Some(inner) = first_type_child(cst, node) {
                out.put_byte(b'(');
                emit_ts_type(cst, inner, out, usage, depth + 1, max_depth)?;
                out.put_byte(b')');
            } else {
                out.put_str("void");
            }
            Ok(())
        }
        SyntaxKind::NEVER_TYPE => {
            out.put_str("never");
            Ok(())
        }
        SyntaxKind::INFER_TYPE => {
            out.put_str("unknown");
            Ok(())
        }
        SyntaxKind::IN_REGION_TYPE => {
            if let Some(inner) = first_type_child(cst, node) {
                emit_ts_type(cst, inner, out, usage, depth + 1, max_depth)
            } else {
                out.put_str("unknown");
                Ok(())
            }
        }
        SyntaxKind::PATTERN_TYPE => {
            if let Some(inner) = first_type_child(cst, node) {
                emit_ts_type(cst, inner, out, usage, depth + 1, max_depth)
            } else {
                out.put_str("unknown");
                Ok(())
            }
        }
        SyntaxKind::SLICE_TYPE | SyntaxKind::ARRAY_TYPE => {
            if let Some(elem) = first_type_child(cst, node) {
                if cst.trimmed_text(elem) == "u8" {
                    out.put_str("Uint8Array");
                } else {
                    out.put_str("readonly ");
                    emit_ts_type(cst, elem, out, usage, depth + 1, max_depth)?;
                    out.put_str("[]");
                }
            } else {
                out.put_str("readonly unknown[]");
            }
            Ok(())
        }
        SyntaxKind::TUPLE_TYPE => {
            let mut count = 0usize;
            for child in cst.children(node) {
                if is_type_node(cst.kind(child)) {
                    count += 1;
                }
            }
            if count == 0 {
                out.put_str("void");
                return Ok(());
            }
            out.put_str("readonly [");
            let mut idx = 0usize;
            for child in cst.children(node) {
                if is_type_node(cst.kind(child)) {
                    if idx > 0 {
                        out.put_str(", ");
                    }
                    emit_ts_type(cst, child, out, usage, depth + 1, max_depth)?;
                    idx += 1;
                }
            }
            out.put_byte(b']');
            Ok(())
        }
        SyntaxKind::RECORD_TYPE => {
            // Structural record `{ ok: bool, count: u32 }` -> `{ readonly ok: boolean; readonly count: number }`
            out.put_str("{ ");
            let mut first = true;
            if let Some(list) = cst.child_of_kind(node, SyntaxKind::RECORD_FIELD_LIST) {
                for field in cst.children(list) {
                    if cst.kind(field) != SyntaxKind::RECORD_FIELD {
                        continue;
                    }
                    if let Some(name_node) = cst.child_of_kind(field, SyntaxKind::NAME) {
                        if !first {
                            out.put_str("; ");
                        }
                        first = false;
                        out.put_str("readonly ");
                        write_js_ident(out, cst.trimmed_text(name_node));
                        out.put_str(": ");
                        if let Some(ty_node) = first_type_child(cst, field) {
                            emit_ts_type(cst, ty_node, out, usage, depth + 1, max_depth)?;
                        } else {
                            out.put_str("unknown");
                        }
                    }
                }
            }
            out.put_str(" }");
            Ok(())
        }
        SyntaxKind::UNION_TYPE => {
            // Structural union `A | B | C` -> `A | B | C`
            let mut first = true;
            for child in cst.children(node) {
                if is_type_node(cst.kind(child)) {
                    if !first {
                        out.put_str(" | ");
                    }
                    first = false;
                    emit_ts_type(cst, child, out, usage, depth + 1, max_depth)?;
                }
            }
            Ok(())
        }
        SyntaxKind::PATH_TYPE => emit_path_ts_type(cst, node, out, usage, depth, max_depth),
        SyntaxKind::FN_PTR_TYPE => {
            out.put_str("(");
            if let Some(params) = cst.child_of_kind(node, SyntaxKind::PARAM_LIST) {
                let mut idx = 0usize;
                for param in cst.children(params) {
                    if cst.kind(param) != SyntaxKind::PARAM {
                        continue;
                    }
                    if idx > 0 {
                        out.put_str(", ");
                    }
                    out.put_str("arg");
                    let _ = out.int(idx);
                    out.put_str(": ");
                    if let Some(ty) = first_type_child(cst, param) {
                        emit_ts_type(cst, ty, out, usage, depth + 1, max_depth)?;
                    } else {
                        out.put_str("unknown");
                    }
                    idx += 1;
                }
            }
            out.put_str(") => ");
            if let Some(ret) = cst.child_of_kind(node, SyntaxKind::RET_TYPE) {
                if let Some(ty) = first_type_child(cst, ret) {
                    emit_ts_type(cst, ty, out, usage, depth + 1, max_depth)?;
                } else {
                    out.put_str("void");
                }
            } else {
                out.put_str("void");
            }
            Ok(())
        }
        _ => {
            out.put_str("unknown");
            Ok(())
        }
    }
}

fn emit_path_ts_type<P: Put + ?Sized>(
    cst: &Cst<'_>,
    node: NodeId,
    out: &mut P,
    usage: &mut TsTypeUsage,
    depth: u32,
    max_depth: u32,
) -> Result<(), JsEmitError> {
    let Some(path) = cst.child_of_kind(node, SyntaxKind::PATH) else {
        out.put_str("unknown");
        return Ok(());
    };
    let last_seg = last_path_segment(cst, path);
    let Some(seg) = last_seg else {
        out.put_str("unknown");
        return Ok(());
    };
    let name = seg_ident_name(cst, seg);
    let generic_args = cst.child_of_kind(seg, SyntaxKind::GENERIC_ARG_LIST);

    // Primitives & built-in std/edge types.
    match name {
        "bool" => {
            out.put_str("boolean");
            return Ok(());
        }
        "u8" | "u16" | "u32" | "u64" | "usize" | "i8" | "i16" | "i32" | "i64" | "isize"
        | "f32" | "f64" => {
            out.put_str("number");
            return Ok(());
        }
        "u128" | "i128" => {
            out.put_str("bigint");
            return Ok(());
        }
        "str" | "String" | "CompactString" | "AString" | "FrameString" | "char"
        | "EdgeSecret" | "Secret" => {
            out.put_str("string");
            return Ok(());
        }
        "Bytes" => {
            out.put_str("Uint8Array");
            return Ok(());
        }
        "EdgeCache" => {
            out.put_str("Cache");
            return Ok(());
        }
        "KvNamespace" => {
            out.put_str("KVNamespace");
            return Ok(());
        }
        "R2Bucket" | "R2Object" | "R2ObjectBody" | "Request" | "Response" | "Headers" | "URL"
        | "Cache" | "KVNamespace" | "D1Database" | "DurableObjectNamespace" | "Fetcher"
        | "Queue" | "ExecutionContext" => {
            out.put_str(name);
            return Ok(());
        }
        "Vec" | "CompactVec" | "AVec" | "FrameVec" => {
            if let Some(args) = generic_args {
                if let Some(first_ty) = first_generic_type_arg(cst, args) {
                    if cst.trimmed_text(first_ty) == "u8" {
                        out.put_str("Uint8Array");
                        return Ok(());
                    }
                    emit_ts_type(cst, first_ty, out, usage, depth + 1, max_depth)?;
                    out.put_str("[]");
                    return Ok(());
                }
            }
            out.put_str("unknown[]");
            return Ok(());
        }
        "Option" => {
            usage.uses_option = true;
            out.put_str("Option<");
            if let Some(args) = generic_args {
                if let Some(first_ty) = first_generic_type_arg(cst, args) {
                    emit_ts_type(cst, first_ty, out, usage, depth + 1, max_depth)?;
                } else {
                    out.put_str("unknown");
                }
            } else {
                out.put_str("unknown");
            }
            out.put_byte(b'>');
            return Ok(());
        }
        "Result" => {
            usage.uses_result = true;
            out.put_str("Result<");
            if let Some(args) = generic_args {
                let mut count = 0usize;
                for arg in cst.children(args) {
                    if cst.kind(arg) == SyntaxKind::TYPE_ARG {
                        if let Some(ty) = first_type_child(cst, arg) {
                            if count > 0 {
                                out.put_str(", ");
                            }
                            emit_ts_type(cst, ty, out, usage, depth + 1, max_depth)?;
                            count += 1;
                        }
                    }
                }
                if count == 0 {
                    out.put_str("unknown, unknown");
                } else if count == 1 {
                    out.put_str(", unknown");
                }
            } else {
                out.put_str("unknown, unknown");
            }
            out.put_byte(b'>');
            return Ok(());
        }
        _ => {}
    }

    // Named user type (struct, enum, type alias) with optional generic type arguments.
    write_js_ident(out, name);
    if let Some(args) = generic_args {
        let mut emitted_any = false;
        for arg in cst.children(args) {
            if cst.kind(arg) == SyntaxKind::TYPE_ARG {
                if let Some(ty) = first_type_child(cst, arg) {
                    if !emitted_any {
                        out.put_byte(b'<');
                        emitted_any = true;
                    } else {
                        out.put_str(", ");
                    }
                    emit_ts_type(cst, ty, out, usage, depth + 1, max_depth)?;
                }
            }
        }
        if emitted_any {
            out.put_byte(b'>');
        }
    }
    Ok(())
}

/// Returns the final `PATH_SEGMENT` of a possibly qualified `PATH`.
pub(crate) fn last_path_segment(cst: &Cst<'_>, path: NodeId) -> Option<NodeId> {
    let mut last = None;
    for child in cst.children(path) {
        if cst.kind(child) == SyntaxKind::PATH_SEGMENT {
            last = Some(child);
        }
    }
    last
}

/// Returns the identifier text of a `PATH_SEGMENT`.
pub(crate) fn seg_ident_name<'src>(cst: &Cst<'src>, seg: NodeId) -> &'src str {
    if let Some(name_ref) = cst.child_of_kind(seg, SyntaxKind::NAME_REF) {
        return cst.trimmed_text(name_ref);
    }
    cst.trimmed_text(seg)
}

/// Returns the first `TYPE_ARG`'s inner type node inside a `GENERIC_ARG_LIST`.
fn first_generic_type_arg(cst: &Cst<'_>, args: NodeId) -> Option<NodeId> {
    for arg in cst.children(args) {
        if cst.kind(arg) == SyntaxKind::TYPE_ARG {
            if let Some(ty) = first_type_child(cst, arg) {
                return Some(ty);
            }
        }
    }
    None
}

/// Returns the first direct child of `parent` that is a type AST node.
pub(crate) fn first_type_child(cst: &Cst<'_>, parent: NodeId) -> Option<NodeId> {
    for child in cst.children(parent) {
        if is_type_node(cst.kind(child)) {
            return Some(child);
        }
    }
    None
}

/// Returns the last direct child of `parent` that is a type AST node.
pub(crate) fn last_type_child(cst: &Cst<'_>, parent: NodeId) -> Option<NodeId> {
    let mut found = None;
    for child in cst.children(parent) {
        if is_type_node(cst.kind(child)) {
            found = Some(child);
        }
    }
    found
}

/// True if `kind` is any Rust/Blaze type node kind.
#[inline]
pub(crate) fn is_type_node(kind: SyntaxKind) -> bool {
    matches!(
        kind,
        SyntaxKind::ARRAY_TYPE
            | SyntaxKind::DYN_TRAIT_TYPE
            | SyntaxKind::FN_PTR_TYPE
            | SyntaxKind::FOR_TYPE
            | SyntaxKind::IMPL_TRAIT_TYPE
            | SyntaxKind::INFER_TYPE
            | SyntaxKind::IN_REGION_TYPE
            | SyntaxKind::MACRO_TYPE
            | SyntaxKind::NEVER_TYPE
            | SyntaxKind::PAREN_TYPE
            | SyntaxKind::PATH_TYPE
            | SyntaxKind::PATTERN_TYPE
            | SyntaxKind::PTR_TYPE
            | SyntaxKind::RECORD_TYPE
            | SyntaxKind::REF_TYPE
            | SyntaxKind::SLICE_TYPE
            | SyntaxKind::TUPLE_TYPE
            | SyntaxKind::UNION_TYPE
    )
}

fn strip_ref_prefix(s: &str) -> &str {
    let mut cur = s.trim();
    loop {
        if let Some(rest) = cur.strip_prefix('&') {
            cur = rest.trim_start();
            if cur.starts_with('\'') {
                if let Some(space_idx) = cur.find(|c: char| c.is_ascii_whitespace()) {
                    cur = cur[space_idx..].trim_start();
                }
            }
            if let Some(rest) = cur.strip_prefix("mut ") {
                cur = rest.trim_start();
            } else if let Some(rest) = cur.strip_prefix("uniq ") {
                cur = rest.trim_start();
            }
            continue;
        }
        return cur;
    }
}
