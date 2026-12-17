//! Deterministic TypeScript `.d.ts` declaration emitter (Rule 25).
//!
//! Emits:
//! - `export type Option<T>` / `export type Result<T, E>` (only when referenced)
//! - `export interface Env { ... }` for Cloudflare Worker `using (...)` capabilities
//! - `export interface` for structs, `export type` for discriminated-union enums & type aliases
//! - `export const` and `export function` signatures
//! - Cloudflare Worker default export declaration (`declare const worker: ...; export default worker;`)
//!
//! Zero `core::fmt`, zero `as` casts, zero ambient state.

#![blaze::sans_io]

use blaze_own::cap::String;
use blaze_own::{Alloc, LinearGuard};
use blaze_text::Put;
use parser::SyntaxKind;

use crate::analysis::{ModuleInfo, VariantPayload};
use crate::cst::Cst;
use crate::types::{
    BoundedSink, TsTypeUsage, emit_ts_type, first_type_child, write_js_ident,
};
use crate::{JsCompileLimits, JsEmitError, TextSink, scoped};

pub(crate) fn emit_dts<'src>(
    cst: &Cst<'src>,
    module: &ModuleInfo<'src>,
    limits: JsCompileLimits,
) -> Result<String, JsEmitError> using alloc: Alloc<'_> {
    // Emit body declarations first into a temporary string so we know whether Option/Result
    // helper aliases are actually referenced (zero-bloat!).
    let mut body = scoped(String::new());
    let mut usage = TsTypeUsage::default();
    let mut writer = TextSink::new(&mut body, alloc);
    let mut sink = BoundedSink::new(&mut writer, limits.max_output_bytes);

    // 1. Cloudflare Worker `export interface Env` (when any `using` bindings exist).
    if !module.env_bindings.is_empty() {
        sink.put_str("export interface Env {\n");
        for binding in module.env_bindings.as_slice() {
            sink.write_indent(1);
            write_js_ident(&mut sink, binding.name.as_str());
            sink.put_str(": ");
            sink.put_str(binding.ts_type.as_str());
            sink.put_str(";\n");
        }
        sink.put_str("}\n\n");
    }

    // 2. Struct interfaces.
    for st in module.structs.as_slice() {
        sink.put_str("export interface ");
        write_js_ident(&mut sink, st.name);
        sink.put_str(" {\n");
        if let Some(flist) = cst.child_of_kind(st.node, SyntaxKind::RECORD_FIELD_LIST) {
            for field in cst.children(flist) {
                if cst.kind(field) != SyntaxKind::RECORD_FIELD {
                    continue;
                }
                if let Some(fname) = cst.child_of_kind(field, SyntaxKind::NAME) {
                    sink.write_indent(1);
                    sink.put_str("readonly ");
                    write_js_ident(&mut sink, cst.trimmed_text(fname));
                    sink.put_str(": ");
                    if let Some(ty) = first_type_child(cst, field) {
                        emit_ts_type(cst, ty, &mut sink, &mut usage, 0, limits.max_depth)?;
                    } else {
                        sink.put_str("unknown");
                    }
                    sink.put_str(";\n");
                }
            }
        }
        sink.put_str("}\n\n");
    }

    // 3. Discriminated-union enums.
    for en in module.enums.as_slice() {
        sink.put_str("export type ");
        write_js_ident(&mut sink, en.name);
        sink.put_str(" =\n");
        let variants = module.variants.as_slice().get(en.variants_start..en.variants_end)
            .ok_or(JsEmitError::ParseError { byte_offset: 0 })?;
        for (idx, v) in variants.iter().enumerate() {
            sink.write_indent(1);
            sink.put_str("| { readonly tag: \"");
            sink.put_str(v.variant_name);
            sink.put_byte(b'"');
            match v.payload {
                VariantPayload::Unit => {}
                VariantPayload::SingleTuple => {
                    sink.put_str("; readonly value: ");
                    if let Some(tlist) = cst.child_of_kind(v.node, SyntaxKind::TUPLE_FIELD_LIST) {
                        let mut emitted = false;
                        for tf in cst.children(tlist) {
                            if cst.kind(tf) == SyntaxKind::TUPLE_FIELD {
                                if let Some(ty) = first_type_child(cst, tf) {
                                    emit_ts_type(
                                        cst,
                                        ty,
                                        &mut sink,
                                        &mut usage,
                                        0,
                                        limits.max_depth,
                                    )?;
                                    emitted = true;
                                    break;
                                }
                            }
                        }
                        if !emitted {
                            sink.put_str("unknown");
                        }
                    } else {
                        sink.put_str("unknown");
                    }
                }
                VariantPayload::MultiTuple => {
                    if let Some(tlist) = cst.child_of_kind(v.node, SyntaxKind::TUPLE_FIELD_LIST) {
                        let mut idx = 0usize;
                        for tf in cst.children(tlist) {
                            if cst.kind(tf) == SyntaxKind::TUPLE_FIELD {
                                sink.put_str("; readonly _");
                                let _ = blaze_text::Writes::int(&mut sink, idx);
                                sink.put_str(": ");
                                if let Some(ty) = first_type_child(cst, tf) {
                                    emit_ts_type(
                                        cst,
                                        ty,
                                        &mut sink,
                                        &mut usage,
                                        0,
                                        limits.max_depth,
                                    )?;
                                } else {
                                    sink.put_str("unknown");
                                }
                                idx += 1;
                            }
                        }
                    }
                }
                VariantPayload::Record => {
                    if let Some(flist) = cst.child_of_kind(v.node, SyntaxKind::RECORD_FIELD_LIST) {
                        for field in cst.children(flist) {
                            if cst.kind(field) != SyntaxKind::RECORD_FIELD {
                                continue;
                            }
                            if let Some(fname) = cst.child_of_kind(field, SyntaxKind::NAME) {
                                sink.put_str("; readonly ");
                                write_js_ident(&mut sink, cst.trimmed_text(fname));
                                sink.put_str(": ");
                                if let Some(ty) = first_type_child(cst, field) {
                                    emit_ts_type(
                                        cst,
                                        ty,
                                        &mut sink,
                                        &mut usage,
                                        0,
                                        limits.max_depth,
                                    )?;
                                } else {
                                    sink.put_str("unknown");
                                }
                            }
                        }
                    }
                }
            }
            if idx + 1 == variants.len() {
                sink.put_str(" };\n\n");
            } else {
                sink.put_str(" }\n");
            }
        }
        if variants.is_empty() {
            sink.write_indent(1);
            sink.put_str("never;\n\n");
        }
    }

    // 4. Type aliases (including structural records `{ a: T }` and unions `A | B`).
    for ta in module.type_aliases.as_slice() {
        sink.put_str("export type ");
        write_js_ident(&mut sink, ta.name);
        sink.put_str(" = ");
        if let Some(target) = ta.target_type {
            emit_ts_type(cst, target, &mut sink, &mut usage, 0, limits.max_depth)?;
        } else {
            sink.put_str("unknown");
        }
        sink.put_str(";\n\n");
    }

    // 5. Public constants.
    for c in module.consts.as_slice() {
        if !c.is_pub {
            continue;
        }
        sink.put_str("export const ");
        write_js_ident(&mut sink, c.name);
        sink.put_str(": ");
        if let Some(ty) = c.type_node {
            emit_ts_type(cst, ty, &mut sink, &mut usage, 0, limits.max_depth)?;
        } else {
            sink.put_str("unknown");
        }
        sink.put_str(";\n\n");
    }

    // 6. Exported non-worker functions.
    for f in module.functions.as_slice() {
        if f.is_worker_fetch || !f.is_pub {
            continue;
        }
        sink.put_str("export function ");
        write_js_ident(&mut sink, f.name);
        sink.put_byte(b'(');
        let mut first = true;
        for p in f.params.as_slice() {
            if !first {
                sink.put_str(", ");
            }
            first = false;
            write_js_ident(&mut sink, p.name);
            sink.put_str(": ");
            if let Some(ty) = p.type_node {
                emit_ts_type(cst, ty, &mut sink, &mut usage, 0, limits.max_depth)?;
            } else {
                sink.put_str("unknown");
            }
        }
        if !f.using_params.is_empty() {
            if !first {
                sink.put_str(", ");
            }
            sink.put_str("env: Env");
        }
        sink.put_str("): ");
        if f.is_async {
            sink.put_str("Promise<");
        }
        if let Some(rt) = f.ret_type {
            emit_ts_type(cst, rt, &mut sink, &mut usage, 0, limits.max_depth)?;
        } else {
            sink.put_str("void");
        }
        if f.is_async {
            sink.put_byte(b'>');
        }
        sink.put_str(";\n\n");
    }

    // 7. Cloudflare Worker default export declaration.
    for f in module.functions.as_slice() {
        if !f.is_worker_fetch {
            continue;
        }
        let req_name = f.params.first().map(|p| p.name).unwrap_or("req");
        sink.put_str("declare const worker: {\n");
        sink.write_indent(1);
        sink.put_str("fetch(");
        write_js_ident(&mut sink, req_name);
        sink.put_str(": Request, env: ");
        if module.env_bindings.is_empty() {
            sink.put_str("Record<string, unknown>");
        } else {
            sink.put_str("Env");
        }
        sink.put_str(", ctx?: ExecutionContext): ");
        if f.is_async {
            sink.put_str("Promise<");
        }
        if let Some(rt) = f.ret_type {
            emit_ts_type(cst, rt, &mut sink, &mut usage, 0, limits.max_depth)?;
        } else {
            sink.put_str("Response");
        }
        if f.is_async {
            sink.put_byte(b'>');
        }
        sink.put_str(";\n};\nexport default worker;\n");
    }

    let body_limit = sink.check();
    writer.status?;
    body_limit?;

    // Assemble final `.d.ts` with header + only referenced built-in union aliases.
    let mut final_dts = scoped(String::new());
    let mut writer = TextSink::new(&mut final_dts, alloc);
    let mut out = BoundedSink::new(&mut writer, limits.max_output_bytes);
    out.put_str("// Generated by blaze-js (deterministic TypeScript declarations)\n\n");
    if usage.uses_option {
        out.put_str(
            "export type Option<T> = { readonly tag: \"Some\"; readonly value: T } | { readonly tag: \"None\" };\n",
        );
    }
    if usage.uses_result {
        out.put_str(
            "export type Result<T, E> = { readonly tag: \"Ok\"; readonly value: T } | { readonly tag: \"Err\"; readonly error: E };\n",
        );
    }
    if usage.uses_option || usage.uses_result {
        out.put_byte(b'\n');
    }
    out.put_str(body.as_str());
    let output_limit = out.check();
    writer.status?;
    output_limit?;

    Ok(LinearGuard::dismiss(final_dts))
}
