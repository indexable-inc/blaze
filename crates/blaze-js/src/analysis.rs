//! Deterministic first-pass module analysis over a [`VerifiedSafeTree`].
//!
//! Extracts structs, enums (with variant payload shapes), type aliases, consts, functions
//! (parameters, return types, `using (...)` capability clauses, direct + transitive `.do`/`.await`
//! asyncness, Cloudflare Worker `fetch` entry point), and exported `Env` bindings in exact
//! declaration order (Rule 25).

#![blaze::sans_io]

use blaze_own::{AString, AVec, Alloc};
use parser::SyntaxKind;

use crate::cst::{Cst, NodeId};
use crate::safety::VerifiedSafeTree;
use crate::types::{
    TsTypeUsage, classify_edge_binding, edge_binding_ts_type, emit_ts_type, first_type_child,
    last_path_segment, seg_ident_name,
};
use crate::{EdgeBindingKind, EnvBinding, JsCompileLimits, JsEmitError};

/// Shape of a single enum variant's payload for JS `{ tag, ... }` lowering.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum VariantPayload {
    Unit,
    SingleTuple,
    MultiTuple,
    Record,
}

/// Analyzed enum variant entry.
#[derive(Clone, Copy, Debug)]
pub(crate) struct VariantInfo<'src> {
    pub(crate) enum_name: &'src str,
    pub(crate) variant_name: &'src str,
    pub(crate) payload: VariantPayload,
    pub(crate) node: NodeId,
}

/// Analyzed `using (...)` capability parameter on a function.
#[derive(Clone, Copy, Debug)]
pub(crate) struct UsingParamInfo<'src> {
    pub(crate) name: &'src str,
    pub(crate) rust_type: &'src str,
    pub(crate) type_node: Option<NodeId>,
    pub(crate) kind: EdgeBindingKind,
}

/// Analyzed function parameter.
#[derive(Clone, Copy, Debug)]
pub(crate) struct FnParamInfo<'src> {
    pub(crate) name: &'src str,
    pub(crate) rust_type: &'src str,
    pub(crate) type_node: Option<NodeId>,
}

/// Analyzed return-type wrapper classification for `?` propagation.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum ReturnWrapper {
    Plain,
    Result,
    Option,
}

/// Analyzed top-level function declaration.
pub(crate) struct FnInfo<'src, 'alloc> {
    pub(crate) node: NodeId,
    pub(crate) name: &'src str,
    pub(crate) is_pub: bool,
    pub(crate) is_async: bool,
    pub(crate) is_worker_fetch: bool,
    pub(crate) params: AVec<'alloc, FnParamInfo<'src>>,
    pub(crate) using_params: AVec<'alloc, UsingParamInfo<'src>>,
    pub(crate) ret_type: Option<NodeId>,
    pub(crate) ret_wrapper: ReturnWrapper,
    pub(crate) body: Option<NodeId>,
}

/// Analyzed top-level `struct` declaration.
#[derive(Clone, Copy, Debug)]
pub(crate) struct StructInfo<'src> {
    pub(crate) node: NodeId,
    pub(crate) name: &'src str,
    pub(crate) is_pub: bool,
}

/// Analyzed top-level `enum` declaration.
#[derive(Clone, Copy, Debug)]
pub(crate) struct EnumInfo<'src> {
    pub(crate) node: NodeId,
    pub(crate) name: &'src str,
    pub(crate) is_pub: bool,
}

/// Analyzed top-level `type` alias declaration.
#[derive(Clone, Copy, Debug)]
pub(crate) struct TypeAliasInfo<'src> {
    pub(crate) node: NodeId,
    pub(crate) name: &'src str,
    pub(crate) is_pub: bool,
    pub(crate) target_type: Option<NodeId>,
}

/// Analyzed top-level `const` declaration.
#[derive(Clone, Copy, Debug)]
pub(crate) struct ConstInfo<'src> {
    pub(crate) node: NodeId,
    pub(crate) name: &'src str,
    pub(crate) is_pub: bool,
    pub(crate) type_node: Option<NodeId>,
    pub(crate) value_expr: Option<NodeId>,
}

/// Complete first-pass module summary in deterministic source order.
pub(crate) struct ModuleInfo<'src, 'alloc> {
    pub(crate) structs: AVec<'alloc, StructInfo<'src>>,
    pub(crate) enums: AVec<'alloc, EnumInfo<'src>>,
    pub(crate) variants: AVec<'alloc, VariantInfo<'src>>,
    pub(crate) type_aliases: AVec<'alloc, TypeAliasInfo<'src>>,
    pub(crate) consts: AVec<'alloc, ConstInfo<'src>>,
    pub(crate) functions: AVec<'alloc, FnInfo<'src, 'alloc>>,
    pub(crate) env_bindings: AVec<'alloc, EnvBinding<'alloc>>,
    pub(crate) has_worker_fetch: bool,
    pub(crate) is_async_worker: bool,
}

impl<'src, 'alloc> ModuleInfo<'src, 'alloc> {
    pub(crate) fn analyze(
        safe: &VerifiedSafeTree<'_, 'src, 'alloc>,
        limits: JsCompileLimits,
        alloc: Alloc<'alloc>,
    ) -> Result<ModuleInfo<'src, 'alloc>, JsEmitError> {
        let cst = safe.cst();
        let mut info = ModuleInfo {
            structs: AVec::new_in(alloc),
            enums: AVec::new_in(alloc),
            variants: AVec::new_in(alloc),
            type_aliases: AVec::new_in(alloc),
            consts: AVec::new_in(alloc),
            functions: AVec::new_in(alloc),
            env_bindings: AVec::new_in(alloc),
            has_worker_fetch: false,
            is_async_worker: false,
        };

        let root = cst.root();
        for item in cst.children(root) {
            match cst.kind(item) {
                SyntaxKind::STRUCT => {
                    if let Some(name_node) = cst.child_of_kind(item, SyntaxKind::NAME) {
                        info.structs.push(StructInfo {
                            node: item,
                            name: cst.trimmed_text(name_node),
                            is_pub: cst.has_child_kind(item, SyntaxKind::VISIBILITY),
                        });
                    }
                }
                SyntaxKind::ENUM => {
                    if let Some(name_node) = cst.child_of_kind(item, SyntaxKind::NAME) {
                        let enum_name = cst.trimmed_text(name_node);
                        info.enums.push(EnumInfo {
                            node: item,
                            name: enum_name,
                            is_pub: cst.has_child_kind(item, SyntaxKind::VISIBILITY),
                        });
                        if let Some(vlist) = cst.child_of_kind(item, SyntaxKind::VARIANT_LIST) {
                            for v in cst.children(vlist) {
                                if cst.kind(v) != SyntaxKind::VARIANT {
                                    continue;
                                }
                                if let Some(vname) = cst.child_of_kind(v, SyntaxKind::NAME) {
                                    let payload = classify_variant_payload(cst, v);
                                    info.variants.push(VariantInfo {
                                        enum_name,
                                        variant_name: cst.trimmed_text(vname),
                                        payload,
                                        node: v,
                                    });
                                }
                            }
                        }
                    }
                }
                SyntaxKind::TYPE_ALIAS => {
                    if let Some(name_node) = cst.child_of_kind(item, SyntaxKind::NAME) {
                        info.type_aliases.push(TypeAliasInfo {
                            node: item,
                            name: cst.trimmed_text(name_node),
                            is_pub: cst.has_child_kind(item, SyntaxKind::VISIBILITY),
                            target_type: first_type_child(cst, item),
                        });
                    }
                }
                SyntaxKind::CONST => {
                    if let Some(name_node) = cst.child_of_kind(item, SyntaxKind::NAME) {
                        let type_node = first_type_child(cst, item);
                        let value_expr = find_const_value_expr(cst, item);
                        info.consts.push(ConstInfo {
                            node: item,
                            name: cst.trimmed_text(name_node),
                            is_pub: cst.has_child_kind(item, SyntaxKind::VISIBILITY),
                            type_node,
                            value_expr,
                        });
                    }
                }
                SyntaxKind::FN => {
                    if let Some(fn_info) = analyze_fn(cst, item, alloc) {
                        info.functions.push(fn_info);
                    }
                }
                _ => {}
            }
        }

        // Transitive async propagation (bounded fixpoint: at most functions.len() rounds).
        let fn_count = info.functions.len();
        let mut round = 0usize;
        while round < fn_count {
            let mut changed = false;
            let mut idx = 0usize;
            while idx < fn_count {
                if !info.functions[idx].is_async {
                    if let Some(body) = info.functions[idx].body {
                        if body_calls_async_fn(cst, body, info.functions.as_slice(), alloc) {
                            info.functions[idx].is_async = true;
                            changed = true;
                        }
                    }
                }
                idx += 1;
            }
            if !changed {
                break;
            }
            round += 1;
        }

        // Detect Cloudflare Worker `fetch` entry point and collect unique `Env` bindings in order.
        let mut idx = 0usize;
        while idx < info.functions.len() {
            let f = &info.functions[idx];
            if f.is_worker_fetch {
                info.has_worker_fetch = true;
                if f.is_async {
                    info.is_async_worker = true;
                }
            }
            for u in f.using_params.as_slice() {
                if !env_has_binding(info.env_bindings.as_slice(), u.name) {
                    let mut name_s = AString::new_in(alloc);
                    name_s.push_str(u.name);
                    let mut rust_s = AString::new_in(alloc);
                    rust_s.push_str(u.rust_type);
                    let mut ts_s = AString::new_in(alloc);
                    if let Some(known) = edge_binding_ts_type(u.kind) {
                        ts_s.push_str(known);
                    } else if let Some(ty_node) = u.type_node {
                        let mut usage = TsTypeUsage::default();
                        emit_ts_type(cst, ty_node, &mut ts_s, &mut usage, 0, limits.max_depth)?;
                    } else {
                        ts_s.push_str("unknown");
                    }
                    info.env_bindings.push(EnvBinding {
                        name: name_s,
                        rust_type: rust_s,
                        ts_type: ts_s,
                        kind: u.kind,
                    });
                }
            }
            idx += 1;
        }

        Ok(info)
    }

    pub(crate) fn find_fn(&self, name: &str) -> Option<&FnInfo<'src, 'alloc>> {
        for f in self.functions.as_slice() {
            if f.name == name {
                return Some(f);
            }
        }
        None
    }

    pub(crate) fn find_variant(
        &self,
        enum_hint: Option<&str>,
        variant_name: &str,
    ) -> Option<VariantInfo<'src>> {
        for v in self.variants.as_slice() {
            if v.variant_name == variant_name {
                if let Some(eh) = enum_hint {
                    if v.enum_name == eh {
                        return Some(*v);
                    }
                } else {
                    return Some(*v);
                }
            }
        }
        None
    }

    pub(crate) fn is_enum_name(&self, name: &str) -> bool {
        for e in self.enums.as_slice() {
            if e.name == name {
                return true;
            }
        }
        false
    }
}

fn env_has_binding(bindings: &[EnvBinding<'_>], name: &str) -> bool {
    for b in bindings {
        if b.name.as_str() == name {
            return true;
        }
    }
    false
}

fn classify_variant_payload(cst: &Cst<'_, '_>, variant: NodeId) -> VariantPayload {
    if cst.has_child_kind(variant, SyntaxKind::RECORD_FIELD_LIST) {
        return VariantPayload::Record;
    }
    if let Some(tlist) = cst.child_of_kind(variant, SyntaxKind::TUPLE_FIELD_LIST) {
        let mut count = 0usize;
        for child in cst.children(tlist) {
            if cst.kind(child) == SyntaxKind::TUPLE_FIELD {
                count += 1;
            }
        }
        return if count <= 1 {
            VariantPayload::SingleTuple
        } else {
            VariantPayload::MultiTuple
        };
    }
    VariantPayload::Unit
}

fn find_const_value_expr(cst: &Cst<'_, '_>, item: NodeId) -> Option<NodeId> {
    let mut saw_eq = false;
    for child in cst.children(item) {
        let kind = cst.kind(child);
        if kind == SyntaxKind::EQ {
            saw_eq = true;
            continue;
        }
        if saw_eq && kind != SyntaxKind::SEMICOLON {
            return Some(child);
        }
    }
    None
}

fn analyze_fn<'src, 'alloc>(
    cst: &Cst<'src, 'alloc>,
    fn_node: NodeId,
    alloc: Alloc<'alloc>,
) -> Option<FnInfo<'src, 'alloc>> {
    let name_node = cst.child_of_kind(fn_node, SyntaxKind::NAME)?;
    let name = cst.trimmed_text(name_node);
    let is_pub = cst.has_child_kind(fn_node, SyntaxKind::VISIBILITY);
    let explicit_async = cst.has_child_kind(fn_node, SyntaxKind::ASYNC_KW);

    let mut params = AVec::new_in(alloc);
    if let Some(plist) = cst.child_of_kind(fn_node, SyntaxKind::PARAM_LIST) {
        for p in cst.children(plist) {
            if cst.kind(p) != SyntaxKind::PARAM {
                continue;
            }
            let pname = extract_param_name(cst, p).unwrap_or("_");
            let type_node = first_type_child(cst, p);
            let rust_type = match type_node {
                Some(t) => cst.trimmed_text(t),
                None => "",
            };
            params.push(FnParamInfo {
                name: pname,
                rust_type,
                type_node,
            });
        }
    }

    let mut using_params = AVec::new_in(alloc);
    if let Some(uclause) = cst.child_of_kind(fn_node, SyntaxKind::USING_CLAUSE) {
        for up in cst.children(uclause) {
            if cst.kind(up) != SyntaxKind::USING_PARAM {
                continue;
            }
            let uname = match cst.child_of_kind(up, SyntaxKind::NAME) {
                Some(n) => cst.trimmed_text(n),
                None => continue,
            };
            let type_node = first_type_child(cst, up);
            let rust_type = match type_node {
                Some(t) => cst.trimmed_text(t),
                None => "",
            };
            let kind = classify_edge_binding(rust_type);
            using_params.push(UsingParamInfo {
                name: uname,
                rust_type,
                type_node,
                kind,
            });
        }
    }

    let ret_type = cst
        .child_of_kind(fn_node, SyntaxKind::RET_TYPE)
        .and_then(|rt| first_type_child(cst, rt));
    let ret_wrapper = classify_return_wrapper(cst, ret_type);
    let body = cst.child_of_kind(fn_node, SyntaxKind::BLOCK_EXPR);

    let direct_async = explicit_async
        || match body {
            Some(b) => subtree_contains_suspension(cst, b, alloc),
            None => false,
        };

    let takes_request = params
        .first()
        .map(|p| {
            let t = p.rust_type.trim_start_matches('&').trim();
            t == "Request" || t.ends_with("::Request")
        })
        .unwrap_or(false);
    let is_worker_fetch = name == "fetch" && (!using_params.is_empty() || takes_request);

    Some(FnInfo {
        node: fn_node,
        name,
        is_pub,
        is_async: direct_async,
        is_worker_fetch,
        params,
        using_params,
        ret_type,
        ret_wrapper,
        body,
    })
}

fn extract_param_name<'src>(cst: &Cst<'src, '_>, param: NodeId) -> Option<&'src str> {
    for child in cst.children(param) {
        match cst.kind(child) {
            SyntaxKind::IDENT_PAT => {
                if let Some(n) = cst.child_of_kind(child, SyntaxKind::NAME) {
                    return Some(cst.trimmed_text(n));
                }
                return Some(cst.trimmed_text(child));
            }
            SyntaxKind::WILDCARD_PAT => return Some("_"),
            _ => {}
        }
    }
    None
}

fn classify_return_wrapper(cst: &Cst<'_, '_>, ret_type: Option<NodeId>) -> ReturnWrapper {
    let Some(ty) = ret_type else {
        return ReturnWrapper::Plain;
    };
    if cst.kind(ty) == SyntaxKind::PATH_TYPE {
        if let Some(path) = cst.child_of_kind(ty, SyntaxKind::PATH) {
            if let Some(seg) = last_path_segment(cst, path) {
                match seg_ident_name(cst, seg) {
                    "Result" => return ReturnWrapper::Result,
                    "Option" => return ReturnWrapper::Option,
                    _ => {}
                }
            }
        }
    }
    ReturnWrapper::Plain
}

/// Returns true if `root` contains `.do` or `.await` outside nested closures/inner functions.
pub(crate) fn subtree_contains_suspension(
    cst: &Cst<'_, '_>,
    root: NodeId,
    alloc: Alloc<'_>,
) -> bool {
    let mut stack = AVec::new_in(alloc);
    stack.push(root);
    while let Some(id) = stack.pop() {
        let kind = cst.kind(id);
        if matches!(kind, SyntaxKind::DO_EXPR | SyntaxKind::AWAIT_EXPR) {
            return true;
        }
        // Do not cross closure or nested fn boundaries (they have their own asyncness).
        if id != root && matches!(kind, SyntaxKind::CLOSURE_EXPR | SyntaxKind::FN) {
            continue;
        }
        for child in cst.children(id) {
            stack.push(child);
        }
    }
    false
}

fn body_calls_async_fn(
    cst: &Cst<'_, '_>,
    root: NodeId,
    fns: &[FnInfo<'_, '_>],
    alloc: Alloc<'_>,
) -> bool {
    let mut stack = AVec::new_in(alloc);
    stack.push(root);
    while let Some(id) = stack.pop() {
        let kind = cst.kind(id);
        if id != root && matches!(kind, SyntaxKind::CLOSURE_EXPR | SyntaxKind::FN) {
            continue;
        }
        if kind == SyntaxKind::CALL_EXPR {
            if let Some(callee) = cst.children(id).next() {
                if cst.kind(callee) == SyntaxKind::PATH_EXPR {
                    let callee_name = cst.trimmed_text(callee);
                    for f in fns {
                        if f.is_async && f.name == callee_name {
                            return true;
                        }
                    }
                }
            }
        }
        for child in cst.children(id) {
            stack.push(child);
        }
    }
    false
}
