//! Deterministic first-pass module analysis over a [`VerifiedSafeTree`].
//!
//! Extracts structs, enums (with variant payload shapes), type aliases, consts, functions
//! (parameters, return types, `using (...)` capability clauses, direct + transitive `.do`/`.await`
//! asyncness, Cloudflare Worker `fetch` entry point), and exported `Env` bindings in exact
//! declaration order (Rule 25).

#![blaze::sans_io]

use blaze_own::cap::{BTreeMap, BTreeSet, String, Vec};
use blaze_own::{Alloc, DropWith, LinearGuard};
use parser::SyntaxKind;

use crate::cst::{Cst, NodeId};
use crate::safety::VerifiedSafeTree;
use crate::types::{
    TsTypeUsage, classify_edge_binding, edge_binding_ts_type, emit_ts_type, first_type_child,
    last_path_segment, seg_ident_name,
};
use crate::{EdgeBindingKind, EnvBinding, JsCompileLimits, JsEmitError, TextSink, push_owned, scoped};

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
#[blaze::linear]
pub(crate) struct FnInfo<'src> {
    pub(crate) node: NodeId,
    pub(crate) name: &'src str,
    pub(crate) is_pub: bool,
    pub(crate) is_async: bool,
    pub(crate) is_worker_fetch: bool,
    pub(crate) params: Vec<FnParamInfo<'src>>,
    pub(crate) using_params: Vec<UsingParamInfo<'src>>,
    pub(crate) requests: BTreeSet<&'src str>,
    pub(crate) bindings: BTreeMap<&'src str, EdgeBindingKind>,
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
    pub(crate) variants_start: usize,
    pub(crate) variants_end: usize,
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
#[blaze::linear]
pub(crate) struct ModuleInfo<'src> {
    pub(crate) structs: Vec<StructInfo<'src>>,
    pub(crate) enums: Vec<EnumInfo<'src>>,
    pub(crate) variants: Vec<VariantInfo<'src>>,
    pub(crate) type_aliases: Vec<TypeAliasInfo<'src>>,
    pub(crate) consts: Vec<ConstInfo<'src>>,
    pub(crate) functions: Vec<FnInfo<'src>>,
    pub(crate) env_bindings: Vec<EnvBinding>,
    fn_index: BTreeMap<&'src str, usize>,
    variant_index: BTreeMap<(Option<&'src str>, &'src str), usize>,
    enum_names: BTreeSet<&'src str>,
    pub(crate) has_worker_fetch: bool,
    pub(crate) is_async_worker: bool,
}

impl<'a> DropWith<Alloc<'a>> for FnInfo<'_> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { params, using_params, requests, bindings, .. } = self;
        requests.drop_with(alloc);
        bindings.drop_with(alloc);
        params.drop_with(alloc);
        using_params.drop_with(alloc);
    }
}

impl<'a> DropWith<Alloc<'a>> for ModuleInfo<'_> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self {
            fn_index, variant_index, enum_names, structs, enums,
            variants, type_aliases, consts, functions, env_bindings, ..
        } = self;
        fn_index.drop_with(alloc);
        variant_index.drop_with(alloc);
        enum_names.drop_with(alloc);
        structs.drop_with(alloc);
        enums.drop_with(alloc);
        variants.drop_with(alloc);
        type_aliases.drop_with(alloc);
        consts.drop_with(alloc);
        functions.drop_with_alloc_elems(alloc);
        env_bindings.drop_with_alloc_elems(alloc);
    }
}

impl<'src> ModuleInfo<'src> {
    pub(crate) fn analyze(
        safe: &VerifiedSafeTree<'_, 'src>,
        limits: JsCompileLimits,
    ) -> Result<ModuleInfo<'src>, JsEmitError> using alloc: Alloc<'_> {
        let cst = safe.cst();
        let mut module = scoped(ModuleInfo {
            fn_index: BTreeMap::new(),
            variant_index: BTreeMap::new(),
            enum_names: BTreeSet::new(),
            structs: Vec::new(),
            enums: Vec::new(),
            variants: Vec::new(),
            type_aliases: Vec::new(),
            consts: Vec::new(),
            functions: Vec::new(),
            env_bindings: Vec::new(),
            has_worker_fetch: false,
            is_async_worker: false,
        });
        let info = &mut *module;

        let root = cst.root();
        for item in cst.children(root) {
            let kind = cst.kind(item);
            if kind == SyntaxKind::STRUCT {
                if let Some(name_node) = cst.child_of_kind(item, SyntaxKind::NAME) {
                    info.structs.try_push(StructInfo {
                        node: item,
                        name: cst.trimmed_text(name_node),
                        is_pub: cst.has_child_kind(item, SyntaxKind::VISIBILITY),
                    }).map_err(|r| r.why)?;
                }
            } else if kind == SyntaxKind::ENUM {
                if let Some(name_node) = cst.child_of_kind(item, SyntaxKind::NAME) {
                    let enum_name = cst.trimmed_text(name_node);
                    let variants_start = info.variants.len();
                    info.enum_names.try_insert(enum_name).map_err(|r| r.why)?;
                    if let Some(vlist) = cst.child_of_kind(item, SyntaxKind::VARIANT_LIST) {
                        for v in cst.children(vlist) {
                            if cst.kind(v) != SyntaxKind::VARIANT {
                                continue;
                            }
                            if let Some(vname) = cst.child_of_kind(v, SyntaxKind::NAME) {
                                let payload = classify_variant_payload(cst, v);
                                info.variants.try_push(VariantInfo {
                                    enum_name,
                                    variant_name: cst.trimmed_text(vname),
                                    payload,
                                    node: v,
                                }).map_err(|r| r.why)?;
                            }
                        }
                    }
                    info.enums.try_push(EnumInfo {
                        name: enum_name,
                        variants_start,
                        variants_end: info.variants.len(),
                        is_pub: cst.has_child_kind(item, SyntaxKind::VISIBILITY),
                    }).map_err(|r| r.why)?;
                }
            } else if kind == SyntaxKind::TYPE_ALIAS {
                if let Some(name_node) = cst.child_of_kind(item, SyntaxKind::NAME) {
                    info.type_aliases.try_push(TypeAliasInfo {
                        node: item,
                        name: cst.trimmed_text(name_node),
                        is_pub: cst.has_child_kind(item, SyntaxKind::VISIBILITY),
                        target_type: first_type_child(cst, item),
                    }).map_err(|r| r.why)?;
                }
            } else if kind == SyntaxKind::CONST {
                if let Some(name_node) = cst.child_of_kind(item, SyntaxKind::NAME) {
                    let type_node = first_type_child(cst, item);
                    let value_expr = find_const_value_expr(cst, item);
                    info.consts.try_push(ConstInfo {
                        node: item,
                        name: cst.trimmed_text(name_node),
                        is_pub: cst.has_child_kind(item, SyntaxKind::VISIBILITY),
                        type_node,
                        value_expr,
                    }).map_err(|r| r.why)?;
                }
            } else if kind == SyntaxKind::FN {
                if let Some(fn_info) = analyze_fn(cst, item)? {
                    push_owned(&mut info.functions, fn_info)?;
                }
            }
        }

        // Reverse insertion preserves first-declaration lookup for ambiguous names.
        for (idx, f) in info.functions.iter().enumerate().rev() {
            let _ = info.fn_index.try_insert(f.name, idx).map_err(|r| r.why)?;
        }
        for (idx, v) in info.variants.iter().enumerate().rev() {
            let _ = info.variant_index.try_insert((None, v.variant_name), idx).map_err(|r| r.why)?;
            let _ = info.variant_index.try_insert((Some(v.enum_name), v.variant_name), idx).map_err(|r| r.why)?;
        }
        info.propagate_async(cst)?;

        // Detect Cloudflare Worker `fetch` entry point and collect unique `Env` bindings in order.
        let mut seen = scoped(BTreeSet::new());
        for f in info.functions.as_slice() {
            if f.is_worker_fetch {
                info.has_worker_fetch = true;
                if f.is_async {
                    info.is_async_worker = true;
                }
            }
            for u in f.using_params.as_slice() {
                if seen.try_insert(u.name).map_err(|r| r.why)? {
                    let mut ts_s = scoped(String::new());
                    if let Some(known) = edge_binding_ts_type(u.kind) {
                        ts_s.try_push_str(known)?;
                    } else if let Some(ty_node) = u.type_node {
                        let mut usage = TsTypeUsage::default();
                        let mut writer = TextSink::new(&mut ts_s, alloc);
                        emit_ts_type(
                            cst, ty_node, &mut writer, &mut usage,
                            0, limits.max_depth,
                        )?;
                        writer.status?;
                    } else {
                        ts_s.try_push_str("unknown")?;
                    }

                    let name = scoped(String::try_from_str(u.name)?);
                    let rust_type = String::try_from_str(u.rust_type)?;
                    push_owned(&mut info.env_bindings, EnvBinding {
                        name: LinearGuard::dismiss(name),
                        rust_type,
                        ts_type: LinearGuard::dismiss(ts_s),
                        kind: u.kind,
                    })?;
                }
            }
        }

        Ok(LinearGuard::dismiss(module))
    }

    pub(crate) fn find_fn(&self, name: &str) -> Option<&FnInfo<'src>> {
        self.fn_index.get(name).and_then(|&idx| self.functions.as_slice().get(idx))
    }

    pub(crate) fn find_variant(
        &self,
        enum_hint: Option<&'src str>,
        variant_name: &'src str,
    ) -> Option<VariantInfo<'src>> {
        self.variant_index.get(&(enum_hint, variant_name))
            .and_then(|&idx| self.variants.as_slice().get(idx).copied())
    }

    pub(crate) fn is_enum_name(&self, name: &str) -> bool {
        self.enum_names.contains(name)
    }

    /// Store each call once as a reverse edge, then visit only newly async functions.
    fn propagate_async(&mut self, cst: &Cst<'src>) -> Result<(), JsEmitError> using alloc: Alloc<'_> {
        let mut pending = scoped(Vec::new());
        for f in self.functions.as_slice() {
            if f.is_async {
                pending.try_push(f.name).map_err(|r| r.why)?;
            }
        }
        if pending.is_empty() {
            return Ok(());
        }

        let mut heads = scoped(Vec::<Option<usize>>::new());
        heads.try_resize(self.functions.len(), None)?;
        let mut edges = scoped(Vec::new());
        let mut stack = scoped(Vec::new());
        for (caller, f) in self.functions.iter().enumerate() {
            if f.is_async {
                continue;
            }
            let Some(root) = f.body else { continue };
            stack.try_push(root).map_err(|r| r.why)?;
            while let Some(id) = stack.pop() {
                let kind = cst.kind(id);
                if id != root && matches!(kind, SyntaxKind::CLOSURE_EXPR | SyntaxKind::FN) {
                    continue;
                }
                if kind == SyntaxKind::CALL_EXPR {
                    if let Some(path) = cst.children(id).next() {
                        if cst.kind(path) == SyntaxKind::PATH_EXPR {
                            if let Some(&callee) = self.fn_index.get(cst.trimmed_text(path)) {
                                if let Some(head) = heads.as_mut_slice().get_mut(callee) {
                                    let next = head.replace(edges.len());
                                    edges.try_push((caller, next)).map_err(|r| r.why)?;
                                }
                            }
                        }
                    }
                }
                stack.try_extend_from_iter(cst.children(id))?;
            }
        }

        while let Some(name) = pending.pop() {
            let mut edge = self.fn_index.get(name)
                .and_then(|&callee| heads.as_mut_slice().get_mut(callee).and_then(Option::take));
            while let Some(idx) = edge {
                let Some(&(caller, next)) = edges.as_slice().get(idx) else { break };
                if let Some(f) = self.functions.as_mut_slice().get_mut(caller) {
                    if !f.is_async {
                        f.is_async = true;
                        pending.try_push(f.name).map_err(|r| r.why)?;
                    }
                }
                edge = next;
            }
        }
        Ok(())
    }
}

fn classify_variant_payload(cst: &Cst<'_>, variant: NodeId) -> VariantPayload {
    if cst.has_child_kind(variant, SyntaxKind::RECORD_FIELD_LIST) {
        return VariantPayload::Record;
    }
    if let Some(tlist) = cst.child_of_kind(variant, SyntaxKind::TUPLE_FIELD_LIST) {
        let mut fields = cst.children(tlist).filter(|&child| cst.kind(child) == SyntaxKind::TUPLE_FIELD);
        return if fields.nth(1).is_some() {
            VariantPayload::MultiTuple
        } else {
            VariantPayload::SingleTuple
        };
    }
    VariantPayload::Unit
}

fn find_const_value_expr(cst: &Cst<'_>, item: NodeId) -> Option<NodeId> {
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

fn analyze_fn<'src>(
    cst: &Cst<'src>,
    fn_node: NodeId,
) -> Result<Option<FnInfo<'src>>, JsEmitError> using alloc: Alloc<'_> {
    let Some(name_node) = cst.child_of_kind(fn_node, SyntaxKind::NAME) else { return Ok(None) };
    let name = cst.trimmed_text(name_node);
    let is_pub = cst.has_child_kind(fn_node, SyntaxKind::VISIBILITY);
    let explicit_async = cst.has_child_kind(fn_node, SyntaxKind::ASYNC_KW);

    let mut requests = scoped(BTreeSet::new());
    let mut params = scoped(Vec::new());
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
            let ty = rust_type.trim_start_matches('&').trim();
            if ty == "Request" || ty.ends_with("::Request") {
                requests.try_insert(pname).map_err(|r| r.why)?;
            }
            params.try_push(FnParamInfo {
                name: pname,
                rust_type,
                type_node,
            }).map_err(|r| r.why)?;
        }
    }

    let mut bindings = scoped(BTreeMap::new());
    let mut using_params = scoped(Vec::new());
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
            if !bindings.contains_key(uname) {
                let _ = bindings.try_insert(uname, kind).map_err(|r| r.why)?;
            }
            using_params.try_push(UsingParamInfo {
                name: uname,
                rust_type,
                type_node,
                kind,
            }).map_err(|r| r.why)?;
        }
    }

    let ret_type = cst
        .child_of_kind(fn_node, SyntaxKind::RET_TYPE)
        .and_then(|rt| first_type_child(cst, rt));
    let ret_wrapper = classify_return_wrapper(cst, ret_type);
    let body = cst.child_of_kind(fn_node, SyntaxKind::BLOCK_EXPR);

    let direct_async = explicit_async
        || match body {
            Some(b) => subtree_contains_suspension(cst, b)?,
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

    Ok(Some(FnInfo {
        node: fn_node,
        name,
        is_pub,
        is_async: direct_async,
        is_worker_fetch,
        requests: LinearGuard::dismiss(requests),
        bindings: LinearGuard::dismiss(bindings),
        params: LinearGuard::dismiss(params),
        using_params: LinearGuard::dismiss(using_params),
        ret_type,
        ret_wrapper,
        body,
    }))
}

fn extract_param_name<'src>(cst: &Cst<'src>, param: NodeId) -> Option<&'src str> {
    for child in cst.children(param) {
        let kind = cst.kind(child);
        if kind == SyntaxKind::IDENT_PAT {
            if let Some(n) = cst.child_of_kind(child, SyntaxKind::NAME) {
                return Some(cst.trimmed_text(n));
            }
            return Some(cst.trimmed_text(child));
        } else if kind == SyntaxKind::WILDCARD_PAT {
            return Some("_");
        }
    }
    None
}

fn classify_return_wrapper(cst: &Cst<'_>, ret_type: Option<NodeId>) -> ReturnWrapper {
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
    cst: &Cst<'_>,
    root: NodeId,
) -> Result<bool, JsEmitError> using alloc: Alloc<'_> {
    let mut stack = scoped(Vec::new());
    stack.try_push(root).map_err(|r| r.why)?;
    while let Some(id) = stack.pop() {
        let kind = cst.kind(id);
        if matches!(kind, SyntaxKind::DO_EXPR | SyntaxKind::AWAIT_EXPR) {
            return Ok(true);
        }
        // Do not cross closure or nested fn boundaries (they have their own asyncness).
        if id != root && matches!(kind, SyntaxKind::CLOSURE_EXPR | SyntaxKind::FN) {
            continue;
        }
        for child in cst.children(id) {
            stack.try_push(child).map_err(|r| r.why)?;
        }
    }
    Ok(false)
}
