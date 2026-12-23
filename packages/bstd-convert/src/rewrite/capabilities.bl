//! Workspace capability inference, signature edits and call-site argument forwarding.

use alloc::{
    borrow::ToOwned,
    collections::{BTreeMap, BTreeSet},
    format,
    string::{String, ToString},
    vec,
    vec::Vec,
};

use syntax::{
    AstNode, SyntaxKind,
    ast::{self, HasArgList, HasGenericParams, HasName, HasVisibility},
};

use super::{
    WorkspaceFile,
    edits::{SpanEdit, try_apply_span_edits},
    rules::{flatten_use_tree, follows_comma, is_threadable_fn, shadowed_names},
    types::{pick_fresh_alloc_lifetime, rewrite_owned_type},
};
use crate::questions::AllocStrategy;

// Frame implements Headed. Borrow its allocator for exactly the Cx borrow.
pub(super) const FRAME_ALLOC: &str = "bstd::mem::Alloc::of(cx.frame())";

/// Capability or explicit allocator parameter threaded across a crate's call graph.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum CapParam {
    Alloc,
    Cx,
    Clock,
    Env,
    Rng,
}

fn contains_cap_vector(ty: &ast::Type) -> bool {
    ty.syntax().descendants().filter_map(ast::PathType::cast).any(|ty| {
        ty.path().is_some_and(|path| {
            path.segments().filter_map(|seg| seg.name_ref().map(|name| name.text().to_owned()))
                .eq(["bstd", "cap", "Vec"])
        })
    })
}

impl CapParam {
    const fn param_name(self) -> &'static str {
        match self {
            Self::Alloc => "alloc",
            Self::Cx => "cx",
            Self::Clock => "clock",
            Self::Env => "env",
            Self::Rng => "rng",
        }
    }

    fn param_decl(self, alloc_lt: Option<&str>) -> String {
        match self {
            Self::Alloc => match alloc_lt {
                Some(lt) => format!("alloc: bstd::mem::Alloc<{lt}>"),
                None => "alloc: bstd::mem::Alloc<'_>".to_owned(),
            },
            Self::Cx => match alloc_lt {
                Some(lt) => format!("cx: &{lt} bstd::Cx"),
                None => "cx: &bstd::Cx".to_owned(),
            },
            Self::Clock => "clock: &bstd::clock::Clock".to_owned(),
            Self::Env => "env: &bstd::env::Env".to_owned(),
            Self::Rng => "rng: &mut bstd::rng::Rng".to_owned(),
        }
    }
}

#[derive(Debug, Clone)]
struct FnCapInfo {
    file_idx: usize,
    summary_idx: usize,
    crate_ident: String,
    fn_start: usize,
    name: String,
    is_pub: bool,
    is_method: bool,
    already_has: BTreeSet<CapParam>,
    needed: BTreeSet<CapParam>,
    /// Intra-crate free-fn calls (`foo(...)` or `mod::foo(...)`).
    free_callees: BTreeSet<String>,
    /// Cross-crate qualified or imported calls `(target_crate_ident, fn_name)`.
    cross_crate_callees: BTreeSet<(String, String)>,
    method_callees: BTreeSet<String>,
}

/// Extract `use other_crate::...::item [as alias];` imports in a file for cross-crate call resolution.
fn collect_cross_crate_imports(
    root: &ast::SourceFile,
    known_crates: &BTreeSet<String>,
    own_crate: &str,
    emit: &mut impl FnMut(&str, &str, &str),
) {
    for node in root.syntax().descendants() {
        if node.kind() != SyntaxKind::USE {
            continue;
        }
        let Some(use_item) = ast::Use::cast(node) else { continue };
        let Some(tree) = use_item.use_tree() else { continue };
        let mut leaves = Vec::new();
        flatten_use_tree("", &tree, &mut leaves);
        for leaf in leaves {
            let (path_part, alias_part) = match leaf.split_once(" as ") {
                Some((p, a)) => (p.trim(), Some(a.trim())),
                None => (leaf.trim(), None),
            };
            let cleaned = path_part.strip_prefix("::").unwrap_or(path_part);
            let mut segs = cleaned.split("::");
            let Some(first) = segs.next() else { continue };
            if first == own_crate || !known_crates.contains(first) {
                continue;
            }
            let Some(last) = cleaned.rsplit("::").next() else { continue };
            if last == "*" || !last.starts_with(|c: char| c.is_ascii_lowercase()) {
                continue;
            }
            let local_name = alias_part.unwrap_or(last);
            emit(local_name, first, last);
        }
    }
}

/// Pass B (SOTA 1): whole-workspace cross-crate call-graph fixpoint that:
/// 1. Detects direct capability/allocator uses introduced by Pass A in every threadable function
///    (including the `with alloc` bindings around vector operations),
/// 2. Propagates those parameters upward through both intra-crate AND cross-crate workspace-internal
///    callers (`other_crate::foo(...)` and `use other_crate::foo; foo(...)`) to a fixpoint,
/// 3. Rewrites every affected function's `ParamList`, generic lifetime (`'a` / `'alloc`), and
///    owned-heap return types (`String` / `Vec<T>` / `Box<T>` / `HashMap` / `BTreeMap` / etc.),
/// 4. Forwards the added arguments at every intra-crate and cross-crate call site (passing
///    `bstd::mem::Alloc::global()` at `main` / `#[test]` root boundaries).
///
/// Invokes `on_crate_edit(summary_idx, edits, needs_std_bridge)` for each modified file and returns the total
/// cross-crate call-site rewrites applied.
pub(super) fn propagate_and_rewrite_workspace_capabilities(
    files: &mut [WorkspaceFile],
    alloc_strategy: AllocStrategy,
    on_crate_edit: &mut impl FnMut(usize, usize, bool),
) -> Option<usize> {
    let known_crates: BTreeSet<String> = files.iter().map(|wf| wf.crate_ident.clone()).collect();

    // 1. Collect all threadable functions & per-file cross-crate imports across the workspace.
    let mut modules = BTreeSet::new();
    let mut fns: Vec<FnCapInfo> = Vec::new();
    let mut typed_locals = BTreeSet::new();
    let mut file_imports: Vec<BTreeMap<String, (String, String)>> =
        Vec::with_capacity(files.len().min(crate::MAX_INITIAL_CAPACITY));

    for (file_idx, wf) in files.iter().enumerate() {
        let summary_idx = &wf.summary_idx;
        let crate_ident = &wf.crate_ident;
        let src = &wf.src;
        let Some(root) = super::parsed_source(src) else {
            file_imports.push(BTreeMap::new());
            continue;
        };
        for module in root.syntax().descendants().filter_map(ast::Module::cast) {
            if let Some(name) = module.name() {
                modules.insert((*summary_idx, name.text().to_string()));
            }
        }
        let mut imports: BTreeMap<String, (String, String)> = BTreeMap::new();
        collect_cross_crate_imports(
            &root,
            &known_crates,
            crate_ident,
            &mut |local, krate, item| {
                imports.insert(local.to_owned(), (krate.to_owned(), item.to_owned()));
            },
        );
        for node in root.syntax().descendants() {
            let Some(func) = ast::Fn::cast(node) else { continue };
            if !is_threadable_fn(&func) {
                continue;
            }
            let Some(name_node) = func.name() else { continue };
            let name = name_node.text().to_string();
            let is_method = func
                .param_list()
                .is_some_and(|pl| pl.self_param().is_some());
            let is_pub = !is_method
                && func
                    .visibility()
                    .is_some_and(|v| v.syntax().text().to_string().trim() == "pub");

            let already_has = parameter_caps(&func);
            let mut needed = BTreeSet::new();
            let mut free_callees = BTreeSet::new();
            let mut cross_crate_callees = BTreeSet::new();
            let mut method_callees = BTreeSet::new();
            if let Some(body) = func.body() {
                scan_body_caps_and_callees(
                    body.syntax(),
                    alloc_strategy,
                    crate_ident,
                    &known_crates,
                    &imports,
                    &mut needed,
                    &mut free_callees,
                    &mut cross_crate_callees,
                    &mut method_callees,
                    &mut |ty| {
                        typed_locals.insert((file_idx, ty.syntax().text_range().start()));
                    },
                );
            }

            fns.push(FnCapInfo {
                file_idx,
                summary_idx: *summary_idx,
                crate_ident: crate_ident.clone(),
                fn_start: func.syntax().text_range().start().into(),
                name,
                is_pub,
                is_method,
                already_has,
                needed,
                free_callees,
                cross_crate_callees,
                method_callees,
            });
        }
        file_imports.push(imports);
    }

    // Build unambiguous lookup tables using borrowed `&str` keys (single pass: `Some(idx)` = unique,
    // `None` = ambiguous).
    let mut free_fn_idx: BTreeMap<(usize, &str), Option<usize>> = BTreeMap::new();
    let mut method_idx: BTreeMap<(usize, &str), Option<usize>> = BTreeMap::new();
    let mut ws_pub_fn_idx: BTreeMap<(&str, &str), Option<usize>> = BTreeMap::new();
    for (idx, f) in fns.iter().enumerate() {
        if !f.is_method {
            free_fn_idx.entry((f.summary_idx, f.name.as_str())).and_modify(|s| *s = None).or_insert(Some(idx));
            if f.is_pub {
                ws_pub_fn_idx.entry((f.crate_ident.as_str(), f.name.as_str())).and_modify(|s| *s = None).or_insert(Some(idx));
            }
        } else if !is_common_std_method(&f.name) {
            method_idx.entry((f.summary_idx, f.name.as_str())).and_modify(|s| *s = None).or_insert(Some(idx));
        }
    }

    // Propagate only newly required parameters. An existing parameter satisfies
    // the demand locally and must never change that function's callers.
    let mut callers = vec![Vec::new(); fns.len()];
    let mut needed_per_fn = vec![BTreeSet::new(); fns.len()];
    let mut work = Vec::new();
    for (idx, f) in fns.iter().enumerate() {
        for &cap in f.needed.difference(&f.already_has) {
            work.push((idx, cap));
        }
        for name in &f.free_callees {
            let leaf = if let Some((module, _)) = name.split_once("::") {
                if !matches!(module, "crate" | "self" | "super")
                    && !modules.contains(&(f.summary_idx, module.to_owned()))
                {
                    continue;
                }
                name.rsplit("::").next().unwrap_or(name)
            } else {
                name.as_str()
            };
            if let Some(&Some(target)) = free_fn_idx.get(&(f.summary_idx, leaf)) {
                let edges = callers.get_mut(target)?;
                edges.push(idx);
            }
        }
        for (krate, name) in &f.cross_crate_callees {
            if let Some(&Some(target)) = ws_pub_fn_idx.get(&(krate.as_str(), name.as_str())) {
                let edges = callers.get_mut(target)?;
                edges.push(idx);
            }
        }
        for name in &f.method_callees {
            if let Some(&Some(target)) = method_idx.get(&(f.summary_idx, name.as_str())) {
                let edges = callers.get_mut(target)?;
                edges.push(idx);
            }
        }
    }
    while let Some((idx, cap)) = work.pop() {
        let (Some(f), Some(needed), Some(edges)) =
            (fns.get(idx), needed_per_fn.get_mut(idx), callers.get(idx))
        else { return None };
        if !f.already_has.contains(&cap) && needed.insert(cap) {
            work.extend(edges.iter().map(|&caller| (caller, cap)));
        }
    }

    // Map `(file_idx, fn_start)` -> newly added `CapParam`s (excluding already_has).
    let mut added_by_fn: BTreeMap<(usize, usize), BTreeSet<CapParam>> = BTreeMap::new();
    let mut added_by_free_name: BTreeMap<(usize, &str), BTreeSet<CapParam>> = BTreeMap::new();
    let mut added_by_method_name: BTreeMap<(usize, &str), BTreeSet<CapParam>> = BTreeMap::new();
    let mut added_by_ws_pub_fn: BTreeMap<(&str, &str), BTreeSet<CapParam>> = BTreeMap::new();
    for (needed, f) in needed_per_fn.iter().zip(&fns) {
        let added: BTreeSet<CapParam> =
            needed.difference(&f.already_has).copied().collect();
        if added.is_empty() {
            continue;
        }
        added_by_fn.insert((f.file_idx, f.fn_start), added.iter().copied().collect());
        if !f.is_method {
            if matches!(free_fn_idx.get(&(f.summary_idx, f.name.as_str())), Some(Some(_))) {
                added_by_free_name.insert((f.summary_idx, f.name.as_str()), added.iter().copied().collect());
            }
            if f.is_pub && matches!(ws_pub_fn_idx.get(&(f.crate_ident.as_str(), f.name.as_str())), Some(Some(_))) {
                added_by_ws_pub_fn.insert((f.crate_ident.as_str(), f.name.as_str()), added);
            }
        } else if matches!(method_idx.get(&(f.summary_idx, f.name.as_str())), Some(Some(_))) {
            added_by_method_name.insert((f.summary_idx, f.name.as_str()), added);
        }
    }

    if added_by_fn.is_empty() && typed_locals.is_empty() {
        return Some(0);
    }

    // 3. Emit signature edits + intra-crate & cross-crate call-site argument forwarding.
    let mut cross_crate_rewrites = 0usize;
    let mut staged = Vec::new();

    for (file_idx, (wf, imports)) in files.iter_mut().zip(&file_imports).enumerate() {
        let summary_idx = &wf.summary_idx;
        let crate_ident = &wf.crate_ident;
        let src = &mut wf.src;
        let Some(root) = super::parsed_source(src) else { continue };
        let mut edits: Vec<SpanEdit> = Vec::new();
        let mut needs_std_bridge = false;
        let shadowed = shadowed_names(&root);

        for node in root.syntax().descendants() {
            if let Some(stmt) = ast::LetStmt::cast(node.clone()) {
                let Some(ty) = stmt.ty() else { continue };
                let range = ty.syntax().text_range();
                if typed_locals.contains(&(file_idx, range.start())) {
                    if let Some((replacement, _)) = rewrite_owned_type(&ty.syntax().text().to_string(), "'_", &shadowed) {
                        edits.push(SpanEdit { start: range.start().into(), end: range.end().into(), replacement });
                    }
                }
            } else if node.kind() == SyntaxKind::FN {
                let Some(func) = ast::Fn::cast(node) else { continue };
                let fn_start: usize = func.syntax().text_range().start().into();
                let Some(added) = added_by_fn.get(&(file_idx, fn_start)) else { continue };
                let plist = func.param_list()?;
                let rparen = plist.r_paren_token()?;

                let mut alloc_lt: Option<String> = None;
                if added.contains(&CapParam::Alloc) || added.contains(&CapParam::Cx) {
                    let chosen_lt = pick_fresh_alloc_lifetime(&func);
                    let mut needs_lifetime = false;
                    let inputs = plist.params().filter_map(|param| param.ty()).filter(contains_cap_vector);
                    let output = func.ret_type().and_then(|ret| ret.ty());
                    for ty in inputs.chain(output) {
                        let raw = ty.syntax().text().to_string();
                        if let Some((replacement, stores_alloc)) = rewrite_owned_type(&raw, &chosen_lt, &shadowed) {
                            needs_lifetime |= stores_alloc;
                            let range = ty.syntax().text_range();
                            edits.push(SpanEdit { start: range.start().into(), end: range.end().into(), replacement });
                        }
                    }
                    if needs_lifetime {
                        let (pos, replacement) = if let Some(gpl) = func.generic_param_list() {
                            let pos = usize::from(gpl.l_angle_token()?.text_range().end());
                            let separator = if gpl.generic_params().next().is_some() { ", " } else { "" };
                            (pos, format!("{chosen_lt}{separator}"))
                        } else {
                            let pos = usize::from(func.name()?.syntax().text_range().end());
                            (pos, format!("<{chosen_lt}>"))
                        };
                        edits.push(SpanEdit { start: pos, end: pos, replacement });
                        alloc_lt = Some(chosen_lt);
                    }
                }

                let ins_pos: usize = rparen.text_range().start().into();
                let has_existing = plist.self_param().is_some() || plist.params().next().is_some();
                let decls: Vec<String> = added.iter().map(|c| c.param_decl(alloc_lt.as_deref())).collect();
                let has_trailing_comma = follows_comma(&rparen);
                let text = if !has_existing {
                    decls.join(", ")
                } else if has_trailing_comma {
                    format!(" {}, ", decls.join(", "))
                } else {
                    format!(", {}", decls.join(", "))
                };
                edits.push(SpanEdit { start: ins_pos, end: ins_pos, replacement: text });
            } else if node.kind() == SyntaxKind::CALL_EXPR {
                let Some(call) = ast::CallExpr::cast(node) else { continue };
                let Some(compact) = called_path(&call) else { continue };
                let cleaned = compact.strip_prefix("::").unwrap_or(&compact);
                let leaf = cleaned.rsplit("::").next().unwrap_or(cleaned);
                if let Some((prefix, _)) = cleaned.rsplit_once("::") {
                    let parent_seg = prefix.rsplit("::").next().unwrap_or(prefix);
                    if parent_seg.starts_with(|c: char| c.is_ascii_uppercase()) {
                        continue;
                    }
                }

                // Resolve either cross-crate (`other_crate::...::fn` or imported `use other_crate::fn`)
                // or intra-crate (`fn` / `mod::fn`).
                let first_seg = cleaned.split("::").next().unwrap_or("");
                let (callee_added, is_cross_crate) = if cleaned.contains("::")
                    && first_seg != crate_ident.as_str()
                    && known_crates.contains(first_seg)
                {
                    match added_by_ws_pub_fn.get(&(first_seg, leaf)) {
                        Some(a) => (Some(a), true),
                        None => (None, false),
                    }
                } else if !cleaned.contains("::") {
                    if let Some((target_crate, orig_fn)) = imports.get(leaf) {
                        match added_by_ws_pub_fn.get(&(target_crate.as_str(), orig_fn.as_str())) {
                            Some(a) => (Some(a), true),
                            None => (None, false),
                        }
                    } else {
                        (added_by_free_name.get(&(*summary_idx, leaf)), false)
                    }
                } else if matches!(first_seg, "crate" | "self" | "super")
                    || modules.contains(&(*summary_idx, first_seg.to_owned()))
                {
                    (added_by_free_name.get(&(*summary_idx, leaf)), false)
                } else {
                    (None, false)
                };

                let Some(callee_added) = callee_added else { continue };
                let arg_list = call.arg_list()?;
                let args_str = format_forwarded_args(call.syntax(), callee_added, file_idx, &added_by_fn, &mut needs_std_bridge)?;
                edits.push(argument_edit(&arg_list, args_str)?);
                if is_cross_crate {
                    cross_crate_rewrites = cross_crate_rewrites.saturating_add(1);
                }
            } else if node.kind() == SyntaxKind::METHOD_CALL_EXPR {
                let Some(mc) = ast::MethodCallExpr::cast(node) else { continue };
                let Some(mname_ref) = mc.name_ref() else { continue };
                let mname = mname_ref.text().to_string();
                let Some(callee_added) = added_by_method_name.get(&(*summary_idx, mname.as_str())) else { continue };
                let arg_list = mc.arg_list()?;
                let args_str = format_forwarded_args(mc.syntax(), callee_added, file_idx, &added_by_fn, &mut needs_std_bridge)?;
                edits.push(argument_edit(&arg_list, args_str)?);
            }
        }

        if !edits.is_empty() {
            let count = edits.len();
            let rewritten = try_apply_span_edits(src, edits)?;
            super::parsed_source(&rewritten)?;
            staged.push((src, *summary_idx, count, needs_std_bridge, rewritten));
        }
    }

    for (slot, summary_idx, count, needs_std_bridge, rewritten) in staged {
        *slot = rewritten;
        on_crate_edit(summary_idx, count, needs_std_bridge);
    }
    Some(cross_crate_rewrites)
}

// Binding syntax can contain comments, raw identifiers and destructuring.
// Use exactly the same names when deciding what to add and what to forward.
fn parameter_caps(func: &ast::Fn) -> BTreeSet<CapParam> {
    let mut caps = BTreeSet::new();
    let Some(params) = func.param_list() else { return caps };
    for pat in params.params().filter_map(|param| param.pat()) {
        for binding in pat.syntax().descendants().filter_map(ast::IdentPat::cast) {
            if let Some(name) = binding.name() {
                let ident = name.text();
                let ident = ident.strip_prefix("r#").unwrap_or(ident);
                for cap in [CapParam::Alloc, CapParam::Cx, CapParam::Clock, CapParam::Env, CapParam::Rng] {
                    if ident == cap.param_name() {
                        caps.insert(cap);
                    }
                }
            }
        }
    }
    caps
}

fn called_path(call: &ast::CallExpr) -> Option<String> {
    let ast::Expr::PathExpr(expr) = call.expr()? else { return None };
    let path = expr.path()?;
    let mut names = Vec::new();
    for segment in path.segments() {
        names.push(segment.name_ref()?.text().to_string());
    }
    Some(names.join("::"))
}

fn argument_edit(list: &ast::ArgList, args: String) -> Option<SpanEdit> {
    let close = list.r_paren_token()?;
    let pos: usize = close.text_range().start().into();
    let replacement = if list.args().next().is_none() {
        args
    } else if follows_comma(&close) {
        format!(" {args}, ")
    } else {
        format!(", {args}")
    };
    Some(SpanEdit { start: pos, end: pos, replacement })
}

fn format_forwarded_args(
    call_node: &syntax::SyntaxNode,
    callee_added: &BTreeSet<CapParam>,
    file_idx: usize,
    added_by_fn: &BTreeMap<(usize, usize), BTreeSet<CapParam>>,
    needs_std_bridge: &mut bool,
) -> Option<String> {
    let enclosing = call_node.ancestors().skip(1).find_map(ast::Fn::cast)?;
    let fn_start: usize = enclosing.syntax().text_range().start().into();
    let caller_is_threadable = is_threadable_fn(&enclosing);
    let caller_has_added = added_by_fn.get(&(file_idx, fn_start));

    let existing_params = parameter_caps(&enclosing);
    let mut args = Vec::with_capacity(callee_added.len().min(crate::MAX_INITIAL_CAPACITY));
    for &cap in callee_added {
        let in_scope = existing_params.contains(&cap)
            || (caller_is_threadable && caller_has_added.is_some_and(|s| s.contains(&cap)));
        if in_scope {
            args.push(cap.param_name());
        } else if !caller_is_threadable && cap == CapParam::Alloc {
            // Root boundary (`main` / `#[test]`): supply explicit global allocator handle.
            args.push("bstd::mem::Alloc::global()");
            *needs_std_bridge = true;
        } else {
            // Non-threadable caller missing a non-global capability: do not emit broken syntax.
            return None;
        }
    }
    Some(args.join(", "))
}

fn allocator_cap(arg: impl PartialEq<&'static str>) -> Option<CapParam> {
    if arg == "alloc" {
        Some(CapParam::Alloc)
    } else if arg == FRAME_ALLOC {
        Some(CapParam::Cx)
    } else {
        None
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "single-pass body scanner recording direct capability uses and intra/cross-crate callees"
)]
fn scan_body_caps_and_callees(
    body: &syntax::SyntaxNode,
    alloc_strategy: AllocStrategy,
    own_crate: &str,
    known_crates: &BTreeSet<String>,
    imports: &BTreeMap<String, (String, String)>,
    needed: &mut BTreeSet<CapParam>,
    free_callees: &mut BTreeSet<String>,
    cross_crate_callees: &mut BTreeSet<(String, String)>,
    method_callees: &mut BTreeSet<String>,
    on_typed_local: &mut impl FnMut(ast::Type),
) {
    // A plain local named after a capability is not evidence for adding a
    // parameter. A let binding takes effect only after its initializer.
    let mut locals = BTreeMap::new();
    for node in body.descendants() {
        // Don't bleed nested `fn` bodies into the outer function.
        if node.kind() == SyntaxKind::FN {
            continue;
        }
        if node.ancestors().skip(1).take_while(|a| *a != *body).any(|a| a.kind() == SyntaxKind::FN) {
            continue;
        }
        if let Some(stmt) = ast::LetStmt::cast(node.clone()) {
            if alloc_strategy != AllocStrategy::KeepAllocForNow {
                if let Some(ty) = stmt.ty() {
                    // Vector constructors no longer carry an allocator argument.
                    // Their element type can still contain allocator-owning fields.
                    if contains_cap_vector(&ty) {
                        on_typed_local(ty);
                    }
                }
            }
            if let (Some(pat), Some(scope)) = (stmt.pat(), node.parent()) {
                for binding in pat.syntax().descendants().filter_map(ast::IdentPat::cast) {
                    if let Some(name) = binding.name() {
                        if matches!(name.text(), "rng" | "env" | "clock" | "alloc" | "cx") {
                            locals.entry((scope.text_range().start(), name.text().to_owned()))
                                .or_insert(node.text_range().end());
                        }
                    }
                }
            }
            continue;
        }
        let is_local = |name: &str| {
            node.ancestors().filter(|scope| scope.kind() == SyntaxKind::STMT_LIST).any(|scope| {
                locals.get(&(scope.text_range().start(), name.to_owned()))
                    .is_some_and(|&end| end <= node.text_range().start())
            })
        };
        // A direct constructor can also change the allocator argument of
        // an explicit let type, even when the function already takes alloc.
        let mut record_alloc = |cap: Option<CapParam>| {
            let Some(cap) = cap else { return };
            if !is_local(cap.param_name()) {
                needed.insert(cap);
            }
            let parent = node.parent().and_then(|parent| {
                if parent.kind() == SyntaxKind::MACRO_EXPR { parent.parent() } else { Some(parent) }
            });
            if let Some(ty) = parent.and_then(ast::LetStmt::cast).and_then(|stmt| stmt.ty()) {
                on_typed_local(ty);
            }
        };
        if node.kind() == SyntaxKind::WITH_BINDING && alloc_strategy != AllocStrategy::KeepAllocForNow {
            if node.children().find_map(ast::Name::cast).is_some_and(|name| name.text() == "alloc") {
                if let Some(expr) = node.children().find_map(ast::Expr::cast) {
                    record_alloc(allocator_cap(expr.syntax().text()));
                }
            }
        } else if node.kind() == SyntaxKind::CALL_EXPR {
            let Some(call) = ast::CallExpr::cast(node.clone()) else { continue };
            let Some(compact) = called_path(&call) else { continue };
            let cleaned = compact.strip_prefix("::").unwrap_or(&compact);
            if cleaned.starts_with("bstd::vec::Vec::")
                || cleaned.starts_with("bstd::mem::String::")
                || cleaned.starts_with("bstd::boxed::Box::new_in")
                || cleaned.starts_with("bstd::boxed::Arc::new_in")
                || cleaned.starts_with("bstd::boxed::Rc::new_in")
                || cleaned.starts_with("bstd::map::BTreeMap::new_in")
                || cleaned.starts_with("bstd::set::BTreeSet::new_in")
                || cleaned.starts_with("bstd::map::Map::new")
                || cleaned.starts_with("bstd::set::Set::new")
            {
                if alloc_strategy != AllocStrategy::KeepAllocForNow {
                    if let Some(arg) = call.arg_list().and_then(|al| al.args().last()) {
                        if let ast::Expr::RecordExpr(record) = &arg {
                            if let Some(fields) = record.record_expr_field_list() {
                                for field in fields.fields() {
                                    if field.name_ref().is_some_and(|name| name.text() == "alloc") {
                                        if let Some(value) = field.expr() {
                                            record_alloc(allocator_cap(value.syntax().text()));
                                        }
                                    }
                                }
                            }
                        } else {
                            record_alloc(allocator_cap(arg.syntax().text()));
                        }
                    }
                }
                continue;
            }
            let leaf = cleaned.rsplit("::").next().unwrap_or(cleaned);
            let is_type_assoc = cleaned
                .rsplit_once("::")
                .is_some_and(|(pfx, _)| pfx.rsplit("::").next().unwrap_or(pfx).starts_with(|c: char| c.is_ascii_uppercase()));
            if !is_type_assoc && !leaf.is_empty() {
                let first_seg = cleaned.split("::").next().unwrap_or("");
                if cleaned.contains("::") && first_seg != own_crate && known_crates.contains(first_seg) {
                    cross_crate_callees.insert((first_seg.to_owned(), leaf.to_owned()));
                } else if !cleaned.contains("::") {
                    if let Some((target_crate, orig_fn)) = imports.get(leaf) {
                        cross_crate_callees.insert((target_crate.clone(), orig_fn.clone()));
                    } else {
                        free_callees.insert(leaf.to_owned());
                    }
                } else {
                    free_callees.insert(cleaned.to_owned());
                }
            }
        } else if node.kind() == SyntaxKind::METHOD_CALL_EXPR {
            let Some(mc) = ast::MethodCallExpr::cast(node.clone()) else { continue };
            let Some(mname_ref) = mc.name_ref() else { continue };
            let mname = mname_ref.text().to_string();
            if mname == "collect_in" {
                if alloc_strategy != AllocStrategy::KeepAllocForNow {
                    if let Some(arg) = mc.arg_list().and_then(|al| al.args().next()) {
                        record_alloc(allocator_cap(arg.syntax().text()));
                    }
                }
                continue;
            }
            if let Some(ast::Expr::PathExpr(recv)) = mc.receiver() {
                let rtxt = recv.syntax().text().to_string();
                let rtrim = rtxt.trim();
                if matches!(rtrim, "clock" | "rng" | "env") && is_local(rtrim) {
                    continue;
                }
                if rtrim == "clock" && matches!(mname.as_str(), "now" | "wall" | "after" | "sleep") {
                    needed.insert(CapParam::Clock);
                    continue;
                }
                if rtrim == "env" && matches!(mname.as_str(), "get" | "may_read" | "each") {
                    needed.insert(CapParam::Env);
                    continue;
                }
                if rtrim == "rng" {
                    needed.insert(CapParam::Rng);
                    continue;
                }
            }
            method_callees.insert(mname);
        } else if node.kind() == SyntaxKind::MACRO_CALL {
            let Some(mc) = ast::MacroCall::cast(node.clone()) else { continue };
            let mpath = mc.path().map(|p| p.syntax().text().to_string()).unwrap_or_default();
            let compact: String = mpath.chars().filter(|c| !c.is_whitespace()).collect();
            if compact == "bstd::mem::format_in" || compact == "bstd::vec::vec_in" {
                if let Some(tree) = mc.token_tree() {
                    let raw = tree.syntax().text().to_string();
                    let args = raw.get(1..).unwrap_or("").trim_start();
                    if let Some((arg, _)) = args.split_once([',', ';']) {
                        record_alloc(allocator_cap(arg.trim()));
                    }
                }
            }
        } else if node.kind() == SyntaxKind::PATH_EXPR {
            if node.text().to_string().trim() == "rng" && !is_local("rng") {
                needed.insert(CapParam::Rng);
            }
        }
    }
}

fn is_common_std_method(name: &str) -> bool {
    matches!(
        name,
        "new"
            | "default"
            | "len"
            | "is_empty"
            | "push"
            | "pop"
            | "get"
            | "get_mut"
            | "insert"
            | "remove"
            | "clear"
            | "extend"
            | "contains"
            | "clone"
            | "fmt"
            | "from"
            | "into"
            | "iter"
            | "iter_mut"
            | "into_iter"
            | "next"
            | "map"
            | "filter"
            | "collect"
            | "unwrap"
            | "expect"
            | "ok"
            | "err"
            | "as_str"
            | "as_bytes"
            | "as_slice"
            | "to_string"
            | "to_owned"
            | "to_vec"
            | "read"
            | "write"
            | "flush"
            | "eq"
            | "cmp"
            | "hash"
            | "drop"
    )
}
