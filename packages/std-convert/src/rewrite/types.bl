//! Allocator lifetimes in struct fields, inherent impls and function return types.

use alloc::{
    borrow::ToOwned,
    collections::BTreeSet,
    format,
    string::{String, ToString},
    vec,
    vec::Vec,
};

use syntax::{
    AstNode, SyntaxKind,
    ast::{self, HasGenericArgs, HasGenericParams, HasName},
};

use super::{
    edits::{SpanEdit, try_apply_span_edits},
    rules::{follows_comma, is_cfg_test_item, shadowed_names},
};

/// Named result of [`rewrite_struct_alloc_fields_into`] (`newtypes-and-named-returns`, rule 85).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct StructAllocStats {
    pub structs_changed: usize,
    pub edits_applied: usize,
}

/// Rewrite owned fields to Blaze packages. Only containers that store their allocator need
/// a lifetime on the struct and its inherent impls. A vector of bytes needs none.
///
/// Skips `#[repr(C)]`, `#[repr(transparent)]`, `Serialize`/`Deserialize`/`Copy` derives, structs
/// already carrying `'a` or an `Allocator` parameter, and `#[cfg(test)]` items.
/// Returns zero edits if the sink rejects the output.
pub fn rewrite_struct_alloc_fields_into(
    src: &str,
    out: &mut impl core::fmt::Write,
) -> StructAllocStats {
    let (rewritten, stats) = match struct_alloc_edits(src) {
        Some((text, stats)) => (Some(text), stats),
        None => (None, StructAllocStats::default()),
    };
    match out.write_str(rewritten.as_deref().unwrap_or(src)) {
        Ok(()) => stats,
        Err(_) => StructAllocStats::default(),
    }
}

fn struct_alloc_edits(src: &str) -> Option<(String, StructAllocStats)> {
    let root = super::parsed_source(src)?;
    let mut edits: Vec<SpanEdit> = Vec::new();
    let shadowed = shadowed_names(&root);
    let mut parameterized_structs = BTreeSet::new();
    let mut structs_changed = 0usize;

    // 1. Inspect structs and rewrite owned-heap fields + add `'a` lifetime param.
    for node in root.syntax().descendants() {
        let Some(st) = ast::Struct::cast(node) else { continue };
        let st_syn = st.syntax();
        if st_syn.ancestors().any(|a| is_cfg_test_item(&a)) || is_cfg_test_item(st_syn) {
            continue;
        }
        // Skip structs nested inside function bodies.
        if st_syn.ancestors().skip(1).any(|a| a.kind() == SyntaxKind::FN) {
            continue;
        }
        let Some(name_tok) = st.name() else { continue };
        let sname = name_tok.text().to_string();

        let attr_txt: String = st
            .syntax()
            .children()
            .filter(|c| c.kind() == SyntaxKind::ATTR)
            .map(|c| c.text().to_string())
            .collect();
        let attr_txt: String = attr_txt.chars().filter(|c| !c.is_whitespace()).collect();
        if attr_txt.contains("repr(")
            || attr_txt.contains("Serialize")
            || attr_txt.contains("Deserialize")
            || attr_txt.contains("Copy")
        {
            continue;
        }

        if let Some(gpl) = st.generic_param_list() {
            let gtxt = gpl.syntax().text().to_string();
            if gtxt.contains("'a") || gtxt.contains("Allocator") || gtxt.contains("Alloc") {
                continue;
            }
        }

        let Some(ast::FieldList::RecordFieldList(rfl)) = st.field_list() else {
            continue;
        };

        let lt = fresh_alloc_lifetime(core::iter::once(st_syn));
        let mut field_edits: Vec<SpanEdit> = Vec::new();
        let mut stores_alloc = false;
        for field in rfl.fields() {
            if let Some(ty) = field.ty() {
                let raw = ty.syntax().text().to_string();
                if let Some((rewritten, stored)) = rewrite_owned_type(&raw, &lt, &shadowed) {
                    stores_alloc |= stored;
                    let r = ty.syntax().text_range();
                    field_edits.push(SpanEdit {
                        start: r.start().into(),
                        end: r.end().into(),
                        replacement: rewritten,
                    });
                }
            }
        }
        if field_edits.is_empty() {
            continue;
        }
        structs_changed = structs_changed.checked_add(1)?;
        edits.extend(field_edits);
        if !stores_alloc {
            continue;
        }

        // Insert `'a` into struct's generic param list.
        if let Some(gpl) = st.generic_param_list() {
            if let Some(langle) = gpl.l_angle_token() {
                let pos: usize = langle.text_range().end().into();
                let has_any = gpl.generic_params().next().is_some();
                let rep = if has_any { format!("{lt}, ") } else { lt.clone() };
                edits.push(SpanEdit { start: pos, end: pos, replacement: rep });
            }
        } else {
            let pos: usize = name_tok.syntax().text_range().end().into();
            edits.push(SpanEdit { start: pos, end: pos, replacement: format!("<{lt}>") });
        }
        parameterized_structs.insert((st_syn.parent().map(|p| p.text_range().start()), sname));
    }

    if edits.is_empty() {
        return None;
    }

    // 2. Update matching inherent `impl` blocks in the same file (`impl Foo` -> `impl<'a> Foo<'a>`).
    for node in root.syntax().descendants() {
        let Some(imp) = ast::Impl::cast(node) else { continue };
        if imp.trait_().is_some() || imp.syntax().ancestors().any(|a| is_cfg_test_item(&a)) {
            continue;
        }
        let Some(ast::Type::PathType(self_ty)) = imp.self_ty() else { continue };
        let Some(path) = self_ty.path() else { continue };
        let Some(segment) = path.segment() else { continue };
        if path.qualifier().is_some() || segment.coloncolon_token().is_some() {
            continue;
        }
        let Some(name) = segment.name_ref() else { continue };
        let scope = imp.syntax().parent().map(|p| p.text_range().start());
        if !parameterized_structs.contains(&(scope, name.text().to_owned())) {
            continue;
        }
        let lt = fresh_alloc_lifetime(core::iter::once(imp.syntax()));
        if let Some(gpl) = imp.generic_param_list() {
            if let Some(langle) = gpl.l_angle_token() {
                let pos: usize = langle.text_range().end().into();
                let replacement = if gpl.generic_params().next().is_some() { format!("{lt}, ") } else { lt.clone() };
                edits.push(SpanEdit { start: pos, end: pos, replacement });
            }
        } else if let Some(impl_tok) = imp.impl_token() {
            let pos: usize = impl_tok.text_range().end().into();
            edits.push(SpanEdit { start: pos, end: pos, replacement: format!("<{lt}>") });
        }
        if let Some(list) = segment.generic_arg_list() {
            if let Some(open) = list.l_angle_token() {
                let pos: usize = open.text_range().end().into();
                edits.push(SpanEdit { start: pos, end: pos, replacement: format!("{lt}, ") });
            }
        } else {
            let pos: usize = name.syntax().text_range().end().into();
            edits.push(SpanEdit { start: pos, end: pos, replacement: format!("<{lt}>") });
        }
    }

    let edits_applied = edits.len();
    Some((try_apply_span_edits(src, edits)?, StructAllocStats { structs_changed, edits_applied }))
}

pub(super) fn pick_fresh_alloc_lifetime(func: &ast::Fn) -> String {
    let outer = func.syntax().ancestors().find_map(ast::Impl::cast)
        .and_then(|imp| imp.generic_param_list());
    fresh_alloc_lifetime(core::iter::once(func.syntax()).chain(outer.iter().map(|g| g.syntax())))
}

fn fresh_alloc_lifetime<'a>(scopes: impl Iterator<Item = &'a syntax::SyntaxNode>) -> String {
    let mut taken = BTreeSet::new();
    for scope in scopes {
        for token in scope.descendants_with_tokens().filter_map(|e| e.into_token()) {
            if token.kind() == SyntaxKind::LIFETIME_IDENT {
                taken.insert(token.text().to_string());
            }
        }
    }
    let mut candidate = "'a".to_owned();
    if taken.contains(&candidate) {
        candidate = "'alloc".to_owned();
        for index in 1..=taken.len() {
            if !taken.contains(&candidate) {
                break;
            }
            candidate = format!("'alloc{index}");
        }
    }
    candidate
}

/// Recursively rewrite an owned-heap return type (`String`, `Vec<T>`, `Box<T>`, `Arc<T>`, `Rc<T>`,
/// `BTreeMap<K, V>`, `BTreeSet<T>`, `HashMap<K, V>`, `HashSet<T>`, nested inside `Result`,
/// `Option`, tuples, etc.) into `runtime` types. Only stored allocators use `blaze_own::Alloc<lt>`.
/// Returns `None` if no heap container was rewritten.
pub fn rewrite_return_type_with_alloc(ty_text: &str, lt: &str) -> Option<String> {
    if !crate::source_fits(lt) {
        return None;
    }
    let lifetime = syntax::LexedStr::new(syntax::Edition::CURRENT, lt);
    if lifetime.len() != 1 || lifetime.kind(0) != SyntaxKind::LIFETIME_IDENT || lifetime.error(0).is_some() {
        return None;
    }
    rewrite_owned_type(ty_text, lt, &BTreeSet::new()).map(|(text, _)| text)
}

/// Return the rewritten type and whether it introduces the allocator lifetime.
pub(super) fn rewrite_owned_type(ty_text: &str, lt: &str, shadowed: &BTreeSet<String>) -> Option<(String, bool)> {
    // Parse a single type and walk only its owned type arguments. In particular,
    // commas inside const expressions, token trees and comments are never separators.
    const PREFIX: &str = "type Output = ";
    if !crate::source_fits(ty_text) || !crate::source_fits(lt) {
        return None;
    }
    let source = format!("{PREFIX}{ty_text};");
    let root = super::parsed_source(&source)?;
    let alias = root.syntax().children().find_map(ast::TypeAlias::cast)?;
    let ty = alias.ty()?;
    if ty.syntax().text().to_string() != ty_text.trim() {
        return None;
    }
    let mut pending = vec![ty];
    let mut lifetime_budget = super::MAX_EXPANSION_BYTES;
    let mut stores_alloc = false;
    let mut edits = Vec::new();
    while let Some(ty) = pending.pop() {
        if matches!(ty.syntax().kind(), SyntaxKind::TUPLE_TYPE | SyntaxKind::PAREN_TYPE) {
            pending.extend(ty.syntax().children().filter_map(ast::Type::cast));
            continue;
        }
        let ast::Type::PathType(pt) = ty else { continue };
        let path = pt.path()?;
        let segment = path.segment()?;
        let Some(name) = segment.name_ref() else { continue };
        let start = usize::from(path.syntax().text_range().start()).checked_sub(PREFIX.len())?;
        let end = usize::from(name.syntax().text_range().end()).checked_sub(PREFIX.len())?;
        let head = ty_text.get(start..end)?;
        if !head.contains("::") && (shadowed.contains(head) || shadowed.contains("*")) {
            continue;
        }
        let Some(list) = segment.generic_arg_list() else {
            if matches!(head, "String" | "std::string::String" | "alloc::string::String") {
                stores_alloc = true;
                lifetime_budget = lifetime_budget.checked_sub(lt.len())?;
                edits.push(SpanEdit {
                    start,
                    end,
                    replacement: format!("blaze_own::String<blaze_own::Alloc<{lt}>>"),
                });
            }
            continue;
        };
        let mut arity = 0usize;
        for arg in list.generic_args() {
            arity = arity.checked_add(1)?;
            if let ast::GenericArg::TypeArg(arg) = arg {
                pending.push(arg.ty()?);
            }
        }
        let (target, hash) = match (head, arity) {
            ("Vec" | "std::vec::Vec" | "alloc::vec::Vec", 1) => {
                edits.push(SpanEdit { start, end, replacement: "blaze_own::cap::Vec".to_owned() });
                continue;
            }
            ("Box" | "std::boxed::Box" | "alloc::boxed::Box", 1) => ("blaze_own::Box", ""),
            // Pass A may already have mapped the qualified type. Match only
            // the original arity so an explicit allocator is never duplicated.
            ("Arc" | "std::sync::Arc" | "alloc::sync::Arc" | "blaze_own::Arc", 1) => ("blaze_own::Arc", ""),
            ("Rc" | "std::rc::Rc" | "alloc::rc::Rc" | "blaze_own::Rc", 1) => ("blaze_own::Rc", ""),
            ("BTreeMap" | "std::collections::BTreeMap" | "alloc::collections::BTreeMap" | "blaze_own::BTreeMap", 2) => {
                ("blaze_own::BTreeMap", "")
            }
            ("BTreeSet" | "std::collections::BTreeSet" | "alloc::collections::BTreeSet" | "blaze_own::BTreeSet", 1) => {
                ("blaze_own::BTreeSet", "")
            }
            ("HashMap" | "std::collections::HashMap" | "FxHashMap" | "blaze_hash::HashMap", 2) => {
                ("blaze_hash::Map", "blaze_hash::FixedState, ")
            }
            ("HashSet" | "std::collections::HashSet" | "FxHashSet" | "blaze_hash::HashSet", 1) => {
                ("blaze_hash::Set", "blaze_hash::FixedState, ")
            }
            _ => continue,
        };
        stores_alloc = true;
        lifetime_budget = lifetime_budget.checked_sub(lt.len())?;
        let close = list.r_angle_token()?;
        let pos = usize::from(close.text_range().start()).checked_sub(PREFIX.len())?;
        let separator = if follows_comma(&close) { " " } else { ", " };
        edits.push(SpanEdit { start, end, replacement: target.to_owned() });
        edits.push(SpanEdit {
            start: pos,
            end: pos,
            replacement: format!("{separator}{hash}blaze_own::Alloc<{lt}>"),
        });
    }
    if edits.is_empty() {
        return None;
    }
    Some((try_apply_span_edits(ty_text, edits)?, stores_alloc))
}
