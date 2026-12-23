//! File-local Rust rewrites and AST predicates shared by the workspace passes.

use alloc::{
    borrow::ToOwned,
    collections::{BTreeMap, BTreeSet},
    format,
    string::{String, ToString},
    vec::Vec,
};

use syntax::{
    AstNode, AstToken, SourceFile, SyntaxKind,
    ast::{self, HasArgList, HasGenericArgs, HasName},
};

use super::edits::{SpanEdit, try_apply_span_edits};
use crate::{analyze::compact_path, catalog::is_std_core_leaf, questions::AllocStrategy};

/// Map a single leaf path under `std::` for `#![no_std]` foundation crates (`core` + `alloc`,
/// without pulling in `runtime` so crates below `runtime` never create circular dependencies).
pub fn map_std_leaf_no_std_core(rest: &str) -> (&'static str, String) {
    let mod_name = rest.split("::").next().unwrap_or("");
    if path_under(rest, "borrow::Cow") || path_under(rest, "borrow::ToOwned") {
        return ("alloc", rest.to_owned());
    }
    if is_std_core_leaf(mod_name, rest) {
        return ("core", rest.to_owned());
    }
    if path_under(rest, "sync::atomic") || path_under(rest, "time::Duration") {
        return ("core", rest.to_owned());
    }
    // std::alloc also exports System and the process-wide hook APIs.
    // An import of the module or a glob cannot prove those are unused.
    if matches!(rest.split_once("::"), Some(("alloc", tail)) if matches!(
        tail.split("::").next(),
        Some("alloc" | "alloc_zeroed" | "dealloc" | "realloc" | "handle_alloc_error"
            | "AllocError" | "Allocator" | "Global" | "GlobalAlloc" | "Layout" | "LayoutError")
    ))
        || rest.starts_with("boxed::")
        || rest.starts_with("string::")
        || path_under(rest, "vec")
        || rest.starts_with("rc::")
        || path_under(rest, "sync::Arc")
        || path_under(rest, "sync::Weak")
        || path_under(rest, "collections::BTreeMap")
        || path_under(rest, "collections::BTreeSet")
        || path_under(rest, "collections::VecDeque")
        || path_under(rest, "collections::BinaryHeap")
        || path_under(rest, "collections::btree_map")
        || path_under(rest, "collections::btree_set")
        || path_under(rest, "collections::vec_deque")
        || rest == "format"
    {
        return ("alloc", rest.to_owned());
    }
    ("std", rest.to_owned())
}

/// Only match complete path components. A longer identifier sharing a prefix
/// with a known type does not necessarily live in the same target module.
fn path_under(path: &str, prefix: &str) -> bool {
    path == prefix || path.strip_prefix(prefix).is_some_and(|tail| tail.starts_with("::"))
}

fn map_path(path: &str, strategy: Option<AllocStrategy>, rewrites: &[(&str, &str)], budget: &mut Option<usize>) -> (String, bool, bool) {
    let (absolute, bare) = match path.strip_prefix("::") {
        Some(rest) => ("::", rest),
        None => ("", path),
    };
    if let Some(rest) = bare.strip_prefix("std::") {
        let (target, mapped) = match strategy {
            None => map_std_leaf_no_std_core(rest),
            Some(AllocStrategy::KeepAllocForNow) if rest.starts_with("collections::")
                || path_under(rest, "sync::Arc") || path_under(rest, "rc::Rc") => ("std", rest.to_owned()),
            Some(_) => map_std_leaf(rest),
        };
        return (format!("{absolute}{target}::{mapped}"), target == "std", target == "alloc");
    }
    if strategy.is_none() && bare.starts_with("alloc::") {
        return (path.to_owned(), false, true);
    }
    // Treat destinations as terminal, including same-crate moves such as
    // foo:: -> foo::bar::. Otherwise each pass can add another segment.
    if rewrites.iter().any(|&(_, new)| {
        !new.is_empty() && (path_under(bare, new) || (new.ends_with("::") && bare.starts_with(new)))
    }) {
        return (path.to_owned(), bare == "std", false);
    }
    for &(old, new) in rewrites {
        let Some(tail) = bare.strip_prefix(old) else { continue };
        if !old.is_empty() && (tail.is_empty() || tail.starts_with("::") || old.ends_with("::")) {
            *budget = budget.and_then(|left| left.checked_sub(new.len().saturating_sub(old.len())));
            if budget.is_none() {
                return (path.to_owned(), true, false);
            }
            return (format!("{absolute}{new}{tail}"), false, false);
        }
    }
    (path.to_owned(), bare == "std", false)
}

/// Own the entire use tree, including the non-std siblings. A child path
/// in a use tree is relative to its parent and must never be edited alone.
fn rewrite_use(
    item: &ast::Use,
    strategy: Option<AllocStrategy>,
    rewrites: &[(&str, &str)],
    budget: &mut Option<usize>,
    edits: &mut Vec<SpanEdit>,
) -> (bool, bool) {
    let Some(tree) = item.use_tree() else { return (true, false) };
    let raw = tree.syntax().text().to_string();
    // Splitting cannot preserve the attachment of comments or the type-only
    // namespace of a grouped self import. Leave these imports intact.
    if raw.contains("/*") || raw.contains("//")
        || tree.syntax().descendants().any(|n| n.kind() == SyntaxKind::NAME_REF && n.text().to_string() == "self")
        || tree.syntax().descendants().filter_map(ast::UseTreeList::cast).any(|l| l.use_trees().next().is_none())
    {
        // Both passes inspect the remaining identifiers after editing. A
        // comment on an untouched import is not evidence of a std dependency.
        return (false, false);
    }
    let mut leaves = Vec::new();
    flatten_use_tree("", &tree, &mut leaves);
    let mut remaining = false;
    let mut alloc = false;
    let mut changed = false;
    let mut groups: BTreeMap<&str, Vec<String>> = BTreeMap::new();
    let mut targets = Vec::new();
    for leaf in &leaves {
        let (path, alias) = match leaf.split_once(" as ") {
            Some((p, a)) => (p, Some(a)),
            None => (leaf.as_str(), None),
        };
        let (mut mapped, std, needs_alloc) = if matches!(strategy, Some(AllocStrategy::ExplicitAllocHandle | AllocStrategy::CxFrameScratch))
            && matches!(path.trim_start_matches("::"), "std::vec::Vec" | "alloc::vec::Vec")
        {
            // Aliases are shadowed at use sites. Replacing just the import
            // could leave e.g. Buf<T, A> referring to a one-parameter Vec.
            if alias.is_some() {
                (path.to_owned(), path.trim_start_matches("::").starts_with("std::"), false)
            } else {
                ("blaze_own::cap::Vec".to_owned(), false, false)
            }
        } else {
            map_path(path, strategy, rewrites, budget)
        };
        remaining |= std;
        alloc |= needs_alloc;
        changed |= mapped != path;
        let old_name = path.rsplit("::").next().unwrap_or(path);
        if alias.is_some() || mapped.rsplit("::").next() != Some(old_name) {
            mapped.push_str(" as ");
            mapped.push_str(alias.unwrap_or(old_name));
        }
        targets.push(mapped);
    }
    if changed {
        // Only split plain private imports. Attributes, docs and visibility
        // belong to the original item and must cover all its branches.
        let replacement = if let [only] = targets.as_slice() {
            only.clone()
        } else if item.syntax().text().to_string() == format!("use {raw};")
            && targets.iter().all(|t| !t.starts_with("::") && t.contains("::"))
        {
            for target in &targets {
                let Some((root, tail)) = target.split_once("::") else { return (true, false) };
                groups.entry(root).or_default().push(tail.to_owned());
            }
            groups.into_iter().map(|(root, items)| {
                if let [only] = items.as_slice() { format!("{root}::{only}") }
                else { format!("{root}::{{{}}}", items.join(", ")) }
            }).collect::<Vec<_>>().join(";\nuse ")
        } else {
            format!("{{{}}}", targets.join(", "))
        };
        let range = tree.syntax().text_range();
        edits.push(SpanEdit { start: range.start().into(), end: range.end().into(), replacement });
    }
    (remaining, alloc)
}

fn is_editable_path(node: &syntax::SyntaxNode) -> bool {
    !node.parent().is_some_and(|p| p.kind() == SyntaxKind::PATH)
        && !node.ancestors().any(|a| matches!(a.kind(), SyntaxKind::USE | SyntaxKind::ATTR | SyntaxKind::MACRO_CALL))
}

/// Replace only the matched names. Generic arguments have their own paths,
/// and are visited independently with disjoint ranges.
fn rewrite_path(
    path: &ast::Path,
    src: &str,
    strategy: Option<AllocStrategy>,
    rewrites: &[(&str, &str)],
    budget: &mut Option<usize>,
    edits: &mut Vec<SpanEdit>,
) -> (bool, bool) {
    let mut names = Vec::new();
    for seg in path.segments() {
        let Some(name) = seg.name_ref() else { break };
        names.push(name);
        if seg.generic_arg_list().is_some() || seg.parenthesized_arg_list().is_some() {
            break;
        }
    }
    let Some(first) = names.first() else { return (false, false) };
    let parts: Vec<_> = names.iter().map(|n| n.text().to_string()).collect();
    let head = parts.join("::");
    let (mapped, remaining, alloc) = map_path(&head, strategy, rewrites, budget);
    if head != mapped {
        let mut target: Vec<_> = mapped.split("::").collect();
        let mut names_rev = names.iter().rev();
        let Some(mut last) = names_rev.next() else { return (true, false) };
        for part in parts.iter().rev() {
            if target.len() <= 1 || target.last().copied() != Some(part.as_str()) {
                break;
            }
            let Some(next) = names_rev.next() else { break };
            last = next;
            target.pop();
        }
        let start: usize = first.syntax().text_range().start().into();
        let end: usize = last.syntax().text_range().end().into();
        if src.get(start..end).map_or(true, |text| text.contains('/')) {
            return (true, false);
        }
        edits.push(SpanEdit { start, end, replacement: target.join("::") });
    }
    (remaining, alloc)
}

/// Inspect identifier tokens in the final text, including opaque macro
/// arguments and attributes. A string or comment spelling std is harmless.
fn has_std_tokens(root: &SourceFile) -> bool {
    root.syntax().descendants_with_tokens().filter_map(|e| e.into_token()).any(|t| {
        t.kind() == SyntaxKind::IDENT && matches!(t.text(), "std" | "r#std")
            && !t.parent().is_some_and(|p| p.ancestors().any(|a| is_cfg_test_item(&a)))
    })
}

// Also cover path overrides nested in cfg_attr, ignoring doc text and comments.
fn parent_path_attribute(node: &syntax::SyntaxNode) -> bool {
    let Some(attr) = ast::Attr::cast(node.clone()) else { return false };
    for meta in attr.skip_cfg_attrs() {
        if !matches!(meta.simple_name().as_deref(), Some("path" | "r#path")) {
            continue;
        }
        let ast::Meta::KeyValueMeta(pair) = meta else { continue };
        let Some(ast::Expr::Literal(expr)) = pair.expr() else { return true };
        let Some(literal) = expr.syntax().first_token().and_then(ast::String::cast) else { return true };
        let Ok(path) = literal.value() else { return true };
        if path.split(['/', '\\']).any(|component| component == "..") {
            return true;
        }
    }
    false
}

/// Rewrite one Rust source file to `#![no_std]` (`core::` + `alloc::`), preserving whitespace
/// inside generic arguments and splitting grouped `use std::{...};` imports cleanly.
/// Returns `(rewritten_source, edits_applied, has_remaining_std_use, needs_alloc_extern)`.
pub fn rewrite_rust_no_std_core(src: &str) -> (String, usize, bool, bool) {
    let mut edits = Vec::new();
    let mut has_remaining_std = false;
    let mut budget = Some(super::MAX_EXPANSION_BYTES);
    let mut needs_alloc = false;
    let Some(root) = super::parsed_source(src) else {
        return (src.to_owned(), 0, true, false);
    };
    let mut alloc_prelude_needed: BTreeSet<&'static str> = BTreeSet::new();
    let mut existing_imports: BTreeSet<String> = BTreeSet::new();
    let local_defs = shadowed_names(&root);
    if local_defs.contains("std") || local_defs.contains("*") {
        return (src.to_owned(), 0, true, false);
    }

    for node in root.syntax().descendants() {
        if node.ancestors().any(|a| is_cfg_test_item(&a)) {
            continue;
        }
        if let Some(tree) = ast::Use::cast(node).and_then(|u| u.use_tree()) {
            let mut leaves = Vec::new();
            flatten_use_tree("", &tree, &mut leaves);
            for leaf in leaves {
                if let Some(id) = leaf.rsplit("::").next().and_then(|p| p.split(" as ").last()) {
                    existing_imports.insert(id.trim().to_owned());
                }
            }
        }
    }

    for node in root.syntax().descendants() {
        if node.ancestors().any(|a| is_cfg_test_item(&a)) {
            continue;
        }
        if node.kind() == SyntaxKind::ATTR {
            has_remaining_std |= parent_path_attribute(&node);
        } else if let Some(item) = ast::Use::cast(node.clone()) {
            let (remaining, alloc) = rewrite_use(&item, None, &[], &mut budget, &mut edits);
            has_remaining_std |= remaining;
            needs_alloc |= alloc;
        } else if let Some(path) = ast::Path::cast(node.clone()) {
            if !is_editable_path(&node) {
                continue;
            }
            let (remaining, alloc) = rewrite_path(&path, src, None, &[], &mut budget, &mut edits);
            has_remaining_std |= remaining;
            needs_alloc |= alloc;
            if let Some(name) = path.first_segment().and_then(|s| s.name_ref()) {
                let name = name.text().to_string();
                let first_seg = name.as_str();
                if !existing_imports.contains(first_seg) && !local_defs.contains(first_seg) {
                    let import = match first_seg {
                        "Vec" => "vec::Vec",
                        "String" => "string::String",
                        "Box" => "boxed::Box",
                        "ToOwned" => "borrow::ToOwned",
                        "ToString" => "string::ToString",
                        _ => continue,
                    };
                    needs_alloc = true;
                    alloc_prelude_needed.insert(import);
                }
            }
        } else if let Some(mc) = ast::MethodCallExpr::cast(node.clone()) {
            let m = mc.name_ref().map(|n| n.text().to_string()).unwrap_or_default();
            if m == "to_owned" && !existing_imports.contains("ToOwned") {
                needs_alloc = true;
                alloc_prelude_needed.insert("borrow::ToOwned");
            } else if m == "to_string" && !existing_imports.contains("ToString") {
                needs_alloc = true;
                alloc_prelude_needed.insert("string::ToString");
            }
        } else if let Some(mc) = ast::MacroCall::cast(node.clone()) {
            let Some(path) = mc.path() else { continue };
            let mname = compact_path(path.syntax());
            let leaf = mname.trim_start_matches("::");
            needs_alloc |= leaf.starts_with("alloc::");
            if matches!(leaf, "std::format" | "std::vec") {
                let (remaining, alloc) = rewrite_path(&path, src, None, &[], &mut budget, &mut edits);
                has_remaining_std |= remaining;
                needs_alloc |= alloc;
                continue;
            }
            if !existing_imports.contains(leaf) && !local_defs.contains(leaf) {
                if matches!(leaf, "format" | "vec") {
                    needs_alloc = true;
                    alloc_prelude_needed.insert(if leaf == "format" { "format" } else { "vec" });
                } else if matches!(leaf, "println" | "eprintln" | "print" | "eprint" | "thread_local" | "dbg") {
                    has_remaining_std = true;
                }
            }
        } else if let Some(e) = ast::ExternCrate::cast(node) {
            has_remaining_std |= e.name_ref().is_some_and(|n| n.text().to_string() == "std");
        }
    }

    let mut count = edits.len();
    let Some(mut rewritten) = try_apply_span_edits(src, edits) else {
        return (src.to_owned(), 0, true, false);
    };

    let Some(updated) = super::parsed_source(&rewritten) else { return (src.to_owned(), 0, true, false) };
    has_remaining_std |= has_std_tokens(&updated);
    // Imports in the file root are not visible inside inline modules.
    if !alloc_prelude_needed.is_empty()
        && root.syntax().descendants().filter_map(ast::Module::cast)
            .any(|m| m.item_list().is_some() && !is_cfg_test_item(m.syntax()))
    {
        has_remaining_std = true;
    }
    // Inject missing `alloc` prelude imports cleanly right after inner attributes / doc comments!
    if !has_remaining_std && !alloc_prelude_needed.is_empty() {
        let items: Vec<&str> = alloc_prelude_needed.into_iter().collect();
        let use_line = if let [only] = items.as_slice() {
            format!("use alloc::{only};\n")
        } else {
            format!("use alloc::{{{}}};\n", items.join(", "))
        };
        let pos = after_header_insert_pos(&updated, &rewritten);
        let (Some(before), Some(after)) = (rewritten.get(..pos), rewritten.get(pos..)) else {
            return (src.to_owned(), 0, true, false);
        };
        let mut with_use = before.to_owned();
        if pos != 0 && !with_use.ends_with('\n') {
            with_use.push('\n');
        }
        with_use.push_str(&use_line);
        with_use.push_str(after);
        rewritten = with_use;
        count = count.saturating_add(1);
    }

    (rewritten, count, has_remaining_std, needs_alloc)
}

fn after_header_insert_pos(root: &SourceFile, src: &str) -> usize {
    for node in root.syntax().children() {
        if ast::Attr::cast(node.clone()).is_some_and(|a| a.excl_token().is_some())
            || ast::DocComment::cast(node.clone()).is_some_and(|d| d.kind().is_inner())
        {
            continue;
        }
        return node.text_range().start().into();
    }
    src.len()
}

pub(super) fn is_cfg_test_item(node: &syntax::SyntaxNode) -> bool {
    if !matches!(
        node.kind(),
        SyntaxKind::MODULE
            | SyntaxKind::USE
            | SyntaxKind::FN
            | SyntaxKind::IMPL
            | SyntaxKind::MACRO_CALL
            | SyntaxKind::STRUCT
            | SyntaxKind::ENUM
            | SyntaxKind::STATIC
            | SyntaxKind::CONST
    ) {
        return false;
    }
    for attr in node.children().filter_map(ast::Attr::cast) {
        if attr.path().and_then(|path| path.segment()).and_then(|seg| seg.name_ref())
            .is_some_and(|name| name.text() == "test")
            || compact_path(attr.syntax()) == "#[cfg(test)]"
        {
            return true;
        }
    }
    false
}

/// Insert `#![no_std]`, `#![forbid(unsafe_code)]` and optional `extern crate alloc;` after
/// leading crate doc comments (`//!`) and inner attributes (`#![...]`).
pub fn insert_no_std_header(lib_src: &str, add_extern_alloc: bool) -> String {
    let Some(root) = super::parsed_source(lib_src) else { return lib_src.to_owned() };
    if root.syntax().descendants_with_tokens().any(|item| item.kind() == SyntaxKind::UNSAFE_KW)
        || super::modern_source_issue(&root).is_some()
    {
        return lib_src.to_owned();
    }
    let mut already_no_std = false;
    let mut forbidden = false;
    let mut edits = Vec::new();
    for attr in root.syntax().children().filter_map(ast::Attr::cast) {
        match compact_path(attr.syntax()).as_str() {
            "#![no_std]" => already_no_std = true,
            "#![forbid(unsafe_code)]" | "#![forbid(unsafe_code,)]" => forbidden = true,
            "#![cfg_attr(not(test),no_std)]" | "#![cfg_attr(not(test),no_std,)]" => {
                let range = attr.syntax().text_range();
                edits.push(SpanEdit {
                    start: range.start().into(),
                    end: range.end().into(),
                    replacement: super::comments_from(attr.syntax(), range.start()),
                });
            }
            _ => {}
        }
    }
    let already_alloc = root.syntax().children().filter_map(ast::ExternCrate::cast).any(|e| {
        e.rename().is_none() && e.name_ref().is_some_and(|name| name.text().to_string() == "alloc")
    });
    if edits.is_empty() && already_no_std && forbidden && (!add_extern_alloc || already_alloc) {
        return lib_src.to_owned();
    }
    let pos = after_header_insert_pos(&root, lib_src);
    let Some(before) = lib_src.get(..pos) else { return lib_src.to_owned() };
    let mut out = String::new();
    if !before.is_empty() && !before.ends_with('\n') {
        out.push('\n');
    }
    if !already_no_std {
        out.push_str("#![no_std]\n");
    }
    if !forbidden {
        out.push_str("#![forbid(unsafe_code)]\n");
    }
    if add_extern_alloc && !already_alloc {
        out.push_str("extern crate alloc;\n");
    }
    edits.push(SpanEdit { start: pos, end: pos, replacement: out });
    super::apply_span_edits(lib_src, edits)
}

/// Map a single leaf path under `std::` (e.g. `mem::swap`, `collections::HashMap`, `fs::read`)
/// into its `(target_root, leaf_path)` (`"core"`, `"runtime"`, or `"std"` if still std-only).
fn map_std_leaf(rest: &str) -> (&'static str, String) {
    let mod_name = rest.split("::").next().unwrap_or("");
    if is_std_core_leaf(mod_name, rest) {
        return ("core", rest.to_owned());
    }
    if path_under(rest, "sync::atomic") || path_under(rest, "time::Duration") {
        return ("core", rest.to_owned());
    }
    match rest {
        "collections::HashMap" => ("blaze_hash", "HashMap".to_owned()),
        "collections::HashSet" => ("blaze_hash", "HashSet".to_owned()),
        "collections::BTreeMap" => ("blaze_own", "BTreeMap".to_owned()),
        "collections::BTreeSet" => ("blaze_own", "BTreeSet".to_owned()),
        "time::Instant" => ("blaze_runtime", "clock::Instant".to_owned()),
        "sync::Arc" => ("blaze_own", "Arc".to_owned()),
        "rc::Rc" => ("blaze_own", "Rc".to_owned()),
        // In particular, runtime locks have different acquisition and poisoning contracts.
        _ => ("std", rest.to_owned()),
    }
}

/// Flatten a `use` tree into individual `(full_path, alias)` leaves so grouped `use std::{...};`
/// imports can be cleanly partitioned into `core::`, `blaze_own::`, and remaining `std::`.
pub(super) fn flatten_use_tree(prefix: &str, tree: &ast::UseTree, out: &mut Vec<String>) {
    let mut pending = alloc::vec![(alloc::rc::Rc::new(prefix.to_owned()), tree.clone())];
    while let Some((prefix, tree)) = pending.pop() {
        let seg = tree.path().map(|p| compact_path(p.syntax()));
        let combined = match (prefix.is_empty(), seg.as_deref()) {
            (true, Some(s)) => s.to_owned(),
            (false, Some("self")) => prefix.as_str().to_owned(),
            (false, Some(s)) => format!("{prefix}::{s}"),
            (_, None) => prefix.as_str().to_owned(),
        };
        if let Some(list) = tree.use_tree_list() {
            let children: Vec<_> = list.use_trees().collect();
            let parent = alloc::rc::Rc::new(combined);
            pending.extend(children.into_iter().rev().map(|child| (parent.clone(), child)));
        } else {
            let mut leaf = combined;
            if tree.star_token().is_some() {
                if !leaf.is_empty() {
                    leaf.push_str("::*");
                }
            }
            if let Some(rename) = tree.rename() {
                let alias = rename.name().map(|n| n.text().to_string()).unwrap_or_else(|| "_".to_owned());
                leaf.push_str(" as ");
                leaf.push_str(&alias);
            }
            if !leaf.is_empty() {
                out.push(leaf);
            }
        }
    }
}

/// File-wide conservative guard. A local definition, alias or foreign glob
/// prevents us proving the meaning of an otherwise familiar bare name.
pub(super) fn shadowed_names(root: &SourceFile) -> BTreeSet<String> {
    shadows(root, false)
}

/// A legacy import permits diagnostics, but never authorizes replacing a
/// one-argument constructor as if the name came from the std prelude.
pub(crate) fn migration_shadows(root: &SourceFile) -> BTreeSet<String> {
    shadows(root, true)
}

fn shadows(root: &SourceFile, diagnose: bool) -> BTreeSet<String> {
    let mut shadowed = BTreeSet::new();
    for node in root.syntax().descendants() {
        if node.ancestors().any(|a| is_cfg_test_item(&a)) {
            continue;
        }
        if node.kind() == SyntaxKind::NAME {
            shadowed.insert(node.text().to_string().trim_start_matches("r#").to_owned());
        } else if let Some(tree) = ast::Use::cast(node).and_then(|u| u.use_tree()) {
            let mut leaves = Vec::new();
            flatten_use_tree("", &tree, &mut leaves);
            for leaf in leaves {
                let path = leaf.trim_start_matches("::");
                if let Some((_, alias)) = path.split_once(" as ") {
                    shadowed.insert(alias.trim_start_matches("r#").to_owned());
                } else if diagnose && path.rsplit_once("::").is_some_and(|(owner, name)| {
                    matches!(owner, "blaze_own")
                        && matches!(name, "Vec" | "FrameVec" | "UnmanagedVec" | "RegionVec")
                }) {
                    continue;
                } else if !path.starts_with("std::") && !path.starts_with("alloc::") && !path.starts_with("rand::")
                    && !matches!(path, "blaze_own::cap::Vec" | "blaze_hash::HashMap" | "blaze_hash::HashSet" | "blaze_own::BTreeMap"
                        | "blaze_own::BTreeSet" | "blaze_own::Arc" | "blaze_own::Rc")
                {
                    if let Some(name) = path.rsplit("::").next() {
                        shadowed.insert(name.trim_start_matches("r#").to_owned());
                    }
                }
            }
        }
    }
    shadowed
}

/// Preserve an explicit element type without accepting an allocator argument.
fn vector_element(src: &str, path: &ast::Path) -> Option<(usize, ast::Type)> {
    let seg = path.segment()?;
    let start = usize::from(path.syntax().text_range().start());
    let end = usize::from(seg.name_ref()?.syntax().text_range().end());
    if !matches!(src.get(start..end)?, "Vec" | "std::vec::Vec" | "alloc::vec::Vec" | "::std::vec::Vec" | "::alloc::vec::Vec") {
        return None;
    }
    let list = seg.generic_arg_list()?;
    let mut args = list.generic_args();
    let ast::GenericArg::TypeArg(arg) = args.next()? else { return None };
    if args.next().is_some() {
        return None;
    }
    Some((end, arg.ty()?))
}

/// Migrate both sides of a direct factory together. A caller-provided allocator
/// expression, a stored local or an alternate return needs ownership analysis.
fn vector_factory(func: &ast::Fn, src: &str, shadowed: &BTreeSet<String>) -> Option<[SpanEdit; 2]> {
    let ast::Type::PathType(output) = func.ret_type()?.ty()? else { return None };
    let path = output.path()?;
    if !crate::analyze::legacy_vector(&path, shadowed) || !is_threadable_fn(func) {
        return None;
    }
    let owner = compact_path(path.qualifier()?.syntax());
    if !matches!(owner.as_str(), "blaze_own")
        || shadowed.contains("blaze_own")
    {
        return None;
    }
    let segment = path.segment()?;
    if segment.name_ref()?.text() != "Vec" {
        return None;
    }
    let list = segment.generic_arg_list()?;
    let mut generics = list.generic_args();
    let ast::GenericArg::TypeArg(element) = generics.next()? else { return None };
    let ast::GenericArg::TypeArg(handle) = generics.next()? else { return None };
    let ast::Type::PathType(handle_ty) = handle.ty()? else { return None };
    let handle_path = handle_ty.path()?;
    let handle = compact_path(handle.syntax());
    if handle_path.segment()?.name_ref()?.text() != "Alloc"
        || !matches!(compact_path(handle_path.qualifier()?.syntax()).as_str(), "blaze_own" | "blaze_own::cap")
        || !func.param_list()?.params().any(|param| {
            param.pat().is_some_and(|pat| compact_path(pat.syntax()) == "alloc")
                && param.ty().is_some_and(|ty| compact_path(ty.syntax()) == handle)
        })
    {
        return None;
    }
    let body = func.body()?;
    if body.statements().next().is_some() {
        return None;
    }
    let ast::Expr::CallExpr(call) = body.tail_expr()? else { return None };
    let ast::Expr::PathExpr(callee) = call.expr()? else { return None };
    let constructor = compact_path(callee.syntax());
    let (receiver, method) = constructor.rsplit_once("::")?;
    if receiver != format!("{owner}::Vec") {
        return None;
    }
    let arguments = call.arg_list()?;
    let mut args = arguments.args();
    let replacement = match method {
        "new_in" => "blaze_own::cap::Vec::new()".to_owned(),
        "with_capacity_in" => {
            let size = args.next()?;
            if !matches!(size, ast::Expr::Literal(_) | ast::Expr::PathExpr(_)) {
                return None;
            }
            format!("with alloc = alloc {{ blaze_own::cap::Vec::with_capacity({}) }}", size.syntax().text())
        }
        _ => return None,
    };
    if compact_path(args.next()?.syntax()) != "alloc" || args.next().is_some() {
        return None;
    }
    let span = |node: &syntax::SyntaxNode, replacement| {
        let range = node.text_range();
        let (start, end) = (usize::from(range.start()), usize::from(range.end()));
        let original = src.get(start..end)?;
        (!original.contains('/') && !original.contains('#')).then_some(SpanEdit { start, end, replacement })
    };
    Some([
        span(output.syntax(), format!("blaze_own::cap::Vec<{}>", element.syntax().text()))?,
        span(call.syntax(), replacement)?,
    ])
}

fn collect_vector(element: &str) -> String {
    let mut method = "fold(blaze_own::cap::Vec::".to_owned();
    if element != "_" {
        method.push('<');
        method.push_str(element);
        method.push_str(">::");
    }
    method.push_str("new(), |mut items, item| { items.push(item); items })");
    method
}

/// Pass A: rewrite paths, grouped `use`, direct implicit-alloc expressions, and direct capability
/// calls inside threadable functions. Pass B adds and forwards parameters.
pub(super) fn rewrite_rust_source_expressions(
    src: &str,
    crate_rewrites: &[(&str, &str)],
    alloc_strategy: AllocStrategy,
    lower_hash_bytes: bool,
) -> (String, usize, bool) {
    let mut edits = Vec::new();
    let mut has_remaining_std = false;
    let mut budget = Some(super::MAX_EXPANSION_BYTES);

    let Some(root) = super::parsed_source(src) else {
        return (src.to_owned(), 0, true);
    };
    // Vec owns no allocator. Bind once around the whole body, including later
    // pushes and teardown. Keep the explicit ABI used by the call-graph pass.
    let mut vector_bodies = BTreeMap::new();
    let mut bind_vector = |func: &ast::Fn| {
        if let Some(body) = func.body() {
            let range = body.syntax().text_range();
            vector_bodies.insert(range.start(), range.end());
        }
    };
    let mut replaced_generics = BTreeSet::new();
    let shadowed = shadowed_names(&root);
    if shadowed.contains("std") || shadowed.contains("*") {
        return (src.to_owned(), 0, true);
    }
    let alloc_arg = match alloc_strategy {
        AllocStrategy::ExplicitAllocHandle => Some("alloc"),
        AllocStrategy::CxFrameScratch => Some(super::capabilities::FRAME_ALLOC),
        AllocStrategy::KeepAllocForNow => None,
    };
    // Associate elapsed() only with unique bindings whose initializer we
    // actually rewrote. A sibling method on a user type must stay untouched.
    let mut bindings = BTreeMap::new();
    for binding in root.syntax().descendants().filter_map(ast::IdentPat::cast) {
        let Some(name) = binding.name() else { continue };
        let Some(func) = binding.syntax().ancestors().find(|n| n.kind() == SyntaxKind::FN) else { continue };
        let key = (func.text_range().start(), name.text().trim_start_matches("r#").to_owned());
        bindings.entry(key).and_modify(|unique| *unique = false).or_insert(true);
    }
    let mut instants = BTreeMap::new();
    let maps_blake3 = !shadowed.contains("blake3")
        && (lower_hash_bytes || crate_rewrites.contains(&("blake3::hash", "blaze_ids::b3::hash")));
    // Descendants are in source order. Once an expression is replaced,
    // its callee must not receive an independent path edit.
    let mut covered_until = 0usize;
    for node in root.syntax().descendants() {
        let range = node.text_range();
        let start: usize = range.start().into();
        let end: usize = range.end().into();
        if start < covered_until || node.ancestors().any(|a| is_cfg_test_item(&a)) {
            continue;
        }
        // The receiver precedes the turbofish and can still need edits. Skip
        // only the generic arguments owned by a collect replacement.
        if node.kind() == SyntaxKind::GENERIC_ARG_LIST && replaced_generics.remove(&start) {
            covered_until = end;
            continue;
        }
        if node.kind() == SyntaxKind::FN && alloc_strategy == AllocStrategy::ExplicitAllocHandle {
            if let Some(pair) = ast::Fn::cast(node.clone()).and_then(|func| vector_factory(&func, src, &shadowed)) {
                edits.extend(pair);
                covered_until = end;
            }
        } else if node.kind() == SyntaxKind::ATTR {
            has_remaining_std |= parent_path_attribute(&node);
            covered_until = end;
        } else if let Some(item) = ast::Use::cast(node.clone()) {
            has_remaining_std |= rewrite_use(&item, Some(alloc_strategy), crate_rewrites, &mut budget, &mut edits).0;
        } else if let Some(path) = ast::Path::cast(node.clone()) {
            // A qualified macro invocation can name a replaced dependency
            // (e.g. log::info!). Its token tree remains opaque.
            if is_editable_path(&node) || node.parent().is_some_and(|p| p.kind() == SyntaxKind::MACRO_CALL) {
                if let Some(name) = path.first_segment().and_then(|s| s.name_ref()) {
                    if shadowed.contains(&name.text().to_string()) {
                        continue;
                    }
                }
                if alloc_arg.is_some() && node.parent().is_some_and(|p| p.kind() == SyntaxKind::PATH_TYPE) {
                    if let (Some((head_end, _)), Some(func)) = (vector_element(src, &path), enclosing_threadable_fn(&node)) {
                        let position = node.ancestors().find(|a| matches!(a.kind(),
                            SyntaxKind::PARAM | SyntaxKind::LET_STMT | SyntaxKind::RET_TYPE | SyntaxKind::FN
                        ));
                        if let Some(position) = position.filter(|p| p.kind() != SyntaxKind::FN) {
                            edits.push(SpanEdit { start, end: head_end, replacement: "blaze_own::cap::Vec".to_owned() });
                            if position.kind() != SyntaxKind::RET_TYPE {
                                bind_vector(&func);
                            }
                            continue;
                        }
                    }
                }
                has_remaining_std |= rewrite_path(&path, src, Some(alloc_strategy), crate_rewrites, &mut budget, &mut edits).0;
            }
        } else if let Some(call) = ast::CallExpr::cast(node.clone()) {
            let Some(func) = enclosing_threadable_fn(&node) else { continue };
            let Some(ast::Expr::PathExpr(callee)) = call.expr() else { continue };
            let Some(args) = call.arg_list() else { continue };
            let callee_text = callee.syntax().text().to_string();
            let path: String = callee_text.split_whitespace().collect();
            let head = path.split("::").next().unwrap_or("");
            if shadowed.contains(head) || start != usize::from(callee.syntax().text_range().start()) {
                continue;
            }
            // Fully qualified constructors need the same allocator as their
            // imported spelling. Match only known module/type combinations.
            let bare = if path.starts_with("::std::") || path.starts_with("::alloc::") {
                path.trim_start_matches("::")
            } else {
                path.as_str()
            };
            let path = match bare.strip_prefix("std::").or_else(|| bare.strip_prefix("alloc::")) {
                Some(rest) if rest.starts_with("vec::Vec::") || rest.starts_with("string::String::")
                    || rest.starts_with("boxed::Box::") || rest.starts_with("sync::Arc::")
                    || rest.starts_with("rc::Rc::") || rest.starts_with("collections::HashMap::")
                    || rest.starts_with("collections::HashSet::") || rest.starts_with("collections::BTreeMap::")
                    || rest.starts_with("collections::BTreeSet::") => {
                    rest.split_once("::").map_or(bare, |(_, tail)| tail)
                }
                Some(_) | None => bare,
            };
            let mut iter = args.args();
            if alloc_arg.is_some() && path.starts_with("Vec::<")
                && (path.ends_with(">::new") || path.ends_with(">::with_capacity"))
            {
                if let Some(owner) = callee.path().and_then(|p| p.qualifier()) {
                    if let Some((head_end, _)) = vector_element(src, &owner) {
                        bind_vector(&func);
                        edits.push(SpanEdit { start, end: head_end, replacement: "blaze_own::cap::Vec".to_owned() });
                        covered_until = head_end;
                        continue;
                    }
                }
            }
            let Some(arg) = iter.next() else {
                if src.get(start..end).map_or(true, |text| text.contains('/')) {
                    continue;
                }
                let replacement = match (path, alloc_arg) {
                    ("Instant::now" | "std::time::Instant::now", Some(_) | None) => {
                        let binding = node.parent().and_then(ast::LetStmt::cast).and_then(|stmt| stmt.pat());
                        if let Some(ast::Pat::IdentPat(pat)) = binding {
                            if let (Some(name), Some(scope)) = (pat.name(), node.parent().and_then(|stmt| stmt.parent())) {
                                let id = name.text().to_string();
                                let key = (func.syntax().text_range().start(), id.trim_start_matches("r#").to_owned());
                                if bindings.get(&key) == Some(&true) && compact_path(pat.syntax()) == id {
                                    instants.insert(key, scope.text_range());
                                }
                            }
                        }
                        "clock.now()".to_owned()
                    }
                    ("SystemTime::now" | "std::time::SystemTime::now", Some(_) | None) => "clock.wall()".to_owned(),
                    ("rand::thread_rng" | "rand::rng" | "thread_rng", Some(_) | None) => "rng".to_owned(),
                    ("Vec::new" | "Vec::default", Some(_)) => {
                        bind_vector(&func);
                        "blaze_own::cap::Vec::new()".to_owned()
                    }
                    ("String::new", Some(a)) => format!("blaze_own::String::new_in({a})"),
                    ("BTreeMap::new", Some(a)) => format!("blaze_own::BTreeMap::new_in({a})"),
                    ("BTreeSet::new", Some(a)) => format!("blaze_own::BTreeSet::new_in({a})"),
                    ("HashMap::new" | "FxHashMap::default", Some(a)) => format!(
                        "blaze_hash::Map::new(blaze_hash::MapOpts {{ hasher: blaze_hash::FixedState, alloc: {a}, capacity: None }})"
                    ),
                    ("HashSet::new" | "FxHashSet::default", Some(a)) => format!(
                        "blaze_hash::Set::new(blaze_hash::SetOpts {{ hasher: blaze_hash::FixedState, alloc: {a}, capacity: None }})"
                    ),
                    (_, Some(_) | None) => continue,
                };
                edits.push(SpanEdit { start, end, replacement });
                covered_until = end;
                continue;
            };
            if iter.next().is_some() {
                continue;
            }
            let arg_start: usize = arg.syntax().text_range().start().into();
            let arg_end: usize = arg.syntax().text_range().end().into();
            if src.get(start..arg_start).map_or(true, |text| text.contains('/')) || src.get(arg_end..end).map_or(true, |text| text.contains('/')) {
                continue;
            }
            let string = arg.syntax().kind() == SyntaxKind::LITERAL && src.get(arg_start..arg_end).is_some_and(|text| text.starts_with('"'));
            let (prefix, suffix) = match (path, alloc_arg) {
                ("env::var" | "std::env::var", Some(_) | None) if string => {
                    // Env::get returns Result<Option<&str>, NotAllowed>. Only
                    // an untyped discard can ignore the change from std's
                    // Result<String, VarError>. var! also validates at compile time.
                    let discard = node.parent().and_then(ast::LetStmt::cast).is_some_and(|stmt| {
                        stmt.ty().is_none() && matches!(stmt.pat(), Some(ast::Pat::WildcardPat(_)))
                    });
                    let key = src.get(arg_start..arg_end)
                        .and_then(|s| s.strip_prefix('"'))
                        .and_then(|s| s.strip_suffix('"'));
                    if !discard || !key.is_some_and(|s| !s.is_empty() && !s.contains(['=', '\\', '\0'])) {
                        has_remaining_std = true;
                        continue;
                    }
                    ("env.get(&blaze_runtime::var!(".to_owned(), "))".to_owned())
                }
                ("Vec::with_capacity", Some(_)) => {
                    bind_vector(&func);
                    ("blaze_own::cap::Vec::with_capacity(".to_owned(), ")".to_owned())
                }
                ("String::with_capacity", Some(a)) => ("blaze_own::String::with_capacity_in(".to_owned(), format!(", {a})")),
                ("String::from", Some(a)) if string => ("blaze_own::String::from_str_in(".to_owned(), format!(", {a})")),
                ("Box::new", Some(a)) => ("blaze_own::Box::new_in(".to_owned(), format!(", {a})")),
                ("Arc::new", Some(a)) => ("blaze_own::Arc::new_in(".to_owned(), format!(", {a})")),
                ("Rc::new", Some(a)) => ("blaze_own::Rc::new_in(".to_owned(), format!(", {a})")),
                ("HashMap::with_capacity", Some(a)) => (
                    format!("blaze_hash::Map::new(blaze_hash::MapOpts {{ hasher: blaze_hash::FixedState, alloc: {a}, capacity: Some("),
                    ") })".to_owned(),
                ),
                ("HashSet::with_capacity", Some(a)) => (
                    format!("blaze_hash::Set::new(blaze_hash::SetOpts {{ hasher: blaze_hash::FixedState, alloc: {a}, capacity: Some("),
                    ") })".to_owned(),
                ),
                (_, Some(_) | None) => continue,
            };
            edits.push(SpanEdit { start, end: arg_start, replacement: prefix });
            edits.push(SpanEdit { start: arg_end, end, replacement: suffix });
            covered_until = arg_start;
        } else if let Some(mc) = ast::MethodCallExpr::cast(node.clone()) {
            if mc.arg_list().map_or(true, |al| al.args().next().is_some()) {
                continue;
            }
            let Some(name) = mc.name_ref() else { continue };
            let Some(recv) = mc.receiver() else { continue };
            let recv_end: usize = recv.syntax().text_range().end().into();
            if src.get(recv_end..end).map_or(true, |text| text.contains('/')) || start != usize::from(recv.syntax().text_range().start()) {
                continue;
            }
            let Some(receiver) = src.get(start..recv_end) else { return (src.to_owned(), 0, true) };
            let method = name.text().to_string();
            // blaze_ids returns bytes directly. Rewrite the callee and projection
            // together, leaving the arguments available for other edits.
            if maps_blake3 && method == "as_bytes" && mc.generic_arg_list().is_none() {
                if let ast::Expr::CallExpr(call) = &recv {
                    let Some(callee) = call.expr() else { continue };
                    let callee_end = usize::from(callee.syntax().text_range().end());
                    if let Some(hash_path @ ("blake3::hash" | "::blake3::hash")) = src.get(start..callee_end) {
                        let absolute = if hash_path.starts_with("::") { "::" } else { "" };
                        edits.push(SpanEdit { start, end: callee_end, replacement: format!("{absolute}blaze_ids::b3::hash") });
                        covered_until = callee_end;
                        let deref = node.parent().and_then(ast::PrefixExpr::cast)
                            .filter(|expr| expr.op_kind() == Some(ast::UnaryOp::Deref))
                            .and_then(|expr| expr.op_token());
                        if let Some(star) = deref {
                            let range = star.text_range();
                            edits.push(SpanEdit { start: range.start().into(), end: range.end().into(), replacement: String::new() });
                            edits.push(SpanEdit { start: recv_end, end, replacement: String::new() });
                        } else {
                            edits.push(SpanEdit { start, end: start, replacement: "(&".to_owned() });
                            edits.push(SpanEdit { start: recv_end, end, replacement: ")".to_owned() });
                        }
                        continue;
                    }
                }
            }
            let Some(func) = enclosing_threadable_fn(&node) else { continue };
            if method == "elapsed" && mc.generic_arg_list().is_none() && matches!(recv, ast::Expr::PathExpr(_))
                && instants.get(&(func.syntax().text_range().start(), receiver.trim_start_matches("r#").to_owned()))
                    .is_some_and(|scope| scope.contains_range(range))
            {
                // std saturates backwards readings to zero.
                edits.push(SpanEdit {
                    start,
                    end,
                    replacement: format!("clock.now().since_start().saturating_sub({receiver}.since_start())"),
                });
                covered_until = end;
                continue;
            }
            let Some(a) = alloc_arg else { continue };
            if method == "collect" && !shadowed.contains("Vec") {
                let element = if let Some(generic) = mc.generic_arg_list() {
                    let mut args = generic.generic_args();
                    let Some(ast::GenericArg::TypeArg(arg)) = args.next() else { continue };
                    let Some(ast::Type::PathType(ty)) = arg.ty() else { continue };
                    if args.next().is_some() {
                        continue;
                    }
                    let Some((_, elem)) = ty.path().and_then(|p| vector_element(src, &p)) else { continue };
                    replaced_generics.insert(usize::from(generic.syntax().text_range().start()));
                    elem.syntax().text().to_string()
                } else {
                    // Only a direct initializer or tail expression has an
                    // unambiguous destination type without type checking.
                    let ty = if let Some(stmt) = node.parent().and_then(ast::LetStmt::cast) {
                        stmt.ty()
                    } else if func.body().and_then(|body| body.tail_expr())
                        .is_some_and(|tail| tail.syntax().text_range() == range)
                    {
                        func.ret_type().and_then(|ret| ret.ty())
                    } else {
                        None
                    };
                    let Some(ast::Type::PathType(ty)) = ty else { continue };
                    if ty.path().and_then(|p| vector_element(src, &p)).is_none() {
                        continue;
                    }
                    "_".to_owned()
                };
                edits.push(SpanEdit {
                    start: name.syntax().text_range().start().into(),
                    end,
                    replacement: collect_vector(&element),
                });
                bind_vector(&func);
            } else if mc.generic_arg_list().is_none() {
                if matches!(method.as_str(), "to_string" | "to_owned")
                    && recv.syntax().kind() == SyntaxKind::LITERAL && receiver.starts_with('"')
                {
                    edits.push(SpanEdit { start, end, replacement: format!("blaze_own::String::from_str_in({}, {a})", receiver) });
                    covered_until = end;
                } else if method == "to_vec" && ast::ArrayExpr::cast(recv.syntax().clone()).is_some() {
                    bind_vector(&func);
                    edits.push(SpanEdit { start, end: start, replacement: "blaze_own::cap::Vec::from_slice(&(".to_owned() });
                    edits.push(SpanEdit { start: recv_end, end, replacement: "))".to_owned() });
                }
            }
        } else if let Some(mc) = ast::MacroCall::cast(node.clone()) {
            let Some(a) = alloc_arg else { continue };
            let Some(func) = enclosing_threadable_fn(&node) else { continue };
            let Some(path) = mc.path() else { continue };
            let name = path.syntax().text().to_string();
            let Some(tt) = mc.token_tree() else { continue };
            let start: usize = path.syntax().text_range().start().into();
            let open: usize = tt.syntax().text_range().start().into();
            let end: usize = tt.syntax().text_range().end().into();
            if shadowed.contains(name.split("::").next().unwrap_or(""))
                || src.get(start..open).map_or(true, |text| text.contains('/'))
            {
                continue;
            }
            // Keep the complete token payload including a possible newline
            // terminating a // comment. The item's semicolon is outside tt.
            let Some(payload) = src.get(open..end) else { return (src.to_owned(), 0, true) };
            let Some(inner) = payload.strip_prefix('[').and_then(|s| s.strip_suffix(']'))
                .or_else(|| payload.strip_prefix('(').and_then(|s| s.strip_suffix(')')))
                .or_else(|| payload.strip_prefix('{').and_then(|s| s.strip_suffix('}')))
            else { return (src.to_owned(), 0, true) };
            let replacement = match name.as_str() {
                "format" | "std::format" | "alloc::format" => format!("blaze_own::format_in!({a}, {inner})"),
                "vec" | "std::vec" | "alloc::vec" => {
                    bind_vector(&func);
                    // A semicolon inside a nested expression is not the repeat separator.
                    let separator = tt.syntax().children_with_tokens().find(|t| t.kind() == SyntaxKind::SEMICOLON);
                    if inner.trim().is_empty() {
                        "blaze_own::cap::Vec::new()".to_owned()
                    } else if let Some(semi) = separator {
                        let range = semi.text_range();
                        let (Some(value), Some(count)) = (
                            src.get(open.saturating_add(1)..usize::from(range.start())),
                            src.get(usize::from(range.end())..end.saturating_sub(1)),
                        ) else { return (src.to_owned(), 0, true) };
                        format!("blaze_own::cap::Vec::from_elem({value},{count})")
                    } else {
                        // Move the elements, as vec![...] does, without requiring Clone.
                        format!("[{inner}].into_iter().{}", collect_vector("_"))
                    }
                }
                _ => continue,
            };
            edits.push(SpanEdit { start, end, replacement });
            covered_until = end;
        }
    }

    if budget.is_none() {
        return (src.to_owned(), 0, true);
    }
    if let Some(alloc) = alloc_arg {
        for (start, end) in vector_bodies {
            let (start, end) = (usize::from(start), usize::from(end));
            edits.push(SpanEdit { start, end: start, replacement: format!("{{ with alloc = {alloc} ") });
            edits.push(SpanEdit { start: end, end, replacement: " }".to_owned() });
        }
    }
    let count = edits.len();
    let Some(rewritten) = try_apply_span_edits(src, edits) else {
        return (src.to_owned(), 0, true);
    };
    let remaining = has_remaining_std || super::parsed_source(&rewritten).as_ref().map_or(true, has_std_tokens);
    (rewritten, count, remaining)
}

pub(super) fn follows_comma(close: &syntax::SyntaxToken) -> bool {
    core::iter::successors(close.prev_sibling_or_token(), |e| e.prev_sibling_or_token())
        .find(|e| !e.kind().is_trivia())
        .is_some_and(|e| e.kind() == SyntaxKind::COMMA)
}

pub(super) fn is_threadable_fn(func: &ast::Fn) -> bool {
    let fname = func.name().map(|n| n.text().to_string()).unwrap_or_default();
    if fname == "main" || fname.is_empty() {
        return false;
    }
    if func.body().is_none() || func.abi().is_some() || func.const_token().is_some() {
        return false;
    }
    // Skip trait impl methods (trait fixes signature).
    for outer in func.syntax().ancestors().skip(1) {
        if outer.kind() == SyntaxKind::TRAIT {
            return false;
        }
        if let Some(imp) = ast::Impl::cast(outer) {
            if imp.trait_().is_some() {
                return false;
            }
            break;
        }
    }
    // Skip `#[test]` or `#[cfg(test)]` functions.
    if func.syntax().ancestors().any(|a| is_cfg_test_item(&a)) {
        return false;
    }
    true
}

/// Find the enclosing threadable non-trait, non-`main`, non-`#[test]` function.
fn enclosing_threadable_fn(node: &syntax::SyntaxNode) -> Option<ast::Fn> {
    for anc in node.ancestors().skip(1) {
        if let Some(func) = ast::Fn::cast(anc) {
            return if is_threadable_fn(&func) { Some(func) } else { None };
        }
    }
    None
}
