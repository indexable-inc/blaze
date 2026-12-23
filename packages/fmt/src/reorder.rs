// Follows `src/tools/rustfmt/src/reorder.rs` at rust-lang/rust 12433c307 (MIT or Apache-2.0).

//! Reorder items.
//!
//! `mod`, `extern crate` and `use` declarations are reordered in alphabetical
//! order. Trait items are reordered in pre-determined order (associated types
//! and constants comes before methods).

// FIXME(#2455): Reorder trait items.

use core::cmp::Ordering;

use crate::ast::{self, attr};
use crate::span::{Span, symbol::sym};

use crate::StyleEdition;
use crate::config::{Config, GroupImportsTactic};
use crate::imports::{UseSegmentKind, UseTree, normalize_use_trees_with_granularity};
use crate::items::{is_mod_decl, rewrite_extern_crate, rewrite_mod};
use crate::lists::{ListFormatting, ListItem, itemize_list, write_list};
use crate::rewrite::{RewriteContext, RewriteError, RewriteResult};
use crate::shape::Shape;
use crate::sort::version_sort;
use crate::source_map::LineRangeUtils;
use crate::spanned::Spanned;
use crate::utils::{contains_skip, mk_sp};
use crate::visitor::FmtVisitor;

/// Choose the ordering between the given two items.
fn compare_items(a: &ast::Item, b: &ast::Item, context: &RewriteContext<'_>) -> Ordering {
    let style_edition = context.config.style_edition();
    let compare = |a: &str, b: &str| {
        if style_edition <= StyleEdition::Edition2024 {
            a.cmp(b)
        } else {
            version_sort(a, b)
        }
    };
    if let (ast::ItemKind::Mod(_, a_ident, _), ast::ItemKind::Mod(_, b_ident, _)) =
        (&a.kind, &b.kind)
    {
        return compare(a_ident.as_str(), b_ident.as_str());
    }
    let (
        ast::ItemKind::ExternCrate(a_name, a_ident),
        ast::ItemKind::ExternCrate(b_name, b_ident),
    ) = (&a.kind, &b.kind) else {
        // Preserve source order if an unexpected item reaches this group.
        return Ordering::Equal;
    };
    let a_orig_name = a_name.unwrap_or(a_ident.name);
    let b_orig_name = b_name.unwrap_or(b_ident.name);
    compare(a_orig_name.as_str(), b_orig_name.as_str()).then_with(|| match (a_name, b_name) {
        (Some(..), None) => Ordering::Greater,
        (None, Some(..)) => Ordering::Less,
        (None, None) => Ordering::Equal,
        (Some(..), Some(..)) => compare(a_ident.as_str(), b_ident.as_str()),
    })
}

fn wrap_reorderable_items(
    context: &RewriteContext<'_>,
    list_items: &[ListItem],
    shape: Shape,
) -> RewriteResult {
    let fmt = ListFormatting::new(shape, context.config)
        .separator("")
        .align_comments(false);
    write_list(list_items, &fmt)
}

fn rewrite_reorderable_item(
    context: &RewriteContext<'_>,
    item: &ast::Item,
    shape: Shape,
) -> RewriteResult {
    if let ast::ItemKind::ExternCrate(..) = item.kind {
        rewrite_extern_crate(context, item, shape)
    } else if let ast::ItemKind::Mod(_, ident, _) = item.kind {
        rewrite_mod(context, item, ident, shape)
    } else {
        Err(RewriteError::Unknown)
    }
}

/// Rewrite a list of items with reordering and/or regrouping. Every item
/// in `items` must have the same `ast::ItemKind`. Whether reordering, regrouping,
/// or both are done is determined from the `context`.
fn rewrite_reorderable_or_regroupable_items(
    context: &RewriteContext<'_>,
    reorderable_items: &[&ast::Item],
    shape: Shape,
    span: Span,
) -> RewriteResult {
    let first = reorderable_items.first().ok_or(RewriteError::Unknown)?;
    if let ast::ItemKind::Use(..) = first.kind {
        // FIXME: Remove duplicated code.
        let mut normalized_items: Vec<_> = reorderable_items
            .iter()
            .filter_map(|item| UseTree::from_ast_with_normalization(context, item))
            .collect();
        // Add comments before merging.
        let list_items = itemize_list(
            context.snippet_provider,
            normalized_items.iter(),
            "",
            ";",
            |item| item.span().lo(),
            |item| item.span().hi(),
            |_item| Ok("".to_owned()),
            span.lo(),
            span.hi(),
            false,
        )
        .collect::<Vec<_>>();
        for (item, list_item) in normalized_items.iter_mut().zip(list_items) {
            item.list_item = Some(list_item);
        }
        normalized_items = normalize_use_trees_with_granularity(
            context,
            normalized_items,
            context.config.imports_granularity(),
        )
        .ok_or(RewriteError::Unknown)?;

        let mut regrouped_items = match context.config.group_imports() {
            GroupImportsTactic::Preserve | GroupImportsTactic::One => {
                vec![normalized_items]
            }
            GroupImportsTactic::StdExternalCrate => group_imports(normalized_items),
        };

        if context.config.reorder_imports() {
            regrouped_items.iter_mut().for_each(|items| items.sort())
        }

        // 4 = "use ", 1 = ";"
        let nested_shape = shape.offset_left(4, span)?.sub_width(1, span)?;
        let item_vec: Vec<_> = regrouped_items
            .into_iter()
            .filter(|use_group| !use_group.is_empty())
            .map(|use_group| {
                let item_vec: Vec<_> = use_group
                    .into_iter()
                    .map(|use_tree| {
                        let item = use_tree.rewrite_top_level(context, nested_shape);
                        if let Some(list_item) = use_tree.list_item {
                            ListItem {
                                item: item,
                                ..list_item
                            }
                        } else {
                            ListItem::from_item(item)
                        }
                    })
                    .collect();
                wrap_reorderable_items(context, &item_vec, nested_shape)
            })
            .collect::<Result<Vec<_>, RewriteError>>()?;

        let join_string = format!("\n\n{}", shape.indent.to_string(context.config));
        Ok(item_vec.join(&join_string))
    } else {
        let list_items = itemize_list(
            context.snippet_provider,
            reorderable_items.iter(),
            "",
            ";",
            |item| item.span().lo(),
            |item| item.span().hi(),
            |item| rewrite_reorderable_item(context, item, shape),
            span.lo(),
            span.hi(),
            false,
        );

        let mut item_pair_vec: Vec<_> = list_items.zip(reorderable_items.iter()).collect();
        item_pair_vec.sort_by(|a, b| compare_items(a.1, b.1, context));
        let item_vec: Vec<_> = item_pair_vec.into_iter().map(|pair| pair.0).collect();

        wrap_reorderable_items(context, &item_vec, shape)
    }
}

fn contains_macro_use_attr(item: &ast::Item) -> bool {
    attr::contains_name(&item.attrs, sym::macro_use)
}

/// Divides imports into three groups, corresponding to standard, external
/// and local imports. Sorts each subgroup.
fn group_imports(uts: Vec<UseTree>) -> Vec<Vec<UseTree>> {
    let mut std_imports = Vec::new();
    let mut external_imports = Vec::new();
    let mut local_imports = Vec::new();

    for ut in uts.into_iter() {
        let Some(first) = ut.path.first() else {
            external_imports.push(ut);
            continue;
        };
        match &first.kind {
            UseSegmentKind::Ident(id, _) => match id.as_ref() {
                "std" | "alloc" | "core" => std_imports.push(ut),
                _ => external_imports.push(ut),
            },
            UseSegmentKind::Slf(_) | UseSegmentKind::Super(_) | UseSegmentKind::Crate(_) => {
                local_imports.push(ut)
            }
            // These are probably illegal here
            UseSegmentKind::Glob | UseSegmentKind::List(_) => external_imports.push(ut),
        }
    }

    vec![std_imports, external_imports, local_imports]
}

/// A simplified version of `ast::ItemKind`.
#[derive(Debug, PartialEq, Eq, Copy, Clone)]
enum ReorderableItemKind {
    ExternCrate,
    Mod,
    Use,
    /// An item that cannot be reordered. Either has an unreorderable item kind
    /// or an `macro_use` attribute.
    Other,
}

impl ReorderableItemKind {
    fn from(item: &ast::Item) -> Self {
        if contains_macro_use_attr(item) || contains_skip(&item.attrs) {
            return Self::Other;
        }
        if let ast::ItemKind::ExternCrate(..) = item.kind {
            Self::ExternCrate
        } else if let ast::ItemKind::Use(..) = item.kind {
            Self::Use
        } else if matches!(item.kind, ast::ItemKind::Mod(..)) && is_mod_decl(item) {
            Self::Mod
        } else {
            Self::Other
        }
    }

    fn is_same_item_kind(self, item: &ast::Item) -> bool {
        ReorderableItemKind::from(item) == self
    }

    fn is_reorderable(self, config: &Config) -> bool {
        match self {
            ReorderableItemKind::ExternCrate | ReorderableItemKind::Use => config.reorder_imports(),
            ReorderableItemKind::Mod => config.reorder_modules(),
            ReorderableItemKind::Other => false,
        }
    }

    fn is_regroupable(self, config: &Config) -> bool {
        match self {
            ReorderableItemKind::ExternCrate
            | ReorderableItemKind::Mod
            | ReorderableItemKind::Other => false,
            ReorderableItemKind::Use => config.group_imports() != GroupImportsTactic::Preserve,
        }
    }

    fn in_group(self, config: &Config) -> bool {
        match self {
            ReorderableItemKind::ExternCrate | ReorderableItemKind::Mod => true,
            ReorderableItemKind::Use => config.group_imports() == GroupImportsTactic::Preserve,
            ReorderableItemKind::Other => false,
        }
    }
}

impl<'b, 'a: 'b> FmtVisitor<'a> {
    /// Format items with the same item kind and reorder them, regroup them, or
    /// both. If `in_group` is `true`, then the items separated by an empty line
    /// will not be reordered together.
    fn walk_reorderable_or_regroupable_items<'slice, 'item>(
        &mut self,
        items: &'slice [&'item ast::Item],
        item_kind: ReorderableItemKind,
        in_group: bool,
    ) -> Option<&'slice [&'item ast::Item]> {
        let (first, rest) = items.split_first()?;
        let mut last = self.psess.lookup_line_range(first.span());
        let additional = rest
            .iter()
            .take_while(|ppi| {
                item_kind.is_same_item_kind(&***ppi)
                    && (!in_group || {
                        let current = self.psess.lookup_line_range(ppi.span());
                        let in_same_group = current.lo <= last.hi.saturating_add(1);
                        last = current;
                        in_same_group
                    })
            })
            .count();
        let (items, remaining) = items.split_at(1 + additional);

        let at_least_one_in_file_lines = items
            .iter()
            .any(|item| !self.psess.outside_file_lines(self.config, item.span));

        if at_least_one_in_file_lines {
            let lo = first.span().lo();
            let hi = items.last()?.span().hi();
            let span = mk_sp(lo, hi);
            let rw = rewrite_reorderable_or_regroupable_items(
                &self.get_context(),
                items,
                self.shape(),
                span,
            );
            self.push_rewrite(span, rw.ok());
        } else {
            for item in items {
                self.push_rewrite(item.span, None);
            }
        }

        Some(remaining)
    }

    /// Visits and format the given items. Items are reordered If they are
    /// consecutive and reorderable.
    pub(crate) fn visit_items_with_reordering(&mut self, mut items: &[&ast::Item]) {
        while let Some((item, rest)) = items.split_first() {
            // If the next item is a `use`, `extern crate` or `mod`, then extract it and any
            // subsequent items that have the same item kind to be reordered within
            // `walk_reorderable_items`. Otherwise, just format the next item for output.
            let item_kind = ReorderableItemKind::from(item);
            if item_kind.is_reorderable(self.config) || item_kind.is_regroupable(self.config) {
                if let Some(remaining) = self.walk_reorderable_or_regroupable_items(
                    items,
                    item_kind,
                    item_kind.in_group(self.config),
                ) {
                    items = remaining;
                    continue;
                }
            }
            self.visit_item(item);
            items = rest;
        }
    }
}
