// Follows `src/tools/rustfmt/src/imports.rs` at rust-lang/rust 12433c307 (MIT or Apache-2.0).

use core::cmp::Ordering;
use core::fmt;
use std::borrow::Cow;
use std::collections::{HashMap, hash_map::Entry};

use core::hash::{Hash, Hasher};

use crate::ast::{self, UseTreeKind};
use crate::span::{
    BytePos, DUMMY_SP, Span,
    symbol::{self, sym},
};

use crate::comment::combine_strs_with_missing_comments;
use crate::config::ImportGranularity;
use crate::config::lists::*;
use crate::config::{Edition, IndentStyle, StyleEdition};
use crate::lists::{
    ListFormatting, ListItem, Separator, definitive_tactic, itemize_list, write_list,
};
use crate::rewrite::{Rewrite, RewriteContext, RewriteErrorExt, RewriteResult};
use crate::shape::Shape;
use crate::sort::version_sort;
use crate::source_map::SpanUtils;
use crate::spanned::Spanned;
use crate::utils::{format_visibility, mk_sp, rewrite_ident};
use crate::visitor::FmtVisitor;

/// Returns a name imported by a `use` declaration.
/// E.g., returns `Ordering` for `core::cmp::Ordering` and `self` for `core::cmp::self`.
pub(crate) fn path_to_imported_ident(path: &ast::Path) -> symbol::Ident {
    // Like UseTree::ident, retain the source span for a missing name.
    path.segments.last().map_or_else(
        || symbol::Ident::new(symbol::Symbol::new_static(""), path.span),
        |segment| segment.ident,
    )
}

/// Returns all but the last portion of the module path, except in the case of
/// top-level modules (length 1), which remain unchanged. Used for Module-level
/// imports_granularity.
fn module_prefix(path: &[UseSegment]) -> &[UseSegment] {
    match path.split_last() {
        Some((_, prefix)) if !prefix.is_empty() => prefix,
        Some(_) | None => path,
    }
}

impl<'a> FmtVisitor<'a> {
    pub(crate) fn format_import(&mut self, item: &ast::Item, tree: &ast::UseTree) {
        let span = item.span();
        let shape = self.shape();
        let rw = UseTree::from_ast(
            &self.get_context(),
            tree,
            None,
            Some(item.vis.clone()),
            Some(item.span.lo()),
            Some(item.attrs.clone()),
        )
        .rewrite_top_level(&self.get_context(), shape)
        .ok();
        match rw {
            Some(ref s) if s.is_empty() => {
                // Format up to last newline
                let prev_span = mk_sp(self.last_pos, source!(self, span).lo());
                let trimmed_snippet = self.snippet(prev_span).trim_end();
                let span_end = self.last_pos.checked_add(trimmed_snippet.len()).unwrap_or(prev_span.hi());
                self.format_missing(span_end);
                // We have an excessive newline from the removed import.
                if self.buffer.ends_with('\n') {
                    self.buffer.pop();
                    self.line_number = self.line_number.saturating_sub(1);
                }
                self.last_pos = source!(self, span).hi();
            }
            Some(ref s) => {
                self.format_missing_with_indent(source!(self, span).lo());
                self.push_str(s);
                self.last_pos = source!(self, span).hi();
            }
            None => {
                self.format_missing_with_indent(source!(self, span).lo());
                self.format_missing(source!(self, span).hi());
            }
        }
    }
}

// Ordering of imports

// We order imports by translating to our own representation and then sorting.
// The Rust AST data structures are really bad for this. Rustfmt applies a bunch
// of normalisations to imports and since we want to sort based on the result
// of these (and to maintain idempotence) we must apply the same normalisations
// to the data structures for sorting.
//
// We sort `self` and `super` before other imports, then identifier imports,
// then glob imports, then lists of imports. We do not take aliases into account
// when ordering unless the imports are identical except for the alias (rare in
// practice).

// FIXME(#2531): we should unify the comparison code here with the formatting
// code elsewhere since we are essentially string-ifying twice. Furthermore, by
// parsing to our own format on comparison, we repeat a lot of work when
// sorting.

// FIXME we do a lot of allocation to make our own representation.
#[derive(Clone, Eq, Hash, PartialEq)]
pub(crate) enum UseSegmentKind {
    Ident(String, Option<String>),
    Slf(Option<String>),
    Super(Option<String>),
    Crate(Option<String>),
    Glob,
    List(Vec<UseTree>),
}

#[derive(Clone, Eq, PartialEq)]
pub(crate) struct UseSegment {
    pub(crate) kind: UseSegmentKind,
    pub(crate) style_edition: StyleEdition,
}

#[derive(Clone)]
pub(crate) struct UseTree {
    pub(crate) path: Vec<UseSegment>,
    pub(crate) span: Span,
    // Comment information within nested use tree.
    pub(crate) list_item: Option<ListItem>,
    // Additional fields for top level use items.
    // Should we have another struct for top-level use items rather than reusing this?
    visibility: Option<ast::Visibility>,
    attrs: Option<ast::AttrVec>,
}

impl PartialEq for UseTree {
    fn eq(&self, other: &UseTree) -> bool {
        self.path == other.path
    }
}
impl Eq for UseTree {}

impl Spanned for UseTree {
    fn span(&self) -> Span {
        let lo = if let Some(ref attrs) = self.attrs {
            attrs.iter().next().map_or(self.span.lo(), |a| a.span.lo())
        } else {
            self.span.lo()
        };
        mk_sp(lo, self.span.hi())
    }
}

impl UseSegment {
    // Clone a version of self with any top-level alias removed.
    fn remove_alias(&self) -> UseSegment {
        let kind = match self.kind {
            UseSegmentKind::Ident(ref s, _) => UseSegmentKind::Ident(s.clone(), None),
            UseSegmentKind::Slf(_) => UseSegmentKind::Slf(None),
            UseSegmentKind::Super(_) => UseSegmentKind::Super(None),
            UseSegmentKind::Crate(_) => UseSegmentKind::Crate(None),
            UseSegmentKind::Glob | UseSegmentKind::List(_) => return self.clone(),
        };
        UseSegment {
            kind,
            style_edition: self.style_edition,
        }
    }

    fn get_alias(&self) -> Option<&str> {
        match &self.kind {
            UseSegmentKind::Ident(_, a)
            | UseSegmentKind::Slf(a)
            | UseSegmentKind::Super(a)
            | UseSegmentKind::Crate(a) => a.as_deref(),
            UseSegmentKind::Glob | UseSegmentKind::List(_) => None,
        }
    }

    fn from_path_segment(
        context: &RewriteContext<'_>,
        path_seg: &ast::PathSegment,
        modsep: bool,
    ) -> Option<UseSegment> {
        let name = rewrite_ident(context, path_seg.ident);
        if name.is_empty() {
            return None;
        }
        let kind = match name {
            "self" => UseSegmentKind::Slf(None),
            "super" => UseSegmentKind::Super(None),
            "crate" => UseSegmentKind::Crate(None),
            _ => {
                let mod_sep = if modsep { "::" } else { "" };
                UseSegmentKind::Ident(format!("{mod_sep}{name}"), None)
            }
        };

        Some(UseSegment {
            kind,
            style_edition: context.config.style_edition(),
        })
    }

    fn contains_comment(&self) -> bool {
        if let UseSegmentKind::List(list) = &self.kind {
            list.iter().any(|subtree| subtree.contains_comment())
        } else {
            false
        }
    }
}

pub(crate) fn normalize_use_trees_with_granularity(
    context: &RewriteContext<'_>,
    use_trees: Vec<UseTree>,
    import_granularity: ImportGranularity,
) -> Option<Vec<UseTree>> {
    let merge_by = match import_granularity {
        ImportGranularity::Item => {
            return Some(flatten_use_trees(context, use_trees, import_granularity));
        }
        ImportGranularity::Preserve => return Some(use_trees),
        ImportGranularity::Crate => SharedPrefix::Crate,
        ImportGranularity::Module => SharedPrefix::Module,
        ImportGranularity::One => SharedPrefix::One,
    };

    // Group before merging. The output order is that of the first occurrence, and
    // neither the prefix nor the visibility depends on a growing merged tree.
    let mut index: HashMap<_, usize> = HashMap::new();
    let mut groups: Vec<(UseTree, Vec<UseTree>)> = Vec::with_capacity(use_trees.len().min(crate::MAX_INITIAL_CAPACITY));
    for use_tree in use_trees {
        if use_tree.contains_comment() || use_tree.attrs.is_some() || use_tree.path.is_empty() {
            groups.push((use_tree, Vec::new()));
            continue;
        }

        let visibility = use_tree.visibility.as_ref().map(|v| format_visibility(context, v));
        for flattened in use_tree.flatten(import_granularity) {
            let Some(first) = flattened.path.first() else {
                groups.push((flattened, Vec::new()));
                continue;
            };
            let prefix = match merge_by {
                SharedPrefix::Crate => core::slice::from_ref(first),
                SharedPrefix::Module => module_prefix(&flattened.path),
                SharedPrefix::One => &[],
            };
            let key = (visibility.clone(), prefix.to_vec());
            match index.entry(key) {
                Entry::Occupied(entry) => {
                    groups.get_mut(*entry.get())?.1.push(flattened);
                }
                Entry::Vacant(entry) => {
                    entry.insert(groups.len());
                    groups.push((flattened, Vec::new()));
                }
            }
        }
    }
    groups
        .into_iter()
        .map(|(mut first, rest)| {
            if rest.is_empty() {
                if first.attrs.is_none() && !first.contains_comment() {
                    first = first.nest_trailing_self();
                }
            } else {
                first.merge_group(rest)?;
            }
            Some(first)
        })
        .collect()
}

fn flatten_use_trees(
    context: &RewriteContext<'_>,
    use_trees: Vec<UseTree>,
    import_granularity: ImportGranularity,
) -> Vec<UseTree> {
    // Return non-sorted single occurrence of the use-trees text string;
    // order is by first occurrence of the use-tree.
    let all = use_trees
        .into_iter()
        .flat_map(|tree| tree.flatten(import_granularity))
        .map(UseTree::nest_trailing_self)
        .collect::<Vec<_>>();
    let mut seen = std::collections::HashSet::with_capacity(all.len().min(crate::MAX_INITIAL_CAPACITY));
    // UseTree equality considers only the path. A cfg-gated import must never
    // suppress a different branch, and comments belong to their own occurrence.
    let keep = all
        .iter()
        .map(|tree| {
            tree.attrs.is_some()
                || tree.contains_comment()
                || seen.insert((tree.visibility.as_ref().map(|v| format_visibility(context, v)), tree))
        })
        .collect::<Vec<_>>();
    drop(seen);
    all.into_iter()
        .zip(keep)
        .filter_map(|(tree, keep)| keep.then_some(tree))
        .collect()
}

impl fmt::Debug for UseTree {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl fmt::Debug for UseSegment {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.kind, f)
    }
}

impl fmt::Display for UseSegment {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.kind, f)
    }
}

impl Hash for UseSegment {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.kind.hash(state);
    }
}

impl fmt::Debug for UseSegmentKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl fmt::Display for UseSegmentKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            UseSegmentKind::Glob => write!(f, "*"),
            UseSegmentKind::Ident(ref s, Some(ref alias)) => write!(f, "{s} as {alias}"),
            UseSegmentKind::Ident(ref s, None) => write!(f, "{s}"),
            UseSegmentKind::Slf(..) => write!(f, "self"),
            UseSegmentKind::Super(..) => write!(f, "super"),
            UseSegmentKind::Crate(..) => write!(f, "crate"),
            UseSegmentKind::List(ref list) => {
                write!(f, "{{")?;
                for (i, item) in list.iter().enumerate() {
                    if i != 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{item}")?;
                }
                write!(f, "}}")
            }
        }
    }
}
impl fmt::Display for UseTree {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (i, segment) in self.path.iter().enumerate() {
            if i != 0 {
                write!(f, "::")?;
            }
            write!(f, "{segment}")?;
        }
        Ok(())
    }
}

impl UseTree {
    // Rewrite use tree with `use ` and a trailing `;`.
    pub(crate) fn rewrite_top_level(
        &self,
        context: &RewriteContext<'_>,
        shape: Shape,
    ) -> RewriteResult {
        let vis = self.visibility.as_ref().map_or(Cow::from(""), |vis| {
            crate::utils::format_visibility(context, vis)
        });
        let use_str = self
            .rewrite_result(context, shape.offset_left(vis.len(), self.span())?)
            .map(|s| {
                if s.is_empty() {
                    s
                } else {
                    format!("{}use {};", vis, s)
                }
            })?;
        match self.attrs {
            Some(ref attrs) if !attrs.is_empty() => {
                let attr_str = attrs.rewrite_result(context, shape)?;
                let lo = attrs.last().unknown_error()?.span.hi();
                let hi = self.span.lo();
                let span = mk_sp(lo, hi);

                let allow_extend = if let [attr] = attrs.as_slice() {
                    let line_len = attr_str.len() + 1 + use_str.len();
                    !attr.is_doc_comment()
                        && context.config.inline_attribute_width() >= line_len
                } else {
                    false
                };

                combine_strs_with_missing_comments(
                    context,
                    &attr_str,
                    &use_str,
                    span,
                    shape,
                    allow_extend,
                )
            }
            Some(_) | None => Ok(use_str),
        }
    }

    // FIXME: Use correct span?
    // The given span is essentially incorrect, since we are reconstructing
    // use-statements. This should not be a problem, though, since we have
    // already tried to extract comment and observed that there are no comment
    // around the given use item, and the span will not be used afterward.
    fn from_path(path: Vec<UseSegment>, span: Span) -> UseTree {
        UseTree {
            path,
            span,
            list_item: None,
            visibility: None,
            attrs: None,
        }
    }

    pub(crate) fn from_ast_with_normalization(
        context: &RewriteContext<'_>,
        item: &ast::Item,
    ) -> Option<UseTree> {
        let ast::ItemKind::Use(use_tree) = &item.kind else {
            return None;
        };
        Some(
            UseTree::from_ast(
                context,
                use_tree,
                None,
                Some(item.vis.clone()),
                Some(item.span.lo()),
                if item.attrs.is_empty() {
                    None
                } else {
                    Some(item.attrs.clone())
                },
            )
            .normalize(),
        )
    }

    fn from_ast(
        context: &RewriteContext<'_>,
        a: &ast::UseTree,
        list_item: Option<ListItem>,
        visibility: Option<ast::Visibility>,
        opt_lo: Option<BytePos>,
        attrs: Option<ast::AttrVec>,
    ) -> UseTree {
        let span = if let Some(lo) = opt_lo {
            mk_sp(lo, a.hi_span().hi())
        } else {
            a.span()
        };
        let mut result = UseTree {
            path: vec![],
            span,
            list_item,
            visibility,
            attrs,
        };

        let leading_modsep =
            context.config.edition() >= Edition::Edition2018 && a.prefix.is_global();

        let mut modsep = leading_modsep;

        for p in &a.prefix.segments {
            if let Some(use_segment) = UseSegment::from_path_segment(context, p, modsep) {
                result.path.push(use_segment);
                modsep = false;
            }
        }

        let style_edition = context.config.style_edition();

        // Preserve the root in `::*` and `::{foo, bar}`.
        if leading_modsep
            && a.prefix.segments.len() == 1
            && !matches!(a.kind, UseTreeKind::Simple(_))
        {
            result.path.push(UseSegment {
                kind: UseSegmentKind::Ident(String::new(), None),
                style_edition,
            });
        }
        let kind = match a.kind {
            UseTreeKind::Glob(_) => UseSegmentKind::Glob,
            UseTreeKind::Nested {
                items: ref list, ..
            } => {
                // Extract comments between nested use items.
                // This needs to be done before sorting use items.
                let items = itemize_list(
                    context.snippet_provider,
                    list.iter().map(|tree| &tree.inner),
                    "}",
                    ",",
                    |tree| tree.prefix.span.lo(),
                    |tree| tree.hi_span().hi(),
                    |_| Ok("".to_owned()), // We only need comments for now.
                    context.snippet_provider.span_after(a.span(), "{"),
                    a.hi_span().hi(),
                    false,
                );

                UseSegmentKind::List(
                    list.iter()
                        .zip(items)
                        .map(|(t, list_item)| {
                            Self::from_ast(context, &t.inner, Some(list_item), None, None, None)
                        })
                        .collect(),
                )
            }
            UseTreeKind::Simple(ref rename) => {
                // If the path has leading double colons and is composed of only 2 segments, then we
                // bypass the call to path_to_imported_ident which would get only the ident and
                // lose the path root, e.g., `that` in `::that`.
                // The span of `a.prefix` contains the leading colons.
                let imported = path_to_imported_ident(&a.prefix);
                let name = if a.prefix.segments.len() == 2 && leading_modsep {
                    context.snippet(a.prefix.span).to_owned()
                } else {
                    rewrite_ident(context, imported).to_owned()
                };
                let alias = rename.and_then(|ident| {
                    if ident.name == sym::underscore_imports {
                        // for impl-only-use
                        Some("_".to_owned())
                    } else if ident == imported {
                        None
                    } else {
                        Some(rewrite_ident(context, ident).to_owned())
                    }
                });
                // The prefix already includes the final identifier without its alias.
                result.path.pop();
                match name.as_ref() {
                    "self" => UseSegmentKind::Slf(alias),
                    "super" => UseSegmentKind::Super(alias),
                    "crate" => UseSegmentKind::Crate(alias),
                    _ => UseSegmentKind::Ident(name, alias),
                }
            }
        };
        result.path.push(UseSegment {
            kind,
            style_edition,
        });
        result
    }

    // Do the adjustments that rustfmt does elsewhere to use paths.
    pub(crate) fn normalize(mut self) -> UseTree {
        let Some(mut last) = self.path.pop() else {
            return self;
        };
        if self.attrs.is_none() && self.visibility.is_some() {
            if matches!(&last.kind, UseSegmentKind::List(list) if list.is_empty())
                || (self.path.is_empty() && matches!(last.kind, UseSegmentKind::Slf(None)))
            {
                self.path.clear();
                return self;
            }
        }

        // A braced self imports only the type namespace, even with an alias.
        // Keep empty groups nested: dropping their suffix would import the prefix.
        if let UseSegmentKind::List(list) = &mut last.kind {
            if let [only] = list.as_mut_slice() {
                if !only.has_comment()
                    && !matches!(only.path.as_slice(), [UseSegment { kind: UseSegmentKind::Slf(_), .. }])
                {
                    self.path.append(&mut only.path);
                    return self.normalize();
                }
            }
        }

        // Recursively normalize elements of a list use (including sorting the list).
        if let UseSegmentKind::List(list) = last.kind {
            let mut list = list.into_iter().map(UseTree::normalize).collect::<Vec<_>>();
            list.sort();
            list.dedup_by(|a, b| a == b && !a.contains_comment() && !b.contains_comment());
            last = UseSegment {
                kind: UseSegmentKind::List(list),
                style_edition: last.style_edition,
            };
        }

        self.path.push(last);
        self
    }

    fn has_comment(&self) -> bool {
        self.list_item.as_ref().map_or(false, ListItem::has_comment)
    }

    fn contains_comment(&self) -> bool {
        self.has_comment() || self.path.iter().any(|path| path.contains_comment())
    }

    fn flatten(mut self, import_granularity: ImportGranularity) -> Vec<UseTree> {
        if self.contains_comment() {
            return vec![self];
        }
        let Some(last) = self.path.pop() else {
            return vec![self];
        };
        match last.kind {
            UseSegmentKind::List(list) => {
                if let [only] = list.as_slice() {
                    if matches!(only.path.as_slice(), [UseSegment { kind: UseSegmentKind::Slf(_), .. }]) {
                        self.path.push(UseSegment {
                            kind: UseSegmentKind::List(list),
                            style_edition: last.style_edition,
                        });
                        return vec![self];
                    }
                }
                let prefix = &self.path;
                let mut result = vec![];
                for nested_use_tree in list {
                    for mut flattened in nested_use_tree.flatten(import_granularity) {
                        let mut new_path = prefix.to_vec();
                        new_path.append(&mut flattened.path);
                        result.push(UseTree {
                            path: new_path,
                            span: self.span,
                            list_item: None,
                            visibility: self.visibility.clone(),
                            // only retain attributes for `ImportGranularity::Item`
                            attrs: match import_granularity {
                                ImportGranularity::Item => self.attrs.clone(),
                                ImportGranularity::Crate
                                | ImportGranularity::Module
                                | ImportGranularity::One
                                | ImportGranularity::Preserve => None,
                            },
                        });
                    }
                }

                result
            }
            UseSegmentKind::Ident(..)
            | UseSegmentKind::Slf(_)
            | UseSegmentKind::Super(_)
            | UseSegmentKind::Crate(_)
            | UseSegmentKind::Glob => {
                self.path.push(last);
                vec![self]
            }
        }
    }

    // The caller has already partitioned by visibility and the requested prefix.
    // Insert each remaining path once. A terminal node can also have descendants
    // (e.g. `a::b` and `a::b::c`), so it must retain both bindings.
    fn merge_group(&mut self, rest: Vec<UseTree>) -> Option<()> {
        #[derive(Default)]
        struct Node {
            terminal: bool,
            children: Vec<(UseSegment, usize)>,
            // Kept leaf-first until a branch, so extending a chain is a push.
            suffix: Vec<UseSegment>,
        }

        let style_edition = self.path.first()?.style_edition;
        let mut nodes = vec![Node::default()];
        let mut edges: HashMap<(usize, &UseSegment), usize> = HashMap::new();
        for tree in core::iter::once(&*self).chain(&rest) {
            let mut parent = 0usize;
            for segment in &tree.path {
                // flatten preserves a singleton `{self as alias}`. In a merged
                // list it is a sibling, and a unary branch restores its braces.
                let segment = match &segment.kind {
                    UseSegmentKind::List(list) => match list.as_slice() {
                        [only] => match only.path.as_slice() {
                            [single] => single,
                            [] | [_, _, ..] => segment,
                        },
                        [] | [_, _, ..] => segment,
                    },
                    UseSegmentKind::Ident(..)
                    | UseSegmentKind::Slf(_)
                    | UseSegmentKind::Super(_)
                    | UseSegmentKind::Crate(_)
                    | UseSegmentKind::Glob => segment,
                };
                parent = match edges.entry((parent, segment)) {
                    Entry::Occupied(entry) => *entry.get(),
                    Entry::Vacant(entry) => {
                        let child = nodes.len();
                        nodes.get_mut(parent)?.children.push((segment.clone(), child));
                        nodes.push(Node::default());
                        entry.insert(child);
                        child
                    }
                };
            }
            nodes.get_mut(parent)?.terminal = true;
        }
        drop(edges);
        for tree in rest {
            self.span = self.span.to(tree.span);
        }

        // Preserve both a terminal path and its descendants, even at the root.
        // Rewriting `a` as `a::{self}` can lose value and macro bindings.
        // Children always have larger indices. Fold once per node, sorting each
        // sibling list only after all its descendants are complete.
        for parent in (0..nodes.len()).rev() {
            let mut list = Vec::new();
            let children = core::mem::take(&mut nodes.get_mut(parent)?.children);
            for (segment, child) in children {
                let node = nodes.get_mut(child)?;
                let mut path = core::mem::take(&mut node.suffix);
                if node.terminal && !path.is_empty() {
                    list.push(UseTree::from_path(vec![segment.clone()], DUMMY_SP));
                }
                path.push(segment);
                list.push(UseTree::from_path(path, DUMMY_SP));
            }
            if list.is_empty() {
                continue;
            }
            if let [only] = list.as_mut_slice() {
                let bare_self = matches!(
                    only.path.as_slice(),
                    [UseSegment { kind: UseSegmentKind::Slf(_), .. }]
                );
                if !bare_self || parent == 0 {
                    nodes.get_mut(parent)?.suffix = core::mem::take(&mut only.path);
                    continue;
                }
            }
            for tree in &mut list {
                tree.path.reverse();
            }
            list.sort();
            list.dedup();
            nodes.get_mut(parent)?.suffix.push(UseSegment {
                kind: UseSegmentKind::List(list),
                style_edition,
            });
        }
        self.path = core::mem::take(&mut nodes.first_mut()?.suffix);
        self.path.reverse();
        Some(())
    }

    /// If this tree ends in `::self`, rewrite it to `::{self}`.
    fn nest_trailing_self(mut self) -> UseTree {
        if let Some(UseSegment {
            kind: UseSegmentKind::Slf(..),
            ..
        }) = self.path.last()
        {
            let Some(self_segment) = self.path.pop() else {
                return self;
            };
            let style_edition = self_segment.style_edition;
            let kind = UseSegmentKind::List(vec![UseTree::from_path(vec![self_segment], DUMMY_SP)]);
            self.path.push(UseSegment {
                kind,
                style_edition,
            });
        }
        self
    }
}

impl Hash for UseTree {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.path.hash(state);
    }
}

impl PartialOrd for UseSegment {
    fn partial_cmp(&self, other: &UseSegment) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl PartialOrd for UseTree {
    fn partial_cmp(&self, other: &UseTree) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for UseSegment {
    fn cmp(&self, other: &UseSegment) -> Ordering {
        use self::UseSegmentKind::*;

        fn is_upper_snake_case(s: &str) -> bool {
            s.chars()
                .all(|c| c.is_uppercase() || c == '_' || c.is_numeric())
        }

        let compare_aliases = |a: &Option<String>, b: &Option<String>| match (a, b) {
            (Some(sa), Some(sb)) if self.style_edition >= StyleEdition::Edition2024 => {
                version_sort(sa.trim_start_matches("r#"), sb.trim_start_matches("r#"))
            }
            (Some(_), Some(_)) | (None, _) | (_, None) => a.cmp(b),
        };
        match (&self.kind, &other.kind) {
            (Slf(a), Slf(b)) | (Super(a), Super(b)) | (Crate(a), Crate(b)) => compare_aliases(a, b),
            (Glob, Glob) => Ordering::Equal,
            (Ident(pia, aa), Ident(pib, ab)) => {
                let (ia, ib) = if self.style_edition >= StyleEdition::Edition2024 {
                    (pia.trim_start_matches("r#"), pib.trim_start_matches("r#"))
                } else {
                    (pia.as_str(), pib.as_str())
                };

                let ident_ord = if self.style_edition >= StyleEdition::Edition2024 {
                    version_sort(ia, ib)
                } else {
                    fn sorting_key(ident: &str) -> (bool, bool, &str) {
                        // snake_case < CamelCase < UPPER_SNAKE_CASE
                        (
                            is_upper_snake_case(ident),
                            ident.starts_with(char::is_uppercase),
                            ident,
                        )
                    }

                    sorting_key(ia).cmp(&sorting_key(ib))
                };

                ident_ord.then_with(|| compare_aliases(aa, ab))
            }
            (List(a), List(b)) => a.iter().cmp(b.iter()),
            (Slf(_), _) => Ordering::Less,
            (_, Slf(_)) => Ordering::Greater,
            (Super(_), _) => Ordering::Less,
            (_, Super(_)) => Ordering::Greater,
            (Crate(_), _) => Ordering::Less,
            (_, Crate(_)) => Ordering::Greater,
            (Ident(..), _) => Ordering::Less,
            (_, Ident(..)) => Ordering::Greater,
            (Glob, _) => Ordering::Less,
            (_, Glob) => Ordering::Greater,
        }
    }
}
impl Ord for UseTree {
    fn cmp(&self, other: &UseTree) -> Ordering {
        let mut alias_order = Ordering::Equal;
        for (a, b) in self.path.iter().zip(other.path.iter()) {
            let ord = a.cmp(b);
            // The comparison without aliases is a hack to avoid situations like
            // comparing `a::b` to `a as c` - where the latter should be ordered
            // first since it is shorter.
            if ord != Ordering::Equal
                && ((a.get_alias().is_none() && b.get_alias().is_none())
                    || a.remove_alias().cmp(&b.remove_alias()) != Ordering::Equal)
            {
                return ord;
            }
            alias_order = alias_order.then(ord);
        }

        self.path.len().cmp(&other.path.len()).then(alias_order)
    }
}

fn rewrite_nested_use_tree(
    context: &RewriteContext<'_>,
    use_tree_list: &[UseTree],
    shape: Shape,
) -> RewriteResult {
    let mut list_items = Vec::with_capacity(use_tree_list.len().min(crate::MAX_INITIAL_CAPACITY));
    let nested_shape = match context.config.imports_indent() {
        IndentStyle::Block => shape
            .block_indent(context.config.tab_spaces())
            .with_max_width(context.config)
            .sub_width_opt(1)
            .unknown_error()?,
        IndentStyle::Visual => shape.visual_indent(0),
    };
    for use_tree in use_tree_list {
        if let Some(mut list_item) = use_tree.list_item.clone() {
            list_item.item = use_tree.rewrite_result(context, nested_shape);
            list_items.push(list_item);
        } else {
            list_items.push(ListItem::from_str(
                use_tree.rewrite_result(context, nested_shape)?,
            ));
        }
    }
    let has_nested_list = use_tree_list.iter().any(|use_segment| {
        use_segment.path.last().map_or(false, |last_segment| {
            matches!(last_segment.kind, UseSegmentKind::List(..))
        })
    });

    let remaining_width = if has_nested_list {
        0
    } else {
        shape.width.saturating_sub(2)
    };

    let tactic = definitive_tactic(
        &list_items,
        context.config.imports_layout(),
        Separator::Comma,
        remaining_width,
    );

    let ends_with_newline = context.config.imports_indent() == IndentStyle::Block
        && tactic != DefinitiveListTactic::Horizontal;
    let trailing_separator = if ends_with_newline {
        context.config.trailing_comma()
    } else {
        SeparatorTactic::Never
    };
    let fmt = ListFormatting::new(nested_shape, context.config)
        .tactic(tactic)
        .trailing_separator(trailing_separator)
        .ends_with_newline(ends_with_newline)
        .preserve_newline(true)
        .nested(has_nested_list);

    let list_str = write_list(&list_items, &fmt)?;

    let result = if (list_str.contains('\n')
        || list_str.len() > remaining_width
        || tactic == DefinitiveListTactic::Vertical)
        && context.config.imports_indent() == IndentStyle::Block
    {
        format!(
            "{{\n{}{}\n{}}}",
            nested_shape.indent.to_string(context.config),
            list_str,
            shape.indent.to_string(context.config)
        )
    } else {
        format!("{{{list_str}}}")
    };

    Ok(result)
}

impl Rewrite for UseSegment {
    fn rewrite_result(&self, context: &RewriteContext<'_>, shape: Shape) -> RewriteResult {
        Ok(match self.kind {
            UseSegmentKind::Ident(ref ident, Some(ref rename)) => {
                format!("{ident} as {rename}")
            }
            UseSegmentKind::Ident(ref ident, None) => ident.clone(),
            UseSegmentKind::Slf(Some(ref rename)) => format!("self as {rename}"),
            UseSegmentKind::Slf(None) => "self".to_owned(),
            UseSegmentKind::Super(Some(ref rename)) => format!("super as {rename}"),
            UseSegmentKind::Super(None) => "super".to_owned(),
            UseSegmentKind::Crate(Some(ref rename)) => format!("crate as {rename}"),
            UseSegmentKind::Crate(None) => "crate".to_owned(),
            UseSegmentKind::Glob => "*".to_owned(),
            UseSegmentKind::List(ref use_tree_list) => {
                rewrite_nested_use_tree(
                    context,
                    use_tree_list,
                    // 1 = "{" and "}"
                    shape
                        .offset_left_opt(1)
                        .and_then(|s| s.sub_width_opt(1))
                        .unknown_error()?,
                )?
            }
        })
    }
}

impl Rewrite for UseTree {
    // This does NOT format attributes and visibility or add a trailing `;`.
    fn rewrite_result(&self, context: &RewriteContext<'_>, mut shape: Shape) -> RewriteResult {
        let mut result = String::with_capacity(256);
        let mut iter = self.path.iter().peekable();
        while let Some(segment) = iter.next() {
            let segment_str = segment.rewrite_result(context, shape)?;
            result.push_str(&segment_str);
            if iter.peek().is_some() {
                result.push_str("::");
                // 2 = "::"
                shape = shape.offset_left(2 + segment_str.len(), self.span())?;
            }
        }
        Ok(result)
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum SharedPrefix {
    Crate,
    Module,
    One,
}
