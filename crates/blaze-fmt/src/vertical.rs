// Follows `src/tools/rustfmt/src/vertical.rs` at rust-lang/rust 12433c307 (MIT or Apache-2.0).

// Format with vertical alignment.

use core::cmp;

use crate::ast;
use crate::span::{BytePos, Span};
use crate::iter::IterExt;

use crate::comment::{combine_strs_with_missing_comments, find_comment_end};
use crate::config::lists::*;
use crate::expr::rewrite_field;
use crate::items::{rewrite_struct_field, rewrite_struct_field_prefix};
use crate::lists::{
    ListFormatting, ListItem, Separator, definitive_tactic, itemize_list, write_list,
};
use crate::rewrite::{Rewrite, RewriteContext, RewriteResult};
use crate::shape::{Indent, Shape};
use crate::source_map::SpanUtils;
use crate::spanned::Spanned;
use crate::utils::{
    contains_skip, is_attributes_extendable, mk_sp, rewrite_ident, trimmed_last_line_width,
};

pub(crate) trait AlignedItem {
    fn skip(&self) -> bool;
    fn get_span(&self) -> Span;
    fn rewrite_prefix(&self, context: &RewriteContext<'_>, shape: Shape) -> RewriteResult;
    fn rewrite_aligned_item(
        &self,
        context: &RewriteContext<'_>,
        shape: Shape,
        prefix_max_width: usize,
    ) -> RewriteResult;
}

macro_rules! aligned_field {
    ($ty:ty, $rewrite:ident, |$field:ident, $cx:ident, $attrs:ident| $prefix:block) => {
        impl AlignedItem for $ty {
            fn skip(&self) -> bool {
                contains_skip(&self.attrs)
            }

            fn get_span(&self) -> Span {
                self.span()
            }

            fn rewrite_prefix(&self, context: &RewriteContext<'_>, shape: Shape) -> RewriteResult {
                let ($field, $cx) = (self, context);
                let $attrs = self.attrs.rewrite_result(context, shape)?;
                let lo = self.span.lo();
                let start = self.attrs.last().map_or(lo, |attr| attr.span.hi());
                let (prefix, extendable) = $prefix;
                combine_strs_with_missing_comments(
                    context, &$attrs, &prefix, mk_sp(start, lo), shape, extendable,
                )
            }

            fn rewrite_aligned_item(
                &self,
                context: &RewriteContext<'_>,
                shape: Shape,
                prefix_max_width: usize,
            ) -> RewriteResult {
                $rewrite(context, self, shape, prefix_max_width)
            }
        }
    };
}

aligned_field!(ast::FieldDef, rewrite_struct_field, |field, cx, attrs| {
    let extendable = field.ident.is_none() && is_attributes_extendable(&attrs);
    (rewrite_struct_field_prefix(cx, field)?, extendable)
});

aligned_field!(ast::ExprField, rewrite_field, |field, cx, attrs| {
    (rewrite_ident(cx, field.ident), is_attributes_extendable(&attrs))
});

pub(crate) fn rewrite_with_alignment<T: AlignedItem>(
    mut fields: &[T],
    context: &RewriteContext<'_>,
    shape: Shape,
    mut span: Span,
    mut one_line_width: usize,
) -> Option<String> {
    // Append each group once. Recursing on the suffix copied it once per blank line.
    let mut result = String::new();
    while !fields.is_empty() {
        let (spaces, group_index) = if context.config.struct_field_align_threshold() > 0 {
            group_aligned_items(context, fields)
        } else {
            ("", fields.len() - 1)
        };
        let end_index = group_index.checked_add(1)?;
        let group = fields.get(..end_index)?;
        let rest = fields.get(end_index..)?;
        let end = if let Some(next) = rest.first() {
            one_line_width = 0;
            let gap = mk_sp(group.last()?.get_span().hi(), next.get_span().lo());
            let after_comma = context.snippet_provider.opt_span_after(gap, ",")?;
            let snippet = context.snippet(mk_sp(after_comma, gap.hi()));
            let comment = snippet.trim_start_matches([' ', '\t']);
            // Use original byte offsets. Joining lines drops CR bytes and assuming the
            // comma immediately follows a field can split a UTF-8 comment.
            if comment.starts_with("//") || comment.starts_with("/*") {
                let leading = snippet.len() - comment.len();
                after_comma + BytePos((leading + find_comment_end(comment)?) as u32)
            } else {
                after_comma
            }
        } else {
            span.hi()
        };
        result.push_str(&rewrite_aligned_items_inner(
            context,
            group,
            mk_sp(span.lo(), end),
            shape.indent,
            one_line_width,
            !rest.is_empty(),
        )?);
        result.push_str(spaces);
        if !rest.is_empty() {
            result.push_str(&shape.indent.to_string_with_newline(context.config));
        }
        fields = rest;
        span = mk_sp(end, span.hi());
    }
    Some(result)
}

fn struct_field_prefix_max_min_width<T: AlignedItem>(
    context: &RewriteContext<'_>,
    fields: &[T],
    shape: Shape,
) -> (usize, usize) {
    fields
        .iter()
        .map(|field| {
            field
                .rewrite_prefix(context, shape)
                .map(|field_str| trimmed_last_line_width(&field_str))
        })
        .try_fold((0, usize::MAX), |(max_len, min_len), len| {
            len.map(|len| (cmp::max(max_len, len), cmp::min(min_len, len)))
        })
        .unwrap_or((0, 0))
}

fn rewrite_aligned_items_inner<T: AlignedItem>(
    context: &RewriteContext<'_>,
    fields: &[T],
    span: Span,
    offset: Indent,
    one_line_width: usize,
    force_trailing_separator: bool,
) -> Option<String> {
    // 1 = ","
    let item_shape = Shape::indented(offset, context.config).sub_width_opt(1)?;
    let (mut field_prefix_max_width, field_prefix_min_width) =
        struct_field_prefix_max_min_width(context, fields, item_shape);
    let max_diff = field_prefix_max_width.saturating_sub(field_prefix_min_width);
    if max_diff > context.config.struct_field_align_threshold() {
        field_prefix_max_width = 0;
    }

    let mut items = itemize_list(
        context.snippet_provider,
        fields.iter(),
        "}",
        ",",
        |field| field.get_span().lo(),
        |field| field.get_span().hi(),
        |field| field.rewrite_aligned_item(context, item_shape, field_prefix_max_width),
        span.lo(),
        span.hi(),
        false,
    )
    .collect::<Vec<_>>();

    let tactic = definitive_tactic(
        &items,
        ListTactic::HorizontalVertical,
        Separator::Comma,
        one_line_width,
    );

    if tactic == DefinitiveListTactic::Horizontal {
        // since the items fits on a line, there is no need to align them
        let do_rewrite =
            |field: &T| -> RewriteResult { field.rewrite_aligned_item(context, item_shape, 0) };
        fields
            .iter()
            .zip(items.iter_mut())
            .for_each(|(field, list_item): (&T, &mut ListItem)| {
                if list_item.item.is_ok() {
                    list_item.item = do_rewrite(field);
                }
            });
    }

    let separator_tactic = if force_trailing_separator {
        SeparatorTactic::Always
    } else {
        context.config.trailing_comma()
    };

    let fmt = ListFormatting::new(item_shape, context.config)
        .tactic(tactic)
        .trailing_separator(separator_tactic)
        .preserve_newline(true);
    write_list(&items, &fmt).ok()
}

/// Returns the index in `fields` up to which a field belongs to the current group.
/// The returned string is the group separator to use when rewriting the fields.
/// Groups are defined by blank lines.
fn group_aligned_items<T: AlignedItem>(
    context: &RewriteContext<'_>,
    fields: &[T],
) -> (&'static str, usize) {
    let mut index = 0;
    for (field, next) in fields.iter().zip(fields.iter().skip(1)) {
        if field.skip() {
            return ("", index);
        }
        let span = mk_sp(field.get_span().hi(), next.get_span().lo());
        let snippet = context
            .snippet(span)
            .lines()
            .skip(1)
            .collect::<Vec<_>>()
            .join("\n");
        let has_blank_line = snippet
            .lines()
            .dropping_back(1)
            .any(|l| l.trim().is_empty());
        if has_blank_line {
            return ("\n", index);
        }
        index += 1;
    }
    ("", index)
}
