//! Compact, deterministic human- and LLM-readable AST explanation (`explain_ast`).

use core::fmt::{self, Write as _};

use blaze_own::{SharedAlloc, String as OwnString};

use crate::ast::QueryExpr;
use crate::range::{NumRange, RangeFilter};

/// Renders a compact, deterministic, human- and LLM-readable explanation of `expr`.
pub fn explain_ast<'a>(expr: &QueryExpr<'_>, alloc: SharedAlloc<'a>) -> OwnString<SharedAlloc<'a>> {
    let mut out = OwnString::new_in(alloc);
    // The string sink always reports success. A formatter error must
    // never expose a truncated explanation as a complete expression.
    if write_explain_ast(expr, &mut out).is_err() {
        out.truncate(0);
    }
    out
}

/// Writes the compact explanation of `expr` into any [`fmt::Write`] sink without allocating.
pub fn write_explain_ast<W: fmt::Write + ?Sized>(
    expr: &QueryExpr<'_>,
    out: &mut W,
) -> fmt::Result {
    match expr {
        QueryExpr::And(items) => {
            out.write_str("(AND")?;
            for item in items.iter() {
                out.write_char(' ')?;
                write_explain_ast(item, out)?;
            }
            out.write_char(')')
        }
        QueryExpr::Or(items) => {
            out.write_str("(OR")?;
            for item in items.iter() {
                out.write_char(' ')?;
                write_explain_ast(item, out)?;
            }
            out.write_char(')')
        }
        QueryExpr::Not(inner) => {
            out.write_str("(NOT ")?;
            write_explain_ast(inner, out)?;
            out.write_char(')')
        }
        QueryExpr::Term { lower, fuzzy_max_dist, boost, .. } => {
            out.write_str(lower.as_str())?;
            if *fuzzy_max_dist > 0 {
                write!(out, "~{fuzzy_max_dist}")?;
            }
            write_boost(*boost, out)
        }
        QueryExpr::Phrase { raw_lower, max_slop, boost, .. } => {
            write_quoted(raw_lower.as_str(), out)?;
            if *max_slop > 0 {
                write!(out, "~{max_slop}")?;
            }
            write_boost(*boost, out)
        }
        QueryExpr::Regex { pattern, case_insensitive } => {
            out.write_char('/')?;
            for ch in pattern.as_str().chars() {
                if ch == '/' {
                    out.write_str("\\/")?;
                } else {
                    out.write_char(ch)?;
                }
            }
            out.write_char('/')?;
            if *case_insensitive {
                out.write_char('i')?;
            }
            Ok(())
        }
        QueryExpr::Field { field, inner } => {
            out.write_str(field.as_str())?;
            out.write_char(':')?;
            write_explain_ast(inner, out)
        }
        QueryExpr::Range(filter) => write_range_filter(*filter, out),
        QueryExpr::SimilarTo { path } => {
            out.write_str("similar:")?;
            write_quoted(path.as_str(), out)
        }
    }
}

fn write_boost<W: fmt::Write + ?Sized>(boost: f32, out: &mut W) -> fmt::Result {
    if (boost - 1.0).abs() > f32::EPSILON {
        write!(out, "^{boost}")
    } else {
        Ok(())
    }
}

fn write_quoted<W: fmt::Write + ?Sized>(s: &str, out: &mut W) -> fmt::Result {
    out.write_char('"')?;
    for ch in s.chars() {
        match ch {
            '"' => out.write_str("\\\"")?,
            '\\' => out.write_str("\\\\")?,
            other => out.write_char(other)?,
        }
    }
    out.write_char('"')
}

fn write_range_filter<W: fmt::Write + ?Sized>(filter: RangeFilter, out: &mut W) -> fmt::Result {
    out.write_str(filter.field_name())?;
    out.write_char(':')?;
    match filter {
        RangeFilter::Size(r) => write_num_range(r, "B", out),
        RangeFilter::Mtime(t) => write_num_range(t.age_secs, "s", out),
        RangeFilter::Depth(r) => write_num_range(r, "", out),
        RangeFilter::Duration(r) => write_num_range(r, "s", out),
        RangeFilter::Resolution(r) => write_num_range(r, "p", out),
        RangeFilter::Width(r) => write_num_range(r, "px", out),
        RangeFilter::Height(r) => write_num_range(r, "px", out),
        RangeFilter::Pages(r) => write_num_range(r, "", out),
    }
}

fn write_num_range<T: Copy + Eq + fmt::Display, W: fmt::Write + ?Sized>(
    range: NumRange<T>,
    unit: &str,
    out: &mut W,
) -> fmt::Result {
    match (range.min, range.max) {
        (Some(lo), Some(hi)) if lo == hi && range.min_inclusive && range.max_inclusive => {
            write!(out, "{lo}{unit}")
        }
        (Some(lo), Some(hi)) => write!(out, "{lo}{unit}..{hi}{unit}"),
        (Some(lo), None) => {
            let op = if range.min_inclusive { ">=" } else { ">" };
            write!(out, "{op}{lo}{unit}")
        }
        (None, Some(hi)) => {
            let op = if range.max_inclusive { "<=" } else { "<" };
            write!(out, "{op}{hi}{unit}")
        }
        (None, None) => out.write_str(".."),
    }
}
