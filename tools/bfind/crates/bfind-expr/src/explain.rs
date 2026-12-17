//! Compact, deterministic human- and LLM-readable AST explanation (`explain_ast`).

use core::fmt;

use blaze_own::{AllocFailure, SharedAlloc, String as OwnString};

use crate::ast::QueryExpr;
use crate::range::{NumRange, RangeFilter};

#[derive(Debug)]
pub enum ExplainError {
    Allocation(AllocFailure),
    Format(fmt::Error),
    Limit(crate::ParseError),
}

// Diagnostics must also be safe for a directly constructed, invalid tree.
impl fmt::Debug for QueryExpr<'_> {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.validate() {
            Ok(()) => write_inner(self, out),
            Err(error) => out.debug_tuple("InvalidQueryExpr").field(&error).finish(),
        }
    }
}

/// Renders a complete explanation, preserving any string allocation refusal.
pub fn explain_ast<'a>(
    expr: &QueryExpr<'_>,
    alloc: SharedAlloc<'a>,
) -> Result<OwnString<SharedAlloc<'a>>, ExplainError> {
    expr.validate().map_err(ExplainError::Limit)?;
    render_in(alloc, |sink| write_inner(expr, sink))
}

pub(crate) fn render_in<'a>(
    alloc: SharedAlloc<'a>,
    write: impl FnOnce(&mut dyn fmt::Write) -> fmt::Result,
) -> Result<OwnString<SharedAlloc<'a>>, ExplainError> {
    struct Sink<'a> {
        text: OwnString<SharedAlloc<'a>>,
        failure: Option<AllocFailure>,
    }
    impl fmt::Write for Sink<'_> {
        fn write_str(&mut self, text: &str) -> fmt::Result {
            self.text.try_push_str(text).map_err(|err| {
                self.failure = Some(err);
                fmt::Error
            })
        }
    }
    let mut sink = Sink { text: OwnString::new_in(alloc), failure: None };
    let result = write(&mut sink);
    if let Some(err) = sink.failure {
        return Err(ExplainError::Allocation(err));
    }
    result.map_err(ExplainError::Format)?;
    Ok(sink.text)
}

/// Writes the compact explanation of `expr` into any [`fmt::Write`] sink without allocating.
pub fn write_explain_ast<W: fmt::Write + ?Sized>(
    expr: &QueryExpr<'_>,
    out: &mut W,
) -> fmt::Result {
    expr.validate().map_err(|_| fmt::Error)?;
    write_inner(expr, out)
}

fn write_inner<W: fmt::Write + ?Sized>(expr: &QueryExpr<'_>, out: &mut W) -> fmt::Result {
    match expr {
        QueryExpr::And(items) => {
            out.write_str("(AND")?;
            for item in items.iter() {
                out.write_char(' ')?;
                write_inner(item, out)?;
            }
            out.write_char(')')
        }
        QueryExpr::Or(items) => {
            out.write_str("(OR")?;
            for item in items.iter() {
                out.write_char(' ')?;
                write_inner(item, out)?;
            }
            out.write_char(')')
        }
        QueryExpr::Not(inner) => {
            out.write_str("(NOT ")?;
            write_inner(inner, out)?;
            out.write_char(')')
        }
        QueryExpr::Term { raw, fuzzy_max_dist, boost, .. } => {
            out.write_str(raw.as_str())?;
            if *fuzzy_max_dist > 0 {
                write!(out, "~{fuzzy_max_dist}")?;
            }
            write_boost(*boost, out)
        }
        QueryExpr::Phrase { raw, max_slop, boost, .. } => {
            write_quoted(raw.as_str(), out)?;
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
            write_inner(inner, out)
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
