//! Infer a common type from the values at each position in a sample.
//! Group by decoded key before descending so even sparse objects cost space
//! proportional to the keys present, without filling in missing cells.

use core::{alloc::Allocator, fmt};

use blaze_data::{Kind, Value};
use blaze_own::{String, Vec, format_in};

use crate::{Error, Limits, read_in};

/// Construct the consumer's description directly. Field names are borrowed
/// from the decoded sample for the duration of the call, in byte order.
pub trait ShapeBuilder {
    type Type;

    fn boolean(&self) -> Self::Type;
    /// The full JSON reader integer domain, including negative and large unsigned values.
    fn integer(&self) -> Self::Type;
    fn float(&self) -> Self::Type;
    fn text(&self) -> Self::Type;
    fn list(&self, item: Self::Type) -> Self::Type;
    fn option(&self, inner: Self::Type) -> Self::Type;
    fn record(&self, fields: &[(&str, Self::Type)]) -> Self::Type;
}

/// Why a sample did not determine a type. Paths start at `$` and use
/// zero-based indices and quoted keys, even when keys contain punctuation.
pub enum SampleError<A: Allocator> {
    Syntax { error: Error, line: usize, column: usize },
    Mixed { path: String<A>, expected: Kind, found: Kind },
    NoEvidence { path: String<A> },
    NonJson { path: String<A> },
}

impl<A: Allocator> fmt::Display for SampleError<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Syntax { error, line, column } => write!(f, "line {line}, column {column}: {error}"),
            Self::Mixed { path, expected, found } => write!(f, "{path}: expected {expected}, found {found}"),
            Self::NoEvidence { path } => write!(f, "{path}: supply at least one non-null sample"),
            Self::NonJson { path } => write!(f, "{path}: bytes have no JSON representation"),
        }
    }
}

impl<A: Allocator> fmt::Debug for SampleError<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl<A: Allocator> core::error::Error for SampleError<A> {}

/// Infer one shape under [`Limits::SHIPPED`]. Merge all rows of a list,
/// including nested lists, before deciding whether there is enough evidence.
/// A missing or null field is optional. Different non-null kinds conflict.
pub fn shape_in<A: Allocator + Clone, B: ShapeBuilder>(
    text: &str,
    builder: &B,
    alloc: A,
) -> Result<B::Type, SampleError<A>> {
    let bytes = text.as_bytes();
    let value = read_in(bytes, Limits::SHIPPED, alloc.clone()).map_err(|error| {
        let (line, column) = error.line_col(bytes);
        SampleError::Syntax { error, line, column }
    })?;
    infer(&[(Path::Root, &value)], 1, &Path::Root, builder, &alloc)
}

enum Path<'a> {
    Root,
    Index(&'a Path<'a>, usize),
    Key(&'a Path<'a>, &'a str),
}

impl Path<'_> {
    fn key(&self) -> &str {
        match self {
            Self::Key(_, name) => name,
            Self::Root | Self::Index(_, _) => "",
        }
    }
}

impl fmt::Display for Path<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Root => f.write_str("$"),
            Self::Index(parent, i) => write!(f, "{parent}[{i}]"),
            Self::Key(parent, name) => write!(f, "{parent}[{name:?}]"),
        }
    }
}

// The reader has already bounded recursion by the shipped depth. A sample
// borrows its parent path. Only an error needs to materialize the string.
fn infer<A: Allocator + Clone, B: ShapeBuilder>(
    samples: &[(Path<'_>, &Value<A>)],
    total: usize,
    parent: &Path<'_>,
    builder: &B,
    alloc: &A,
) -> Result<B::Type, SampleError<A>> {
    let mut first = None;
    let mut present = 0;
    let mut children = Vec::new_in(alloc.clone());
    for (path, value) in samples {
        if value.is_null() {
            continue;
        }
        present += 1;
        let found = value.kind();
        let (expected, _) = *first.get_or_insert((found, path));
        if expected != found {
            return Err(SampleError::Mixed { path: format_in!(alloc.clone(), "{path}"), expected, found });
        }
        match value {
            Value::List(list) => {
                for (i, item) in list.iter().enumerate() {
                    children.push((Path::Index(path, i), item));
                }
            }
            Value::Map(map) => {
                for (name, field) in map.iter() {
                    children.push((Path::Key(path, name), field));
                }
            }
            Value::Null | Value::Int(_) | Value::Bool(_) | Value::Float(_) | Value::Text(_) | Value::Bytes(_) => {}
        }
    }
    let Some((kind, at)) = first else {
        let at = samples.first().map_or(parent, |(path, _)| path);
        return Err(SampleError::NoEvidence { path: format_in!(alloc.clone(), "{at}") });
    };
    let ty = match kind {
        Kind::Bool => builder.boolean(),
        Kind::Int => builder.integer(),
        Kind::Float => builder.float(),
        Kind::Text => builder.text(),
        Kind::List => builder.list(infer(children.as_slice(), children.len(), at, builder, alloc)?),
        Kind::Map => {
            children.sort_stable_by(|a, b| a.0.key().cmp(b.0.key()), alloc.clone());
            let mut fields = Vec::new_in(alloc.clone());
            for column in children.as_slice().chunk_by(|a, b| a.0.key() == b.0.key()) {
                if let Some((path, _)) = column.first() {
                    fields.push((path.key(), infer(column, present, at, builder, alloc)?));
                }
            }
            builder.record(fields.as_slice())
        }
        Kind::Bytes | Kind::Null => return Err(SampleError::NonJson { path: format_in!(alloc.clone(), "{at}") }),
    };
    Ok(if present < total { builder.option(ty) } else { ty })
}
