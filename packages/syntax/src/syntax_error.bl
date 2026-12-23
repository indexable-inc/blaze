//! See docs for `SyntaxError`.

use core::fmt;

use crate::{TextRange, TextSize};

/// Represents the result of unsuccessful tokenization, parsing
/// or tree validation.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct SyntaxError(String, TextRange);

impl SyntaxError {
    pub fn new(message: impl Into<String>, range: TextRange) -> Self {
        Self(message.into(), range)
    }
    pub fn new_at_offset(message: impl Into<String>, offset: TextSize) -> Self {
        Self(message.into(), TextRange::empty(offset))
    }

    /// The heap the error holds, in bytes: its message.
    pub fn heap_bytes(&self) -> usize {
        self.0.capacity()
    }

    pub fn range(&self) -> TextRange {
        self.1
    }

    pub(crate) fn message(&self) -> &str {
        &self.0
    }

    pub fn with_range(mut self, range: TextRange) -> Self {
        self.1 = range;
        self
    }

    pub(crate) fn into_parts(self) -> (String, TextRange) {
        (self.0, self.1)
    }
}

impl fmt::Display for SyntaxError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

impl core::error::Error for SyntaxError {}
