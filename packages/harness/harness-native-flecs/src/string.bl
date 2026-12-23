//! Owned UTF-8 string stored inline in ECS components (exact pointer-sized representation, zero C allocator).
use blaze_own::{Alloc, AllocFailure, DropWith, cap, replace_linear};
use blaze_text::Put;
use core::fmt;
use hyperion_layout::layout::{Layout, Prim, Recipe};

/// Component string stored as a thin niche-optimized `Option<Box<String>>` (8 bytes, 8-byte aligned on 64-bit).
#[derive(Clone, Default)]
pub struct ScriptString(Option<Box<std::string::String>>);

impl ScriptString {
    /// The string's contents, empty when default or empty.
    #[must_use]
    pub fn as_str(&self) -> &str {
        self.0.as_deref().map_or("", std::string::String::as_str)
    }
}

impl From<&str> for ScriptString {
    fn from(words: &str) -> Self {
        if words.is_empty() {
            Self(None)
        } else {
            Self(Some(Box::new(words.to_owned())))
        }
    }
}

impl From<std::string::String> for ScriptString {
    fn from(words: std::string::String) -> Self {
        if words.is_empty() {
            Self(None)
        } else {
            Self(Some(Box::new(words)))
        }
    }
}

impl blaze_text::Show for ScriptString {
    fn show<P: blaze_text::Put + ?Sized>(&self, out: &mut P) {
        out.put_str(self.as_str());
    }
}

impl PartialEq for ScriptString {
    fn eq(&self, other: &Self) -> bool {
        self.as_str() == other.as_str()
    }
}

impl Eq for ScriptString {}

impl fmt::Debug for ScriptString {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_str(), f)
    }
}

impl Layout for ScriptString {
    const RECIPE: &'static Recipe = &Recipe::Prim {
        name: "string",
        kind: Prim::Str,
        size: size_of::<Self>(),
        align: align_of::<Self>(),
    };
}

// Put is infallible. Keep the first allocation error and never expose partial text.
pub(crate) struct TextOutput<'a> {
    alloc: Alloc<'a>,
    text: cap::String,
    status: Result<(), AllocFailure>,
}

impl<'a> TextOutput<'a> {
    pub(crate) fn new(alloc: Alloc<'a>) -> Self {
        Self { alloc, text: cap::String::new(), status: Ok(()) }
    }

    #[cfg(feature = "json")]
    pub(crate) fn as_str(&self) -> Result<&str, AllocFailure> {
        self.status?;
        Ok(self.text.as_str())
    }

    pub(crate) fn finish(mut self) -> Result<cap::String, AllocFailure> {
        self.status?;
        Ok(replace_linear(&mut self.text, cap::String::new()))
    }
}

impl Put for TextOutput<'_> {
    fn put_str(&mut self, s: &str) {
        if self.status.is_ok() {
            self.status = with alloc = self.alloc { self.text.try_push_str(s) };
        }
    }
}

impl Drop for TextOutput<'_> {
    #[blaze::consumes]
    fn drop(&mut self) {
        replace_linear(&mut self.text, cap::String::new()).drop_with(self.alloc);
    }
}
