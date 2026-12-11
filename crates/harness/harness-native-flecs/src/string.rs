//! Owned UTF-8 string stored inline in ECS components (exact pointer-sized representation, zero C allocator).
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
