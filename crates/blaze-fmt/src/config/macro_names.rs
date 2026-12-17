// Follows `src/tools/rustfmt/src/config/macro_names.rs` at rust-lang/rust 12433c307 (MIT or Apache-2.0).

//! This module contains types and functions to support formatting specific macros.

use crate::iter::IterExt;
use std::alloc::Global;
use core::{fmt, str};

/// Defines the name of a macro.
#[derive(Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub struct MacroName(String);

impl MacroName {
    pub fn new(other: String) -> Self {
        Self(other)
    }
}

impl fmt::Display for MacroName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

impl From<MacroName> for String {
    fn from(other: MacroName) -> Self {
        other.0
    }
}

/// Defines a selector to match against a macro.
#[derive(Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub enum MacroSelector {
    Name(MacroName),
    All,
}

impl MacroSelector {
    fn as_str(&self) -> &str {
        match self {
            Self::Name(name) => &name.0,
            Self::All => "*",
        }
    }
}

impl fmt::Display for MacroSelector {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.pad(self.as_str())
    }
}

impl<'a> blaze_data::ToValue<blaze_own::Alloc<'a>> for MacroSelector {
    fn to_value(&self, alloc: blaze_own::Alloc<'a>) -> blaze_data::Value<blaze_own::Alloc<'a>> {
        super::config_type::toml_text(self.as_str(), alloc)
    }
}

impl str::FromStr for MacroSelector {
    type Err = core::convert::Infallible;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        Ok(match s {
            "*" => MacroSelector::All,
            name => MacroSelector::Name(MacroName(name.to_owned())),
        })
    }
}

/// A set of macro selectors.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct MacroSelectors(pub Vec<MacroSelector>);

impl fmt::Display for MacroSelectors {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.0.iter().format(", "))
    }
}

/// Why an override's text is no list of macro selectors: not JSON, or JSON that is not a list
/// of strings (the path in it named).
#[derive(Debug)]
pub enum MacroSelectorsError {
    Json(blaze_json::FromJsonError<Global>),
}

impl fmt::Display for MacroSelectorsError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            MacroSelectorsError::Json(e) => write!(f, "{e}"),
        }
    }
}

impl core::error::Error for MacroSelectorsError {}

// This impl is needed for `Config::override_value` to work for use in tests.
impl str::FromStr for MacroSelectors {
    type Err = MacroSelectorsError;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        // The crate's allocator is still the global one (config/mod.rs reads rustfmt.toml in
        // it too); `FromStr` has no allocator to take.
        let raw: Vec<String> =
            blaze_json::from_slice_in(s.as_bytes(), blaze_json::Limits::SHIPPED, Global)
                .map_err(MacroSelectorsError::Json)?;
        Ok(Self(
            raw.iter()
                .map(|raw| {
                    let Ok(selector) = MacroSelector::from_str(raw);
                    selector
                })
                .collect(),
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::{MacroName, MacroSelector, MacroSelectors};

    #[test]
    fn selectors_read_from_a_json_list_of_names() {
        let Ok(read) = r#"["*", "lazy_static"]"#.parse::<MacroSelectors>() else {
            panic!("invalid MacroSelectors fixture");
        };
        assert_eq!(
            read,
            MacroSelectors(vec![
                MacroSelector::All,
                MacroSelector::Name(MacroName::new("lazy_static".to_owned())),
            ])
        );
    }

    /// The strict read refuses a list item that is not a string, naming its path.
    #[test]
    fn a_selector_that_is_not_a_string_is_refused_at_its_path() {
        let refused = r#"["a", 1]"#.parse::<MacroSelectors>().unwrap_err().to_string();
        assert_eq!(refused, "[1]: expected text, found integer");
    }
}
