// Follows `src/tools/rustfmt/src/config/lists.rs` at rust-lang/rust 12433c307 (MIT or Apache-2.0).

//! Configuration options related to rewriting a list.

use core::fmt;
use core::str::FromStr;

use crate::config::config_type_macro::ConfigEnum;

use crate::config::IndentStyle;

/// The definitive formatting tactic for lists.
#[derive(Eq, PartialEq, Debug, Copy, Clone)]
pub enum DefinitiveListTactic {
    Vertical,
    Horizontal,
    Mixed,
    /// Special case tactic for `format!()`, `write!()` style macros.
    SpecialMacro(usize),
}

impl DefinitiveListTactic {
    pub fn ends_with_newline(&self, indent_style: IndentStyle) -> bool {
        match indent_style {
            IndentStyle::Block => *self != DefinitiveListTactic::Horizontal,
            IndentStyle::Visual => false,
        }
    }
}

/// Formatting tactic for lists. This will be cast down to a
/// `DefinitiveListTactic` depending on the number and length of the items and
/// their comments.
#[derive(Debug, Copy, Clone, Eq, PartialEq)]
pub enum ListTactic {
    /// One item per row.
    Vertical,
    /// All items on one row.
    Horizontal,
    /// Try Horizontal layout, if that fails then vertical.
    HorizontalVertical,
    /// HorizontalVertical with a soft limit of n characters.
    LimitedHorizontalVertical(usize),
    /// Pack as many items as possible per row over (possibly) many rows.
    Mixed,
}

impl ConfigEnum for ListTactic {
    const INPUTS: &'static [Self] = &[
        Self::Vertical,
        Self::Horizontal,
        Self::HorizontalVertical,
        Self::Mixed,
    ];
    const HINT: &'static str = "[Vertical|Horizontal|HorizontalVertical|LimitedHorizontalVertical|Mixed]";

    fn spelling(self) -> &'static str {
        match self {
            Self::Vertical => "Vertical",
            Self::Horizontal => "Horizontal",
            Self::HorizontalVertical => "HorizontalVertical",
            Self::LimitedHorizontalVertical(_) => "LimitedHorizontalVertical",
            Self::Mixed => "Mixed",
        }
    }
}

impl fmt::Display for ListTactic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.spelling())
    }
}

impl FromStr for ListTactic {
    type Err = &'static str;

    fn from_str(text: &str) -> Result<Self, Self::Err> {
        Self::parse(text).ok_or(
            "Bad variant, expected one of: `Vertical` `Horizontal` `HorizontalVertical` `Mixed`",
        )
    }
}

#[derive(Debug, Copy, Clone, Eq, PartialEq)]
pub enum SeparatorTactic {
    Always,
    Never,
    Vertical,
}

impl ConfigEnum for SeparatorTactic {
    const INPUTS: &'static [Self] = &[
        Self::Always,
        Self::Never,
        Self::Vertical,
    ];
    const HINT: &'static str = "[Always|Never|Vertical]";

    fn spelling(self) -> &'static str {
        match self {
            Self::Always => "Always",
            Self::Never => "Never",
            Self::Vertical => "Vertical",
        }
    }
}

impl fmt::Display for SeparatorTactic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.spelling())
    }
}

impl FromStr for SeparatorTactic {
    type Err = &'static str;

    fn from_str(text: &str) -> Result<Self, Self::Err> {
        Self::parse(text).ok_or(
            "Bad variant, expected one of: `Always` `Never` `Vertical`",
        )
    }
}

impl SeparatorTactic {
    pub fn from_bool(b: bool) -> SeparatorTactic {
        if b {
            SeparatorTactic::Always
        } else {
            SeparatorTactic::Never
        }
    }
}

/// Where to put separator.
#[derive(Debug, Copy, Clone, Eq, PartialEq)]
pub enum SeparatorPlace {
    Front,
    Back,
}

impl ConfigEnum for SeparatorPlace {
    const INPUTS: &'static [Self] = &[
        Self::Front,
        Self::Back,
    ];
    const HINT: &'static str = "[Front|Back]";

    fn spelling(self) -> &'static str {
        match self {
            Self::Front => "Front",
            Self::Back => "Back",
        }
    }
}

impl fmt::Display for SeparatorPlace {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.spelling())
    }
}

impl FromStr for SeparatorPlace {
    type Err = &'static str;

    fn from_str(text: &str) -> Result<Self, Self::Err> {
        Self::parse(text).ok_or(
            "Bad variant, expected one of: `Front` `Back`",
        )
    }
}

impl SeparatorPlace {
    pub fn is_front(self) -> bool {
        self == SeparatorPlace::Front
    }

    pub fn is_back(self) -> bool {
        self == SeparatorPlace::Back
    }

    pub fn from_tactic(
        default: SeparatorPlace,
        tactic: DefinitiveListTactic,
        sep: &str,
    ) -> SeparatorPlace {
        match tactic {
            DefinitiveListTactic::Vertical => default,
            DefinitiveListTactic::Horizontal
            | DefinitiveListTactic::Mixed
            | DefinitiveListTactic::SpecialMacro(_) => {
                if sep == "," {
                    SeparatorPlace::Back
                } else {
                    default
                }
            }
        }
    }
}
