// Follows `src/tools/rustfmt/src/config/options.rs` at rust-lang/rust 12433c307 (MIT or Apache-2.0).

use std::collections::{HashSet, hash_set};
use core::fmt;
use std::path::{Path, PathBuf};
use core::str::FromStr;

use crate::config::config_type_macro::ConfigEnum;
use crate::iter::IterExt;

use crate::config::Config;
use crate::config::lists::ListTactic;

#[derive(Debug, Copy, Clone, Eq, PartialEq)]
pub enum NewlineStyle {
    /// Auto-detect based on the raw source input.
    Auto,
    /// Force CRLF (`\r\n`).
    Windows,
    /// Force CR (`\n`).
    Unix,
    /// `\r\n` in Windows, `\n` on other platforms.
    Native,
}

impl ConfigEnum for NewlineStyle {
    const INPUTS: &'static [Self] = &[
        Self::Auto,
        Self::Windows,
        Self::Unix,
        Self::Native,
    ];
    const HINT: &'static str = "[Auto|Windows|Unix|Native]";

    fn spelling(self) -> &'static str {
        match self {
            Self::Auto => "Auto",
            Self::Windows => "Windows",
            Self::Unix => "Unix",
            Self::Native => "Native",
        }
    }
}

impl fmt::Display for NewlineStyle {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.spelling())
    }
}

impl FromStr for NewlineStyle {
    type Err = &'static str;

    fn from_str(text: &str) -> Result<Self, Self::Err> {
        Self::parse(text).ok_or(
            "Bad variant, expected one of: `Auto` `Windows` `Unix` `Native`",
        )
    }
}

/// Where to put the opening brace of items (`fn`, `impl`, etc.).
#[derive(Debug, Copy, Clone, Eq, PartialEq)]
pub enum BraceStyle {
    /// Put the opening brace on the next line.
    AlwaysNextLine,
    /// Put the opening brace on the same line, if possible.
    PreferSameLine,
    /// Prefer the same line except where there is a where-clause, in which
    /// case force the brace to be put on the next line.
    SameLineWhere,
}

impl ConfigEnum for BraceStyle {
    const INPUTS: &'static [Self] = &[
        Self::AlwaysNextLine,
        Self::PreferSameLine,
        Self::SameLineWhere,
    ];
    const HINT: &'static str = "[AlwaysNextLine|PreferSameLine|SameLineWhere]";

    fn spelling(self) -> &'static str {
        match self {
            Self::AlwaysNextLine => "AlwaysNextLine",
            Self::PreferSameLine => "PreferSameLine",
            Self::SameLineWhere => "SameLineWhere",
        }
    }
}

impl fmt::Display for BraceStyle {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.spelling())
    }
}

impl FromStr for BraceStyle {
    type Err = &'static str;

    fn from_str(text: &str) -> Result<Self, Self::Err> {
        Self::parse(text).ok_or(
            "Bad variant, expected one of: `AlwaysNextLine` `PreferSameLine` `SameLineWhere`",
        )
    }
}

/// Where to put the opening brace of conditional expressions (`if`, `match`, etc.).
#[derive(Debug, Copy, Clone, Eq, PartialEq)]
pub enum ControlBraceStyle {
    /// K&R style, Rust community default
    AlwaysSameLine,
    /// Stroustrup style
    ClosingNextLine,
    /// Allman style
    AlwaysNextLine,
}

impl ConfigEnum for ControlBraceStyle {
    const INPUTS: &'static [Self] = &[
        Self::AlwaysSameLine,
        Self::ClosingNextLine,
        Self::AlwaysNextLine,
    ];
    const HINT: &'static str = "[AlwaysSameLine|ClosingNextLine|AlwaysNextLine]";

    fn spelling(self) -> &'static str {
        match self {
            Self::AlwaysSameLine => "AlwaysSameLine",
            Self::ClosingNextLine => "ClosingNextLine",
            Self::AlwaysNextLine => "AlwaysNextLine",
        }
    }
}

impl fmt::Display for ControlBraceStyle {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.spelling())
    }
}

impl FromStr for ControlBraceStyle {
    type Err = &'static str;

    fn from_str(text: &str) -> Result<Self, Self::Err> {
        Self::parse(text).ok_or(
            "Bad variant, expected one of: `AlwaysSameLine` `ClosingNextLine` `AlwaysNextLine`",
        )
    }
}

/// How to indent.
#[derive(Debug, Copy, Clone, Eq, PartialEq)]
pub enum IndentStyle {
    /// First line on the same line as the opening brace, all lines aligned with
    /// the first line.
    Visual,
    /// First line is on a new line and all lines align with **block** indent.
    Block,
}

impl ConfigEnum for IndentStyle {
    const INPUTS: &'static [Self] = &[
        Self::Visual,
        Self::Block,
    ];
    const HINT: &'static str = "[Visual|Block]";

    fn spelling(self) -> &'static str {
        match self {
            Self::Visual => "Visual",
            Self::Block => "Block",
        }
    }
}

impl fmt::Display for IndentStyle {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.spelling())
    }
}

impl FromStr for IndentStyle {
    type Err = &'static str;

    fn from_str(text: &str) -> Result<Self, Self::Err> {
        Self::parse(text).ok_or(
            "Bad variant, expected one of: `Visual` `Block`",
        )
    }
}

/// How to place a list-like items.
/// FIXME: Issue-3581: this should be renamed to ItemsLayout when publishing 2.0
#[derive(Debug, Copy, Clone, Eq, PartialEq)]
pub enum Density {
    /// Fit as much on one line as possible.
    Compressed,
    /// Items are placed horizontally if sufficient space, vertically otherwise.
    Tall,
    /// Place every item on a separate line.
    Vertical,
}

impl ConfigEnum for Density {
    const INPUTS: &'static [Self] = &[
        Self::Compressed,
        Self::Tall,
        Self::Vertical,
    ];
    const HINT: &'static str = "[Compressed|Tall|Vertical]";

    fn spelling(self) -> &'static str {
        match self {
            Self::Compressed => "Compressed",
            Self::Tall => "Tall",
            Self::Vertical => "Vertical",
        }
    }
}

impl fmt::Display for Density {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.spelling())
    }
}

impl FromStr for Density {
    type Err = &'static str;

    fn from_str(text: &str) -> Result<Self, Self::Err> {
        Self::parse(text).ok_or(
            "Bad variant, expected one of: `Compressed` `Tall` `Vertical`",
        )
    }
}

/// Spacing around type combinators.
#[derive(Debug, Copy, Clone, Eq, PartialEq)]
pub enum TypeDensity {
    /// No spaces around "=" and "+"
    Compressed,
    /// Spaces around " = " and " + "
    Wide,
}

impl ConfigEnum for TypeDensity {
    const INPUTS: &'static [Self] = &[
        Self::Compressed,
        Self::Wide,
    ];
    const HINT: &'static str = "[Compressed|Wide]";

    fn spelling(self) -> &'static str {
        match self {
            Self::Compressed => "Compressed",
            Self::Wide => "Wide",
        }
    }
}

impl fmt::Display for TypeDensity {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.spelling())
    }
}

impl FromStr for TypeDensity {
    type Err = &'static str;

    fn from_str(text: &str) -> Result<Self, Self::Err> {
        Self::parse(text).ok_or(
            "Bad variant, expected one of: `Compressed` `Wide`",
        )
    }
}

/// Heuristic settings that can be used to simply
/// the configuration of the granular width configurations
/// like `struct_lit_width`, `array_width`, etc.
#[derive(Debug, Copy, Clone, Eq, PartialEq)]
pub enum Heuristics {
    /// Turn off any heuristics
    Off,
    /// Turn on max heuristics
    Max,
    /// Use scaled values based on the value of `max_width`
    Default,
}

impl ConfigEnum for Heuristics {
    const INPUTS: &'static [Self] = &[
        Self::Off,
        Self::Max,
        Self::Default,
    ];
    const HINT: &'static str = "[Off|Max|Default]";

    fn spelling(self) -> &'static str {
        match self {
            Self::Off => "Off",
            Self::Max => "Max",
            Self::Default => "Default",
        }
    }
}

impl fmt::Display for Heuristics {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.spelling())
    }
}

impl FromStr for Heuristics {
    type Err = &'static str;

    fn from_str(text: &str) -> Result<Self, Self::Err> {
        Self::parse(text).ok_or(
            "Bad variant, expected one of: `Off` `Max` `Default`",
        )
    }
}

/// Heuristic settings for doc comments. Same as `Heuristics`, but `Inherit` will inherit the value
/// from the top-level configuration.
#[derive(Debug, Copy, Clone, Eq, PartialEq)]
pub enum DocCodeHeuristics {
    /// Inherit from the top-level configuration
    Inherit,
    /// Turn off any heuristics
    Off,
    /// Turn on max heuristics
    Max,
    /// Use scaled values based on the value of `max_width`
    Default,
}

impl ConfigEnum for DocCodeHeuristics {
    const INPUTS: &'static [Self] = &[
        Self::Inherit,
        Self::Off,
        Self::Max,
        Self::Default,
    ];
    const HINT: &'static str = "[Inherit|Off|Max|Default]";

    fn spelling(self) -> &'static str {
        match self {
            Self::Inherit => "Inherit",
            Self::Off => "Off",
            Self::Max => "Max",
            Self::Default => "Default",
        }
    }
}

impl fmt::Display for DocCodeHeuristics {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.spelling())
    }
}

impl FromStr for DocCodeHeuristics {
    type Err = &'static str;

    fn from_str(text: &str) -> Result<Self, Self::Err> {
        Self::parse(text).ok_or(
            "Bad variant, expected one of: `Inherit` `Off` `Max` `Default`",
        )
    }
}

impl DocCodeHeuristics {
    pub fn to_heuristics(self) -> Option<Heuristics> {
        match self {
            DocCodeHeuristics::Inherit => None,
            DocCodeHeuristics::Off => Some(Heuristics::Off),
            DocCodeHeuristics::Max => Some(Heuristics::Max),
            DocCodeHeuristics::Default => Some(Heuristics::Default),
        }
    }
}

impl Density {
    pub fn to_list_tactic(self, style_edition: StyleEdition, len: usize) -> ListTactic {
        match self {
            Density::Compressed => ListTactic::Mixed,
            Density::Tall => ListTactic::HorizontalVertical,
            Density::Vertical if len == 1 => {
                if style_edition <= StyleEdition::Edition2024 {
                    ListTactic::Horizontal
                } else {
                    ListTactic::HorizontalVertical
                }
            }
            Density::Vertical => ListTactic::Vertical,
        }
    }
}

/// Configuration for import groups, i.e. sets of imports separated by newlines.
#[derive(Debug, Copy, Clone, Eq, PartialEq)]
pub enum GroupImportsTactic {
    /// Keep groups as they are.
    Preserve,
    /// Discard existing groups, and create new groups for
    ///  1. `std` / `core` / `alloc` imports
    ///  2. other imports
    ///  3. `self` / `crate` / `super` imports
    StdExternalCrate,
    /// Discard existing groups, and create a single group for everything
    One,
}

impl ConfigEnum for GroupImportsTactic {
    const INPUTS: &'static [Self] = &[
        Self::Preserve,
        Self::StdExternalCrate,
        Self::One,
    ];
    const HINT: &'static str = "[Preserve|StdExternalCrate|One]";

    fn spelling(self) -> &'static str {
        match self {
            Self::Preserve => "Preserve",
            Self::StdExternalCrate => "StdExternalCrate",
            Self::One => "One",
        }
    }
}

impl fmt::Display for GroupImportsTactic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.spelling())
    }
}

impl FromStr for GroupImportsTactic {
    type Err = &'static str;

    fn from_str(text: &str) -> Result<Self, Self::Err> {
        Self::parse(text).ok_or(
            "Bad variant, expected one of: `Preserve` `StdExternalCrate` `One`",
        )
    }
}

/// How to merge imports.
#[derive(Debug, Copy, Clone, Eq, PartialEq)]
pub enum ImportGranularity {
    /// Do not merge imports.
    Preserve,
    /// Use one `use` statement per crate.
    Crate,
    /// Use one `use` statement per module.
    Module,
    /// Use one `use` statement per imported item.
    Item,
    /// Use one `use` statement including all items.
    One,
}

impl ConfigEnum for ImportGranularity {
    const INPUTS: &'static [Self] = &[
        Self::Preserve,
        Self::Crate,
        Self::Module,
        Self::Item,
        Self::One,
    ];
    const HINT: &'static str = "[Preserve|Crate|Module|Item|One]";

    fn spelling(self) -> &'static str {
        match self {
            Self::Preserve => "Preserve",
            Self::Crate => "Crate",
            Self::Module => "Module",
            Self::Item => "Item",
            Self::One => "One",
        }
    }
}

impl fmt::Display for ImportGranularity {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.spelling())
    }
}

impl FromStr for ImportGranularity {
    type Err = &'static str;

    fn from_str(text: &str) -> Result<Self, Self::Err> {
        Self::parse(text).ok_or(
            "Bad variant, expected one of: `Preserve` `Crate` `Module` `Item` `One`",
        )
    }
}

/// Controls how rustfmt should handle case in hexadecimal literals.
#[derive(Debug, Copy, Clone, Eq, PartialEq)]
pub enum HexLiteralCase {
    /// Leave the literal as-is
    Preserve,
    /// Ensure all literals use uppercase lettering
    Upper,
    /// Ensure all literals use lowercase lettering
    Lower,
}

impl ConfigEnum for HexLiteralCase {
    const INPUTS: &'static [Self] = &[
        Self::Preserve,
        Self::Upper,
        Self::Lower,
    ];
    const HINT: &'static str = "[Preserve|Upper|Lower]";

    fn spelling(self) -> &'static str {
        match self {
            Self::Preserve => "Preserve",
            Self::Upper => "Upper",
            Self::Lower => "Lower",
        }
    }
}

impl fmt::Display for HexLiteralCase {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.spelling())
    }
}

impl FromStr for HexLiteralCase {
    type Err = &'static str;

    fn from_str(text: &str) -> Result<Self, Self::Err> {
        Self::parse(text).ok_or(
            "Bad variant, expected one of: `Preserve` `Upper` `Lower`",
        )
    }
}

/// How to treat trailing zeros in floating-point literals.
#[derive(Debug, Copy, Clone, Eq, PartialEq)]
pub enum FloatLiteralTrailingZero {
    /// Leave the literal as-is.
    Preserve,
    /// Add a trailing zero to the literal.
    Always,
    /// Add a trailing zero by default. If the literal contains an exponent or a suffix, the zero
    /// and the preceding period are removed.
    IfNoPostfix,
    /// Remove the trailing zero. If the literal contains an exponent or a suffix, the preceding
    /// period is also removed.
    Never,
}

impl ConfigEnum for FloatLiteralTrailingZero {
    const INPUTS: &'static [Self] = &[
        Self::Preserve,
        Self::Always,
        Self::IfNoPostfix,
        Self::Never,
    ];
    const HINT: &'static str = "[Preserve|Always|IfNoPostfix|Never]";

    fn spelling(self) -> &'static str {
        match self {
            Self::Preserve => "Preserve",
            Self::Always => "Always",
            Self::IfNoPostfix => "IfNoPostfix",
            Self::Never => "Never",
        }
    }
}

impl fmt::Display for FloatLiteralTrailingZero {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.spelling())
    }
}

impl FromStr for FloatLiteralTrailingZero {
    type Err = &'static str;

    fn from_str(text: &str) -> Result<Self, Self::Err> {
        Self::parse(text).ok_or(
            "Bad variant, expected one of: `Preserve` `Always` `IfNoPostfix` `Never`",
        )
    }
}

/// What Rustfmt should emit. Mostly corresponds to the `--emit` command line
/// option.
#[derive(Debug, Copy, Clone, Eq, PartialEq)]
pub enum EmitMode {
    /// Emits to files.
    Files,
    /// Writes the output to stdout.
    Stdout,
    /// Displays how much of the input file was processed
    Coverage,
    /// Unfancy stdout
    Checkstyle,
    /// Writes the resulting diffs in a JSON format. Returns an empty array
    /// `[]` if there were no diffs.
    Json,
    /// Output the changed lines (for internal value only)
    ModifiedLines,
    /// Checks if a diff can be generated. If so, rustfmt outputs a diff and
    /// quits with exit code 1.
    /// This option is designed to be run in CI where a non-zero exit signifies
    /// non-standard code formatting. Used for `--check`.
    Diff,
}

impl ConfigEnum for EmitMode {
    const INPUTS: &'static [Self] = &[
        Self::Files,
        Self::Stdout,
        Self::Coverage,
        Self::Checkstyle,
        Self::Json,
        Self::ModifiedLines,
        Self::Diff,
    ];
    const HINT: &'static str = "[Files|Stdout|Coverage|Checkstyle|Json|ModifiedLines|Diff]";

    fn spelling(self) -> &'static str {
        match self {
            Self::Files => "Files",
            Self::Stdout => "Stdout",
            Self::Coverage => "Coverage",
            Self::Checkstyle => "Checkstyle",
            Self::Json => "Json",
            Self::ModifiedLines => "ModifiedLines",
            Self::Diff => "Diff",
        }
    }
}

impl fmt::Display for EmitMode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.spelling())
    }
}

impl FromStr for EmitMode {
    type Err = &'static str;

    fn from_str(text: &str) -> Result<Self, Self::Err> {
        Self::parse(text).ok_or(
            "Bad variant, expected one of: `Files` `Stdout` `Coverage` `Checkstyle` `Json` `ModifiedLines` `Diff`",
        )
    }
}

/// Client-preference for coloured output.
#[derive(Debug, Copy, Clone, Eq, PartialEq)]
pub enum Color {
    /// Always use color, whether it is a piped or terminal output
    Always,
    /// Never use color
    Never,
    /// Automatically use color, if supported by terminal
    Auto,
}

impl ConfigEnum for Color {
    const INPUTS: &'static [Self] = &[
        Self::Always,
        Self::Never,
        Self::Auto,
    ];
    const HINT: &'static str = "[Always|Never|Auto]";

    fn spelling(self) -> &'static str {
        match self {
            Self::Always => "Always",
            Self::Never => "Never",
            Self::Auto => "Auto",
        }
    }
}

impl Color {
    pub(crate) fn parse_variant(text: &str) -> Option<Self> {
        Self::parse(text)
    }
}

impl fmt::Display for Color {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.spelling())
    }
}

impl FromStr for Color {
    type Err = &'static str;

    fn from_str(text: &str) -> Result<Self, Self::Err> {
        Self::parse(text).ok_or(
            "Bad variant, expected one of: `Always` `Never` `Auto`",
        )
    }
}

/// rustfmt format style version.
#[derive(Debug, Copy, Clone, Eq, PartialEq)]
pub enum Version {
    /// 1.x.y. When specified, rustfmt will format in the same style as 1.0.0.
    One,
    /// 2.x.y. When specified, rustfmt will format in the latest style.
    Two,
}

impl ConfigEnum for Version {
    const INPUTS: &'static [Self] = &[
        Self::One,
        Self::Two,
    ];
    const HINT: &'static str = "[One|Two]";

    fn spelling(self) -> &'static str {
        match self {
            Self::One => "One",
            Self::Two => "Two",
        }
    }
}

impl Version {
    pub(crate) fn parse_variant(text: &str) -> Option<Self> {
        Self::parse(text)
    }
}

impl fmt::Display for Version {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.spelling())
    }
}

impl FromStr for Version {
    type Err = &'static str;

    fn from_str(text: &str) -> Result<Self, Self::Err> {
        Self::parse(text).ok_or(
            "Bad variant, expected one of: `One` `Two`",
        )
    }
}

impl Color {
    /// Whether we should use a coloured terminal.
    pub fn use_colored_tty(self) -> bool {
        match self {
            Color::Always | Color::Auto => true,
            Color::Never => false,
        }
    }
}

/// How chatty should Rustfmt be?
#[derive(Debug, Copy, Clone, Eq, PartialEq)]
pub enum Verbosity {
    /// Emit more.
    Verbose,
    /// Default.
    Normal,
    /// Emit as little as possible.
    Quiet,
}

impl ConfigEnum for Verbosity {
    const INPUTS: &'static [Self] = &[
        Self::Verbose,
        Self::Normal,
        Self::Quiet,
    ];
    const HINT: &'static str = "[Verbose|Normal|Quiet]";

    fn spelling(self) -> &'static str {
        match self {
            Self::Verbose => "Verbose",
            Self::Normal => "Normal",
            Self::Quiet => "Quiet",
        }
    }
}

impl fmt::Display for Verbosity {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.spelling())
    }
}

impl FromStr for Verbosity {
    type Err = &'static str;

    fn from_str(text: &str) -> Result<Self, Self::Err> {
        Self::parse(text).ok_or(
            "Bad variant, expected one of: `Verbose` `Normal` `Quiet`",
        )
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct WidthHeuristics {
    // Maximum width of the args of a function call before falling back
    // to vertical formatting.
    pub(crate) fn_call_width: usize,
    // Maximum width of the args of a function-like attributes before falling
    // back to vertical formatting.
    pub(crate) attr_fn_like_width: usize,
    // Maximum width in the body of a struct lit before falling back to
    // vertical formatting.
    pub(crate) struct_lit_width: usize,
    // Maximum width in the body of a struct variant before falling back
    // to vertical formatting.
    pub(crate) struct_variant_width: usize,
    // Maximum width of an array literal before falling back to vertical
    // formatting.
    pub(crate) array_width: usize,
    // Maximum length of a chain to fit on a single line.
    pub(crate) chain_width: usize,
    // Maximum line length for single line if-else expressions. A value
    // of zero means always break if-else expressions.
    pub(crate) single_line_if_else_max_width: usize,
    // Maximum line length for single line let-else statements. A value of zero means
    // always format the divergent `else` block over multiple lines.
    pub(crate) single_line_let_else_max_width: usize,
}

impl fmt::Display for WidthHeuristics {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl WidthHeuristics {
    // Using this WidthHeuristics means we ignore heuristics.
    pub fn null() -> WidthHeuristics {
        WidthHeuristics {
            fn_call_width: usize::MAX,
            attr_fn_like_width: usize::MAX,
            struct_lit_width: 0,
            struct_variant_width: 0,
            array_width: usize::MAX,
            chain_width: usize::MAX,
            single_line_if_else_max_width: 0,
            single_line_let_else_max_width: 0,
        }
    }

    pub fn set(max_width: usize) -> WidthHeuristics {
        WidthHeuristics {
            fn_call_width: max_width,
            attr_fn_like_width: max_width,
            struct_lit_width: max_width,
            struct_variant_width: max_width,
            array_width: max_width,
            chain_width: max_width,
            single_line_if_else_max_width: max_width,
            single_line_let_else_max_width: max_width,
        }
    }

    // scale the default WidthHeuristics according to max_width
    pub fn scaled(max_width: usize) -> WidthHeuristics {
        // Round the scale to tenths, then each scaled width to whole columns.
        // Split off whole units before multiplying so even usize::MAX fits.
        let width = max_width.max(100);
        let tenths = width / 10 + usize::from(width % 10 >= 5);
        let scaled = |base: usize| {
            (tenths / 10) * base + ((tenths % 10) * base + 5) / 10
        };
        WidthHeuristics {
            fn_call_width: scaled(60),
            attr_fn_like_width: scaled(70),
            struct_lit_width: scaled(18),
            struct_variant_width: scaled(35),
            array_width: scaled(60),
            chain_width: scaled(60),
            single_line_if_else_max_width: scaled(50),
            single_line_let_else_max_width: scaled(50),
        }
    }
}

impl ::core::str::FromStr for WidthHeuristics {
    type Err = &'static str;

    fn from_str(_: &str) -> Result<Self, Self::Err> {
        Err("WidthHeuristics is not parsable")
    }
}

impl Default for EmitMode {
    fn default() -> EmitMode {
        EmitMode::Files
    }
}

/// A set of directories, files and modules that rustfmt should ignore.
#[derive(Default, Clone, PartialEq)]
pub struct IgnoreList {
    /// A set of path specified in rustfmt.toml.
    path_set: HashSet<PathBuf>,
    /// A path to rustfmt.toml.
    rustfmt_toml_path: PathBuf,
}

impl fmt::Debug for IgnoreList {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("IgnoreList")
            .field("path_set", &self.sorted_paths())
            .field("rustfmt_toml_path", &self.rustfmt_toml_path)
            .finish()
    }
}

impl fmt::Display for IgnoreList {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "[{}]",
            self.sorted_paths()
                .into_iter()
                .format_with(", ", |path, f| f(&format_args!(
                    "{}",
                    path.to_string_lossy()
                )))
        )
    }
}

impl<'a> IntoIterator for &'a IgnoreList {
    type Item = &'a PathBuf;
    type IntoIter = hash_set::Iter<'a, PathBuf>;

    fn into_iter(self) -> Self::IntoIter {
        self.path_set.iter()
    }
}

impl IgnoreList {
    pub(crate) fn sorted_paths(&self) -> Vec<&PathBuf> {
        let mut paths: Vec<_> = self.into_iter().collect();
        paths.sort_unstable();
        paths
    }

    /// The list a rustfmt.toml's `ignore` names, before `add_prefix` gives it the file's directory.
    pub(crate) fn from_paths(path_set: HashSet<PathBuf>) -> IgnoreList {
        IgnoreList {
            path_set,
            rustfmt_toml_path: PathBuf::new(),
        }
    }

    pub fn add_prefix(&mut self, dir: &Path) {
        self.rustfmt_toml_path = dir.to_path_buf();
    }

    pub fn rustfmt_toml_path(&self) -> &Path {
        &self.rustfmt_toml_path
    }
}

impl FromStr for IgnoreList {
    type Err = &'static str;

    fn from_str(_: &str) -> Result<Self, Self::Err> {
        Err("IgnoreList is not parsable")
    }
}

/// Maps client-supplied options to Rustfmt's internals, mostly overriding
/// values in a config with values from the command line.
pub trait CliOptions {
    fn apply_to(self, config: &mut Config);

    /// It is ok if the returned path doesn't exist or is not canonicalized
    /// (i.e. the callers are expected to handle such cases).
    fn config_path(&self) -> Option<&Path>;
    fn edition(&self) -> Option<Edition>;
    fn style_edition(&self) -> Option<StyleEdition>;
    fn version(&self) -> Option<Version>;
}

/// The edition of the syntax and semantics of code (RFC 2052).
#[derive(Debug, Copy, Clone, Eq, PartialEq)]
pub enum Edition {
    /// Edition 2015.
    Edition2015,
    /// Edition 2018.
    Edition2018,
    /// Edition 2021.
    Edition2021,
    /// Edition 2024.
    Edition2024,
}

impl ConfigEnum for Edition {
    const INPUTS: &'static [Self] = &[
        Self::Edition2015,
        Self::Edition2018,
        Self::Edition2021,
        Self::Edition2024,
    ];
    const HINT: &'static str = "[2015|2018|2021|2024]";

    fn spelling(self) -> &'static str {
        match self {
            Self::Edition2015 => "2015",
            Self::Edition2018 => "2018",
            Self::Edition2021 => "2021",
            Self::Edition2024 => "2024",
        }
    }
}

impl Edition {
    pub(crate) fn parse_variant(text: &str) -> Option<Self> {
        Self::parse(text)
    }
}

impl fmt::Display for Edition {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.spelling())
    }
}

impl FromStr for Edition {
    type Err = &'static str;

    fn from_str(text: &str) -> Result<Self, Self::Err> {
        Self::parse(text).ok_or(
            "Bad variant, expected one of: `Edition2015` `Edition2018` `Edition2021` `Edition2024`",
        )
    }
}

impl Default for Edition {
    fn default() -> Edition {
        Edition::Edition2015
    }
}

impl From<Edition> for crate::span::edition::Edition {
    fn from(edition: Edition) -> Self {
        Self::from(StyleEdition::from(edition))
    }
}

impl From<Edition> for StyleEdition {
    fn from(edition: Edition) -> Self {
        match edition {
            Edition::Edition2015 => StyleEdition::Edition2015,
            Edition::Edition2018 => StyleEdition::Edition2018,
            Edition::Edition2021 => StyleEdition::Edition2021,
            Edition::Edition2024 => StyleEdition::Edition2024,
        }
    }
}

impl PartialOrd for Edition {
    fn partial_cmp(&self, other: &Edition) -> Option<core::cmp::Ordering> {
        crate::span::edition::Edition::partial_cmp(&(*self).into(), &(*other).into())
    }
}

/// Controls how rustfmt should handle leading pipes on match arms.
#[derive(Debug, Copy, Clone, Eq, PartialEq)]
pub enum MatchArmLeadingPipe {
    /// Place leading pipes on all match arms
    Always,
    /// Never emit leading pipes on match arms
    Never,
    /// Preserve any existing leading pipes
    Preserve,
}

impl ConfigEnum for MatchArmLeadingPipe {
    const INPUTS: &'static [Self] = &[
        Self::Always,
        Self::Never,
        Self::Preserve,
    ];
    const HINT: &'static str = "[Always|Never|Preserve]";

    fn spelling(self) -> &'static str {
        match self {
            Self::Always => "Always",
            Self::Never => "Never",
            Self::Preserve => "Preserve",
        }
    }
}

impl fmt::Display for MatchArmLeadingPipe {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.spelling())
    }
}

impl FromStr for MatchArmLeadingPipe {
    type Err = &'static str;

    fn from_str(text: &str) -> Result<Self, Self::Err> {
        Self::parse(text).ok_or(
            "Bad variant, expected one of: `Always` `Never` `Preserve`",
        )
    }
}

/// Defines the default values for each config according to the edition of the
/// [Style Guide] as per [RFC 3338]. Rustfmt output may differ between Style editions.
///
/// [Style Guide]: https://doc.rust-lang.org/nightly/style-guide/
/// [RFC 3338]: https://rust-lang.github.io/rfcs/3338-style-evolution.html
#[derive(Debug, Copy, Clone, Eq, PartialEq)]
pub enum StyleEdition {
    /// [Edition 2015]()
    Edition2015,
    /// [Edition 2018]()
    Edition2018,
    /// [Edition 2021]()
    Edition2021,
    /// [Edition 2024]().
    Edition2024,
    /// [Edition 2027]().
    Edition2027,
}

impl ConfigEnum for StyleEdition {
    const INPUTS: &'static [Self] = &[
        Self::Edition2015,
        Self::Edition2018,
        Self::Edition2021,
        Self::Edition2024,
        Self::Edition2027,
    ];
    const HINT: &'static str = "[2015|2018|2021|2024|2027 (unstable)]";

    fn spelling(self) -> &'static str {
        match self {
            Self::Edition2015 => "2015",
            Self::Edition2018 => "2018",
            Self::Edition2021 => "2021",
            Self::Edition2024 => "2024",
            Self::Edition2027 => "2027",
        }
    }

    fn stable(self) -> bool {
        self != Self::Edition2027
    }
}

impl StyleEdition {
    pub(crate) fn parse_variant(text: &str) -> Option<Self> {
        Self::parse(text)
    }
}

impl fmt::Display for StyleEdition {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.spelling())
    }
}

impl FromStr for StyleEdition {
    type Err = &'static str;

    fn from_str(text: &str) -> Result<Self, Self::Err> {
        Self::parse(text).ok_or(
            "Bad variant, expected one of: `Edition2015` `Edition2018` `Edition2021` `Edition2024` `Edition2027`",
        )
    }
}

impl From<StyleEdition> for crate::span::edition::Edition {
    fn from(edition: StyleEdition) -> Self {
        match edition {
            StyleEdition::Edition2015 => Self::Edition2015,
            StyleEdition::Edition2018 => Self::Edition2018,
            StyleEdition::Edition2021 => Self::Edition2021,
            StyleEdition::Edition2024 => Self::Edition2024,
            // TODO: should update to Edition2027 when it becomes available
            StyleEdition::Edition2027 => Self::Edition2024,
        }
    }
}

impl PartialOrd for StyleEdition {
    fn partial_cmp(&self, other: &StyleEdition) -> Option<core::cmp::Ordering> {
        // FIXME(ytmimi): Update `StyleEdition::Edition2027` logic when
        // `crate::span::edition::Edition::Edition2027` becomes available in the compiler
        match (self, other) {
            (Self::Edition2027, Self::Edition2027) => Some(core::cmp::Ordering::Equal),
            (_, Self::Edition2027) => Some(core::cmp::Ordering::Less),
            (Self::Edition2027, _) => Some(core::cmp::Ordering::Greater),
            (Self::Edition2015 | Self::Edition2018 | Self::Edition2021 | Self::Edition2024, _) => {
                crate::span::edition::Edition::partial_cmp(&(*self).into(), &(*other).into())
            }
        }
    }
}

#[test]
fn style_edition_comparisons() {
    // Style Edition 2015
    assert!(StyleEdition::Edition2015 == StyleEdition::Edition2015);
    assert!(StyleEdition::Edition2015 < StyleEdition::Edition2018);
    assert!(StyleEdition::Edition2015 < StyleEdition::Edition2021);
    assert!(StyleEdition::Edition2015 < StyleEdition::Edition2024);
    assert!(StyleEdition::Edition2015 < StyleEdition::Edition2027);

    // Style Edition 2018
    assert!(StyleEdition::Edition2018 > StyleEdition::Edition2015);
    assert!(StyleEdition::Edition2018 == StyleEdition::Edition2018);
    assert!(StyleEdition::Edition2018 < StyleEdition::Edition2021);
    assert!(StyleEdition::Edition2018 < StyleEdition::Edition2024);
    assert!(StyleEdition::Edition2018 < StyleEdition::Edition2027);

    // Style Edition 2021
    assert!(StyleEdition::Edition2021 > StyleEdition::Edition2015);
    assert!(StyleEdition::Edition2021 > StyleEdition::Edition2018);
    assert!(StyleEdition::Edition2021 == StyleEdition::Edition2021);
    assert!(StyleEdition::Edition2021 < StyleEdition::Edition2024);
    assert!(StyleEdition::Edition2021 < StyleEdition::Edition2027);

    // Style Edition 2024
    assert!(StyleEdition::Edition2024 > StyleEdition::Edition2015);
    assert!(StyleEdition::Edition2024 > StyleEdition::Edition2018);
    assert!(StyleEdition::Edition2024 > StyleEdition::Edition2021);
    assert!(StyleEdition::Edition2024 == StyleEdition::Edition2024);
    assert!(StyleEdition::Edition2024 < StyleEdition::Edition2027);

    // Style Edition 2024
    assert!(StyleEdition::Edition2027 > StyleEdition::Edition2015);
    assert!(StyleEdition::Edition2027 > StyleEdition::Edition2018);
    assert!(StyleEdition::Edition2027 > StyleEdition::Edition2021);
    assert!(StyleEdition::Edition2027 > StyleEdition::Edition2024);
    assert!(StyleEdition::Edition2027 == StyleEdition::Edition2027);
}
