// Follows `src/tools/rustfmt/src/config/config_type.rs` at rust-lang/rust 12433c307 (MIT or Apache-2.0).

use std::collections::HashSet;
use core::fmt;
use std::path::PathBuf;
use core::str::FromStr;

use blaze_data::{Map, ToValue, Value};
use blaze_own::Alloc;
use blaze_toml::{Item, Kind};

use crate::config::file_lines::FileLines;
use crate::config::macro_names::{MacroSelector, MacroSelectors};
use crate::config::options::{IgnoreList, WidthHeuristics};

/// Trait for types that can be used in `Config`.
pub(crate) trait ConfigType: Sized {
    /// Returns hint text for use in `Config::print_docs()`. For enum types, this is a
    /// pipe-separated list of variants; for other types it returns `<type>`.
    fn doc_hint() -> String;

    /// Return `true` if the variant (i.e. value of this type) is stable.
    ///
    /// Enums can opt out for individual experimental variants.
    fn stable_variant(&self) -> bool {
        true
    }

    /// The option's value as a rustfmt.toml writes it, read from its TOML item; a value of
    /// another shape is refused, naming where in the item.
    fn from_toml(item: Item<'_, '_, '_>) -> Result<Self, OptionRefusal>;

    /// Option-specific constraints shared by TOML and inline overrides.
    fn validate(&self, _key: &str) -> Result<(), Refusal> {
        Ok(())
    }

    fn parse_override(key: &str, text: &str) -> Option<Self>
    where
        Self: FromStr,
    {
        match text.parse::<Self>() {
            Ok(value) if value.validate(key).is_ok() => Some(value),
            Ok(_) | Err(_) => None,
        }
    }

    /// The option's value as TOML in `alloc`, for `--print-config`.
    fn to_toml<'a>(&self, alloc: Alloc<'a>) -> Result<Value<Alloc<'a>>, NoTomlForm>;
}

/// Why a rustfmt.toml option's value was refused: the byte offset of the part refused, the
/// path from the option down to it (`.fn_call_width`, `[2]`; empty for the value itself), and
/// what is wrong with it.
#[derive(Debug)]
pub(crate) struct OptionRefusal {
    pub(crate) at: usize,
    pub(crate) below: String,
    pub(crate) what: Refusal,
}

impl OptionRefusal {
    pub(super) fn new(item: Item<'_, '_, '_>, what: Refusal) -> OptionRefusal {
        OptionRefusal {
            at: item.span().start,
            below: String::new(),
            what,
        }
    }

    pub(super) fn expected(item: Item<'_, '_, '_>, expected: &'static str) -> OptionRefusal {
        OptionRefusal::new(
            item,
            Refusal::Expected {
                expected,
                found: item.kind(),
            },
        )
    }

    /// The refusal of a part of the value, `step` (`.key` or `[index]`) below it.
    fn under(mut self, step: fmt::Arguments<'_>) -> OptionRefusal {
        self.below.insert_str(0, &step.to_string());
        self
    }
}

/// What is wrong with a rustfmt.toml option's value.
#[derive(Debug)]
pub enum Refusal {
    /// A value of another TOML type.
    Expected { expected: &'static str, found: Kind },
    /// A negative or too large integer where an unsigned one goes.
    NotUnsigned(i64, core::num::TryFromIntError),
    ZeroTabWidth,
    WhitespaceTooLarge(usize),
    /// An integer past the platform's `isize`.
    NotSigned(i64, core::num::TryFromIntError),
    /// A string that names none of the option's values.
    UnknownVariant {
        found: String,
        allowed: Vec<&'static str>,
    },
    /// A table without a key it must have.
    MissingField(&'static str),
    /// A table with a key it does not take.
    UnknownField(String),
    /// `file_lines`, which only `--file-lines` sets.
    CliOnly,
}

impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Refusal::Expected { expected, found } => {
                write!(f, "expected {expected}, found {}", found.name())
            }
            Refusal::NotUnsigned(n, cause) => {
                write!(f, "expected an unsigned integer, found {n}: {cause}")
            }
            Refusal::ZeroTabWidth => f.write_str("tab width must be positive"),
            Refusal::WhitespaceTooLarge(n) => {
                write!(f, "{n} exceeds the formatter's whitespace or width limit")
            }
            Refusal::NotSigned(n, cause) => {
                write!(f, "{n} is past a signed integer of this platform: {cause}")
            }
            Refusal::UnknownVariant { found, allowed } => {
                write!(f, "unknown variant `{found}`, expected one of ")?;
                for (at, value) in allowed.iter().enumerate() {
                    if at > 0 {
                        f.write_str(", ")?;
                    }
                    write!(f, "`{value}`")?;
                }
                Ok(())
            }
            Refusal::MissingField(field) => write!(f, "missing field `{field}`"),
            Refusal::UnknownField(field) => write!(f, "unknown field `{field}`"),
            Refusal::CliOnly => f.write_str(
                "FileLines cannot be deserialized from a project rustfmt.toml file: please \
                 specify it via the `--file-lines` option instead",
            ),
        }
    }
}

/// Why an option's value has no TOML form.
#[derive(Debug)]
pub enum NoTomlForm {
    /// A path that is not UTF-8.
    NotUtf8(PathBuf),
    /// `file_lines`, which no rustfmt.toml holds.
    CliOnly,
}

impl fmt::Display for NoTomlForm {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            NoTomlForm::NotUtf8(path) => {
                write!(f, "path {path:?} can't be serialized as UTF-8 string")
            }
            NoTomlForm::CliOnly => f.write_str("FileLines cannot be serialized"),
        }
    }
}

/// `text` as a TOML string value in `alloc`.
pub(crate) fn toml_text<'a>(text: &str, alloc: Alloc<'a>) -> Value<Alloc<'a>> {
    text.to_value(alloc)
}

/// The strings of a TOML array, each refused by its index when it is not one.
fn toml_strings<'d>(
    item: Item<'d, '_, '_>,
) -> Result<Vec<&'d str>, OptionRefusal> {
    if !item.is_array() {
        return Err(OptionRefusal::expected(item, "an array of strings"));
    }
    item.children()
        .enumerate()
        .map(|(at, element)| {
            element.as_str().ok_or_else(|| {
                OptionRefusal::expected(element, "a string").under(format_args!("[{at}]"))
            })
        })
        .collect() // alloc: the strings of one option's array, read once
}

impl ConfigType for bool {
    fn doc_hint() -> String {
        String::from("<boolean>")
    }

    fn from_toml(item: Item<'_, '_, '_>) -> Result<Self, OptionRefusal> {
        item.as_bool()
            .ok_or_else(|| OptionRefusal::expected(item, "a boolean"))
    }

    fn to_toml<'a>(&self, _alloc: Alloc<'a>) -> Result<Value<Alloc<'a>>, NoTomlForm> {
        Ok(Value::Bool(*self))
    }
}

impl ConfigType for usize {
    fn doc_hint() -> String {
        String::from("<unsigned integer>")
    }

    fn from_toml(item: Item<'_, '_, '_>) -> Result<Self, OptionRefusal> {
        let n = item
            .as_integer()
            .ok_or_else(|| OptionRefusal::expected(item, "an unsigned integer"))?;
        usize::try_from(n).map_err(|cause| OptionRefusal::new(item, Refusal::NotUnsigned(n, cause)))
    }

    fn validate(&self, key: &str) -> Result<(), Refusal> {
        // Bound generated whitespace per indent or gap. Widths are budgets,
        // and need room for a newline in both a String and a u32 BytePos.
        let limit = usize::try_from(u32::MAX).unwrap_or(usize::MAX).min(usize::MAX / 2);
        match key {
            "tab_spaces" if *self == 0 => Err(Refusal::ZeroTabWidth),
            "tab_spaces" | "blank_lines_lower_bound" if *self > usize::from(u16::MAX) => {
                Err(Refusal::WhitespaceTooLarge(*self))
            }
            "max_width" | "comment_width" | "doc_comment_code_block_width" if *self >= limit => {
                Err(Refusal::WhitespaceTooLarge(*self))
            }
            "blank_lines_upper_bound" if *self == usize::MAX => Err(Refusal::WhitespaceTooLarge(*self)),
            _ => Ok(()),
        }
    }

    fn to_toml<'a>(&self, alloc: Alloc<'a>) -> Result<Value<Alloc<'a>>, NoTomlForm> {
        Ok(self.to_value(alloc))
    }
}

impl ConfigType for isize {
    fn doc_hint() -> String {
        String::from("<signed integer>")
    }

    fn from_toml(item: Item<'_, '_, '_>) -> Result<Self, OptionRefusal> {
        let n = item
            .as_integer()
            .ok_or_else(|| OptionRefusal::expected(item, "a signed integer"))?;
        isize::try_from(n).map_err(|cause| OptionRefusal::new(item, Refusal::NotSigned(n, cause)))
    }

    fn to_toml<'a>(&self, alloc: Alloc<'a>) -> Result<Value<Alloc<'a>>, NoTomlForm> {
        Ok(self.to_value(alloc))
    }
}

impl ConfigType for String {
    fn doc_hint() -> String {
        String::from("<string>")
    }

    fn from_toml(item: Item<'_, '_, '_>) -> Result<Self, OptionRefusal> {
        item.as_str()
            .map(str::to_owned)
            .ok_or_else(|| OptionRefusal::expected(item, "a string"))
    }

    fn to_toml<'a>(&self, alloc: Alloc<'a>) -> Result<Value<Alloc<'a>>, NoTomlForm> {
        Ok(toml_text(self, alloc))
    }
}

impl ConfigType for FileLines {
    fn doc_hint() -> String {
        String::from("<json>")
    }

    fn from_toml(item: Item<'_, '_, '_>) -> Result<Self, OptionRefusal> {
        Err(OptionRefusal::new(item, Refusal::CliOnly))
    }

    fn to_toml<'a>(&self, _alloc: Alloc<'a>) -> Result<Value<Alloc<'a>>, NoTomlForm> {
        Err(NoTomlForm::CliOnly)
    }
}

impl ConfigType for MacroSelectors {
    fn doc_hint() -> String {
        String::from("[<string>, ...]")
    }

    fn from_toml(item: Item<'_, '_, '_>) -> Result<Self, OptionRefusal> {
        let selectors = toml_strings(item)?
            .into_iter()
            .map(|name| {
                let Ok(selector) = MacroSelector::from_str(name);
                selector
            })
            .collect(); // alloc: the option's selectors, kept in the config
        Ok(MacroSelectors(selectors))
    }

    fn to_toml<'a>(&self, alloc: Alloc<'a>) -> Result<Value<Alloc<'a>>, NoTomlForm> {
        Ok(self.0.as_slice().to_value(alloc))
    }
}

impl ConfigType for WidthHeuristics {
    fn doc_hint() -> String {
        String::new()
    }

    fn from_toml(item: Item<'_, '_, '_>) -> Result<Self, OptionRefusal> {
        if !item.is_table() {
            return Err(OptionRefusal::expected(item, "a table"));
        }
        let mut fn_call_width = None;
        let mut attr_fn_like_width = None;
        let mut struct_lit_width = None;
        let mut struct_variant_width = None;
        let mut array_width = None;
        let mut chain_width = None;
        let mut single_line_if_else_max_width = None;
        let mut single_line_let_else_max_width = None;
        for field in item.children() {
            let slot = match field.key() {
                "fn_call_width" => &mut fn_call_width,
                "attr_fn_like_width" => &mut attr_fn_like_width,
                "struct_lit_width" => &mut struct_lit_width,
                "struct_variant_width" => &mut struct_variant_width,
                "array_width" => &mut array_width,
                "chain_width" => &mut chain_width,
                "single_line_if_else_max_width" => &mut single_line_if_else_max_width,
                "single_line_let_else_max_width" => &mut single_line_let_else_max_width,
                name => return Err(OptionRefusal::new(
                    field,
                    Refusal::UnknownField(name.to_owned()),
                )),
            };
            *slot = Some(usize::from_toml(field)
                .map_err(|refusal| refusal.under(format_args!(".{}", field.key())))?);
        }
        let missing = |key| OptionRefusal::new(item, Refusal::MissingField(key));
        Ok(Self {
            fn_call_width: fn_call_width.ok_or_else(|| missing("fn_call_width"))?,
            attr_fn_like_width: attr_fn_like_width.ok_or_else(|| missing("attr_fn_like_width"))?,
            struct_lit_width: struct_lit_width.ok_or_else(|| missing("struct_lit_width"))?,
            struct_variant_width: struct_variant_width.ok_or_else(|| missing("struct_variant_width"))?,
            array_width: array_width.ok_or_else(|| missing("array_width"))?,
            chain_width: chain_width.ok_or_else(|| missing("chain_width"))?,
            single_line_if_else_max_width: single_line_if_else_max_width.ok_or_else(|| missing("single_line_if_else_max_width"))?,
            single_line_let_else_max_width: single_line_let_else_max_width.ok_or_else(|| missing("single_line_let_else_max_width"))?,
        })
    }

    fn to_toml<'a>(&self, alloc: Alloc<'a>) -> Result<Value<Alloc<'a>>, NoTomlForm> {
        let mut map = Map::new_in(alloc);
        for (name, width) in [
            ("fn_call_width", self.fn_call_width),
            ("attr_fn_like_width", self.attr_fn_like_width),
            ("struct_lit_width", self.struct_lit_width),
            ("struct_variant_width", self.struct_variant_width),
            ("array_width", self.array_width),
            ("chain_width", self.chain_width),
            ("single_line_if_else_max_width", self.single_line_if_else_max_width),
            ("single_line_let_else_max_width", self.single_line_let_else_max_width),
        ] {
            map.insert(blaze_own::String::from_str_in(name, alloc), width.to_toml(alloc)?);
        }
        Ok(Value::Map(map))
    }
}

impl super::Config {
    pub(super) fn refresh_option(&mut self, key: &str) {
        match key {
            "max_width" | "use_small_heuristics"
            | "fn_call_width"
            | "attr_fn_like_width"
            | "struct_lit_width"
            | "struct_variant_width"
            | "array_width"
            | "chain_width"
            | "single_line_if_else_max_width"
            | "single_line_let_else_max_width" => self.set_heuristics(),
            "merge_imports" => self.set_merge_imports(),
            "fn_args_layout" => self.set_fn_args_layout(),
            "hide_parse_errors" => self.set_hide_parse_errors(),
            "version" => self.set_version(),
            _ => (),
        }
    }

    pub(super) fn adjust_max_width(&mut self, delta: isize) {
        for width in [
            &mut self.fn_call_width,
            &mut self.attr_fn_like_width,
            &mut self.struct_lit_width,
            &mut self.struct_variant_width,
            &mut self.array_width,
            &mut self.chain_width,
            &mut self.single_line_if_else_max_width,
            &mut self.single_line_let_else_max_width,
            &mut self.max_width,
        ] {
            width.value = width.value.saturating_add_signed(delta);
        }
        self.set_heuristics();
    }

    pub(super) fn set_width_heuristics(&mut self, heuristics: WidthHeuristics) {
        let max_width = self.max_width.value;
        for (key, slot, width) in [
            ("fn_call_width", &mut self.fn_call_width, heuristics.fn_call_width),
            ("attr_fn_like_width", &mut self.attr_fn_like_width, heuristics.attr_fn_like_width),
            ("struct_lit_width", &mut self.struct_lit_width, heuristics.struct_lit_width),
            ("struct_variant_width", &mut self.struct_variant_width, heuristics.struct_variant_width),
            ("array_width", &mut self.array_width, heuristics.array_width),
            ("chain_width", &mut self.chain_width, heuristics.chain_width),
            ("single_line_if_else_max_width", &mut self.single_line_if_else_max_width, heuristics.single_line_if_else_max_width),
            ("single_line_let_else_max_width", &mut self.single_line_let_else_max_width, heuristics.single_line_let_else_max_width),
        ] {
            if !slot.explicit && !slot.cli {
                slot.value = width;
            } else if slot.value > max_width {
                eprintln!(
                    "`{key}` cannot have a value that exceeds `max_width`. \
                    `{key}` will be set to the same value as `max_width`",
                );
                slot.value = max_width;
            }
        }
    }
}

impl ConfigType for IgnoreList {
    fn doc_hint() -> String {
        String::from("[<string>,..]")
    }

    fn from_toml(item: Item<'_, '_, '_>) -> Result<Self, OptionRefusal> {
        let paths: HashSet<PathBuf> = toml_strings(item)?
            .into_iter()
            .map(PathBuf::from)
            .collect(); // alloc: the option's paths, kept in the config
        Ok(IgnoreList::from_paths(paths))
    }

    fn to_toml<'a>(&self, alloc: Alloc<'a>) -> Result<Value<Alloc<'a>>, NoTomlForm> {
        let paths: Vec<&str> = self
            .sorted_paths()
            .into_iter()
            .map(|path| {
                path.to_str()
                    .ok_or_else(|| NoTomlForm::NotUtf8(path.to_owned()))
            })
            .collect::<Result<_, _>>()?; // alloc: the paths as text, written once
        Ok(paths.as_slice().to_value(alloc))
    }
}

pub(crate) fn is_stable_option_and_value<T>(
    option_name: &str,
    option_stable: bool,
    option_value: &T,
) -> bool
where
    T: PartialEq + core::fmt::Debug + ConfigType,
{
    let nightly = crate::is_nightly_channel();
    let variant_stable = option_value.stable_variant();
    match (nightly, option_stable, variant_stable) {
        // Stable with an unstable option
        (false, false, _) => {
            eprintln!(
                "Warning: can't set `{option_name} = {option_value:?}`, unstable features are only \
                       available in nightly channel."
            );
            false
        }
        // Stable with a stable option, but an unstable variant
        (false, true, false) => {
            eprintln!(
                "Warning: can't set `{option_name} = {option_value:?}`, unstable variants are only \
                       available in nightly channel."
            );
            false
        }
        // Nightly: everything allowed
        // Stable with stable option and variant: allowed
        (true, _, _) | (false, true, true) => true,
    }
}
