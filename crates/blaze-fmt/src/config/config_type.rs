// Follows `src/tools/rustfmt/src/config/config_type.rs` at rust-lang/rust 12433c307 (MIT or Apache-2.0).

use std::collections::HashSet;
use core::fmt;
use std::path::PathBuf;
use core::str::FromStr;

use blaze_data::{Int, Map, Value};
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
    /// By default, return true for all values. Enums annotated with `#[config_type]`
    /// are automatically implemented, based on the `#[unstable_variant]` annotation.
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
    fn new(item: Item<'_, '_, '_>, what: Refusal) -> OptionRefusal {
        OptionRefusal {
            at: item.span().start,
            below: String::new(),
            what,
        }
    }

    fn expected(item: Item<'_, '_, '_>, expected: &'static str) -> OptionRefusal {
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
    NotUnsigned(i64),
    ZeroTabWidth,
    WhitespaceTooLarge(usize),
    /// An integer past the platform's `isize`.
    NotSigned(i64),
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
            Refusal::NotUnsigned(n) => write!(f, "expected an unsigned integer, found {n}"),
            Refusal::ZeroTabWidth => f.write_str("tab width must be positive"),
            Refusal::WhitespaceTooLarge(n) => {
                write!(f, "{n} leaves no room for a newline in a source file")
            }
            Refusal::NotSigned(n) => write!(f, "{n} is past a signed integer of this platform"),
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
    Value::Text(blaze_own::String::from_str_in(text, alloc))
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

/// `texts` as a TOML array of strings in `alloc`.
fn toml_list<'s, 'a>(texts: impl Iterator<Item = &'s str>, alloc: Alloc<'a>) -> Value<Alloc<'a>> {
    let mut list = blaze_own::Vec::new_in(alloc);
    for text in texts {
        list.push(toml_text(text, alloc));
    }
    Value::List(list)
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
        usize::try_from(n).map_err(|_| OptionRefusal::new(item, Refusal::NotUnsigned(n)))
    }

    fn validate(&self, key: &str) -> Result<(), Refusal> {
        // Indent divides by tab_spaces. Vertical spacing adds one terminating
        // newline. Both must fit in a String and the formatter's u32 BytePos.
        let limit = (u32::MAX as usize).min(isize::MAX as usize);
        match key {
            "tab_spaces" if *self == 0 => Err(Refusal::ZeroTabWidth),
            "tab_spaces" | "blank_lines_lower_bound" if *self >= limit => {
                Err(Refusal::WhitespaceTooLarge(*self))
            }
            "blank_lines_upper_bound" if *self == usize::MAX => Err(Refusal::WhitespaceTooLarge(*self)),
            _ => Ok(()),
        }
    }

    fn to_toml<'a>(&self, _alloc: Alloc<'a>) -> Result<Value<Alloc<'a>>, NoTomlForm> {
        Ok(Value::Int(Int::from_u64(*self as u64)))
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
        isize::try_from(n).map_err(|_| OptionRefusal::new(item, Refusal::NotSigned(n)))
    }

    fn to_toml<'a>(&self, _alloc: Alloc<'a>) -> Result<Value<Alloc<'a>>, NoTomlForm> {
        Ok(Value::Int(Int::from_i64(*self as i64)))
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
        let names: Vec<String> = self.0.iter().map(ToString::to_string).collect(); // alloc: the selectors as text, written once
        Ok(toml_list(names.iter().map(String::as_str), alloc))
    }
}

// The same fields, in diagnostic and serialization order, drive the TOML codec
// and updates to the individual widths in Config.
macro_rules! width_options {
    ($($key:ident),+ $(,)?) => {
        impl ConfigType for WidthHeuristics {
            fn doc_hint() -> String {
                String::new()
            }

            fn from_toml(item: Item<'_, '_, '_>) -> Result<Self, OptionRefusal> {
                if !item.is_table() {
                    return Err(OptionRefusal::expected(item, "a table"));
                }
                $(let mut $key = None;)+
                for field in item.children() {
                    let slot = match field.key() {
                        $(stringify!($key) => &mut $key,)+
                        name => return Err(OptionRefusal::new(
                            field,
                            Refusal::UnknownField(name.to_owned()),
                        )),
                    };
                    *slot = Some(usize::from_toml(field)
                        .map_err(|refusal| refusal.under(format_args!(".{}", field.key())))?);
                }
                Ok(Self {
                    $($key: $key.ok_or_else(|| {
                        OptionRefusal::new(item, Refusal::MissingField(stringify!($key)))
                    })?,)+
                })
            }

            fn to_toml<'a>(&self, alloc: Alloc<'a>) -> Result<Value<Alloc<'a>>, NoTomlForm> {
                let mut map = Map::new_in(alloc);
                $(
                    map.insert(
                        blaze_own::String::from_str_in(stringify!($key), alloc),
                        self.$key.to_toml(alloc)?,
                    );
                )+
                Ok(Value::Map(map))
            }
        }

        impl super::Config {
            pub(super) fn refresh_option(&mut self, key: &str) {
                match key {
                    "max_width" | "use_small_heuristics" $(| stringify!($key))+ => self.set_heuristics(),
                    "merge_imports" => self.set_merge_imports(),
                    "fn_args_layout" => self.set_fn_args_layout(),
                    "hide_parse_errors" => self.set_hide_parse_errors(),
                    "version" => self.set_version(),
                    _ => (),
                }
            }

            pub(super) fn adjust_max_width(&mut self, delta: isize) {
                $(self.$key.2 = self.$key.2.saturating_add_signed(delta);)+
                self.max_width.2 = self.max_width.2.saturating_add_signed(delta);
                self.set_heuristics();
            }

            pub(super) fn set_width_heuristics(&mut self, heuristics: WidthHeuristics) {
                let max_width = self.max_width.2;
                $(
                    if !self.was_set().$key() {
                        self.$key.2 = heuristics.$key;
                    } else if self.$key.2 > max_width {
                        eprintln!(
                            "`{0}` cannot have a value that exceeds `max_width`. \
                            `{0}` will be set to the same value as `max_width`",
                            stringify!($key),
                        );
                        self.$key.2 = max_width;
                    }
                )+
            }
        }
    };
}

width_options!(
    fn_call_width,
    attr_fn_like_width,
    struct_lit_width,
    struct_variant_width,
    array_width,
    chain_width,
    single_line_if_else_max_width,
    single_line_let_else_max_width,
);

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
            .into_iter()
            .map(|path| {
                path.to_str()
                    .ok_or_else(|| NoTomlForm::NotUtf8(path.to_owned()))
            })
            .collect::<Result<_, _>>()?; // alloc: the paths as text, written once
        Ok(toml_list(paths.into_iter(), alloc))
    }
}

macro_rules! create_config {
    // Options passed into the macro.
    //
    // - $i: the ident name of the option
    // - $ty: the type of the option value
    // - $stb: true if the option is stable
    // - $dstring: description of the option
    ($($i:ident: $ty:ty, $stb:expr, $( $dstring:expr ),+ );+ $(;)*) => (
        use std::io::Write;

        use $crate::config::style_edition::StyleEditionDefault;

        #[derive(Clone)]
        #[allow(unreachable_pub)]
        pub struct Config {
            // For each config item, we store:
            //
            // - 0: true if the value has been access
            // - 1: true if the option was manually initialized
            // - 2: the option value
            // - 3: true if the option is unstable
            // - 4: true if the option was set manually from a CLI flag
            // FIXME: 4 is probably unnecessary and duplicative
            // https://github.com/rust-lang/rustfmt/issues/6252
            $($i: (Cell<bool>, bool, <$ty as StyleEditionDefault>::ConfigType, bool, bool)),+
        }

        // Just like the Config struct but with each property wrapped
        // as Option<T>. This is used to parse a rustfmt.toml that doesn't
        // specify all properties of `Config`.
        // We first parse into `PartialConfig`, then create a default `Config`
        // and overwrite the properties with corresponding values from `PartialConfig`.
        #[derive(Clone)]
        #[allow(unreachable_pub)]
        pub struct PartialConfig {
            $(pub $i: Option<<$ty as StyleEditionDefault>::ConfigType>),+
        }

        impl PartialConfig {
            /// The options of the rustfmt.toml `file`, whose text `text` is and whose root table
            /// `root` is, each read by its type's `ConfigType::from_toml`. Every key is an option:
            /// `refused_options` refuses the file otherwise, before this runs.
            fn read_toml(
                root: ::blaze_toml::Item<'_, '_, '_>,
                text: &str,
                file: &Path,
            ) -> Result<PartialConfig, ConfigError> {
                let mut parsed = PartialConfig { $($i: None),+ };
                for item in root.children() {
                    match item.key() {
                        $(
                            stringify!($i) => {
                                let value = <<$ty as StyleEditionDefault>::ConfigType as
                                    $crate::config::config_type::ConfigType>::from_toml(item)
                                    .map_err(|refusal| {
                                        ConfigError::option(file, text, stringify!($i), refusal)
                                    })?;
                                value.validate(stringify!($i)).map_err(|what| {
                                    ConfigError::option(file, text, stringify!($i), OptionRefusal {
                                        at: item.span().start,
                                        below: String::new(),
                                        what,
                                    })
                                })?;
                                parsed.$i = Some(value);
                            }
                        )+
                        key => {
                            let (line, column) =
                                ::blaze_toml::line_col(text, item.key_span().start);
                            return Err(ConfigError::Refused {
                                file: file.to_owned(),
                                options: vec![format!(
                                    "  `{key}` (line {line}, column {column}): not an option of \
                                     rustfmt {} (the pinned nightly's)",
                                    $crate::RUSTFMT_VERSION
                                )],
                            });
                        }
                    }
                }
                Ok(parsed)
            }

            /// The options that are set, as one TOML table in `alloc`, in the order they are
            /// declared.
            fn toml_map<'a>(
                &self,
                alloc: ::blaze_own::Alloc<'a>,
            ) -> Result<::blaze_data::Map<::blaze_own::Alloc<'a>>, ToTomlError<'a>> {
                let mut map = ::blaze_data::Map::new_in(alloc);
                $(
                    if let Some(value) = &self.$i {
                        let value = $crate::config::config_type::ConfigType::to_toml(value, alloc)
                            .map_err(|why| ToTomlError::NoTomlForm {
                                option: stringify!($i),
                                why,
                            })?;
                        map.insert(
                            ::blaze_own::String::from_str_in(stringify!($i), alloc),
                            value,
                        );
                    }
                )+
                Ok(map)
            }
        }

        // Macro hygiene won't allow us to make `set_$i()` methods on Config
        // for each item, so this struct is used to give the API to set values:
        // `config.set().option(false)`. It's pretty ugly. Consider replacing
        // with `config.set_option(false)` if we ever get a stable/usable
        // `concat_idents!()`.
        #[allow(unreachable_pub)]
        pub struct ConfigSetter<'a>(&'a mut Config);

        impl<'a> ConfigSetter<'a> {
            $(
            #[allow(unreachable_pub)]
            pub fn $i(&mut self, value: <$ty as StyleEditionDefault>::ConfigType) {
                (self.0).$i.2 = value;
                self.0.refresh_option(stringify!($i));
            }
            )+
        }

        #[allow(unreachable_pub)]
        pub struct CliConfigSetter<'a>(&'a mut Config);

        impl<'a> CliConfigSetter<'a> {
            $(
            #[allow(unreachable_pub)]
            pub fn $i(&mut self, value: <$ty as StyleEditionDefault>::ConfigType) {
                (self.0).$i.2 = value;
                (self.0).$i.4 = true;
                self.0.refresh_option(stringify!($i));
            }
            )+
        }

        // Query each option, returns true if the user set the option, false if
        // a default was used.
        #[allow(unreachable_pub)]
        pub struct ConfigWasSet<'a>(&'a Config);

        impl<'a> ConfigWasSet<'a> {
            $(
            #[allow(unreachable_pub)]
            pub fn $i(&self) -> bool {
                (self.0).$i.1
            }
            )+
        }

        // Query each option, returns true if the user set the option via a CLI flag,
        // false if a default was used.
        #[allow(unreachable_pub)]
        pub struct CliConfigWasSet<'a>(&'a Config);

        impl<'a> CliConfigWasSet<'a> {
            $(
            #[allow(unreachable_pub)]
            pub fn $i(&self) -> bool {
                (self.0).$i.4
            }
            )+
        }

        impl Config {
            $(
            #[allow(unreachable_pub)]
            pub fn $i(&self) -> <$ty as StyleEditionDefault>::ConfigType {
                self.$i.0.set(true);
                self.$i.2.clone()
            }
            )+

            #[allow(unreachable_pub)]
            pub(super) fn default_with_style_edition(style_edition: StyleEdition) -> Config {
                Config {
                    $(
                        $i: (
                                Cell::new(false),
                                false,
                                <$ty as StyleEditionDefault>::style_edition_default(
                                    style_edition
                                ),
                                $stb,
                                false,
                            ),
                    )+
                }
            }

            #[allow(unreachable_pub)]
            pub fn set(&mut self) -> ConfigSetter<'_> {
                ConfigSetter(self)
            }

            #[allow(unreachable_pub)]
            pub fn set_cli(&mut self) -> CliConfigSetter<'_> {
                CliConfigSetter(self)
            }

            #[allow(unreachable_pub)]
            pub fn was_set(&self) -> ConfigWasSet<'_> {
                ConfigWasSet(self)
            }

            #[allow(unreachable_pub)]
            pub fn was_set_cli(&self) -> CliConfigWasSet<'_> {
                CliConfigWasSet(self)
            }

            #[allow(unreachable_pub)]
            pub fn was_option_set(&self, key: &str) -> bool {
                match key {
                    $(
                        stringify!($i) => {
                            ConfigWasSet(self).$i()
                        }
                    )+
                    _ => false
                }
            }

            fn fill_from_parsed_config(mut self, parsed: PartialConfig, dir: &Path) -> Config {
            $(
                if let Some(option_value) = parsed.$i {
                    let option_stable = self.$i.3;
                    if $crate::config::config_type::is_stable_option_and_value(
                        stringify!($i), option_stable, &option_value
                    ) {
                        self.$i.1 = true;
                        self.$i.2 = option_value;
                    }
                }
            )+
                self.set_heuristics();
                self.set_ignore(dir);
                self.set_merge_imports();
                self.set_fn_args_layout();
                self.set_hide_parse_errors();
                self.set_version();
                self
            }

            pub(crate) fn is_valid_name(name: &str) -> bool {
                match name {
                    $(
                        stringify!($i) => true,
                    )+
                        _ => false,
                }
            }

            #[allow(unreachable_pub)]
            pub fn is_valid_key_val(key: &str, val: &str) -> bool {
                match key {
                    $(
                        stringify!($i) => {
                            val.parse::<<$ty as StyleEditionDefault>::ConfigType>()
                                .is_ok_and(|value| value.validate(key).is_ok())
                        }
                    )+
                        _ => false,
                }
            }

            /// Keep options read before a reload in `--print-config minimal`
            /// without replacing the new configuration's values.
            pub(crate) fn inherit_usage(&self, previous: &Self) {
                $(
                    self.$i.0.set(self.$i.0.get() || previous.$i.0.get());
                )+
            }

            #[allow(unreachable_pub)]
            pub fn used_options(&self) -> PartialConfig {
                PartialConfig {
                    $(
                        $i: if self.$i.0.get() {
                                Some(self.$i.2.clone())
                            } else {
                                None
                            },
                    )+
                }
            }

            #[allow(unreachable_pub)]
            pub fn all_options(&self) -> PartialConfig {
                PartialConfig {
                    $(
                        $i: Some(self.$i.2.clone()),
                    )+
                }
            }

            #[allow(unreachable_pub)]
            pub fn override_value(&mut self, key: &str, val: &str)
            {
                match key {
                    $(
                        stringify!($i) => {
                            let value = val.parse::<<$ty as StyleEditionDefault>::ConfigType>()
                                .expect(
                                    &format!(
                                        "Failed to parse override for {} (\"{}\") as a {}",
                                        stringify!($i),
                                        val,
                                        stringify!(<$ty as StyleEditionDefault>::ConfigType)
                                    )
                                );

                            value.validate(key).unwrap_or_else(|why| {
                                panic!("Invalid override for {key}: {why}")
                            });

                            // Users are currently allowed to set unstable
                            // options/variants via the `--config` options override.
                            //
                            // There is ongoing discussion about how to move forward here:
                            // https://github.com/rust-lang/rustfmt/pull/5379
                            //
                            // For now, do not validate whether the option or value is stable,
                            // just always set it.
                            self.$i.1 = true;
                            self.$i.2 = value;
                        }
                    )+
                    _ => panic!("Unknown config key in override: {}", key)
                }

                self.refresh_option(key);
            }

            #[allow(unreachable_pub)]
            pub fn is_hidden_option(name: &str) -> bool {
                const HIDE_OPTIONS: [&str; 7] = [
                    "verbose",
                    "verbose_diff",
                    "file_lines",
                    "width_heuristics",
                    "merge_imports",
                    "fn_args_layout",
                    "hide_parse_errors"
                ];
                HIDE_OPTIONS.contains(&name)
            }

            #[allow(unreachable_pub)]
            pub fn print_docs(out: &mut impl Write, include_unstable: bool) -> std::io::Result<()> {
                let style_edition = StyleEdition::Edition2015;
                use core::cmp;
                let max = 0;
                $( let max = cmp::max(max, stringify!($i).len()+1); )+
                let space_str = " ".repeat(max);
                writeln!(out, "Configuration Options:")?;
                $(
                    if $stb || include_unstable {
                        let name_raw = stringify!($i);

                        if !Config::is_hidden_option(name_raw) {
                            let mut name_out = String::with_capacity(max);
                            for _ in name_raw.len()..max-1 {
                                name_out.push(' ')
                            }
                            name_out.push_str(name_raw);
                            name_out.push(' ');
                            let default_value = <$ty as StyleEditionDefault>::style_edition_default(
                                style_edition
                            );
                            let mut default_str = format!("{}", default_value);
                            if default_str.is_empty() {
                                default_str = String::from("\"\"");
                            }
                            writeln!(out,
                                    "{}{} Default: {}{}",
                                    name_out,
                                    <<$ty as StyleEditionDefault>::ConfigType>::doc_hint(),
                                    default_str,
                                    if !$stb { " (unstable)" } else { "" })?;
                            $(
                                writeln!(out, "{}{}", space_str, $dstring)?;
                            )+
                            writeln!(out)?;
                        }
                    }
                )+
                Ok(())
            }

            /// Reduces the maximum width of the configuration.
            ///
            /// This method is intended to be used when creating a forked
            /// configuration for a particular formatting context in which the
            /// total available width needs to be reduced. This reduces the
            /// size of max_width, and all other properties affected by small
            /// heuristics, without treating those adjustments as overrides.
            ///
            /// As an example use case, this method is used when formatting
            /// arms within a declarative macro.
            #[allow(unreachable_pub)]
            pub fn reduce_max_width(&mut self, delta: usize) {
                self.adjust_max_width(-(delta.min(isize::MAX as usize) as isize));
            }

            /// Increases the maximum width of the configuration.
            ///
            /// This method is intended to be used when creating a forked
            /// configuration for a particular formatting context in which the
            /// total available width needs to be increased. This increases the
            /// size of max_width, and all other properties affected by small
            /// heuristics, without treating those adjustments as overrides.
            ///
            /// As an example use case, this method is used when formatting
            /// arms within a declarative macro.
            #[allow(unreachable_pub)]
            pub fn increase_max_width(&mut self, delta: usize) {
                self.adjust_max_width(delta.min(isize::MAX as usize) as isize);
            }

            fn set_heuristics(&mut self) {
                let max_width = self.max_width.2;
                match self.use_small_heuristics.2 {
                    Heuristics::Default =>
                        self.set_width_heuristics(WidthHeuristics::scaled(max_width)),
                    Heuristics::Max => self.set_width_heuristics(WidthHeuristics::set(max_width)),
                    Heuristics::Off => self.set_width_heuristics(WidthHeuristics::null()),
                };
            }

            fn set_ignore(&mut self, dir: &Path) {
                self.ignore.2.add_prefix(dir);
            }

            fn set_merge_imports(&mut self) {
                if self.was_set().merge_imports() {
                    eprintln!(
                        "Warning: the `merge_imports` option is deprecated. \
                        Use `imports_granularity=\"Crate\"` instead"
                    );
                    if !self.was_set().imports_granularity() {
                        self.imports_granularity.2 = if self.merge_imports() {
                            ImportGranularity::Crate
                        } else {
                            ImportGranularity::Preserve
                        };
                    }
                }
            }

            fn set_fn_args_layout(&mut self) {
                if self.was_set().fn_args_layout() {
                    eprintln!(
                        "Warning: the `fn_args_layout` option is deprecated. \
                        Use `fn_params_layout`. instead"
                    );
                    if !self.was_set().fn_params_layout() {
                        self.fn_params_layout.2 = self.fn_args_layout();
                    }
                }
            }

            fn set_hide_parse_errors(&mut self) {
                if self.was_set().hide_parse_errors() {
                    eprintln!(
                        "Warning: the `hide_parse_errors` option is deprecated. \
                        Use `show_parse_errors` instead"
                    );
                    if !self.was_set().show_parse_errors() {
                        self.show_parse_errors.2 = self.hide_parse_errors();
                    }
                }
            }

            fn set_version(&mut self) {
                if !self.was_set().version() {
                    return;
                }

                eprintln!(
                    "Warning: the `version` option is deprecated. \
                    Use `style_edition=\"{0}\"` instead.",
                    match self.version.2 {
                        Version::One => "2015",
                        Version::Two => "2024",
                    }
                );

                if self.was_set().style_edition() || self.was_set_cli().style_edition() {
                    eprintln!(
                        "Warning: the deprecated `version` option was \
                        used in conjunction with the `style_edition` \
                        option which takes precedence. \
                        The value of the `version` option will be ignored."
                    );
                }
            }

            #[allow(unreachable_pub)]
            /// Returns `true` if the config key was explicitly set and is the default value.
            pub fn is_default(&self, key: &str) -> bool {
                let style_edition = StyleEdition::Edition2015;
                $(
                    let default_value = <$ty as StyleEditionDefault>::style_edition_default(
                        style_edition
                    );
                    if let stringify!($i) = key {
                        return self.$i.1 && self.$i.2 == default_value;
                    }
                 )+
                false
            }
        }

        // Template for the default configuration
        impl Default for Config {
            fn default() -> Config {
                Config::default_with_style_edition(StyleEdition::Edition2015)
            }
        }
    )
}

pub(crate) fn is_stable_option_and_value<T>(
    option_name: &str,
    option_stable: bool,
    option_value: &T,
) -> bool
where
    T: PartialEq + core::fmt::Debug + ConfigType,
{
    let nightly = crate::is_nightly_channel!();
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
