// Follows `src/tools/rustfmt/src/config/mod.rs` at rust-lang/rust 12433c307 (MIT or Apache-2.0).
#![expect(
    unreachable_pub,
    reason = "crate::lib re-exports public config items from pub(crate) mod config"
)]

use core::cell::Cell;
use core::fmt;
use core::str::FromStr;
use std::io::{self, ErrorKind, Write};
use std::path::{Path, PathBuf};
use std::{env, fs};

use blaze_own::Alloc;

use crate::config::config_type::{ConfigType, NoTomlForm, OptionRefusal, Refusal};
pub use crate::config::file_lines::{FileLines, FileName, Range};
pub(crate) use crate::config::macro_names::MacroSelector;
use crate::config::lists::{ListTactic, SeparatorPlace, SeparatorTactic};
use crate::config::macro_names::MacroSelectors;
pub use crate::config::options::{
    BraceStyle, CliOptions, Color, ControlBraceStyle, Density, DocCodeHeuristics, Edition,
    EmitMode, FloatLiteralTrailingZero, GroupImportsTactic, Heuristics, HexLiteralCase,
    IgnoreList, ImportGranularity, IndentStyle, MatchArmLeadingPipe, NewlineStyle,
    StyleEdition, TypeDensity, Verbosity, Version, WidthHeuristics,
};

pub(crate) mod config_type;
pub(crate) mod config_type_macro;
pub(crate) mod options;

pub(crate) mod file_lines;
pub(crate) mod lists;
pub(crate) mod macro_names;
pub(crate) mod style_edition;

/// Typed storage for one option. A CLI assignment and an explicit TOML or
/// inline override are tracked independently. Reading a value marks it used.
#[derive(Clone)]
struct Setting<T> {
    value: T,
    used: Cell<bool>,
    explicit: bool,
    cli: bool,
}

impl<T> Setting<T> {
    fn new(value: T) -> Self {
        Self { value, used: Cell::new(false), explicit: false, cli: false }
    }

    fn get(&self) -> T
    where
        T: Clone,
    {
        self.used.set(true);
        self.value.clone()
    }

    fn was_set(&self, cli: bool) -> bool {
        if cli { self.cli } else { self.explicit }
    }
}

#[derive(Clone)]
pub struct Config {
    max_width: Setting<usize>,
    hard_tabs: Setting<bool>,
    tab_spaces: Setting<usize>,
    newline_style: Setting<NewlineStyle>,
    indent_style: Setting<IndentStyle>,
    use_small_heuristics: Setting<Heuristics>,
    width_heuristics: Setting<WidthHeuristics>,
    fn_call_width: Setting<usize>,
    attr_fn_like_width: Setting<usize>,
    struct_lit_width: Setting<usize>,
    struct_variant_width: Setting<usize>,
    array_width: Setting<usize>,
    chain_width: Setting<usize>,
    single_line_if_else_max_width: Setting<usize>,
    single_line_let_else_max_width: Setting<usize>,
    wrap_comments: Setting<bool>,
    format_code_in_doc_comments: Setting<bool>,
    doc_comment_code_block_width: Setting<usize>,
    doc_comment_code_block_small_heuristics: Setting<DocCodeHeuristics>,
    comment_width: Setting<usize>,
    normalize_comments: Setting<bool>,
    normalize_doc_attributes: Setting<bool>,
    format_strings: Setting<bool>,
    format_macro_matchers: Setting<bool>,
    format_macro_bodies: Setting<bool>,
    skip_macro_invocations: Setting<MacroSelectors>,
    hex_literal_case: Setting<HexLiteralCase>,
    float_literal_trailing_zero: Setting<FloatLiteralTrailingZero>,
    empty_item_single_line: Setting<bool>,
    struct_lit_single_line: Setting<bool>,
    fn_single_line: Setting<bool>,
    where_single_line: Setting<bool>,
    imports_indent: Setting<IndentStyle>,
    imports_layout: Setting<ListTactic>,
    imports_granularity: Setting<ImportGranularity>,
    group_imports: Setting<GroupImportsTactic>,
    merge_imports: Setting<bool>,
    reorder_imports: Setting<bool>,
    reorder_modules: Setting<bool>,
    reorder_impl_items: Setting<bool>,
    type_punctuation_density: Setting<TypeDensity>,
    space_before_colon: Setting<bool>,
    space_after_colon: Setting<bool>,
    spaces_around_ranges: Setting<bool>,
    binop_separator: Setting<SeparatorPlace>,
    remove_nested_parens: Setting<bool>,
    combine_control_expr: Setting<bool>,
    short_array_element_width_threshold: Setting<usize>,
    overflow_delimited_expr: Setting<bool>,
    struct_field_align_threshold: Setting<usize>,
    enum_discrim_align_threshold: Setting<usize>,
    match_arm_blocks: Setting<bool>,
    match_arm_leading_pipes: Setting<MatchArmLeadingPipe>,
    match_arm_indent: Setting<bool>,
    force_multiline_blocks: Setting<bool>,
    fn_args_layout: Setting<Density>,
    fn_params_layout: Setting<Density>,
    brace_style: Setting<BraceStyle>,
    control_brace_style: Setting<ControlBraceStyle>,
    trailing_semicolon: Setting<bool>,
    trailing_comma: Setting<SeparatorTactic>,
    match_block_trailing_comma: Setting<bool>,
    blank_lines_upper_bound: Setting<usize>,
    blank_lines_lower_bound: Setting<usize>,
    edition: Setting<Edition>,
    style_edition: Setting<StyleEdition>,
    version: Setting<Version>,
    inline_attribute_width: Setting<usize>,
    format_generated_files: Setting<bool>,
    generated_marker_line_search_limit: Setting<usize>,
    merge_derives: Setting<bool>,
    use_try_shorthand: Setting<bool>,
    use_field_init_shorthand: Setting<bool>,
    force_explicit_abi: Setting<bool>,
    condense_wildcard_suffixes: Setting<bool>,
    color: Setting<Color>,
    required_version: Setting<String>,
    unstable_features: Setting<bool>,
    disable_all_formatting: Setting<bool>,
    skip_children: Setting<bool>,
    hide_parse_errors: Setting<bool>,
    show_parse_errors: Setting<bool>,
    error_on_line_overflow: Setting<bool>,
    error_on_unformatted: Setting<bool>,
    ignore: Setting<IgnoreList>,
    verbose: Setting<Verbosity>,
    file_lines: Setting<FileLines>,
    emit_mode: Setting<EmitMode>,
    make_backup: Setting<bool>,
    print_misformatted_file_names: Setting<bool>,
}

#[derive(Clone, Default)]
pub struct PartialConfig {
    pub max_width: Option<usize>,
    pub hard_tabs: Option<bool>,
    pub tab_spaces: Option<usize>,
    pub newline_style: Option<NewlineStyle>,
    pub indent_style: Option<IndentStyle>,
    pub use_small_heuristics: Option<Heuristics>,
    pub width_heuristics: Option<WidthHeuristics>,
    pub fn_call_width: Option<usize>,
    pub attr_fn_like_width: Option<usize>,
    pub struct_lit_width: Option<usize>,
    pub struct_variant_width: Option<usize>,
    pub array_width: Option<usize>,
    pub chain_width: Option<usize>,
    pub single_line_if_else_max_width: Option<usize>,
    pub single_line_let_else_max_width: Option<usize>,
    pub wrap_comments: Option<bool>,
    pub format_code_in_doc_comments: Option<bool>,
    pub doc_comment_code_block_width: Option<usize>,
    pub doc_comment_code_block_small_heuristics: Option<DocCodeHeuristics>,
    pub comment_width: Option<usize>,
    pub normalize_comments: Option<bool>,
    pub normalize_doc_attributes: Option<bool>,
    pub format_strings: Option<bool>,
    pub format_macro_matchers: Option<bool>,
    pub format_macro_bodies: Option<bool>,
    pub skip_macro_invocations: Option<MacroSelectors>,
    pub hex_literal_case: Option<HexLiteralCase>,
    pub float_literal_trailing_zero: Option<FloatLiteralTrailingZero>,
    pub empty_item_single_line: Option<bool>,
    pub struct_lit_single_line: Option<bool>,
    pub fn_single_line: Option<bool>,
    pub where_single_line: Option<bool>,
    pub imports_indent: Option<IndentStyle>,
    pub imports_layout: Option<ListTactic>,
    pub imports_granularity: Option<ImportGranularity>,
    pub group_imports: Option<GroupImportsTactic>,
    pub merge_imports: Option<bool>,
    pub reorder_imports: Option<bool>,
    pub reorder_modules: Option<bool>,
    pub reorder_impl_items: Option<bool>,
    pub type_punctuation_density: Option<TypeDensity>,
    pub space_before_colon: Option<bool>,
    pub space_after_colon: Option<bool>,
    pub spaces_around_ranges: Option<bool>,
    pub binop_separator: Option<SeparatorPlace>,
    pub remove_nested_parens: Option<bool>,
    pub combine_control_expr: Option<bool>,
    pub short_array_element_width_threshold: Option<usize>,
    pub overflow_delimited_expr: Option<bool>,
    pub struct_field_align_threshold: Option<usize>,
    pub enum_discrim_align_threshold: Option<usize>,
    pub match_arm_blocks: Option<bool>,
    pub match_arm_leading_pipes: Option<MatchArmLeadingPipe>,
    pub match_arm_indent: Option<bool>,
    pub force_multiline_blocks: Option<bool>,
    pub fn_args_layout: Option<Density>,
    pub fn_params_layout: Option<Density>,
    pub brace_style: Option<BraceStyle>,
    pub control_brace_style: Option<ControlBraceStyle>,
    pub trailing_semicolon: Option<bool>,
    pub trailing_comma: Option<SeparatorTactic>,
    pub match_block_trailing_comma: Option<bool>,
    pub blank_lines_upper_bound: Option<usize>,
    pub blank_lines_lower_bound: Option<usize>,
    pub edition: Option<Edition>,
    pub style_edition: Option<StyleEdition>,
    pub version: Option<Version>,
    pub inline_attribute_width: Option<usize>,
    pub format_generated_files: Option<bool>,
    pub generated_marker_line_search_limit: Option<usize>,
    pub merge_derives: Option<bool>,
    pub use_try_shorthand: Option<bool>,
    pub use_field_init_shorthand: Option<bool>,
    pub force_explicit_abi: Option<bool>,
    pub condense_wildcard_suffixes: Option<bool>,
    pub color: Option<Color>,
    pub required_version: Option<String>,
    pub unstable_features: Option<bool>,
    pub disable_all_formatting: Option<bool>,
    pub skip_children: Option<bool>,
    pub hide_parse_errors: Option<bool>,
    pub show_parse_errors: Option<bool>,
    pub error_on_line_overflow: Option<bool>,
    pub error_on_unformatted: Option<bool>,
    pub ignore: Option<IgnoreList>,
    pub verbose: Option<Verbosity>,
    pub file_lines: Option<FileLines>,
    pub emit_mode: Option<EmitMode>,
    pub make_backup: Option<bool>,
    pub print_misformatted_file_names: Option<bool>,
}

/// Keep the public accessors statically typed. Only operations on arbitrary
/// config keys and whole-table walks need to erase an option's type.
struct Field<T> {
    name: &'static str,
    stable: bool,
    description: &'static str,
    get: fn(&Config) -> &Setting<T>,
    edit: fn(&mut Config) -> &mut Setting<T>,
    partial: fn(&mut PartialConfig) -> &mut Option<T>,
}

trait OptionInfo: Sync {
    fn name(&self) -> &'static str;
    fn read(&self, parsed: &mut PartialConfig, item: blaze_toml::Item<'_, '_, '_>) -> Result<(), OptionRefusal>;
    fn serialize<'a>(
        &self,
        parsed: &mut PartialConfig,
        map: &mut blaze_data::Map<Alloc<'a>>,
        alloc: Alloc<'a>,
    ) -> Result<(), ToTomlError<'a>>;
    fn apply(&self, config: &mut Config, parsed: &mut PartialConfig);
    fn was_set(&self, config: &Config) -> bool;
    fn is_default(&self, config: &Config, defaults: &Config) -> bool;
    fn inherit_usage(&self, config: &Config, previous: &Config);
    fn copy_option(&self, config: &Config, parsed: &mut PartialConfig, used_only: bool);
    fn parse_override(&self, text: &str, config: Option<&mut Config>) -> bool;
    fn print(
        &self,
        out: &mut dyn Write,
        defaults: &Config,
        width: usize,
        include_unstable: bool,
    ) -> io::Result<()>;
}

impl<T> OptionInfo for Field<T>
where
    T: ConfigType + Clone + PartialEq + fmt::Debug + fmt::Display + FromStr,
{
    fn name(&self) -> &'static str {
        self.name
    }

    fn read(&self, parsed: &mut PartialConfig, item: blaze_toml::Item<'_, '_, '_>) -> Result<(), OptionRefusal> {
        let value = T::from_toml(item)?;
        value.validate(self.name).map_err(|why| OptionRefusal::new(item, why))?;
        *(self.partial)(parsed) = Some(value);
        Ok(())
    }

    fn serialize<'a>(
        &self,
        parsed: &mut PartialConfig,
        map: &mut blaze_data::Map<Alloc<'a>>,
        alloc: Alloc<'a>,
    ) -> Result<(), ToTomlError<'a>> {
        if let Some(value) = (self.partial)(parsed) {
            let value = value.to_toml(alloc)
                .map_err(|why| ToTomlError::NoTomlForm { option: self.name, why })?;
            map.insert(blaze_own::String::from_str_in(self.name, alloc), value);
        }
        Ok(())
    }

    fn apply(&self, config: &mut Config, parsed: &mut PartialConfig) {
        if let Some(value) = (self.partial)(parsed).take() {
            if config_type::is_stable_option_and_value(self.name, self.stable, &value) {
                let slot = (self.edit)(config);
                slot.explicit = true;
                slot.value = value;
            }
        }
    }

    fn was_set(&self, config: &Config) -> bool {
        (self.get)(config).explicit
    }

    fn is_default(&self, config: &Config, defaults: &Config) -> bool {
        let slot = (self.get)(config);
        slot.explicit && slot.value == (self.get)(defaults).value
    }

    fn inherit_usage(&self, config: &Config, previous: &Config) {
        if (self.get)(previous).used.get() {
            (self.get)(config).used.set(true);
        }
    }

    fn copy_option(&self, config: &Config, parsed: &mut PartialConfig, used_only: bool) {
        let slot = (self.get)(config);
        if !used_only || slot.used.get() {
            *(self.partial)(parsed) = Some(slot.value.clone());
        }
    }

    fn parse_override(&self, text: &str, config: Option<&mut Config>) -> bool {
        let Some(value) = T::parse_override(self.name, text) else {
            return false;
        };
        // Inline overrides can explicitly select unstable options and variants.
        if let Some(config) = config {
            let slot = (self.edit)(config);
            slot.explicit = true;
            slot.value = value;
            config.refresh_option(self.name);
        }
        true
    }

    fn print(
        &self,
        out: &mut dyn Write,
        defaults: &Config,
        width: usize,
        include_unstable: bool,
    ) -> io::Result<()> {
        if (!self.stable && !include_unstable) || Config::is_hidden_option(self.name) {
            return Ok(());
        }
        let default = (self.get)(defaults).value.to_string();
        let default = if default.is_empty() { "\"\"" } else { &default };
        let suffix = if self.stable { "" } else { " (unstable)" };
        writeln!(out, "{:>width$} {} Default: {default}{suffix}", self.name, T::doc_hint())?;
        writeln!(out, "{:>width$} {}\n", "", self.description)
    }
}

// This order is also the order of documentation, diagnostics and TOML output.
static OPTIONS: &[&dyn OptionInfo] = &[
    &Field::<usize> {
        name: "max_width", stable: true,
        description: "Maximum width of each line",
        get: |c| &c.max_width, edit: |c| &mut c.max_width,
        partial: |p| &mut p.max_width,
    },
    &Field::<bool> {
        name: "hard_tabs", stable: true,
        description: "Use tab characters for indentation, spaces for alignment",
        get: |c| &c.hard_tabs, edit: |c| &mut c.hard_tabs,
        partial: |p| &mut p.hard_tabs,
    },
    &Field::<usize> {
        name: "tab_spaces", stable: true,
        description: "Number of spaces per tab",
        get: |c| &c.tab_spaces, edit: |c| &mut c.tab_spaces,
        partial: |p| &mut p.tab_spaces,
    },
    &Field::<NewlineStyle> {
        name: "newline_style", stable: true,
        description: "Unix or Windows line endings",
        get: |c| &c.newline_style, edit: |c| &mut c.newline_style,
        partial: |p| &mut p.newline_style,
    },
    &Field::<IndentStyle> {
        name: "indent_style", stable: false,
        description: "How do we indent expressions or items",
        get: |c| &c.indent_style, edit: |c| &mut c.indent_style,
        partial: |p| &mut p.indent_style,
    },
    &Field::<Heuristics> {
        name: "use_small_heuristics", stable: true,
        description: "Whether to use different \
            formatting for items and expressions if they satisfy a heuristic notion of 'small'",
        get: |c| &c.use_small_heuristics, edit: |c| &mut c.use_small_heuristics,
        partial: |p| &mut p.use_small_heuristics,
    },
    &Field::<WidthHeuristics> {
        name: "width_heuristics", stable: false,
        description: "'small' heuristic values",
        get: |c| &c.width_heuristics, edit: |c| &mut c.width_heuristics,
        partial: |p| &mut p.width_heuristics,
    },
    &Field::<usize> {
        name: "fn_call_width", stable: true,
        description: "Maximum width of the args of a function call before \
            falling back to vertical formatting.",
        get: |c| &c.fn_call_width, edit: |c| &mut c.fn_call_width,
        partial: |p| &mut p.fn_call_width,
    },
    &Field::<usize> {
        name: "attr_fn_like_width", stable: true,
        description: "Maximum width of the args of a function-like \
            attributes before falling back to vertical formatting.",
        get: |c| &c.attr_fn_like_width, edit: |c| &mut c.attr_fn_like_width,
        partial: |p| &mut p.attr_fn_like_width,
    },
    &Field::<usize> {
        name: "struct_lit_width", stable: true,
        description: "Maximum width in the body of a struct lit before \
            falling back to vertical formatting.",
        get: |c| &c.struct_lit_width, edit: |c| &mut c.struct_lit_width,
        partial: |p| &mut p.struct_lit_width,
    },
    &Field::<usize> {
        name: "struct_variant_width", stable: true,
        description: "Maximum width in the body of a struct variant \
            before falling back to vertical formatting.",
        get: |c| &c.struct_variant_width, edit: |c| &mut c.struct_variant_width,
        partial: |p| &mut p.struct_variant_width,
    },
    &Field::<usize> {
        name: "array_width", stable: true,
        description: "Maximum width of an array literal before falling \
            back to vertical formatting.",
        get: |c| &c.array_width, edit: |c| &mut c.array_width,
        partial: |p| &mut p.array_width,
    },
    &Field::<usize> {
        name: "chain_width", stable: true,
        description: "Maximum length of a chain to fit on a single line.",
        get: |c| &c.chain_width, edit: |c| &mut c.chain_width,
        partial: |p| &mut p.chain_width,
    },
    &Field::<usize> {
        name: "single_line_if_else_max_width", stable: true,
        description: "Maximum line length for single \
            line if-else expressions. A value of zero means always break if-else expressions.",
        get: |c| &c.single_line_if_else_max_width, edit: |c| &mut c.single_line_if_else_max_width,
        partial: |p| &mut p.single_line_if_else_max_width,
    },
    &Field::<usize> {
        name: "single_line_let_else_max_width", stable: true,
        description: "Maximum line length for \
            single line let-else statements. A value of zero means always format the divergent `else` \
            block over multiple lines.",
        get: |c| &c.single_line_let_else_max_width, edit: |c| &mut c.single_line_let_else_max_width,
        partial: |p| &mut p.single_line_let_else_max_width,
    },
    &Field::<bool> {
        name: "wrap_comments", stable: false,
        description: "Break comments to fit on the line",
        get: |c| &c.wrap_comments, edit: |c| &mut c.wrap_comments,
        partial: |p| &mut p.wrap_comments,
    },
    &Field::<bool> {
        name: "format_code_in_doc_comments", stable: false,
        description: "Format the code snippet in \
            doc comments.",
        get: |c| &c.format_code_in_doc_comments, edit: |c| &mut c.format_code_in_doc_comments,
        partial: |p| &mut p.format_code_in_doc_comments,
    },
    &Field::<usize> {
        name: "doc_comment_code_block_width", stable: false,
        description: "Maximum width for code \
            snippets in doc comments. No effect unless format_code_in_doc_comments = true",
        get: |c| &c.doc_comment_code_block_width, edit: |c| &mut c.doc_comment_code_block_width,
        partial: |p| &mut p.doc_comment_code_block_width,
    },
    &Field::<DocCodeHeuristics> {
        name: "doc_comment_code_block_small_heuristics", stable: false,
        description: "Value for use_small_heuristics for code blocks in doc comments. \
            No effect unless format_code_in_doc_comments = true",
        get: |c| &c.doc_comment_code_block_small_heuristics, edit: |c| &mut c.doc_comment_code_block_small_heuristics,
        partial: |p| &mut p.doc_comment_code_block_small_heuristics,
    },
    &Field::<usize> {
        name: "comment_width", stable: false,
        description: "Maximum length of comments. No effect unless wrap_comments = true",
        get: |c| &c.comment_width, edit: |c| &mut c.comment_width,
        partial: |p| &mut p.comment_width,
    },
    &Field::<bool> {
        name: "normalize_comments", stable: false,
        description: "Convert /* */ comments to // comments where \
            possible",
        get: |c| &c.normalize_comments, edit: |c| &mut c.normalize_comments,
        partial: |p| &mut p.normalize_comments,
    },
    &Field::<bool> {
        name: "normalize_doc_attributes", stable: false,
        description: "Normalize doc attributes as doc \
            comments",
        get: |c| &c.normalize_doc_attributes, edit: |c| &mut c.normalize_doc_attributes,
        partial: |p| &mut p.normalize_doc_attributes,
    },
    &Field::<bool> {
        name: "format_strings", stable: false,
        description: "Format string literals where necessary",
        get: |c| &c.format_strings, edit: |c| &mut c.format_strings,
        partial: |p| &mut p.format_strings,
    },
    &Field::<bool> {
        name: "format_macro_matchers", stable: false,
        description: "Format the metavariable matching patterns in macros",
        get: |c| &c.format_macro_matchers, edit: |c| &mut c.format_macro_matchers,
        partial: |p| &mut p.format_macro_matchers,
    },
    &Field::<bool> {
        name: "format_macro_bodies", stable: false,
        description: "Format the bodies of declarative macro definitions",
        get: |c| &c.format_macro_bodies, edit: |c| &mut c.format_macro_bodies,
        partial: |p| &mut p.format_macro_bodies,
    },
    &Field::<MacroSelectors> {
        name: "skip_macro_invocations", stable: false,
        description: "Skip formatting the bodies of macros invoked with the following names.",
        get: |c| &c.skip_macro_invocations, edit: |c| &mut c.skip_macro_invocations,
        partial: |p| &mut p.skip_macro_invocations,
    },
    &Field::<HexLiteralCase> {
        name: "hex_literal_case", stable: true,
        description: "Format hexadecimal integer literals",
        get: |c| &c.hex_literal_case, edit: |c| &mut c.hex_literal_case,
        partial: |p| &mut p.hex_literal_case,
    },
    &Field::<FloatLiteralTrailingZero> {
        name: "float_literal_trailing_zero", stable: false,
        description: "Add or remove trailing zero in floating-point literals",
        get: |c| &c.float_literal_trailing_zero, edit: |c| &mut c.float_literal_trailing_zero,
        partial: |p| &mut p.float_literal_trailing_zero,
    },
    &Field::<bool> {
        name: "empty_item_single_line", stable: false,
        description: "Put empty-body functions and impls on a single line",
        get: |c| &c.empty_item_single_line, edit: |c| &mut c.empty_item_single_line,
        partial: |p| &mut p.empty_item_single_line,
    },
    &Field::<bool> {
        name: "struct_lit_single_line", stable: false,
        description: "Put small struct literals on a single line",
        get: |c| &c.struct_lit_single_line, edit: |c| &mut c.struct_lit_single_line,
        partial: |p| &mut p.struct_lit_single_line,
    },
    &Field::<bool> {
        name: "fn_single_line", stable: false,
        description: "Put single-expression functions on a single line",
        get: |c| &c.fn_single_line, edit: |c| &mut c.fn_single_line,
        partial: |p| &mut p.fn_single_line,
    },
    &Field::<bool> {
        name: "where_single_line", stable: false,
        description: "Force where-clauses to be on a single line",
        get: |c| &c.where_single_line, edit: |c| &mut c.where_single_line,
        partial: |p| &mut p.where_single_line,
    },
    &Field::<IndentStyle> {
        name: "imports_indent", stable: false,
        description: "Indent of imports",
        get: |c| &c.imports_indent, edit: |c| &mut c.imports_indent,
        partial: |p| &mut p.imports_indent,
    },
    &Field::<ListTactic> {
        name: "imports_layout", stable: false,
        description: "Item layout inside a import block",
        get: |c| &c.imports_layout, edit: |c| &mut c.imports_layout,
        partial: |p| &mut p.imports_layout,
    },
    &Field::<ImportGranularity> {
        name: "imports_granularity", stable: false,
        description: "Merge or split imports to the provided granularity",
        get: |c| &c.imports_granularity, edit: |c| &mut c.imports_granularity,
        partial: |p| &mut p.imports_granularity,
    },
    &Field::<GroupImportsTactic> {
        name: "group_imports", stable: false,
        description: "Controls the strategy for how imports are grouped together",
        get: |c| &c.group_imports, edit: |c| &mut c.group_imports,
        partial: |p| &mut p.group_imports,
    },
    &Field::<bool> {
        name: "merge_imports", stable: false,
        description: "(deprecated: use imports_granularity instead)",
        get: |c| &c.merge_imports, edit: |c| &mut c.merge_imports,
        partial: |p| &mut p.merge_imports,
    },
    &Field::<bool> {
        name: "reorder_imports", stable: true,
        description: "Reorder import and extern crate statements \
            alphabetically",
        get: |c| &c.reorder_imports, edit: |c| &mut c.reorder_imports,
        partial: |p| &mut p.reorder_imports,
    },
    &Field::<bool> {
        name: "reorder_modules", stable: true,
        description: "Reorder module statements alphabetically in group",
        get: |c| &c.reorder_modules, edit: |c| &mut c.reorder_modules,
        partial: |p| &mut p.reorder_modules,
    },
    &Field::<bool> {
        name: "reorder_impl_items", stable: false,
        description: "Reorder impl items",
        get: |c| &c.reorder_impl_items, edit: |c| &mut c.reorder_impl_items,
        partial: |p| &mut p.reorder_impl_items,
    },
    &Field::<TypeDensity> {
        name: "type_punctuation_density", stable: false,
        description: "Determines if '+' or '=' are wrapped in spaces in the punctuation of types",
        get: |c| &c.type_punctuation_density, edit: |c| &mut c.type_punctuation_density,
        partial: |p| &mut p.type_punctuation_density,
    },
    &Field::<bool> {
        name: "space_before_colon", stable: false,
        description: "Leave a space before the colon",
        get: |c| &c.space_before_colon, edit: |c| &mut c.space_before_colon,
        partial: |p| &mut p.space_before_colon,
    },
    &Field::<bool> {
        name: "space_after_colon", stable: false,
        description: "Leave a space after the colon",
        get: |c| &c.space_after_colon, edit: |c| &mut c.space_after_colon,
        partial: |p| &mut p.space_after_colon,
    },
    &Field::<bool> {
        name: "spaces_around_ranges", stable: false,
        description: "Put spaces around the  .. and ..= range \
            operators",
        get: |c| &c.spaces_around_ranges, edit: |c| &mut c.spaces_around_ranges,
        partial: |p| &mut p.spaces_around_ranges,
    },
    &Field::<SeparatorPlace> {
        name: "binop_separator", stable: false,
        description: "Where to put a binary operator when a binary expression goes multiline",
        get: |c| &c.binop_separator, edit: |c| &mut c.binop_separator,
        partial: |p| &mut p.binop_separator,
    },
    &Field::<bool> {
        name: "remove_nested_parens", stable: true,
        description: "Remove nested parens",
        get: |c| &c.remove_nested_parens, edit: |c| &mut c.remove_nested_parens,
        partial: |p| &mut p.remove_nested_parens,
    },
    &Field::<bool> {
        name: "combine_control_expr", stable: false,
        description: "Combine control expressions with function \
            calls",
        get: |c| &c.combine_control_expr, edit: |c| &mut c.combine_control_expr,
        partial: |p| &mut p.combine_control_expr,
    },
    &Field::<usize> {
        name: "short_array_element_width_threshold", stable: true,
        description: "Width threshold for an array element to be considered short",
        get: |c| &c.short_array_element_width_threshold, edit: |c| &mut c.short_array_element_width_threshold,
        partial: |p| &mut p.short_array_element_width_threshold,
    },
    &Field::<bool> {
        name: "overflow_delimited_expr", stable: false,
        description: "Allow trailing bracket/brace delimited expressions to overflow",
        get: |c| &c.overflow_delimited_expr, edit: |c| &mut c.overflow_delimited_expr,
        partial: |p| &mut p.overflow_delimited_expr,
    },
    &Field::<usize> {
        name: "struct_field_align_threshold", stable: false,
        description: "Align struct fields if their diffs fits within threshold",
        get: |c| &c.struct_field_align_threshold, edit: |c| &mut c.struct_field_align_threshold,
        partial: |p| &mut p.struct_field_align_threshold,
    },
    &Field::<usize> {
        name: "enum_discrim_align_threshold", stable: false,
        description: "Align enum variants discrims, if their diffs fit within threshold",
        get: |c| &c.enum_discrim_align_threshold, edit: |c| &mut c.enum_discrim_align_threshold,
        partial: |p| &mut p.enum_discrim_align_threshold,
    },
    &Field::<bool> {
        name: "match_arm_blocks", stable: false,
        description: "Wrap the body of arms in blocks when it does not fit \
            on the same line with the pattern of arms",
        get: |c| &c.match_arm_blocks, edit: |c| &mut c.match_arm_blocks,
        partial: |p| &mut p.match_arm_blocks,
    },
    &Field::<MatchArmLeadingPipe> {
        name: "match_arm_leading_pipes", stable: true,
        description: "Determines whether leading pipes are emitted on match arms",
        get: |c| &c.match_arm_leading_pipes, edit: |c| &mut c.match_arm_leading_pipes,
        partial: |p| &mut p.match_arm_leading_pipes,
    },
    &Field::<bool> {
        name: "match_arm_indent", stable: false,
        description: "Determines whether match arms are indented",
        get: |c| &c.match_arm_indent, edit: |c| &mut c.match_arm_indent,
        partial: |p| &mut p.match_arm_indent,
    },
    &Field::<bool> {
        name: "force_multiline_blocks", stable: false,
        description: "Force multiline closure bodies and match arms to be wrapped in a block",
        get: |c| &c.force_multiline_blocks, edit: |c| &mut c.force_multiline_blocks,
        partial: |p| &mut p.force_multiline_blocks,
    },
    &Field::<Density> {
        name: "fn_args_layout", stable: true,
        description: "(deprecated: use fn_params_layout instead)",
        get: |c| &c.fn_args_layout, edit: |c| &mut c.fn_args_layout,
        partial: |p| &mut p.fn_args_layout,
    },
    &Field::<Density> {
        name: "fn_params_layout", stable: true,
        description: "Control the layout of parameters in function signatures.",
        get: |c| &c.fn_params_layout, edit: |c| &mut c.fn_params_layout,
        partial: |p| &mut p.fn_params_layout,
    },
    &Field::<BraceStyle> {
        name: "brace_style", stable: false,
        description: "Brace style for items",
        get: |c| &c.brace_style, edit: |c| &mut c.brace_style,
        partial: |p| &mut p.brace_style,
    },
    &Field::<ControlBraceStyle> {
        name: "control_brace_style", stable: false,
        description: "Brace style for control flow constructs",
        get: |c| &c.control_brace_style, edit: |c| &mut c.control_brace_style,
        partial: |p| &mut p.control_brace_style,
    },
    &Field::<bool> {
        name: "trailing_semicolon", stable: false,
        description: "Add trailing semicolon after break, continue and return",
        get: |c| &c.trailing_semicolon, edit: |c| &mut c.trailing_semicolon,
        partial: |p| &mut p.trailing_semicolon,
    },
    &Field::<SeparatorTactic> {
        name: "trailing_comma", stable: false,
        description: "How to handle trailing commas for lists",
        get: |c| &c.trailing_comma, edit: |c| &mut c.trailing_comma,
        partial: |p| &mut p.trailing_comma,
    },
    &Field::<bool> {
        name: "match_block_trailing_comma", stable: true,
        description: "Put a trailing comma after a block based match arm (non-block arms are not affected)",
        get: |c| &c.match_block_trailing_comma, edit: |c| &mut c.match_block_trailing_comma,
        partial: |p| &mut p.match_block_trailing_comma,
    },
    &Field::<usize> {
        name: "blank_lines_upper_bound", stable: false,
        description: "Maximum number of blank lines which can be put between items",
        get: |c| &c.blank_lines_upper_bound, edit: |c| &mut c.blank_lines_upper_bound,
        partial: |p| &mut p.blank_lines_upper_bound,
    },
    &Field::<usize> {
        name: "blank_lines_lower_bound", stable: false,
        description: "Minimum number of blank lines which must be put between items",
        get: |c| &c.blank_lines_lower_bound, edit: |c| &mut c.blank_lines_lower_bound,
        partial: |p| &mut p.blank_lines_lower_bound,
    },
    &Field::<Edition> {
        name: "edition", stable: true,
        description: "The edition of the parser (RFC 2052)",
        get: |c| &c.edition, edit: |c| &mut c.edition,
        partial: |p| &mut p.edition,
    },
    &Field::<StyleEdition> {
        name: "style_edition", stable: true,
        description: "The edition of the Style Guide (RFC 3338)",
        get: |c| &c.style_edition, edit: |c| &mut c.style_edition,
        partial: |p| &mut p.style_edition,
    },
    &Field::<Version> {
        name: "version", stable: false,
        description: "Version of formatting rules",
        get: |c| &c.version, edit: |c| &mut c.version,
        partial: |p| &mut p.version,
    },
    &Field::<usize> {
        name: "inline_attribute_width", stable: false,
        description: "Write an item and its attribute on the same line \
            if their combined width is below a threshold",
        get: |c| &c.inline_attribute_width, edit: |c| &mut c.inline_attribute_width,
        partial: |p| &mut p.inline_attribute_width,
    },
    &Field::<bool> {
        name: "format_generated_files", stable: false,
        description: "Format generated files",
        get: |c| &c.format_generated_files, edit: |c| &mut c.format_generated_files,
        partial: |p| &mut p.format_generated_files,
    },
    &Field::<usize> {
        name: "generated_marker_line_search_limit", stable: false,
        description: "Number of lines to \
            check for a `@generated` marker when `format_generated_files` is enabled",
        get: |c| &c.generated_marker_line_search_limit, edit: |c| &mut c.generated_marker_line_search_limit,
        partial: |p| &mut p.generated_marker_line_search_limit,
    },
    &Field::<bool> {
        name: "merge_derives", stable: true,
        description: "Merge multiple `#[derive(...)]` into a single one",
        get: |c| &c.merge_derives, edit: |c| &mut c.merge_derives,
        partial: |p| &mut p.merge_derives,
    },
    &Field::<bool> {
        name: "use_try_shorthand", stable: true,
        description: "Replace uses of the try! macro by the ? shorthand",
        get: |c| &c.use_try_shorthand, edit: |c| &mut c.use_try_shorthand,
        partial: |p| &mut p.use_try_shorthand,
    },
    &Field::<bool> {
        name: "use_field_init_shorthand", stable: true,
        description: "Use field initialization shorthand if \
            possible",
        get: |c| &c.use_field_init_shorthand, edit: |c| &mut c.use_field_init_shorthand,
        partial: |p| &mut p.use_field_init_shorthand,
    },
    &Field::<bool> {
        name: "force_explicit_abi", stable: true,
        description: "Always print the abi for extern items",
        get: |c| &c.force_explicit_abi, edit: |c| &mut c.force_explicit_abi,
        partial: |p| &mut p.force_explicit_abi,
    },
    &Field::<bool> {
        name: "condense_wildcard_suffixes", stable: false,
        description: "Replace strings of _ wildcards \
            by a single .. in tuple patterns",
        get: |c| &c.condense_wildcard_suffixes, edit: |c| &mut c.condense_wildcard_suffixes,
        partial: |p| &mut p.condense_wildcard_suffixes,
    },
    &Field::<Color> {
        name: "color", stable: false,
        description: "What Color option to use when none is supplied: Always, Never, Auto",
        get: |c| &c.color, edit: |c| &mut c.color,
        partial: |p| &mut p.color,
    },
    &Field::<String> {
        name: "required_version", stable: false,
        description: "Require a specific version of rustfmt",
        get: |c| &c.required_version, edit: |c| &mut c.required_version,
        partial: |p| &mut p.required_version,
    },
    &Field::<bool> {
        name: "unstable_features", stable: false,
        description: "Enables unstable features. Only available on nightly channel",
        get: |c| &c.unstable_features, edit: |c| &mut c.unstable_features,
        partial: |p| &mut p.unstable_features,
    },
    &Field::<bool> {
        name: "disable_all_formatting", stable: true,
        description: "Don't reformat anything",
        get: |c| &c.disable_all_formatting, edit: |c| &mut c.disable_all_formatting,
        partial: |p| &mut p.disable_all_formatting,
    },
    &Field::<bool> {
        name: "skip_children", stable: false,
        description: "Don't reformat out of line modules",
        get: |c| &c.skip_children, edit: |c| &mut c.skip_children,
        partial: |p| &mut p.skip_children,
    },
    &Field::<bool> {
        name: "hide_parse_errors", stable: false,
        description: "Hide errors from the parser",
        get: |c| &c.hide_parse_errors, edit: |c| &mut c.hide_parse_errors,
        partial: |p| &mut p.hide_parse_errors,
    },
    &Field::<bool> {
        name: "show_parse_errors", stable: false,
        description: "Show errors from the parser (unstable)",
        get: |c| &c.show_parse_errors, edit: |c| &mut c.show_parse_errors,
        partial: |p| &mut p.show_parse_errors,
    },
    &Field::<bool> {
        name: "error_on_line_overflow", stable: false,
        description: "Error if unable to get all lines within \
            max_width",
        get: |c| &c.error_on_line_overflow, edit: |c| &mut c.error_on_line_overflow,
        partial: |p| &mut p.error_on_line_overflow,
    },
    &Field::<bool> {
        name: "error_on_unformatted", stable: false,
        description: "Error if unable to get comments or string literals within max_width, \
             or they are left with trailing whitespaces",
        get: |c| &c.error_on_unformatted, edit: |c| &mut c.error_on_unformatted,
        partial: |p| &mut p.error_on_unformatted,
    },
    &Field::<IgnoreList> {
        name: "ignore", stable: false,
        description: "Skip formatting the specified files and directories",
        get: |c| &c.ignore, edit: |c| &mut c.ignore,
        partial: |p| &mut p.ignore,
    },
    &Field::<Verbosity> {
        name: "verbose", stable: false,
        description: "How much to information to emit to the user",
        get: |c| &c.verbose, edit: |c| &mut c.verbose,
        partial: |p| &mut p.verbose,
    },
    &Field::<FileLines> {
        name: "file_lines", stable: false,
        description: "Lines to format; this is not supported in rustfmt.toml, and can only be specified \
             via the --file-lines option",
        get: |c| &c.file_lines, edit: |c| &mut c.file_lines,
        partial: |p| &mut p.file_lines,
    },
    &Field::<EmitMode> {
        name: "emit_mode", stable: false,
        description: "What emit Mode to use when none is supplied",
        get: |c| &c.emit_mode, edit: |c| &mut c.emit_mode,
        partial: |p| &mut p.emit_mode,
    },
    &Field::<bool> {
        name: "make_backup", stable: false,
        description: "Backup changed files",
        get: |c| &c.make_backup, edit: |c| &mut c.make_backup,
        partial: |p| &mut p.make_backup,
    },
    &Field::<bool> {
        name: "print_misformatted_file_names", stable: true,
        description: "Prints the names of mismatched files that were formatted. Prints the names of \
             files that would be formatted when used with `--check` mode. ",
        get: |c| &c.print_misformatted_file_names, edit: |c| &mut c.print_misformatted_file_names,
        partial: |p| &mut p.print_misformatted_file_names,
    },
];

fn option_info(key: &str) -> Option<&'static dyn OptionInfo> {
    OPTIONS.iter().copied().find(|field| field.name() == key)
}

#[test]
fn setting_fn_call_width_retains_the_assigned_width() {
    let mut config = Config::default();
    config.set().fn_call_width(12);
    assert_eq!(config.fn_call_width(), 12);
    assert_eq!(config.width_heuristics().fn_call_width, 12);
}

#[test]
fn fn_call_width_is_independent_of_max_width_order() {
    for (limit, expected) in [(140, 120), (80, 80)] {
        let mut child_first = Config::default();
        child_first.set().fn_call_width(120);
        child_first.set().max_width(limit);

        let mut max_first = Config::default();
        max_first.set().max_width(limit);
        max_first.set().fn_call_width(120);

        for mut config in [child_first, max_first] {
            assert_eq!(config.fn_call_width(), expected);
            assert_eq!(config.width_heuristics().fn_call_width, expected);
            config.set().max_width(140);
            assert_eq!(config.fn_call_width(), 120);
            assert_eq!(config.width_heuristics().fn_call_width, 120);
        }
    }
}

#[test]
fn option_table_preserves_usage_and_override_sources() {
    let mut config = Config::default_with_style_edition(StyleEdition::Edition2027);
    assert_eq!(config.style_edition(), StyleEdition::Edition2024);
    assert_eq!(config.version(), Version::Two);
    assert_eq!(config.used_options().max_width, None);
    config.set_cli().max_width(120);
    assert!(config.was_set_cli().max_width());
    assert!(!config.was_option_set("max_width"));
    assert_eq!(config.fn_call_width(), 72);
    assert_eq!(config.width_heuristics().fn_call_width, 72);
    config.override_value("max_width", "100");
    assert!(config.was_set().max_width());
    assert!(config.is_default("max_width"));
    assert_eq!(config.max_width(), 100);
    assert_eq!(config.used_options().max_width, Some(100));
    assert_eq!(config.used_options().tab_spaces, None);
    assert_eq!(config.all_options().tab_spaces, Some(4));
}

#[test]
fn enum_spellings_keep_display_only_and_unstable_variants_distinct() {
    assert_eq!("mIxEd".parse::<ListTactic>(), Ok(ListTactic::Mixed));
    let limited = ListTactic::LimitedHorizontalVertical(4);
    assert_eq!(limited.to_string(), "LimitedHorizontalVertical");
    assert!(limited.to_string().parse::<ListTactic>().is_err());
    assert_eq!("2027".parse::<StyleEdition>(), Ok(StyleEdition::Edition2027));
    assert!(!StyleEdition::Edition2027.stable_variant());
    assert_eq!(StyleEdition::doc_hint(), "[2015|2018|2021|2024|2027 (unstable)]");
}

impl PartialConfig {
    fn read_toml(
        root: blaze_toml::Item<'_, '_, '_>,
        text: &str,
        file: &Path,
    ) -> Result<PartialConfig, ConfigError> {
        let mut parsed = Self::default();
        for item in root.children() {
            let key = item.key();
            let Some(field) = option_info(key) else {
                let (line, column) = blaze_toml::line_col(text, item.key_span().start);
                return Err(ConfigError::Refused {
                    file: file.to_owned(),
                    options: vec![format!(
                        "  `{key}` (line {line}, column {column}): not an option of \
                         rustfmt {} (the pinned nightly's)",
                        crate::RUSTFMT_VERSION
                    )],
                });
            };
            field.read(&mut parsed, item)
                .map_err(|refusal| ConfigError::option(file, text, field.name(), refusal))?;
        }
        Ok(parsed)
    }

    fn toml_map<'a>(mut self, alloc: Alloc<'a>) -> Result<blaze_data::Map<Alloc<'a>>, ToTomlError<'a>> {
        let mut map = blaze_data::Map::new_in(alloc);
        for field in OPTIONS {
            field.serialize(&mut self, &mut map, alloc)?;
        }
        Ok(map)
    }
}

pub struct ConfigSetter<'a, const CLI: bool = false>(&'a mut Config);
pub type CliConfigSetter<'a> = ConfigSetter<'a, true>;

impl<const CLI: bool> ConfigSetter<'_, CLI> {
    fn assign<T: ConfigType>(&mut self, name: &str, select: fn(&mut Config) -> &mut Setting<T>, value: T) {
        if value.validate(name).is_err() {
            return;
        }
        let slot = select(self.0);
        slot.value = value;
        slot.cli |= CLI;
        match name {
            "fn_call_width"
            | "attr_fn_like_width"
            | "struct_lit_width"
            | "struct_variant_width"
            | "array_width"
            | "chain_width"
            | "single_line_if_else_max_width"
            | "single_line_let_else_max_width" => {
                // Keep directly assigned widths through later default scaling.
                slot.explicit |= !CLI;
                self.0.sync_width_heuristics();
            }
            _ => self.0.refresh_option(name),
        }
    }

    pub fn max_width(&mut self, value: usize) {
        self.assign("max_width", |c| &mut c.max_width, value);
    }
    pub fn hard_tabs(&mut self, value: bool) {
        self.assign("hard_tabs", |c| &mut c.hard_tabs, value);
    }
    pub fn tab_spaces(&mut self, value: usize) {
        self.assign("tab_spaces", |c| &mut c.tab_spaces, value);
    }
    pub fn newline_style(&mut self, value: NewlineStyle) {
        self.assign("newline_style", |c| &mut c.newline_style, value);
    }
    pub fn indent_style(&mut self, value: IndentStyle) {
        self.assign("indent_style", |c| &mut c.indent_style, value);
    }
    pub fn use_small_heuristics(&mut self, value: Heuristics) {
        self.assign("use_small_heuristics", |c| &mut c.use_small_heuristics, value);
    }
    pub fn width_heuristics(&mut self, value: WidthHeuristics) {
        self.assign("width_heuristics", |c| &mut c.width_heuristics, value);
    }
    pub fn fn_call_width(&mut self, value: usize) {
        self.assign("fn_call_width", |c| &mut c.fn_call_width, value);
    }
    pub fn attr_fn_like_width(&mut self, value: usize) {
        self.assign("attr_fn_like_width", |c| &mut c.attr_fn_like_width, value);
    }
    pub fn struct_lit_width(&mut self, value: usize) {
        self.assign("struct_lit_width", |c| &mut c.struct_lit_width, value);
    }
    pub fn struct_variant_width(&mut self, value: usize) {
        self.assign("struct_variant_width", |c| &mut c.struct_variant_width, value);
    }
    pub fn array_width(&mut self, value: usize) {
        self.assign("array_width", |c| &mut c.array_width, value);
    }
    pub fn chain_width(&mut self, value: usize) {
        self.assign("chain_width", |c| &mut c.chain_width, value);
    }
    pub fn single_line_if_else_max_width(&mut self, value: usize) {
        self.assign("single_line_if_else_max_width", |c| &mut c.single_line_if_else_max_width, value);
    }
    pub fn single_line_let_else_max_width(&mut self, value: usize) {
        self.assign("single_line_let_else_max_width", |c| &mut c.single_line_let_else_max_width, value);
    }
    pub fn wrap_comments(&mut self, value: bool) {
        self.assign("wrap_comments", |c| &mut c.wrap_comments, value);
    }
    pub fn format_code_in_doc_comments(&mut self, value: bool) {
        self.assign("format_code_in_doc_comments", |c| &mut c.format_code_in_doc_comments, value);
    }
    pub fn doc_comment_code_block_width(&mut self, value: usize) {
        self.assign("doc_comment_code_block_width", |c| &mut c.doc_comment_code_block_width, value);
    }
    pub fn doc_comment_code_block_small_heuristics(&mut self, value: DocCodeHeuristics) {
        self.assign("doc_comment_code_block_small_heuristics", |c| &mut c.doc_comment_code_block_small_heuristics, value);
    }
    pub fn comment_width(&mut self, value: usize) {
        self.assign("comment_width", |c| &mut c.comment_width, value);
    }
    pub fn normalize_comments(&mut self, value: bool) {
        self.assign("normalize_comments", |c| &mut c.normalize_comments, value);
    }
    pub fn normalize_doc_attributes(&mut self, value: bool) {
        self.assign("normalize_doc_attributes", |c| &mut c.normalize_doc_attributes, value);
    }
    pub fn format_strings(&mut self, value: bool) {
        self.assign("format_strings", |c| &mut c.format_strings, value);
    }
    pub fn format_macro_matchers(&mut self, value: bool) {
        self.assign("format_macro_matchers", |c| &mut c.format_macro_matchers, value);
    }
    pub fn format_macro_bodies(&mut self, value: bool) {
        self.assign("format_macro_bodies", |c| &mut c.format_macro_bodies, value);
    }
    pub fn skip_macro_invocations(&mut self, value: MacroSelectors) {
        self.assign("skip_macro_invocations", |c| &mut c.skip_macro_invocations, value);
    }
    pub fn hex_literal_case(&mut self, value: HexLiteralCase) {
        self.assign("hex_literal_case", |c| &mut c.hex_literal_case, value);
    }
    pub fn float_literal_trailing_zero(&mut self, value: FloatLiteralTrailingZero) {
        self.assign("float_literal_trailing_zero", |c| &mut c.float_literal_trailing_zero, value);
    }
    pub fn empty_item_single_line(&mut self, value: bool) {
        self.assign("empty_item_single_line", |c| &mut c.empty_item_single_line, value);
    }
    pub fn struct_lit_single_line(&mut self, value: bool) {
        self.assign("struct_lit_single_line", |c| &mut c.struct_lit_single_line, value);
    }
    pub fn fn_single_line(&mut self, value: bool) {
        self.assign("fn_single_line", |c| &mut c.fn_single_line, value);
    }
    pub fn where_single_line(&mut self, value: bool) {
        self.assign("where_single_line", |c| &mut c.where_single_line, value);
    }
    pub fn imports_indent(&mut self, value: IndentStyle) {
        self.assign("imports_indent", |c| &mut c.imports_indent, value);
    }
    pub fn imports_layout(&mut self, value: ListTactic) {
        self.assign("imports_layout", |c| &mut c.imports_layout, value);
    }
    pub fn imports_granularity(&mut self, value: ImportGranularity) {
        self.assign("imports_granularity", |c| &mut c.imports_granularity, value);
    }
    pub fn group_imports(&mut self, value: GroupImportsTactic) {
        self.assign("group_imports", |c| &mut c.group_imports, value);
    }
    pub fn merge_imports(&mut self, value: bool) {
        self.assign("merge_imports", |c| &mut c.merge_imports, value);
    }
    pub fn reorder_imports(&mut self, value: bool) {
        self.assign("reorder_imports", |c| &mut c.reorder_imports, value);
    }
    pub fn reorder_modules(&mut self, value: bool) {
        self.assign("reorder_modules", |c| &mut c.reorder_modules, value);
    }
    pub fn reorder_impl_items(&mut self, value: bool) {
        self.assign("reorder_impl_items", |c| &mut c.reorder_impl_items, value);
    }
    pub fn type_punctuation_density(&mut self, value: TypeDensity) {
        self.assign("type_punctuation_density", |c| &mut c.type_punctuation_density, value);
    }
    pub fn space_before_colon(&mut self, value: bool) {
        self.assign("space_before_colon", |c| &mut c.space_before_colon, value);
    }
    pub fn space_after_colon(&mut self, value: bool) {
        self.assign("space_after_colon", |c| &mut c.space_after_colon, value);
    }
    pub fn spaces_around_ranges(&mut self, value: bool) {
        self.assign("spaces_around_ranges", |c| &mut c.spaces_around_ranges, value);
    }
    pub fn binop_separator(&mut self, value: SeparatorPlace) {
        self.assign("binop_separator", |c| &mut c.binop_separator, value);
    }
    pub fn remove_nested_parens(&mut self, value: bool) {
        self.assign("remove_nested_parens", |c| &mut c.remove_nested_parens, value);
    }
    pub fn combine_control_expr(&mut self, value: bool) {
        self.assign("combine_control_expr", |c| &mut c.combine_control_expr, value);
    }
    pub fn short_array_element_width_threshold(&mut self, value: usize) {
        self.assign("short_array_element_width_threshold", |c| &mut c.short_array_element_width_threshold, value);
    }
    pub fn overflow_delimited_expr(&mut self, value: bool) {
        self.assign("overflow_delimited_expr", |c| &mut c.overflow_delimited_expr, value);
    }
    pub fn struct_field_align_threshold(&mut self, value: usize) {
        self.assign("struct_field_align_threshold", |c| &mut c.struct_field_align_threshold, value);
    }
    pub fn enum_discrim_align_threshold(&mut self, value: usize) {
        self.assign("enum_discrim_align_threshold", |c| &mut c.enum_discrim_align_threshold, value);
    }
    pub fn match_arm_blocks(&mut self, value: bool) {
        self.assign("match_arm_blocks", |c| &mut c.match_arm_blocks, value);
    }
    pub fn match_arm_leading_pipes(&mut self, value: MatchArmLeadingPipe) {
        self.assign("match_arm_leading_pipes", |c| &mut c.match_arm_leading_pipes, value);
    }
    pub fn match_arm_indent(&mut self, value: bool) {
        self.assign("match_arm_indent", |c| &mut c.match_arm_indent, value);
    }
    pub fn force_multiline_blocks(&mut self, value: bool) {
        self.assign("force_multiline_blocks", |c| &mut c.force_multiline_blocks, value);
    }
    pub fn fn_args_layout(&mut self, value: Density) {
        self.assign("fn_args_layout", |c| &mut c.fn_args_layout, value);
    }
    pub fn fn_params_layout(&mut self, value: Density) {
        self.assign("fn_params_layout", |c| &mut c.fn_params_layout, value);
    }
    pub fn brace_style(&mut self, value: BraceStyle) {
        self.assign("brace_style", |c| &mut c.brace_style, value);
    }
    pub fn control_brace_style(&mut self, value: ControlBraceStyle) {
        self.assign("control_brace_style", |c| &mut c.control_brace_style, value);
    }
    pub fn trailing_semicolon(&mut self, value: bool) {
        self.assign("trailing_semicolon", |c| &mut c.trailing_semicolon, value);
    }
    pub fn trailing_comma(&mut self, value: SeparatorTactic) {
        self.assign("trailing_comma", |c| &mut c.trailing_comma, value);
    }
    pub fn match_block_trailing_comma(&mut self, value: bool) {
        self.assign("match_block_trailing_comma", |c| &mut c.match_block_trailing_comma, value);
    }
    pub fn blank_lines_upper_bound(&mut self, value: usize) {
        self.assign("blank_lines_upper_bound", |c| &mut c.blank_lines_upper_bound, value);
    }
    pub fn blank_lines_lower_bound(&mut self, value: usize) {
        self.assign("blank_lines_lower_bound", |c| &mut c.blank_lines_lower_bound, value);
    }
    pub fn edition(&mut self, value: Edition) {
        self.assign("edition", |c| &mut c.edition, value);
    }
    pub fn style_edition(&mut self, value: StyleEdition) {
        self.assign("style_edition", |c| &mut c.style_edition, value);
    }
    pub fn version(&mut self, value: Version) {
        self.assign("version", |c| &mut c.version, value);
    }
    pub fn inline_attribute_width(&mut self, value: usize) {
        self.assign("inline_attribute_width", |c| &mut c.inline_attribute_width, value);
    }
    pub fn format_generated_files(&mut self, value: bool) {
        self.assign("format_generated_files", |c| &mut c.format_generated_files, value);
    }
    pub fn generated_marker_line_search_limit(&mut self, value: usize) {
        self.assign("generated_marker_line_search_limit", |c| &mut c.generated_marker_line_search_limit, value);
    }
    pub fn merge_derives(&mut self, value: bool) {
        self.assign("merge_derives", |c| &mut c.merge_derives, value);
    }
    pub fn use_try_shorthand(&mut self, value: bool) {
        self.assign("use_try_shorthand", |c| &mut c.use_try_shorthand, value);
    }
    pub fn use_field_init_shorthand(&mut self, value: bool) {
        self.assign("use_field_init_shorthand", |c| &mut c.use_field_init_shorthand, value);
    }
    pub fn force_explicit_abi(&mut self, value: bool) {
        self.assign("force_explicit_abi", |c| &mut c.force_explicit_abi, value);
    }
    pub fn condense_wildcard_suffixes(&mut self, value: bool) {
        self.assign("condense_wildcard_suffixes", |c| &mut c.condense_wildcard_suffixes, value);
    }
    pub fn color(&mut self, value: Color) {
        self.assign("color", |c| &mut c.color, value);
    }
    pub fn required_version(&mut self, value: String) {
        self.assign("required_version", |c| &mut c.required_version, value);
    }
    pub fn unstable_features(&mut self, value: bool) {
        self.assign("unstable_features", |c| &mut c.unstable_features, value);
    }
    pub fn disable_all_formatting(&mut self, value: bool) {
        self.assign("disable_all_formatting", |c| &mut c.disable_all_formatting, value);
    }
    pub fn skip_children(&mut self, value: bool) {
        self.assign("skip_children", |c| &mut c.skip_children, value);
    }
    pub fn hide_parse_errors(&mut self, value: bool) {
        self.assign("hide_parse_errors", |c| &mut c.hide_parse_errors, value);
    }
    pub fn show_parse_errors(&mut self, value: bool) {
        self.assign("show_parse_errors", |c| &mut c.show_parse_errors, value);
    }
    pub fn error_on_line_overflow(&mut self, value: bool) {
        self.assign("error_on_line_overflow", |c| &mut c.error_on_line_overflow, value);
    }
    pub fn error_on_unformatted(&mut self, value: bool) {
        self.assign("error_on_unformatted", |c| &mut c.error_on_unformatted, value);
    }
    pub fn ignore(&mut self, value: IgnoreList) {
        self.assign("ignore", |c| &mut c.ignore, value);
    }
    pub fn verbose(&mut self, value: Verbosity) {
        self.assign("verbose", |c| &mut c.verbose, value);
    }
    pub fn file_lines(&mut self, value: FileLines) {
        self.assign("file_lines", |c| &mut c.file_lines, value);
    }
    pub fn emit_mode(&mut self, value: EmitMode) {
        self.assign("emit_mode", |c| &mut c.emit_mode, value);
    }
    pub fn make_backup(&mut self, value: bool) {
        self.assign("make_backup", |c| &mut c.make_backup, value);
    }
    pub fn print_misformatted_file_names(&mut self, value: bool) {
        self.assign("print_misformatted_file_names", |c| &mut c.print_misformatted_file_names, value);
    }
}

pub struct ConfigWasSet<'a, const CLI: bool = false>(&'a Config);
pub type CliConfigWasSet<'a> = ConfigWasSet<'a, true>;

impl<const CLI: bool> ConfigWasSet<'_, CLI> {
    pub fn max_width(&self) -> bool { self.0.max_width.was_set(CLI) }
    pub fn hard_tabs(&self) -> bool { self.0.hard_tabs.was_set(CLI) }
    pub fn tab_spaces(&self) -> bool { self.0.tab_spaces.was_set(CLI) }
    pub fn newline_style(&self) -> bool { self.0.newline_style.was_set(CLI) }
    pub fn indent_style(&self) -> bool { self.0.indent_style.was_set(CLI) }
    pub fn use_small_heuristics(&self) -> bool { self.0.use_small_heuristics.was_set(CLI) }
    pub fn width_heuristics(&self) -> bool { self.0.width_heuristics.was_set(CLI) }
    pub fn fn_call_width(&self) -> bool { self.0.fn_call_width.was_set(CLI) }
    pub fn attr_fn_like_width(&self) -> bool { self.0.attr_fn_like_width.was_set(CLI) }
    pub fn struct_lit_width(&self) -> bool { self.0.struct_lit_width.was_set(CLI) }
    pub fn struct_variant_width(&self) -> bool { self.0.struct_variant_width.was_set(CLI) }
    pub fn array_width(&self) -> bool { self.0.array_width.was_set(CLI) }
    pub fn chain_width(&self) -> bool { self.0.chain_width.was_set(CLI) }
    pub fn single_line_if_else_max_width(&self) -> bool { self.0.single_line_if_else_max_width.was_set(CLI) }
    pub fn single_line_let_else_max_width(&self) -> bool { self.0.single_line_let_else_max_width.was_set(CLI) }
    pub fn wrap_comments(&self) -> bool { self.0.wrap_comments.was_set(CLI) }
    pub fn format_code_in_doc_comments(&self) -> bool { self.0.format_code_in_doc_comments.was_set(CLI) }
    pub fn doc_comment_code_block_width(&self) -> bool { self.0.doc_comment_code_block_width.was_set(CLI) }
    pub fn doc_comment_code_block_small_heuristics(&self) -> bool { self.0.doc_comment_code_block_small_heuristics.was_set(CLI) }
    pub fn comment_width(&self) -> bool { self.0.comment_width.was_set(CLI) }
    pub fn normalize_comments(&self) -> bool { self.0.normalize_comments.was_set(CLI) }
    pub fn normalize_doc_attributes(&self) -> bool { self.0.normalize_doc_attributes.was_set(CLI) }
    pub fn format_strings(&self) -> bool { self.0.format_strings.was_set(CLI) }
    pub fn format_macro_matchers(&self) -> bool { self.0.format_macro_matchers.was_set(CLI) }
    pub fn format_macro_bodies(&self) -> bool { self.0.format_macro_bodies.was_set(CLI) }
    pub fn skip_macro_invocations(&self) -> bool { self.0.skip_macro_invocations.was_set(CLI) }
    pub fn hex_literal_case(&self) -> bool { self.0.hex_literal_case.was_set(CLI) }
    pub fn float_literal_trailing_zero(&self) -> bool { self.0.float_literal_trailing_zero.was_set(CLI) }
    pub fn empty_item_single_line(&self) -> bool { self.0.empty_item_single_line.was_set(CLI) }
    pub fn struct_lit_single_line(&self) -> bool { self.0.struct_lit_single_line.was_set(CLI) }
    pub fn fn_single_line(&self) -> bool { self.0.fn_single_line.was_set(CLI) }
    pub fn where_single_line(&self) -> bool { self.0.where_single_line.was_set(CLI) }
    pub fn imports_indent(&self) -> bool { self.0.imports_indent.was_set(CLI) }
    pub fn imports_layout(&self) -> bool { self.0.imports_layout.was_set(CLI) }
    pub fn imports_granularity(&self) -> bool { self.0.imports_granularity.was_set(CLI) }
    pub fn group_imports(&self) -> bool { self.0.group_imports.was_set(CLI) }
    pub fn merge_imports(&self) -> bool { self.0.merge_imports.was_set(CLI) }
    pub fn reorder_imports(&self) -> bool { self.0.reorder_imports.was_set(CLI) }
    pub fn reorder_modules(&self) -> bool { self.0.reorder_modules.was_set(CLI) }
    pub fn reorder_impl_items(&self) -> bool { self.0.reorder_impl_items.was_set(CLI) }
    pub fn type_punctuation_density(&self) -> bool { self.0.type_punctuation_density.was_set(CLI) }
    pub fn space_before_colon(&self) -> bool { self.0.space_before_colon.was_set(CLI) }
    pub fn space_after_colon(&self) -> bool { self.0.space_after_colon.was_set(CLI) }
    pub fn spaces_around_ranges(&self) -> bool { self.0.spaces_around_ranges.was_set(CLI) }
    pub fn binop_separator(&self) -> bool { self.0.binop_separator.was_set(CLI) }
    pub fn remove_nested_parens(&self) -> bool { self.0.remove_nested_parens.was_set(CLI) }
    pub fn combine_control_expr(&self) -> bool { self.0.combine_control_expr.was_set(CLI) }
    pub fn short_array_element_width_threshold(&self) -> bool { self.0.short_array_element_width_threshold.was_set(CLI) }
    pub fn overflow_delimited_expr(&self) -> bool { self.0.overflow_delimited_expr.was_set(CLI) }
    pub fn struct_field_align_threshold(&self) -> bool { self.0.struct_field_align_threshold.was_set(CLI) }
    pub fn enum_discrim_align_threshold(&self) -> bool { self.0.enum_discrim_align_threshold.was_set(CLI) }
    pub fn match_arm_blocks(&self) -> bool { self.0.match_arm_blocks.was_set(CLI) }
    pub fn match_arm_leading_pipes(&self) -> bool { self.0.match_arm_leading_pipes.was_set(CLI) }
    pub fn match_arm_indent(&self) -> bool { self.0.match_arm_indent.was_set(CLI) }
    pub fn force_multiline_blocks(&self) -> bool { self.0.force_multiline_blocks.was_set(CLI) }
    pub fn fn_args_layout(&self) -> bool { self.0.fn_args_layout.was_set(CLI) }
    pub fn fn_params_layout(&self) -> bool { self.0.fn_params_layout.was_set(CLI) }
    pub fn brace_style(&self) -> bool { self.0.brace_style.was_set(CLI) }
    pub fn control_brace_style(&self) -> bool { self.0.control_brace_style.was_set(CLI) }
    pub fn trailing_semicolon(&self) -> bool { self.0.trailing_semicolon.was_set(CLI) }
    pub fn trailing_comma(&self) -> bool { self.0.trailing_comma.was_set(CLI) }
    pub fn match_block_trailing_comma(&self) -> bool { self.0.match_block_trailing_comma.was_set(CLI) }
    pub fn blank_lines_upper_bound(&self) -> bool { self.0.blank_lines_upper_bound.was_set(CLI) }
    pub fn blank_lines_lower_bound(&self) -> bool { self.0.blank_lines_lower_bound.was_set(CLI) }
    pub fn edition(&self) -> bool { self.0.edition.was_set(CLI) }
    pub fn style_edition(&self) -> bool { self.0.style_edition.was_set(CLI) }
    pub fn version(&self) -> bool { self.0.version.was_set(CLI) }
    pub fn inline_attribute_width(&self) -> bool { self.0.inline_attribute_width.was_set(CLI) }
    pub fn format_generated_files(&self) -> bool { self.0.format_generated_files.was_set(CLI) }
    pub fn generated_marker_line_search_limit(&self) -> bool { self.0.generated_marker_line_search_limit.was_set(CLI) }
    pub fn merge_derives(&self) -> bool { self.0.merge_derives.was_set(CLI) }
    pub fn use_try_shorthand(&self) -> bool { self.0.use_try_shorthand.was_set(CLI) }
    pub fn use_field_init_shorthand(&self) -> bool { self.0.use_field_init_shorthand.was_set(CLI) }
    pub fn force_explicit_abi(&self) -> bool { self.0.force_explicit_abi.was_set(CLI) }
    pub fn condense_wildcard_suffixes(&self) -> bool { self.0.condense_wildcard_suffixes.was_set(CLI) }
    pub fn color(&self) -> bool { self.0.color.was_set(CLI) }
    pub fn required_version(&self) -> bool { self.0.required_version.was_set(CLI) }
    pub fn unstable_features(&self) -> bool { self.0.unstable_features.was_set(CLI) }
    pub fn disable_all_formatting(&self) -> bool { self.0.disable_all_formatting.was_set(CLI) }
    pub fn skip_children(&self) -> bool { self.0.skip_children.was_set(CLI) }
    pub fn hide_parse_errors(&self) -> bool { self.0.hide_parse_errors.was_set(CLI) }
    pub fn show_parse_errors(&self) -> bool { self.0.show_parse_errors.was_set(CLI) }
    pub fn error_on_line_overflow(&self) -> bool { self.0.error_on_line_overflow.was_set(CLI) }
    pub fn error_on_unformatted(&self) -> bool { self.0.error_on_unformatted.was_set(CLI) }
    pub fn ignore(&self) -> bool { self.0.ignore.was_set(CLI) }
    pub fn verbose(&self) -> bool { self.0.verbose.was_set(CLI) }
    pub fn file_lines(&self) -> bool { self.0.file_lines.was_set(CLI) }
    pub fn emit_mode(&self) -> bool { self.0.emit_mode.was_set(CLI) }
    pub fn make_backup(&self) -> bool { self.0.make_backup.was_set(CLI) }
    pub fn print_misformatted_file_names(&self) -> bool { self.0.print_misformatted_file_names.was_set(CLI) }
}

impl Default for Config {
    fn default() -> Config {
        Config::default_with_style_edition(StyleEdition::Edition2015)
    }
}

impl Config {
    pub fn max_width(&self) -> usize { self.max_width.get() }
    pub fn hard_tabs(&self) -> bool { self.hard_tabs.get() }
    pub fn tab_spaces(&self) -> usize { self.tab_spaces.get() }
    pub fn newline_style(&self) -> NewlineStyle { self.newline_style.get() }
    pub fn indent_style(&self) -> IndentStyle { self.indent_style.get() }
    pub fn use_small_heuristics(&self) -> Heuristics { self.use_small_heuristics.get() }
    pub fn width_heuristics(&self) -> WidthHeuristics { self.width_heuristics.get() }
    pub fn fn_call_width(&self) -> usize {
        self.fn_call_width.get().min(self.max_width.get())
    }
    pub fn attr_fn_like_width(&self) -> usize {
        self.attr_fn_like_width.get().min(self.max_width.get())
    }
    pub fn struct_lit_width(&self) -> usize {
        self.struct_lit_width.get().min(self.max_width.get())
    }
    pub fn struct_variant_width(&self) -> usize {
        self.struct_variant_width.get().min(self.max_width.get())
    }
    pub fn array_width(&self) -> usize {
        self.array_width.get().min(self.max_width.get())
    }
    pub fn chain_width(&self) -> usize {
        self.chain_width.get().min(self.max_width.get())
    }
    pub fn single_line_if_else_max_width(&self) -> usize {
        self.single_line_if_else_max_width.get().min(self.max_width.get())
    }
    pub fn single_line_let_else_max_width(&self) -> usize {
        self.single_line_let_else_max_width.get().min(self.max_width.get())
    }
    pub fn wrap_comments(&self) -> bool { self.wrap_comments.get() }
    pub fn format_code_in_doc_comments(&self) -> bool { self.format_code_in_doc_comments.get() }
    pub fn doc_comment_code_block_width(&self) -> usize { self.doc_comment_code_block_width.get() }
    pub fn doc_comment_code_block_small_heuristics(&self) -> DocCodeHeuristics { self.doc_comment_code_block_small_heuristics.get() }
    pub fn comment_width(&self) -> usize { self.comment_width.get() }
    pub fn normalize_comments(&self) -> bool { self.normalize_comments.get() }
    pub fn normalize_doc_attributes(&self) -> bool { self.normalize_doc_attributes.get() }
    pub fn format_strings(&self) -> bool { self.format_strings.get() }
    pub fn format_macro_matchers(&self) -> bool { self.format_macro_matchers.get() }
    pub fn format_macro_bodies(&self) -> bool { self.format_macro_bodies.get() }
    pub fn skip_macro_invocations(&self) -> MacroSelectors { self.skip_macro_invocations.get() }
    pub fn hex_literal_case(&self) -> HexLiteralCase { self.hex_literal_case.get() }
    pub fn float_literal_trailing_zero(&self) -> FloatLiteralTrailingZero { self.float_literal_trailing_zero.get() }
    pub fn empty_item_single_line(&self) -> bool { self.empty_item_single_line.get() }
    pub fn struct_lit_single_line(&self) -> bool { self.struct_lit_single_line.get() }
    pub fn fn_single_line(&self) -> bool { self.fn_single_line.get() }
    pub fn where_single_line(&self) -> bool { self.where_single_line.get() }
    pub fn imports_indent(&self) -> IndentStyle { self.imports_indent.get() }
    pub fn imports_layout(&self) -> ListTactic { self.imports_layout.get() }
    pub fn imports_granularity(&self) -> ImportGranularity { self.imports_granularity.get() }
    pub fn group_imports(&self) -> GroupImportsTactic { self.group_imports.get() }
    pub fn merge_imports(&self) -> bool { self.merge_imports.get() }
    pub fn reorder_imports(&self) -> bool { self.reorder_imports.get() }
    pub fn reorder_modules(&self) -> bool { self.reorder_modules.get() }
    pub fn reorder_impl_items(&self) -> bool { self.reorder_impl_items.get() }
    pub fn type_punctuation_density(&self) -> TypeDensity { self.type_punctuation_density.get() }
    pub fn space_before_colon(&self) -> bool { self.space_before_colon.get() }
    pub fn space_after_colon(&self) -> bool { self.space_after_colon.get() }
    pub fn spaces_around_ranges(&self) -> bool { self.spaces_around_ranges.get() }
    pub fn binop_separator(&self) -> SeparatorPlace { self.binop_separator.get() }
    pub fn remove_nested_parens(&self) -> bool { self.remove_nested_parens.get() }
    pub fn combine_control_expr(&self) -> bool { self.combine_control_expr.get() }
    pub fn short_array_element_width_threshold(&self) -> usize { self.short_array_element_width_threshold.get() }
    pub fn overflow_delimited_expr(&self) -> bool { self.overflow_delimited_expr.get() }
    pub fn struct_field_align_threshold(&self) -> usize { self.struct_field_align_threshold.get() }
    pub fn enum_discrim_align_threshold(&self) -> usize { self.enum_discrim_align_threshold.get() }
    pub fn match_arm_blocks(&self) -> bool { self.match_arm_blocks.get() }
    pub fn match_arm_leading_pipes(&self) -> MatchArmLeadingPipe { self.match_arm_leading_pipes.get() }
    pub fn match_arm_indent(&self) -> bool { self.match_arm_indent.get() }
    pub fn force_multiline_blocks(&self) -> bool { self.force_multiline_blocks.get() }
    pub fn fn_args_layout(&self) -> Density { self.fn_args_layout.get() }
    pub fn fn_params_layout(&self) -> Density { self.fn_params_layout.get() }
    pub fn brace_style(&self) -> BraceStyle { self.brace_style.get() }
    pub fn control_brace_style(&self) -> ControlBraceStyle { self.control_brace_style.get() }
    pub fn trailing_semicolon(&self) -> bool { self.trailing_semicolon.get() }
    pub fn trailing_comma(&self) -> SeparatorTactic { self.trailing_comma.get() }
    pub fn match_block_trailing_comma(&self) -> bool { self.match_block_trailing_comma.get() }
    pub fn blank_lines_upper_bound(&self) -> usize { self.blank_lines_upper_bound.get() }
    pub fn blank_lines_lower_bound(&self) -> usize { self.blank_lines_lower_bound.get() }
    pub fn edition(&self) -> Edition { self.edition.get() }
    pub fn style_edition(&self) -> StyleEdition { self.style_edition.get() }
    pub fn version(&self) -> Version { self.version.get() }
    pub fn inline_attribute_width(&self) -> usize { self.inline_attribute_width.get() }
    pub fn format_generated_files(&self) -> bool { self.format_generated_files.get() }
    pub fn generated_marker_line_search_limit(&self) -> usize { self.generated_marker_line_search_limit.get() }
    pub fn merge_derives(&self) -> bool { self.merge_derives.get() }
    pub fn use_try_shorthand(&self) -> bool { self.use_try_shorthand.get() }
    pub fn use_field_init_shorthand(&self) -> bool { self.use_field_init_shorthand.get() }
    pub fn force_explicit_abi(&self) -> bool { self.force_explicit_abi.get() }
    pub fn condense_wildcard_suffixes(&self) -> bool { self.condense_wildcard_suffixes.get() }
    pub fn color(&self) -> Color { self.color.get() }
    pub fn required_version(&self) -> String { self.required_version.get() }
    pub fn unstable_features(&self) -> bool { self.unstable_features.get() }
    pub fn disable_all_formatting(&self) -> bool { self.disable_all_formatting.get() }
    pub fn skip_children(&self) -> bool { self.skip_children.get() }
    pub fn hide_parse_errors(&self) -> bool { self.hide_parse_errors.get() }
    pub fn show_parse_errors(&self) -> bool { self.show_parse_errors.get() }
    pub fn error_on_line_overflow(&self) -> bool { self.error_on_line_overflow.get() }
    pub fn error_on_unformatted(&self) -> bool { self.error_on_unformatted.get() }
    pub fn ignore(&self) -> IgnoreList { self.ignore.get() }
    pub fn verbose(&self) -> Verbosity { self.verbose.get() }
    pub fn file_lines(&self) -> FileLines { self.file_lines.get() }
    pub fn emit_mode(&self) -> EmitMode { self.emit_mode.get() }
    pub fn make_backup(&self) -> bool { self.make_backup.get() }
    pub fn print_misformatted_file_names(&self) -> bool { self.print_misformatted_file_names.get() }

    pub(super) fn default_with_style_edition(edition: StyleEdition) -> Config {
        let (style_edition, version) = edition.defaults();
        Config {
            max_width: Setting::new(100),
            hard_tabs: Setting::new(false),
            tab_spaces: Setting::new(4),
            newline_style: Setting::new(NewlineStyle::Auto),
            indent_style: Setting::new(IndentStyle::Block),
            use_small_heuristics: Setting::new(Heuristics::Default),
            width_heuristics: Setting::new(WidthHeuristics::scaled(100)),
            fn_call_width: Setting::new(60),
            attr_fn_like_width: Setting::new(70),
            struct_lit_width: Setting::new(18),
            struct_variant_width: Setting::new(35),
            array_width: Setting::new(60),
            chain_width: Setting::new(60),
            single_line_if_else_max_width: Setting::new(50),
            single_line_let_else_max_width: Setting::new(50),
            wrap_comments: Setting::new(false),
            format_code_in_doc_comments: Setting::new(false),
            doc_comment_code_block_width: Setting::new(100),
            doc_comment_code_block_small_heuristics: Setting::new(DocCodeHeuristics::Inherit),
            comment_width: Setting::new(80),
            normalize_comments: Setting::new(false),
            normalize_doc_attributes: Setting::new(false),
            format_strings: Setting::new(false),
            format_macro_matchers: Setting::new(false),
            format_macro_bodies: Setting::new(true),
            skip_macro_invocations: Setting::new(MacroSelectors::default()),
            hex_literal_case: Setting::new(HexLiteralCase::Preserve),
            float_literal_trailing_zero: Setting::new(FloatLiteralTrailingZero::Preserve),
            empty_item_single_line: Setting::new(true),
            struct_lit_single_line: Setting::new(true),
            fn_single_line: Setting::new(false),
            where_single_line: Setting::new(false),
            imports_indent: Setting::new(IndentStyle::Block),
            imports_layout: Setting::new(ListTactic::Mixed),
            imports_granularity: Setting::new(ImportGranularity::Preserve),
            group_imports: Setting::new(GroupImportsTactic::Preserve),
            merge_imports: Setting::new(false),
            reorder_imports: Setting::new(true),
            reorder_modules: Setting::new(true),
            reorder_impl_items: Setting::new(false),
            type_punctuation_density: Setting::new(TypeDensity::Wide),
            space_before_colon: Setting::new(false),
            space_after_colon: Setting::new(true),
            spaces_around_ranges: Setting::new(false),
            binop_separator: Setting::new(SeparatorPlace::Front),
            remove_nested_parens: Setting::new(true),
            combine_control_expr: Setting::new(true),
            short_array_element_width_threshold: Setting::new(10),
            overflow_delimited_expr: Setting::new(false),
            struct_field_align_threshold: Setting::new(0),
            enum_discrim_align_threshold: Setting::new(0),
            match_arm_blocks: Setting::new(true),
            match_arm_leading_pipes: Setting::new(MatchArmLeadingPipe::Never),
            match_arm_indent: Setting::new(true),
            force_multiline_blocks: Setting::new(false),
            fn_args_layout: Setting::new(Density::Tall),
            fn_params_layout: Setting::new(Density::Tall),
            brace_style: Setting::new(BraceStyle::SameLineWhere),
            control_brace_style: Setting::new(ControlBraceStyle::AlwaysSameLine),
            trailing_semicolon: Setting::new(true),
            trailing_comma: Setting::new(SeparatorTactic::Vertical),
            match_block_trailing_comma: Setting::new(false),
            blank_lines_upper_bound: Setting::new(1),
            blank_lines_lower_bound: Setting::new(0),
            edition: Setting::new(Edition::Edition2015),
            style_edition: Setting::new(style_edition),
            version: Setting::new(version),
            inline_attribute_width: Setting::new(0),
            format_generated_files: Setting::new(true),
            generated_marker_line_search_limit: Setting::new(5),
            merge_derives: Setting::new(true),
            use_try_shorthand: Setting::new(false),
            use_field_init_shorthand: Setting::new(false),
            force_explicit_abi: Setting::new(true),
            condense_wildcard_suffixes: Setting::new(false),
            color: Setting::new(Color::Auto),
            required_version: Setting::new(crate::RUSTFMT_VERSION.to_owned()),
            unstable_features: Setting::new(false),
            disable_all_formatting: Setting::new(false),
            skip_children: Setting::new(false),
            hide_parse_errors: Setting::new(false),
            show_parse_errors: Setting::new(true),
            error_on_line_overflow: Setting::new(false),
            error_on_unformatted: Setting::new(false),
            ignore: Setting::new(IgnoreList::default()),
            verbose: Setting::new(Verbosity::Normal),
            file_lines: Setting::new(FileLines::all()),
            emit_mode: Setting::new(EmitMode::Files),
            make_backup: Setting::new(false),
            print_misformatted_file_names: Setting::new(false),
        }
    }

    pub fn set(&mut self) -> ConfigSetter<'_> {
        ConfigSetter(self)
    }

    pub fn set_cli(&mut self) -> CliConfigSetter<'_> {
        ConfigSetter(self)
    }

    pub fn was_set(&self) -> ConfigWasSet<'_> {
        ConfigWasSet(self)
    }

    pub fn was_set_cli(&self) -> CliConfigWasSet<'_> {
        ConfigWasSet(self)
    }

    pub fn was_option_set(&self, key: &str) -> bool {
        option_info(key).is_some_and(|field| field.was_set(self))
    }

    fn fill_from_parsed_config(mut self, mut parsed: PartialConfig, dir: &Path) -> Config {
        for field in OPTIONS {
            field.apply(&mut self, &mut parsed);
        }
        self.set_heuristics();
        self.set_ignore(dir);
        self.set_merge_imports();
        self.set_fn_args_layout();
        self.set_hide_parse_errors();
        self.set_version();
        self
    }

    pub(crate) fn is_valid_name(name: &str) -> bool {
        option_info(name).is_some()
    }

    pub fn is_valid_key_val(key: &str, val: &str) -> bool {
        option_info(key).is_some_and(|field| field.parse_override(val, None))
    }

    /// Keep options read before a reload in `--print-config minimal`
    /// without replacing the new configuration's values.
    pub(crate) fn inherit_usage(&self, previous: &Self) {
        for field in OPTIONS {
            field.inherit_usage(self, previous);
        }
    }

    fn snapshot(&self, used_only: bool) -> PartialConfig {
        let mut parsed = PartialConfig::default();
        for field in OPTIONS {
            field.copy_option(self, &mut parsed, used_only);
        }
        let max_width = self.max_width.get();
        for width in [
            &mut parsed.fn_call_width,
            &mut parsed.attr_fn_like_width,
            &mut parsed.struct_lit_width,
            &mut parsed.struct_variant_width,
            &mut parsed.array_width,
            &mut parsed.chain_width,
            &mut parsed.single_line_if_else_max_width,
            &mut parsed.single_line_let_else_max_width,
        ] {
            if let Some(ref mut v) = *width {
                *v = (*v).min(max_width);
            }
        }
        parsed
    }

    pub fn used_options(&self) -> PartialConfig {
        self.snapshot(true)
    }

    pub fn all_options(&self) -> PartialConfig {
        self.snapshot(false)
    }

    /// Invalid overrides leave the configuration unchanged. Call
    /// `is_valid_key_val` first when a diagnostic is needed.
    pub fn override_value(&mut self, key: &str, val: &str) {
        if let Some(field) = option_info(key) {
            field.parse_override(val, Some(self));
        }
    }

    pub fn is_hidden_option(name: &str) -> bool {
        matches!(name, "verbose" | "verbose_diff" | "file_lines" | "width_heuristics"
            | "merge_imports" | "fn_args_layout" | "hide_parse_errors")
    }

    pub fn print_docs(out: &mut impl Write, include_unstable: bool) -> io::Result<()> {
        let defaults = Config::default();
        let width = OPTIONS.iter().map(|field| field.name().len()).max().unwrap_or_default();
        writeln!(out, "Configuration Options:")?;
        for field in OPTIONS {
            field.print(out, &defaults, width, include_unstable)?;
        }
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
    pub fn reduce_max_width(&mut self, delta: usize) {
        self.adjust_max_width(-isize::try_from(delta).unwrap_or(isize::MAX));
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
    pub fn increase_max_width(&mut self, delta: usize) {
        self.adjust_max_width(isize::try_from(delta).unwrap_or(isize::MAX));
    }

    fn sync_width_heuristics(&mut self) {
        let max_width = self.max_width.value;
        self.width_heuristics.value = WidthHeuristics {
            fn_call_width: self.fn_call_width.value.min(max_width),
            attr_fn_like_width: self.attr_fn_like_width.value.min(max_width),
            struct_lit_width: self.struct_lit_width.value.min(max_width),
            struct_variant_width: self.struct_variant_width.value.min(max_width),
            array_width: self.array_width.value.min(max_width),
            chain_width: self.chain_width.value.min(max_width),
            single_line_if_else_max_width: self.single_line_if_else_max_width.value.min(max_width),
            single_line_let_else_max_width: self.single_line_let_else_max_width.value.min(max_width),
        };
    }

    fn set_heuristics(&mut self) {
        let max_width = self.max_width.value;
        let defaults = match self.use_small_heuristics.value {
            Heuristics::Default => WidthHeuristics::scaled(max_width),
            Heuristics::Max => WidthHeuristics::set(max_width),
            Heuristics::Off => WidthHeuristics::null(),
        };
        // Disable set_width_heuristics' in-place clamp while applying defaults.
        // Only the effective widths should be capped.
        self.max_width.value = usize::MAX;
        self.set_width_heuristics(defaults);
        self.max_width.value = max_width;
        self.sync_width_heuristics();
    }

    fn set_ignore(&mut self, dir: &Path) {
        self.ignore.value.add_prefix(dir);
    }

    fn set_merge_imports(&mut self) {
        if self.was_set().merge_imports() {
            eprintln!(
                "Warning: the `merge_imports` option is deprecated. \
                Use `imports_granularity=\"Crate\"` instead"
            );
            if !self.was_set().imports_granularity() {
                self.imports_granularity.value = if self.merge_imports() {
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
                self.fn_params_layout.value = self.fn_args_layout();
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
                self.show_parse_errors.value = !self.hide_parse_errors();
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
            match self.version.value {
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

    /// Whether the option was explicitly set to its original default.
    pub fn is_default(&self, key: &str) -> bool {
        option_info(key).is_some_and(|field| field.is_default(self, &Config::default()))
    }
}

/// A config that could not be written out as TOML; a write error's path is in the allocator
/// the config was written in.
#[derive(Debug)]
pub enum ToTomlError<'a> {
    /// The value of `option` has no TOML form.
    NoTomlForm {
        option: &'static str,
        why: NoTomlForm,
    },
    /// blaze-toml could not write the table.
    Write(blaze_toml::WriteError<Alloc<'a>>),
}

impl fmt::Display for ToTomlError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ToTomlError::NoTomlForm { option, why } => {
                write!(f, "Could not output config: `{option}`: {why}")
            }
            ToTomlError::Write(error) => write!(f, "Could not output config: {error}"),
        }
    }
}

// No `source`: the write error borrows its allocator, so it is no `'static` error; `Display`
// says it whole.
impl core::error::Error for ToTomlError<'_> {}

/// A rustfmt.toml that could not be found, read or used; each names the file, and a refused
/// value its option and line.
#[derive(Debug)]
pub enum ConfigError {
    /// An IO error while `what` (`reading`, `canonicalizing`, ...) `path`.
    Io {
        what: &'static str,
        path: PathBuf,
        error: io::Error,
    },
    /// `--config-path` names nothing.
    NotFound { path: PathBuf },
    /// The file is no TOML.
    Toml {
        file: PathBuf,
        line: usize,
        column: usize,
        error: blaze_toml::Error,
    },
    /// Options blaze fmt does not run, one line each.
    Refused { file: PathBuf, options: Vec<String> },
    /// A value `option` does not take.
    Option {
        file: PathBuf,
        option: &'static str,
        below: String,
        line: usize,
        column: usize,
        what: Refusal,
    },
    /// The file has no parent directory to resolve `ignore` against.
    NoParent { file: PathBuf },
}

impl ConfigError {
    fn io<'p>(what: &'static str, path: &'p Path) -> impl FnOnce(io::Error) -> ConfigError + 'p {
        move |error| ConfigError::Io {
            what,
            path: path.to_owned(),
            error,
        }
    }

    fn option(file: &Path, text: &str, option: &'static str, refusal: OptionRefusal) -> ConfigError {
        let (line, column) = blaze_toml::line_col(text, refusal.at);
        ConfigError::Option {
            file: file.to_owned(),
            option,
            below: refusal.below,
            line,
            column,
            what: refusal.what,
        }
    }
}

impl fmt::Display for ConfigError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ConfigError::Io { what, path, error } => {
                write!(f, "{what} {}: {error}", path.display())
            }
            ConfigError::NotFound { path } => write!(
                f,
                "Error: unable to find a config file for the given path: `{}`",
                path.display()
            ),
            ConfigError::Toml {
                file,
                line,
                column,
                error,
            } => write!(
                f,
                "{}:{line}:{column}: Could not parse TOML: {}",
                file.display(),
                error.what
            ),
            // rustfmt warns of an option it does not know and formats without it; blaze fmt
            // has no rustfmt to leave it to, so an option it would not run refuses the file,
            // naming each.
            ConfigError::Refused { file, options } => write!(
                f,
                "blaze fmt refuses `{}`: it has options blaze fmt does not run (remove them, or \
                 file them against crates/blaze-fmt):\n{}",
                file.display(),
                options.join("\n")
            ),
            ConfigError::Option {
                file,
                option,
                below,
                line,
                column,
                what,
            } => write!(
                f,
                "The file `{}` failed to parse.\nError details: line {line}, column {column}: \
                 `{option}{below}`: {what}",
                file.display()
            ),
            ConfigError::NoParent { file } => {
                write!(f, "failed to get parent directory for {}", file.display())
            }
        }
    }
}

impl core::error::Error for ConfigError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            ConfigError::Io { error, .. } => Some(error),
            ConfigError::Toml { error, .. } => Some(error),
            ConfigError::NotFound { .. }
            | ConfigError::Refused { .. }
            | ConfigError::Option { .. }
            | ConfigError::NoParent { .. } => None,
        }
    }
}

impl PartialConfig {
    /// The options as a rustfmt.toml's text, written in `alloc`.
    pub fn to_toml<'a>(&self, alloc: Alloc<'a>) -> Result<String, ToTomlError<'a>> {
        // Non-user-facing options can't be specified in TOML
        let mut cloned = self.clone();
        cloned.file_lines = None;
        cloned.verbose = None;
        cloned.width_heuristics = None;
        cloned.print_misformatted_file_names = None;
        cloned.merge_imports = None;
        cloned.fn_args_layout = None;
        cloned.hide_parse_errors = None;

        let map = cloned.toml_map(alloc)?;
        let mut out = blaze_own::String::new_in(alloc);
        blaze_toml::write_document(&map, &mut out, blaze_toml::DocumentOptions::CARGO)
            .map_err(ToTomlError::Write)?;
        Ok(out.as_str().to_owned())
    }

    pub(super) fn to_parsed_config(
        self,
        style_edition_override: Option<StyleEdition>,
        edition_override: Option<Edition>,
        version_override: Option<Version>,
        dir: &Path,
    ) -> Config {
        Config::default_for_possible_style_edition(
            style_edition_override.or(self.style_edition),
            edition_override.or(self.edition),
            version_override.or(self.version),
        )
        .fill_from_parsed_config(self, dir)
    }
}

/// Whether `actual` meets `range_requirement`, both read in `alloc`.
fn check_semver_version(range_requirement: &str, actual: &str, alloc: Alloc<'_>) -> bool {
    // A bare version (no comparator prefix) is a caret requirement, as Cargo treats
    // dependency version requirements.
    let limits = blaze_semver::Limits::CARGO;
    let version_req = match blaze_semver::VersionReq::parse_in(range_requirement, limits, alloc) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("Error: failed to parse required version {range_requirement:?}: {e}");
            return false;
        }
    };
    let actual_version = match blaze_semver::Version::parse_in(actual, limits, alloc) {
        Ok(v) => v,
        Err(e) => {
            eprintln!("Error: failed to parse current version {actual:?}: {e}");
            return false;
        }
    };

    version_req.matches(&actual_version)
}

impl Config {
    pub fn default_for_possible_style_edition(
        style_edition: Option<StyleEdition>,
        edition: Option<Edition>,
        version: Option<Version>,
    ) -> Config {
        // Ensures the configuration defaults associated with Style Editions
        // follow the precedence set in
        // https://rust-lang.github.io/rfcs/3338-style-evolution.html
        // 'version' is a legacy alias for 'style_edition' that we'll support
        // for some period of time
        // FIXME(calebcartwright) - remove 'version' at some point
        match (style_edition, version, edition) {
            (Some(se), _, _) => Self::default_with_style_edition(se),
            (None, Some(Version::Two), _) => {
                Self::default_with_style_edition(StyleEdition::Edition2024)
            }
            (None, Some(Version::One), _) => {
                Self::default_with_style_edition(StyleEdition::Edition2015)
            }
            (None, None, Some(e)) => Self::default_with_style_edition(e.into()),
            (None, None, None) => Config::default(),
        }
    }

    /// Whether rustfmt's version meets `required_version`, the versions read in `alloc`.
    pub(crate) fn version_meets_requirement(&self, alloc: Alloc<'_>) -> bool {
        if self.was_set().required_version() {
            let version = crate::RUSTFMT_VERSION;
            let required_version = self.required_version();
            if !check_semver_version(&required_version, version, alloc) {
                eprintln!(
                    "Error: rustfmt version ({}) doesn't match the required version ({})",
                    version, required_version
                );
                return false;
            }
        }

        true
    }

    /// Constructs a `Config` from the toml file specified at `file_path`.
    ///
    /// This method only looks at the provided path, for a method that
    /// searches parents for a `rustfmt.toml` see `from_resolved_toml_path`.
    ///
    /// Returns a `Config` if the config could be read and parsed from
    /// the file, otherwise errors. The file is parsed in `alloc`.
    pub(super) fn from_toml_path(
        file_path: &Path,
        edition: Option<Edition>,
        style_edition: Option<StyleEdition>,
        version: Option<Version>,
        alloc: Alloc<'_>,
    ) -> Result<Config, ConfigError> {
        let toml = fs::read_to_string(file_path).map_err(ConfigError::io("reading", file_path))?;
        Config::from_toml_for_style_edition(&toml, file_path, edition, style_edition, version, alloc)
    }

    /// Resolves the config for input in `dir`.
    ///
    /// Searches for `rustfmt.toml` beginning with `dir`, and
    /// recursively checking parents of `dir` if no config file is found.
    /// If no config file exists in `dir` or in any parent, a
    /// default `Config` will be returned (and the returned path will be empty).
    ///
    /// Returns the `Config` to use, and the path of the project file if there was
    /// one. The file is parsed in `alloc`.
    pub(super) fn from_resolved_toml_path(
        dir: &Path,
        edition: Option<Edition>,
        style_edition: Option<StyleEdition>,
        version: Option<Version>,
        alloc: Alloc<'_>,
    ) -> Result<(Config, Option<PathBuf>), ConfigError> {
        let path = match resolve_project_file(dir)? {
            Some(path) => Some(path),
            None => config_from_user_dirs()?,
        };

        match path {
            None => Ok((
                Config::default_for_possible_style_edition(style_edition, edition, version),
                None,
            )),
            Some(path) => Config::from_toml_path(&path, edition, style_edition, version, alloc)
                .map(|config| (config, Some(path))),
        }
    }

    /// The config the rustfmt.toml text `toml` (of `file_path`) says, parsed in `alloc`.
    pub(crate) fn from_toml_for_style_edition(
        toml: &str,
        file_path: &Path,
        edition: Option<Edition>,
        style_edition: Option<StyleEdition>,
        version: Option<Version>,
        alloc: Alloc<'_>,
    ) -> Result<Config, ConfigError> {
        let parsed_config = blaze_toml::Document::with_parsed(toml, blaze_toml::Limits::CARGO, alloc, |doc| {
            let root = doc.root();
            let refused = refused_options(root, toml);
            if !refused.is_empty() {
                return Err(ConfigError::Refused {
                    file: file_path.to_owned(),
                    options: refused,
                });
            }

            PartialConfig::read_toml(root, toml, file_path)
        })
        .map_err(|error| {
            let (line, column) = error.line_col(toml);
            ConfigError::Toml {
                file: file_path.to_owned(),
                line,
                column,
                error,
            }
        })??;
        let dir = file_path.parent().ok_or_else(|| ConfigError::NoParent {
            file: file_path.to_owned(),
        })?;
        Ok(parsed_config.to_parsed_config(style_edition, edition, version, dir))
    }
}

/// The options of a rustfmt.toml that blaze fmt refuses, each with why and its line: a name
/// that is none of rustfmt 1.11.0's options (the pinned nightly's), and a non-empty `ignore`,
/// whose gitignore matching is not ported (`ignore_path`).
fn refused_options(
    table: blaze_toml::Item<'_, '_, '_>,
    text: &str,
) -> Vec<String> {
    // Report every refusal without rescanning the file prefix for each key.
    let mut invalid = Vec::new();
    for item in table.children() {
        let key = item.key();
        if !Config::is_valid_name(key) || (key == "ignore" && !(item.is_array() && item.is_empty())) {
            invalid.push((item.key_span().start, key));
        }
    }
    invalid.sort_unstable_by_key(|&(at, _)| at);
    let mut refused = Vec::with_capacity(invalid.len().min(crate::MAX_INITIAL_CAPACITY));
    let mut chars = text.char_indices().peekable();
    let (mut line, mut column) = (1usize, 1usize);
    for (at, key) in invalid {
        while let Some((_, c)) = chars.next_if(|&(pos, _)| pos < at) {
            if c == '\n' {
                line += 1;
                column = 1;
            } else {
                column += 1;
            }
        }
        if key != "ignore" {
            refused.push(format!(
                "  `{key}` (line {line}, column {column}): not an option of rustfmt {} (the \
                 pinned nightly's)",
                crate::RUSTFMT_VERSION
            ));
        } else {
            refused.push(format!(
                "  `ignore` (line {line}, column {column}): rustfmt's gitignore matching of it is \
                 not ported to blaze fmt",
            ));
        }
    }
    refused
}

/// Looks for a configuration file in the given directory and its parents.
///
/// Returns the path of the configuration file nearest to that directory if one exists, or `None` if
/// none was found.
fn resolve_project_file(dir: &Path) -> Result<Option<PathBuf>, ConfigError> {
    let mut current = if dir.is_relative() {
        env::current_dir()
            .map_err(ConfigError::io("reading the current directory to resolve", dir))?
            .join(dir)
    } else {
        dir.to_path_buf()
    };

    current = fs::canonicalize(&current).map_err(ConfigError::io("canonicalizing", &current))?;

    loop {
        match get_toml_path(&current) {
            Ok(Some(path)) => return Ok(Some(path)),
            Err(e) => return Err(e),
            Ok(None) => (),
        }

        // If the current directory has no parent, we're done searching.
        if !current.pop() {
            break Ok(None);
        }
    }
}

/// Looks for a configuration file in the user's home directory and configuration directory.
///
/// Returns the path of the first configuration file found in that order, or `None` if none was
/// found.
fn config_from_user_dirs() -> Result<Option<PathBuf>, ConfigError> {
    for dir in [home_dir(), config_dir().map(|d| d.join("rustfmt"))]
        .iter()
        .flatten()
    {
        if let Some(path) = get_toml_path(&dir)? {
            return Ok(Some(path));
        }
    }

    Ok(None)
}

/// Loads a config by checking the client-supplied options and if appropriate, the
/// file system (including searching the file system for overrides). A rustfmt.toml is parsed in
/// `alloc`.
pub fn load_config<O: CliOptions>(
    file_path: Option<&Path>,
    options: Option<O>,
    alloc: Alloc<'_>,
) -> Result<(Config, Option<PathBuf>), ConfigError> {
    let (over_ride, edition, style_edition, version) = match options {
        Some(ref opts) => (
            config_path(opts)?,
            opts.edition(),
            opts.style_edition(),
            opts.version(),
        ),
        None => (None, None, None, None),
    };

    let result = if let Some(over_ride) = over_ride {
        Config::from_toml_path(over_ride.as_ref(), edition, style_edition, version, alloc)
            .map(|p| (p, Some(over_ride.to_owned())))
    } else if let Some(file_path) = file_path {
        Config::from_resolved_toml_path(file_path, edition, style_edition, version, alloc)
    } else {
        Ok((
            Config::default_for_possible_style_edition(style_edition, edition, version),
            None,
        ))
    };

    result.map(|(mut c, p)| {
        if let Some(options) = options {
            options.apply_to(&mut c);
        }
        (c, p)
    })
}

// Check for the presence of known config file names (`rustfmt.toml`, `.rustfmt.toml`) in `dir`
//
// Return the path if a config file exists, empty if no file exists, and Error for IO errors
fn get_toml_path(dir: &Path) -> Result<Option<PathBuf>, ConfigError> {
    const CONFIG_FILE_NAMES: [&str; 2] = [".rustfmt.toml", "rustfmt.toml"];
    for config_file_name in &CONFIG_FILE_NAMES {
        let config_file = dir.join(config_file_name);
        match fs::metadata(&config_file) {
            // Only return if it's a file to handle the unlikely situation of a directory named
            // `rustfmt.toml`.
            Ok(ref md) if md.is_file() => {
                let canonical = config_file
                    .canonicalize()
                    .map_err(ConfigError::io("canonicalizing", &config_file))?;
                return Ok(Some(canonical));
            }
            // We didn't find the project file yet, and continue searching if:
            // `NotFound` => file not found
            // `NotADirectory` => rare case where expected directory is a file
            // Otherwise, return the error
            Err(e) => {
                if !matches!(e.kind(), ErrorKind::NotFound | ErrorKind::NotADirectory) {
                    return Err(ConfigError::io(
                        "Failed to get metadata for config file",
                        &config_file,
                    )(e));
                }
            }
            Ok(_) => {}
        }
    }
    Ok(None)
}

pub(crate) fn config_path(options: &impl CliOptions) -> Result<Option<PathBuf>, ConfigError> {
    let Some(path) = options.config_path() else {
        return Ok(None);
    };
    let metadata = match fs::metadata(path) {
        Ok(metadata) => metadata,
        Err(error) if error.kind() == ErrorKind::NotFound => {
            return Err(ConfigError::NotFound { path: path.to_owned() });
        }
        Err(error) => return Err(ConfigError::io("reading metadata for", path)(error)),
    };
    // An existing directory with no config in its ancestry falls back to per-input discovery.
    if metadata.is_dir() {
        resolve_project_file(path)
    } else {
        path.canonicalize().map(Some).map_err(ConfigError::io("canonicalizing", path))
    }
}

/// `dirs::home_dir`, as blaze answers it ([`blaze_core::home::user`]): `$HOME` when set and not
/// empty, else the system's record of the user. A user with no home has no configuration in it.
fn home_dir() -> Option<PathBuf> {
    blaze_core::home::user().ok()
}

/// `dirs::config_dir`: `~/Library/Application Support` on macOS, `$XDG_CONFIG_HOME` (if absolute)
/// or `~/.config` elsewhere.
fn config_dir() -> Option<PathBuf> {
    if cfg!(target_os = "macos") {
        return home_dir().map(|h| h.join("Library/Application Support"));
    }
    env::var_os("XDG_CONFIG_HOME")
        .map(PathBuf::from)
        .filter(|p| p.is_absolute())
        .or_else(|| home_dir().map(|h| h.join(".config")))
}

#[test]
fn deprecated_hide_parse_errors_respects_explicit_show_parse_errors() {
    let mut config = Config::default();
    config.override_value("hide_parse_errors", "true");
    assert!(!config.show_parse_errors());
    config.override_value("hide_parse_errors", "false");
    assert!(config.show_parse_errors());

    config.override_value("show_parse_errors", "true");
    config.override_value("hide_parse_errors", "true");
    assert!(config.show_parse_errors());
}
