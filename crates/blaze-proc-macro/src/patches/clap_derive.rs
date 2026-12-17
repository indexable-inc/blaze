//! Clap 4 derives for ordinary arguments, subcommands and value enums.

use core::fmt::Write as _;

use blaze_expand::{GuardedVec, Raw, TokenKind, TokenStream};

use crate::comptime_patch::{
    AdtKind, Declined, FieldsShape, ParsedAdt, ParsedField, RawAttr, generic_inner_range,
    is_ident, is_pair, is_punct, parse_adt, quote_str, render_tokens, to_snake_case,
    unquote_str,
};

const MATCHES: &str = "__clap_matches";
type MetaItem<'a> = (&'a str, Option<&'a str>);

pub(crate) fn plan_clap(
    stream: &TokenStream<'_>,
    macro_name: &str,
    version: Option<&str>,
) -> Result<String, Declined> {
    let adt = parse_adt(stream).ok_or(Declined::Unparsed)?;
    adt.check_attributes()?;
    if !adt.generics.is_empty() || !adt.where_predicates.is_empty() {
        return Err(Declined::Generics);
    }
    // Older v4 releases generated different argument-group and argument-match APIs.
    // ValueEnum uses the same interface throughout v4.
    let version = version.and_then(super::parse_version);
    if macro_name != "ValueEnum" && version.map_or(false, |(_, minor, _)| minor < 4) {
        return Err(Declined::NotPatched);
    }
    let legacy_errors = version.map_or(false, |version| version < (4, 5, 47));
    match (macro_name, adt.kind) {
        ("Parser", AdtKind::Struct | AdtKind::Enum)
        | ("Args", AdtKind::Struct) | ("Subcommand", AdtKind::Enum) => {
            command_impl(stream, &adt, macro_name == "Parser", legacy_errors)
        }
        ("ValueEnum", AdtKind::Enum) => value_enum(stream, &adt),
        ("Args", AdtKind::Enum) | ("Subcommand" | "ValueEnum", AdtKind::Struct) => Err(Declined::Shape),
        (_, AdtKind::Struct | AdtKind::Enum) => Err(Declined::NotPatched),
    }
}

fn attrs<'a, 's>(
    stream: &TokenStream<'s>,
    attrs: &'a [RawAttr],
    expected: &str,
) -> Result<GuardedVec<'s, MetaItem<'a>>, Declined> {
    let mut items = with alloc = stream.allocator() { GuardedVec::<MetaItem<'a>>::empty() };
    for attr in attrs {
        match attr.path.as_str() {
            path if path == expected => {
                for item in attr.meta_items().ok_or(Declined::Attribute)? {
                    let (name, value) = match item.split_once('=') {
                        Some((name, value)) => (name.trim(), Some(value.trim())),
                        None => (item.trim(), None),
                    };
                    if !(expected == "value" && name == "alias")
                        && items.iter().any(|(key, _)| *key == name)
                    {
                        return Err(Declined::Attribute);
                    }
                    items.push((name, value));
                }
            }
            "doc" | "deprecated" | "clap" | "structopt" | "group" | "command" | "arg" | "value" => {
                return Err(Declined::Attribute);
            }
            _ => {}
        }
    }
    Ok(items)
}

fn string_value(value: Option<&str>) -> Result<String, Declined> {
    let raw = value.ok_or(Declined::Attribute)?;
    // Keep literal tokens (including the original escapes) after validating their shape.
    unquote_str(raw).filter(|text| !text.contains('\0')).ok_or(Declined::Attribute)?;
    Ok(raw.to_owned())
}

fn push_method(out: &mut String, name: &str, value: &str) {
    let _ = write!(out, ".{name}({value})");
}

fn derived_name(name: &str) -> Result<String, Declined> {
    let name = name.trim_start_matches("r#");
    // The shared case converter agrees with clap's ASCII casing on this identifier subset.
    if name.starts_with('_') || name.ends_with('_') || name.contains("__")
        || !name.bytes().all(|byte| byte.is_ascii_alphabetic() || byte == b'_')
    {
        return Err(Declined::Shape);
    }
    Ok(to_snake_case(name))
}

struct CommandAttrs {
    name: Option<String>,
    methods: String,
    metadata: String,
    subcommand: bool,
}

fn command_attrs(stream: &TokenStream<'_>, raw: &[RawAttr], allow_subcommand: bool) -> Result<CommandAttrs, Declined> {
    let mut command = CommandAttrs {
        name: None,
        methods: String::new(),
        metadata: String::new(),
        subcommand: false,
    };
    for (name, value) in attrs(stream, raw, "command")?.iter().copied() {
        match (name, value) {
            ("name", Some(_)) => command.name = Some(string_value(value)?),
            ("about" | "long_about" | "version", Some(_)) => {
                push_method(&mut command.methods, name, &string_value(value)?);
            }
            ("version" | "about", None) => {
                let env = if name == "version" { "CARGO_PKG_VERSION" } else { "CARGO_PKG_DESCRIPTION" };
                let _ = write!(command.metadata,
                    "let __clap_metadata = ::core::env!(\"{env}\"); if !__clap_metadata.is_empty() {{ __clap_cmd = __clap_cmd.{name}(__clap_metadata); }}"
                );
            }
            // With no doc attributes there is no long help to promote.
            ("long_about", None) => {}
            ("subcommand", None) if allow_subcommand => command.subcommand = true,
            _ => return Err(Declined::Attribute),
        }
    }
    Ok(command)
}

impl CommandAttrs {
    fn configure(&self) -> String {
        let mut configure = String::new();
        if !self.methods.is_empty() {
            let _ = write!(configure, "__clap_cmd = __clap_cmd{};", self.methods);
        }
        configure.push_str(&self.metadata);
        configure
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum FieldShape {
    Scalar,
    Optional,
    Repeated,
    OptionalRepeated,
    OptionalOptional,
}

fn wrapper(stream: &TokenStream<'_>, range: (usize, usize), name: &str) -> Option<(usize, usize)> {
    let (start, end) = range;
    // Clap checks the sole path segment, including whether it is raw. The
    // shared type helper can otherwise peel the *last* segment of a path
    // such as Option<T>::Option<U> and silently select optional extraction.
    if start >= end
        || !matches!(stream.tokens().get(start).map(|token| token.kind), Some(TokenKind::Ident { raw: Raw::No, .. }))
        || !is_ident(stream, start, name)
        || !(is_punct(stream, start + 1, '<')
            || is_pair(stream, start + 1, ':', ':')
                && is_punct(stream, start + 3, '<'))
    {
        return None;
    }
    let inner = generic_inner_range(stream, start, end, name)?;
    let open = if is_punct(stream, start + 1, '<') { start + 1 } else { start + 3 };
    (inner.0 == open + 1).then_some(inner)
}

fn field_shape(stream: &TokenStream<'_>, field: &ParsedField<'_>) -> Result<(FieldShape, String), Declined> {
    if field.ty == "()" {
        return Err(Declined::Shape);
    }
    let (shape, (start, end)) = if let Some(inner) = wrapper(stream, field.ty_range, "Option") {
        if let Some(inner) = wrapper(stream, inner, "Vec") {
            (FieldShape::OptionalRepeated, inner)
        } else if let Some(inner) = wrapper(stream, inner, "Option") {
            (FieldShape::OptionalOptional, inner)
        } else {
            (FieldShape::Optional, inner)
        }
    } else if let Some(inner) = wrapper(stream, field.ty_range, "Vec") {
        (FieldShape::Repeated, inner)
    } else {
        return Ok((FieldShape::Scalar, field.ty.clone()));
    };
    // Nested Vec fields use a different extraction API with Clap's unstable-v5 feature.
    if matches!(shape, FieldShape::Repeated | FieldShape::OptionalRepeated)
        && wrapper(stream, (start, end), "Vec").is_some()
    {
        return Err(Declined::Shape);
    }
    Ok((shape, render_tokens(stream, start, end)))
}

struct Arg {
    builder: String,
    value: String,
}

fn argument(
    stream: &TokenStream<'_>,
    field: &ParsedField<'_>,
    field_name: &str,
    legacy_errors: bool,
) -> Result<Arg, Declined> {
    let id = quote_str(field_name.trim_start_matches("r#"));
    let snake = derived_name(field_name)?;
    let (shape, inner) = field_shape(stream, field)?;
    let default_action = match shape {
        FieldShape::Repeated | FieldShape::OptionalRepeated => "Append",
        FieldShape::Scalar if inner == "bool" => "SetTrue",
        FieldShape::Scalar | FieldShape::Optional | FieldShape::OptionalOptional => "Set",
    };
    let mut methods = String::new();
    let mut action = format!("::clap::ArgAction::{default_action}");
    let mut positional = true;
    let mut has_default = false;
    for (key, value) in attrs(stream, &field.attrs, "arg")?.iter().copied() {
        match (key, value) {
            ("short", value) => {
                let auto = snake.chars().next().ok_or(Declined::Attribute)?;
                let short = if let Some(value) = value {
                    let character = value.strip_prefix('\'').and_then(|s| s.strip_suffix('\''))
                        .filter(|s| {
                            let mut chars = s.chars();
                            chars.next().map_or(false, |c| !c.is_control() && c != '\'' && c != '\\')
                                && chars.next().is_none()
                        })
                        .ok_or(Declined::Attribute)?;
                    format!("'{character}'")
                } else {
                    format!("'{auto}'")
                };
                push_method(&mut methods, key, &short);
                positional = false;
            }
            ("long" | "env", None) => {
                let name = if key == "long" { snake.replace('_', "-") } else { snake.to_ascii_uppercase() };
                push_method(&mut methods, key, &quote_str(&name));
                positional &= key != "long";
            }
            ("long" | "env" | "value_name" | "help" | "default_value", Some(_)) => {
                push_method(&mut methods, key, &string_value(value)?);
                positional &= key != "long";
                if key == "default_value" {
                    if has_default {
                        return Err(Declined::Attribute);
                    }
                    has_default = true;
                }
            }
            ("default_value_t", value) if shape == FieldShape::Scalar && !has_default => {
                let expr = match value {
                    Some(expr) if default_expression(expr) => expr.to_owned(),
                    Some(_) => return Err(Declined::Attribute),
                    None => format!("<{inner} as ::core::default::Default>::default()"),
                };
                let rendered = format!(
                    "{{ let __clap_init = || {{ let __clap_default: {inner} = {expr}; ::std::string::ToString::to_string(&__clap_default) }};
                    {{ static __CLAP_DEFAULT_VALUE: ::std::sync::OnceLock<::std::string::String> = ::std::sync::OnceLock::new();
                    __CLAP_DEFAULT_VALUE.get_or_init(__clap_init).as_str() }} }}"
                );
                push_method(&mut methods, "default_value", &rendered);
                has_default = true;
            }
            ("required", Some(value @ ("true" | "false"))) => push_method(&mut methods, key, value),
            ("value_parser", None) => {}
            ("action", None) => {}
            ("action", Some(value)) => {
                let variant = value.strip_prefix("::clap::ArgAction::")
                    .or_else(|| value.strip_prefix("clap::ArgAction::"))
                    .or_else(|| value.strip_prefix("ArgAction::"))
                    .ok_or(Declined::Attribute)?;
                if !matches!(variant, "Set" | "Append" | "SetTrue" | "SetFalse" | "Count") {
                    return Err(Declined::Attribute);
                }
                action = value.to_owned();
            }
            _ => return Err(Declined::Attribute),
        }
    }
    let value_name = quote_str(&snake.to_ascii_uppercase());
    let arity = match shape {
        FieldShape::Repeated | FieldShape::OptionalRepeated if positional => ".num_args(1..)",
        FieldShape::OptionalOptional => ".num_args(0..=1)",
        FieldShape::Repeated | FieldShape::OptionalRepeated | FieldShape::Scalar | FieldShape::Optional => "",
    };
    let required = if shape == FieldShape::Scalar && !has_default {
        format!(".required(({action}).takes_values())")
    } else {
        String::new()
    };
    let builder = format!(
        "::clap::Arg::new({id}).value_name({value_name}){arity}{required}.value_parser(::clap::value_parser!({inner})).action({action}){methods}"
    );
    let one = format!("{MATCHES}.remove_one::<{inner}>({id})");
    let many = format!("{MATCHES}.remove_many::<{inner}>({id}).map(::core::iter::Iterator::collect)");
    let lead = if legacy_errors { "The" } else { "the" };
    let value = match shape {
        FieldShape::Scalar => format!(
            "{one}.ok_or_else(|| ::clap::Error::raw(::clap::error::ErrorKind::MissingRequiredArgument, ::core::concat!(\"{lead} following required argument was not provided: \", {id})))?"
        ),
        FieldShape::Optional => one,
        FieldShape::Repeated => format!("{many}.unwrap_or_default()"),
        FieldShape::OptionalRepeated => format!(
            "if {MATCHES}.contains_id({id}) {{ ::core::option::Option::Some({many}.unwrap_or_default()) }} else {{ ::core::option::Option::None }}"
        ),
        FieldShape::OptionalOptional => format!(
            "if {MATCHES}.contains_id({id}) {{ ::core::option::Option::Some({one}) }} else {{ ::core::option::Option::None }}"
        ),
    };
    Ok(Arg { builder, value })
}

fn default_expression(expr: &str) -> bool {
    if expr.starts_with('"') {
        return string_value(Some(expr)).is_ok();
    }
    // Integer/float literals and simple constant paths. Leave arbitrary expressions to clap.
    let numeric = expr.strip_prefix('-').map_or(expr, str::trim_start);
    if numeric.starts_with(|c: char| c.is_ascii_digit()) {
        return numeric.bytes().all(|byte| byte.is_ascii_alphanumeric() || matches!(byte, b'_' | b'.'));
    }
    let path = expr.strip_prefix("::").unwrap_or(expr);
    path.split("::").all(|part| {
        let part = part.strip_prefix("r#").unwrap_or(part);
        part.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
            && part.bytes().all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
    })
}

#[derive(Default)]
struct Fields {
    members: String,
    member_count: usize,
    bindings: String,
    normal: String,
    update: String,
    construct: String,
    assign: String,
}

fn fields(
    stream: &TokenStream<'_>,
    fields: &[ParsedField<'_>],
    for_variant: bool,
    legacy_errors: bool,
) -> Result<Fields, Declined> {
    let mut plan = Fields::default();
    let mut has_subcommand = false;
    for (index, field) in fields.iter().enumerate() {
        let name = field.name.as_deref().ok_or(Declined::Shape)?;
        let binding = format!("__clap_field_{index}");
        let _ = write!(plan.construct, "{name}: ");
        if for_variant {
            if index != 0 {
                plan.bindings.push_str(", ");
            }
            let _ = write!(plan.bindings, "{name}: {binding}");
        }
        let place = if for_variant { format!("*{binding}") } else { format!("self.{name}") };
        let command = field.attrs.iter().any(|attr| attr.path == "command");
        if command {
            if has_subcommand || attrs(stream, &field.attrs, "command")?.as_slice() != [("subcommand", None)] {
                return Err(Declined::Attribute);
            }
            has_subcommand = true;
            let (shape, ty) = field_shape(stream, field)?;
            if !matches!(shape, FieldShape::Scalar | FieldShape::Optional) {
                return Err(Declined::Shape);
            }
            let dispatch = format!("<{ty} as ::clap::Subcommand>");
            let read = format!("<{ty} as ::clap::FromArgMatches>");
            let _ = write!(plan.normal, "__clap_cmd = {dispatch}::augment_subcommands(__clap_cmd);");
            let _ = write!(plan.update,
                "__clap_cmd = {dispatch}::augment_subcommands(__clap_cmd).subcommand_required(false).arg_required_else_help(false);"
            );
            if shape == FieldShape::Optional {
                let _ = write!(plan.construct,
                    "if {MATCHES}.subcommand_name().map_or(false, {dispatch}::has_subcommand) {{
                        ::core::option::Option::Some({read}::from_arg_matches_mut({MATCHES})?) }} else {{ ::core::option::Option::None }},"
                );
                let _ = write!(plan.assign, "if let ::core::option::Option::Some(__clap_value) = &mut ({place}) {{
                    {read}::update_from_arg_matches_mut(__clap_value, {MATCHES})?;
                }} else {{ {place} = ::core::option::Option::Some({read}::from_arg_matches_mut({MATCHES})?); }}"
                );
            } else {
                plan.normal.push_str("__clap_cmd = __clap_cmd.subcommand_required(true).arg_required_else_help(true);");
                let _ = write!(plan.construct, "{read}::from_arg_matches_mut({MATCHES})?,");
                let _ = write!(plan.assign, "{read}::update_from_arg_matches_mut(&mut ({place}), {MATCHES})?;");
            }
        } else {
            let id = quote_str(name.trim_start_matches("r#"));
            let arg = argument(stream, field, name, legacy_errors)?;
            if plan.member_count != 0 {
                plan.members.push_str(", ");
            }
            plan.members.push_str(&id);
            plan.member_count += 1;
            let _ = write!(plan.normal, "__clap_cmd = __clap_cmd.arg({});", arg.builder);
            let _ = write!(plan.update, "__clap_cmd = __clap_cmd.arg({}.required(false));", arg.builder);
            let _ = write!(plan.construct, "{},", arg.value);
            let _ = write!(plan.assign, "if {MATCHES}.contains_id({id}) {{ {place} = {}; }}", arg.value);
        }
    }
    Ok(plan)
}

fn group(id: &str, plan: &Fields) -> String {
    let count = plan.member_count;
    let members = &plan.members;
    format!(
        "let __clap_members: [&str; {count}] = [{members}];
        __clap_cmd = __clap_cmd.group(::clap::ArgGroup::new({id}).multiple(true).args(__clap_members));"
    )
}

fn command_impl(
    stream: &TokenStream<'_>,
    adt: &ParsedAdt<'_>,
    parser: bool,
    legacy_errors: bool,
) -> Result<String, Declined> {
    let command = command_attrs(stream, &adt.attrs, false)?;
    let mut out = match adt.kind {
        AdtKind::Struct => args_impl(stream, adt, &command, legacy_errors)?,
        AdtKind::Enum => subcommand_impl(stream, adt, &command, legacy_errors)?,
    };
    if parser {
        let name = &adt.name;
        let command_name = command.name.as_deref().unwrap_or("::core::option_env!(\"CARGO_PKG_NAME\").unwrap_or(\"\")");
        let (trait_name, augment, normal, update) = match adt.kind {
            AdtKind::Struct => ("Args", "augment_args", "", ""),
            AdtKind::Enum => ("Subcommand", "augment_subcommands",
                ".subcommand_required(true).arg_required_else_help(true)",
                ".subcommand_required(false).arg_required_else_help(false)"),
        };
        let _ = write!(out,
            "#[automatically_derived] impl ::clap::Parser for {name} {{}}
            #[automatically_derived] impl ::clap::CommandFactory for {name} {{
                fn command() -> ::clap::Command {{
                    <Self as ::clap::{trait_name}>::{augment}(::clap::Command::new({command_name}){normal})
                }}
                fn command_for_update() -> ::clap::Command {{
                    <Self as ::clap::{trait_name}>::{augment}_for_update(::clap::Command::new({command_name})){update}
                }}
            }}"
        );
    }
    Ok(out)
}

fn matches_impl(name: &str, construct: &str, update: &str) -> String {
    format!(
        "#[automatically_derived] impl ::clap::FromArgMatches for {name} {{
            fn from_arg_matches(matches: &::clap::ArgMatches) -> ::core::result::Result<Self, ::clap::Error> {{
                <Self as ::clap::FromArgMatches>::from_arg_matches_mut(&mut matches.clone())
            }}
            fn from_arg_matches_mut({MATCHES}: &mut ::clap::ArgMatches) -> ::core::result::Result<Self, ::clap::Error> {{
                {construct}
            }}
            fn update_from_arg_matches(&mut self, matches: &::clap::ArgMatches) -> ::core::result::Result<(), ::clap::Error> {{
                <Self as ::clap::FromArgMatches>::update_from_arg_matches_mut(self, &mut matches.clone())
            }}
            fn update_from_arg_matches_mut(&mut self, {MATCHES}: &mut ::clap::ArgMatches) -> ::core::result::Result<(), ::clap::Error> {{
                {update}
                ::core::result::Result::Ok(())
            }}
        }}"
    )
}

fn args_impl(
    stream: &TokenStream<'_>,
    adt: &ParsedAdt<'_>,
    command: &CommandAttrs,
    legacy_errors: bool,
) -> Result<String, Declined> {
    let variant = adt.variants.first().ok_or(Declined::Shape)?;
    if variant.shape == FieldsShape::Tuple {
        return Err(Declined::Shape);
    }
    let plan = fields(stream, &variant.fields, false, legacy_errors)?;
    let name = &adt.name;
    let id = quote_str(name.trim_start_matches("r#"));
    let group = group(&id, &plan);
    let configure = command.configure();
    let value = if variant.shape == FieldsShape::Named { format!("Self {{ {} }}", plan.construct) } else { "Self".to_owned() };
    let matches = matches_impl(name, &format!("::core::result::Result::Ok({value})"), &plan.assign);
    Ok(format!(
        "{matches}
        #[automatically_derived] impl ::clap::Args for {name} {{
            fn group_id() -> ::core::option::Option<::clap::Id> {{ ::core::option::Option::Some(::clap::Id::from({id})) }}
            fn augment_args(mut __clap_cmd: ::clap::Command) -> ::clap::Command {{
                {group} {} {configure} __clap_cmd
            }}
            fn augment_args_for_update(mut __clap_cmd: ::clap::Command) -> ::clap::Command {{
                {group} {} {configure} __clap_cmd
            }}
        }}", plan.normal, plan.update
    ))
}

fn subcommand_impl(
    stream: &TokenStream<'_>,
    adt: &ParsedAdt<'_>,
    command: &CommandAttrs,
    legacy_errors: bool,
) -> Result<String, Declined> {
    if adt.variants.is_empty() {
        return Err(Declined::Shape);
    }
    let mut names = std::collections::BTreeSet::new();
    let mut normal = String::new();
    let mut update = String::new();
    let mut construct = String::new();
    let (missing, lead) = if legacy_errors {
        ("A subcommand is required but one was not provided.", "The")
    } else {
        ("a subcommand is required but one was not provided", "the")
    };
    let mut assign = String::new();
    for variant in adt.variants.iter() {
        let command = command_attrs(stream, &variant.attrs, true)?;
        let variant_name = &variant.name;
        let child_name = match &command.name {
            Some(name) => name.clone(),
            None => quote_str(&derived_name(variant_name)?.replace('_', "-")),
        };
        let decoded = unquote_str(&child_name).ok_or(Declined::Attribute)?;
        if !names.insert(decoded) {
            return Err(Declined::Attribute);
        }
        let configure = command.configure();
        let (build, rebuild, value, pattern, updater) = match variant.shape {
            FieldsShape::Unit if !command.subcommand => (
                String::new(), String::new(), String::new(), String::new(), String::new()
            ),
            FieldsShape::Named if !command.subcommand => {
                let plan = fields(stream, &variant.fields, true, legacy_errors)?;
                let group = group(&quote_str(variant_name.trim_start_matches("r#")), &plan);
                (
                    format!("{group}{}", plan.normal),
                    format!("{group}{}", plan.update),
                    format!("{{ {} }}", plan.construct),
                    format!("{{ {} }}", plan.bindings),
                    plan.assign,
                )
            }
            FieldsShape::Tuple => {
                let [field] = variant.fields.as_slice() else { return Err(Declined::Shape) };
                if !field.attrs.is_empty() {
                    return Err(Declined::Shape);
                }
                let ty = &field.ty;
                let (trait_name, augment, normal) = if command.subcommand {
                    ("Subcommand", "augment_subcommands", ".subcommand_required(true).arg_required_else_help(true)")
                } else {
                    ("Args", "augment_args", "")
                };
                (
                    format!("__clap_cmd = <{ty} as ::clap::{trait_name}>::{augment}(__clap_cmd{normal});"),
                    format!("__clap_cmd = <{ty} as ::clap::{trait_name}>::{augment}_for_update(__clap_cmd);"),
                    format!("(<{ty} as ::clap::FromArgMatches>::from_arg_matches_mut({MATCHES})?)"),
                    "(__clap_value)".into(),
                    format!("<{ty} as ::clap::FromArgMatches>::update_from_arg_matches_mut(__clap_value, {MATCHES})?;"),
                )
            }
            FieldsShape::Unit | FieldsShape::Named => return Err(Declined::Shape),
        };
        let reset_required = if command.subcommand {
            "__clap_cmd = __clap_cmd.subcommand_required(false).arg_required_else_help(false);"
        } else {
            ""
        };
        for (out, build, reset) in [
            (&mut normal, build.as_str(), ""),
            (&mut update, rebuild.as_str(), reset_required),
        ] {
            let child = if build.is_empty() && configure.is_empty() {
                format!("::clap::Command::new({child_name})")
            } else {
                format!("{{ let mut __clap_cmd = ::clap::Command::new({child_name});
                    {build} {configure} {reset} __clap_cmd }}")
            };
            let _ = write!(out, "__clap_cmd = __clap_cmd.subcommand({child});");
        }
        let _ = write!(construct, "{child_name} => ::core::result::Result::Ok(Self::{variant_name}{value}),");
        let _ = write!(assign,
            "Self::{variant_name}{pattern} if __clap_name == {child_name} => {{
                let (_, mut __clap_sub) = {MATCHES}.remove_subcommand().ok_or_else(|| ::clap::Error::raw(::clap::error::ErrorKind::MissingSubcommand, \"{missing}\"))?;
                let {MATCHES} = &mut __clap_sub;
                {updater}
            }},"
        );
    }
    let matches = matches_impl(&adt.name,
        &format!(
            "let ::core::option::Option::Some((__clap_name, mut __clap_sub)) = {MATCHES}.remove_subcommand() else {{
                return ::core::result::Result::Err(::clap::Error::raw(::clap::error::ErrorKind::MissingSubcommand, \"{missing}\"));
            }};
            let {MATCHES} = &mut __clap_sub;
            match __clap_name.as_str() {{
                {construct}
                _ => ::core::result::Result::Err(::clap::Error::raw(::clap::error::ErrorKind::InvalidSubcommand, ::std::format!(\"{lead} subcommand '{{}}' wasn't recognized\", __clap_name))),
            }}"
        ),
        &format!(
            "if let ::core::option::Option::Some(__clap_name) = {MATCHES}.subcommand_name() {{
                match self {{
                    {assign}
                    current => *current = <Self as ::clap::FromArgMatches>::from_arg_matches_mut({MATCHES})?,
                }}
            }}"
        )
    );
    let mut alternatives = String::new();
    for name in names {
        if !alternatives.is_empty() {
            alternatives.push_str(" | ");
        }
        alternatives.push_str(&quote_str(&name));
    }
    let configure = command.configure();
    let name = &adt.name;
    Ok(format!(
        "{matches}
        #[automatically_derived] impl ::clap::Subcommand for {name} {{
            fn augment_subcommands(mut __clap_cmd: ::clap::Command) -> ::clap::Command {{
                {normal} {configure} __clap_cmd
            }}
            fn augment_subcommands_for_update(mut __clap_cmd: ::clap::Command) -> ::clap::Command {{
                {update} {configure} __clap_cmd
            }}
            fn has_subcommand(name: &str) -> bool {{ ::core::matches!(name, {alternatives}) }}
        }}"
    ))
}

fn value_enum(stream: &TokenStream<'_>, adt: &ParsedAdt<'_>) -> Result<String, Declined> {
    if !attrs(stream, &adt.attrs, "value")?.is_empty() {
        return Err(Declined::Attribute);
    }
    if adt.variants.is_empty() {
        return Err(Declined::Shape);
    }
    let mut variants = String::new();
    let mut arms = String::new();
    for variant in adt.variants.iter() {
        if variant.shape != FieldsShape::Unit {
            return Err(Declined::Shape);
        }
        let variant_name = &variant.name;
        let mut name = None;
        let mut methods = String::new();
        for (key, value) in attrs(stream, &variant.attrs, "value")?.iter().copied() {
            let value = string_value(value)?;
            match key {
                "name" => name = Some(value),
                "alias" | "help" => push_method(&mut methods, key, &value),
                _ => return Err(Declined::Attribute),
            }
        }
        let name = match name {
            Some(name) => name,
            None => quote_str(&derived_name(variant_name)?.replace('_', "-")),
        };
        let _ = write!(variants, "Self::{variant_name},");
        let _ = write!(arms, "Self::{variant_name} => ::core::option::Option::Some(::clap::builder::PossibleValue::new({name}){methods}),");
    }
    let name = &adt.name;
    Ok(format!(
        "#[automatically_derived] impl ::clap::ValueEnum for {name} {{
            fn value_variants<'a>() -> &'a [Self] {{ &[{variants}] }}
            fn to_possible_value(&self) -> ::core::option::Option<::clap::builder::PossibleValue> {{
                match self {{ {arms} }}
            }}
        }}"
    ))
}
