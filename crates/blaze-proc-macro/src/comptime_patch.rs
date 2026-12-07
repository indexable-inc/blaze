//! Default built-in comptime "fake patch" library for popular Rust proc-macro crates.
//!
//! Consulted by a [`crate::hook::ProcMacros`] made with [`crate::hook::ComptimePatch::On`]
//! (the caller's choice, [`crate::hook::ProcMacrosOpts::comptime_patch`]).
//!
//! Instead of compiling `syn`/`quote`/`proc-macro2` and running a Wasmtime proc-macro
//! sandbox on every common derive, Blaze intercepts well-known proc macros at
//! comptime and expands them in-process directly over [`blaze_expand::TokenStream`] in
//! microseconds.
//!
//! # One route per call, decided up front
//!
//! [`route`] asks the patch's predicate ([`plan`]) first and alone. It is total: it accepts
//! the input with a [`Plan`] (what it read, the only thing the emitter takes) or declines it
//! with a [`Declined`] reason, before any expansion runs. A declined call is the real proc
//! macro's, and only the real macro runs it; an accepted one is the patch's, and an emitter
//! that then cannot finish is a [`PatchBug`] (the call fails; the real macro is never run
//! after it). The hook counts each call by its route ([`ComptimePatchStats`]).
//!
//! What each predicate accepts (anything else is declined, with the reason in brackets). All
//! decline `$crate`, `crate::` and invisible groups [HygieneSensitive], items the parser does
//! not read: unions, inner attributes, attributes on generic parameters [Unparsed], and
//! `#[cfg]`/`#[cfg_attr]` on a variant or field [CfgOnMembers] (paste: only the first).
//!
//! | Macro | Accepts |
//! |---|---|
//! | serde `Serialize` | structs (named, tuple, unit) and enums; container `rename`, `rename_all`, `transparent` (a one-field struct whose field is not skipped [Shape, Attribute]), `default`, `deny_unknown_fields`, `crate`; field and variant `rename`, `default` (fields only), `skip`, `skip_serializing`, `skip_deserializing` [Attribute] |
//! | serde `Deserialize` | as `Serialize`, and no lifetime parameters [Generics]; an enum needs no container `default` [Attribute], a variant at least [Shape], and each variant deserialized a unit or a one-field tuple whose field is not skipped [Shape] |
//! | bytemuck `Zeroable` | a struct [Shape] with no `#[bytemuck]` attribute [Attribute] |
//! | bytemuck `Pod`, `NoUninit`, `AnyBitPattern` | as `Zeroable`, with `#[repr(C)]` or `#[repr(transparent)]` [Attribute] |
//! | bytemuck `TransparentWrapper` | as `Zeroable`, one field [Shape] and `#[repr(transparent)]` [Attribute] |
//! | thiserror `Error` | no type parameters [Generics]; no field type naming `Path`, `Report`, `eyre`, `anyhow` or `dyn` [FieldType]; no `#[backtrace]`, an `#[error(..)]` on the struct or each variant [Attribute]; `#[error(transparent)]` on one field without `#[source]` [Shape, Attribute] or `#[error("..")]` with `{N}`/`{field}` placeholders naming a field and no specs or extra args [Format]; at least one variant, `#[from]` only on a one-field variant, one `#[from]`/`#[source]` per variant [Shape] |
//! | derive_more `From` | no derive_more attribute anywhere [Attribute]; a one-field struct, or an enum whose variants each hold one field of a type no other variant holds [Shape] |
//! | derive_more `Into`, `Deref`, `DerefMut`, `AsRef`, `AsMut` | no derive_more attribute [Attribute]; a one-field struct [Shape] |
//! | derive_more `Constructor` | no derive_more attribute [Attribute]; a struct [Shape] |
//! | derive_more `Display` | no derive_more attribute [Attribute]; a one-field struct or an enum of unit variants [Shape] |
//! | derive_more `IsVariant` | no derive_more attribute [Attribute]; an enum [Shape] |
//! | strum `EnumCount` | an enum [Shape]; container strum attribute only `serialize_all = "<rule>"` [Attribute] |
//! | strum `AsRefStr`, `IntoStaticStr`, `Display` | as `EnumCount`; variant strum attributes only `serialize`/`to_string = ".."` [Attribute] |
//! | paste `paste!` | each `[< .. >]` group of idents and string or integer literals, each with `:lower`/`:upper`/`:snake`/`:camel` modifiers only, pasting to a non-empty word [PasteSyntax] |
//!
//! # Supported Crates (Enabled by Default)
//! | Crate | Macros |
//! |---|---|
//! | `serde_derive` | `#[derive(Serialize)]`, `#[derive(Deserialize)]` (structs, enums, generics, `rename`, `rename_all`, `transparent`, `default`, `skip`, `skip_serializing`, `skip_deserializing`, `deny_unknown_fields`, `crate`) |
//! | `bytemuck_derive` | `#[derive(Zeroable)]`, `#[derive(Pod)]`, `#[derive(NoUninit)]`, `#[derive(AnyBitPattern)]`, `#[derive(TransparentWrapper)]` |
//! | `thiserror_impl` | `#[derive(Error)]` (`#[error("...")]`, `#[error(transparent)]`, `#[from]`, `#[source]`) |
//! | `derive_more` / `derive_more_impl` | `#[derive(From)]`, `#[derive(Into)]`, `#[derive(Deref)]`, `#[derive(DerefMut)]`, `#[derive(AsRef)]`, `#[derive(AsMut)]`, `#[derive(Constructor)]`, `#[derive(Display)]`, `#[derive(IsVariant)]` |
//! | `strum_macros` | `#[derive(AsRefStr)]`, `#[derive(IntoStaticStr)]`, `#[derive(EnumCount)]`, `#[derive(Display)]` (`#[strum(serialize = "...")]`, `#[strum(serialize_all = "...")]`) |
//! | `paste` | `paste! { ... }` (`[<a b>]` concatenation + `:lower`, `:upper`, `:snake`, `:camel`) |

#![forbid(unsafe_code)]

use core::fmt::Write as _;
use std::borrow::Cow;

use blaze_expand::{
    Delim, Edition, LitKind, ProcCall, ProcKind, Produced, Raw, Reads, Spacing, TokenKind,
    TokenOrigin, TokenStream, Transparency, lex,
};
use blaze_own::Alloc;

/// Versioned digest domain used when caching pure comptime-patch expansions.
pub const COMPTIME_PATCH_VERSION: &[u8] = b"blaze-comptime-patch-v5";

/// Cumulative telemetry counters for the built-in comptime patch library: each call of a
/// patched macro is counted once, by the route [`route`] chose for it.
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub struct ComptimePatchStats {
    /// Calls the patch's predicate accepted, expanded in-process.
    pub hits: u64,
    /// Calls the patch's predicate declined before anything ran ([`Declined`]): only the
    /// real proc macro ran them.
    pub declined: u64,
    /// Calls the predicate accepted whose expansion then did not finish ([`PatchBug`]):
    /// failed, never handed to the real macro.
    pub bugs: u64,
}

/// The one route a call of a patched macro takes, decided by the patch's predicate on the
/// input's shape before any expansion runs (rule 3: a choice made once and counted, never a
/// second route tried after the first failed).
pub enum Route<'a> {
    /// The predicate accepted the input: its expansion.
    Patch(Produced<'a>),
    /// The predicate declined the input: the real proc macro runs it, and only it.
    Real(Declined),
}

/// Why a patch's predicate declined an input: the shape it does not cover (the module docs'
/// table says, per macro, what it does cover).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Declined {
    /// No patch exists for this crate, kind and macro.
    NotPatched,
    /// The input holds `$crate`, invisible groups or `crate::` paths: re-lexed text would drop
    /// their hygiene.
    HygieneSensitive,
    /// The item is not a struct or enum this parser reads (inner attributes, attributes on
    /// generic parameters, a field or variant it does not parse).
    Unparsed,
    /// A variant or field carries `#[cfg]` or `#[cfg_attr]`.
    CfgOnMembers,
    /// An attribute, or an attribute argument, outside the macro's accepted list (or a
    /// required one, such as thiserror's `#[error]` or bytemuck's `#[repr]`, missing).
    Attribute,
    /// Generic parameters the patch does not bound as the real macro does (Deserialize with
    /// lifetimes, thiserror with type parameters).
    Generics,
    /// A field type the real macro treats specially (thiserror: `Path`, `Report`, `eyre`,
    /// `anyhow`, `dyn`).
    FieldType,
    /// An item kind, field count or variant kind the macro's patch does not emit.
    Shape,
    /// A format string the patch does not render (a spec such as `{0:?}`, an unknown field, a
    /// stray brace, an escape it does not read).
    Format,
    /// `paste!` syntax beyond `[< ident | "str" | int (:lower|:upper|:snake|:camel)* >]`.
    PasteSyntax,
}

/// A patch that accepted an input and then did not finish: a bug in the patch, never answered
/// by running the real macro (rule 3). Names the macro and the step.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PatchBug {
    pub krate: String,
    pub macro_name: String,
    pub step: PatchStep,
}

/// Where an accepted patch stopped.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PatchStep {
    /// The emitter met a shape its predicate had accepted and it cannot write.
    Emit,
    /// The text it wrote did not lex.
    Lex,
}

impl core::fmt::Display for PatchBug {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let step = match self.step {
            PatchStep::Emit => "its emitter met a shape its predicate accepted and it cannot write",
            PatchStep::Lex => "the text it wrote does not lex",
        };
        write!(f, "the comptime patch of `{}` macro `{}` accepted the input and then failed: {step} (a bug in comptime_patch.rs)", self.krate, self.macro_name)
    }
}

/// Canonical list of normalized proc-macro crate names shipped in the default comptime patch library.
pub const SUPPORTED_CRATES: &[&str] = &[
    "serde_derive",
    "bytemuck_derive",
    "thiserror_impl",
    "derive_more",
    "derive_more_impl",
    "strum_macros",
    "paste",
];

/// Normalize a crate name or `"name version"` label into a canonical underscore-separated crate name.
pub fn normalize_crate_name(label_or_name: &str) -> String {
    let base = label_or_name.split_whitespace().next().unwrap_or(label_or_name);
    base.replace('-', "_")
}

/// Return `true` if `crate_name` (or `"name version"` label) is in the default comptime patch catalog.
pub fn is_patched_crate(crate_name: &str) -> bool {
    let norm = normalize_crate_name(crate_name);
    SUPPORTED_CRATES.contains(&norm.as_str())
}

/// Return `true` if `(crate_name, kind, macro_name)` has a built-in comptime patch handler.
pub fn has_patch(crate_name: &str, kind: ProcKind, macro_name: &str) -> bool {
    let norm = normalize_crate_name(crate_name);
    match (norm.as_str(), kind, macro_name) {
        ("serde_derive", ProcKind::Derive, "Serialize" | "Deserialize") => true,
        (
            "bytemuck_derive",
            ProcKind::Derive,
            "Zeroable" | "Pod" | "NoUninit" | "AnyBitPattern" | "TransparentWrapper",
        ) => true,
        ("thiserror_impl", ProcKind::Derive, "Error") => true,
        (
            "derive_more" | "derive_more_impl",
            ProcKind::Derive,
            "From"
            | "Into"
            | "Deref"
            | "DerefMut"
            | "AsRef"
            | "AsMut"
            | "Constructor"
            | "Display"
            | "IsVariant",
        ) => true,
        (
            "strum_macros",
            ProcKind::Derive,
            "AsRefStr" | "IntoStaticStr" | "EnumCount" | "Display",
        ) => true,
        ("paste", ProcKind::FnLike, "paste") => true,
        _ => false,
    }
}

/// Returns `true` if `stream` contains macro-rules hygiene markers (`Delim::Invisible`, `$crate`,
/// or `crate::` paths that may carry macro-expansion hygiene), in which case re-lexing a generated
/// string would drop hygiene, so [`plan`] declines the call (the real proc macro's).
fn has_hygiene_sensitive_tokens(stream: &TokenStream<'_>) -> bool {
    let tokens = stream.tokens();
    for i in 0..tokens.len() {
        match tokens[i].kind {
            TokenKind::Open(Delim::Invisible) | TokenKind::Close(Delim::Invisible) => return true,
            TokenKind::Ident { .. } if stream.text_at(i) == "$crate" => return true,
            TokenKind::Ident { .. }
                if stream.text_at(i) == "crate"
                    && i + 2 < tokens.len()
                    && is_punct(stream, i + 1, ':')
                    && is_punct(stream, i + 2, ':') =>
            {
                return true;
            }
            TokenKind::Punct { char: '$', .. }
                if i + 1 < tokens.len()
                    && matches!(tokens[i + 1].kind, TokenKind::Ident { .. })
                    && stream.text_at(i + 1) == "crate" =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

/// The route of a call of `(crate_name, kind, macro_name)`: the patch's predicate ([`plan`]) is
/// asked first and alone, over the input's shape; it accepts with a [`Plan`] (the checked
/// input, rule 74) or declines with a [`Declined`] reason, and nothing has been expanded
/// either way. On a decline the caller runs the real macro. On an accept the patch's emitter
/// runs, and a failure there is a [`PatchBug`]: an error, never a decline after the fact.
pub fn route<'a>(
    crate_name: &str,
    kind: ProcKind,
    macro_name: &str,
    call: &ProcCall<'_>,
    edition: Edition,
    alloc: Alloc<'a>,
) -> Result<Route<'a>, PatchBug> {
    let plan = match plan(crate_name, kind, macro_name, call.input) {
        Ok(plan) => plan,
        Err(declined) => return Ok(Route::Real(declined)),
    };
    let bug = |step| PatchBug { krate: normalize_crate_name(crate_name), macro_name: macro_name.to_owned(), step };
    let code = emit(&plan, call.input).ok_or_else(|| bug(PatchStep::Emit))?;
    let produced = lex_to_produced(&code, edition, alloc).ok_or_else(|| bug(PatchStep::Lex))?;
    Ok(Route::Patch(produced))
}

/// An input a patch's predicate accepted, with what the predicate read of it: all the emitter
/// takes. Built only by [`plan`].
pub struct Plan {
    what: Planned,
}

enum Planned {
    Serde(SerdePlan),
    Bytemuck(ParsedAdt, BytemuckMacro),
    Thiserror(ThiserrorPlan),
    DeriveMore(ParsedAdt, DeriveMoreMacro),
    Strum(StrumPlan),
    Paste(Vec<String>),
}

/// The patch's predicate: whether it covers `input` for `(crate_name, kind, macro_name)`,
/// total over every input (see the module docs' table per macro).
pub fn plan(crate_name: &str, kind: ProcKind, macro_name: &str, input: &TokenStream<'_>) -> Result<Plan, Declined> {
    if !has_patch(crate_name, kind, macro_name) {
        return Err(Declined::NotPatched);
    }
    if has_hygiene_sensitive_tokens(input) {
        return Err(Declined::HygieneSensitive);
    }
    let norm = normalize_crate_name(crate_name);
    let what = match (norm.as_str(), kind, macro_name) {
        ("serde_derive", ProcKind::Derive, "Serialize") => Planned::Serde(plan_serde(input, false)?),
        ("serde_derive", ProcKind::Derive, "Deserialize") => Planned::Serde(plan_serde(input, true)?),
        ("bytemuck_derive", ProcKind::Derive, m) => {
            let (adt, which) = plan_bytemuck(input, m)?;
            Planned::Bytemuck(adt, which)
        }
        ("thiserror_impl", ProcKind::Derive, "Error") => Planned::Thiserror(plan_thiserror(input)?),
        ("derive_more" | "derive_more_impl", ProcKind::Derive, m) => {
            let (adt, which) = plan_derive_more(input, m)?;
            Planned::DeriveMore(adt, which)
        }
        ("strum_macros", ProcKind::Derive, m) => Planned::Strum(plan_strum(input, m)?),
        ("paste", ProcKind::FnLike, "paste") => Planned::Paste(plan_paste(input)?),
        _ => return Err(Declined::NotPatched),
    };
    Ok(Plan { what })
}

/// The emitter: the text of an accepted plan. `None` is a bug (a shape the predicate accepted
/// that the emitter cannot write), which [`route`] names.
fn emit(plan: &Plan, input: &TokenStream<'_>) -> Option<String> {
    match &plan.what {
        Planned::Serde(p) => emit_serde(p),
        Planned::Bytemuck(adt, which) => emit_bytemuck(adt, *which),
        Planned::Thiserror(p) => emit_thiserror(p, input),
        Planned::DeriveMore(adt, which) => emit_derive_more(adt, *which),
        Planned::Strum(p) => Some(emit_strum(p)),
        Planned::Paste(pasted) => emit_paste(input, pasted),
    }
}

fn lex_to_produced<'a>(code: &str, edition: Edition, alloc: Alloc<'a>) -> Option<Produced<'a>> {
    let tokens = lex(code, edition, alloc).ok()?;
    // Populate the owning fields required by blaze_expand::Produced directly.
    let mut origins = blaze_own::Vec::with_capacity_in(tokens.len(), alloc);
    origins.resize(tokens.len(), TokenOrigin::Made(Transparency::Transparent));
    Some(Produced {
        tokens,
        origins,
        reads: Reads::new_in(alloc),
        diagnostics: blaze_own::Vec::new_in(alloc),
        text: blaze_own::Vec::new_in(alloc),
    })
}

// =================================================================================================
// Zero-Dep Linear ADT & Attribute Parser over `blaze_expand::TokenStream`
// =================================================================================================

#[derive(Clone, Debug)]
struct RawAttr {
    /// Leading path segments joined by `::` (e.g. `"serde"`, `"repr"`, `"error"`, `"from"`).
    path: String,
    /// Raw text inside `(...)` if parenthesized, or `= ...` if name-value.
    args: Option<String>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum AdtKind {
    Struct,
    Enum,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum FieldsShape {
    Named,
    Tuple,
    Unit,
}

#[derive(Clone, Debug)]
struct ParsedField {
    attrs: Vec<RawAttr>,
    name: Option<String>,
    ty: String,
    ty_range: (usize, usize),
}

#[derive(Clone, Debug)]
struct ParsedVariant {
    attrs: Vec<RawAttr>,
    name: String,
    shape: FieldsShape,
    fields: Vec<ParsedField>,
}

#[derive(Clone, Debug)]
struct GenericParam {
    /// Full parameter declaration without defaults (e.g. `'a`, `T: Clone`, `const N: usize`).
    decl: String,
    /// Argument form for `Type<...>` (e.g. `'a`, `T`, `N`).
    arg: String,
    kind: GenericParamKind,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum GenericParamKind {
    Lifetime,
    Type,
    Const,
}

#[derive(Clone, Debug)]
struct ParsedAdt {
    attrs: Vec<RawAttr>,
    vis: String,
    kind: AdtKind,
    name: String,
    generics: Vec<GenericParam>,
    where_predicates: Vec<String>,
    /// For structs: a single variant with `name == adt.name`. For enums: all variants.
    variants: Vec<ParsedVariant>,
}

impl ParsedAdt {
    fn has_lifetimes(&self) -> bool {
        self.generics.iter().any(|g| g.kind == GenericParamKind::Lifetime)
    }

    fn impl_generics(&self, extra_lifetime: Option<&str>) -> String {
        if self.generics.is_empty() && extra_lifetime.is_none() {
            return String::new();
        }
        let mut out = String::from("<");
        let mut first = true;
        if let Some(lt) = extra_lifetime {
            out.push_str(lt);
            first = false;
        }
        for g in &self.generics {
            if !first {
                out.push_str(", ");
            }
            out.push_str(&g.decl);
            first = false;
        }
        out.push('>');
        out
    }

    fn ty_generics(&self) -> String {
        if self.generics.is_empty() {
            return String::new();
        }
        let mut out = String::from("<");
        for (i, g) in self.generics.iter().enumerate() {
            if i > 0 {
                out.push_str(", ");
            }
            out.push_str(&g.arg);
        }
        out.push('>');
        out
    }

    fn where_clause_with_bounds(&self, extra_type_bounds: &[&str]) -> String {
        let mut preds: Vec<String> = self.where_predicates.clone();
        for g in &self.generics {
            if g.kind == GenericParamKind::Type {
                for bound in extra_type_bounds {
                    preds.push(format!("{}: {bound}", g.arg));
                }
            }
        }
        if preds.is_empty() {
            String::new()
        } else {
            format!(" where {}", preds.join(", "))
        }
    }

    fn has_cfg_on_members(&self) -> bool {
        for v in &self.variants {
            if v.attrs.iter().any(|a| a.path == "cfg" || a.path == "cfg_attr") {
                return true;
            }
            for f in &v.fields {
                if f.attrs.iter().any(|a| a.path == "cfg" || a.path == "cfg_attr") {
                    return true;
                }
            }
        }
        false
    }
}

/// Render a single `TokenKind::Literal` back to valid Rust source syntax (including quotes).
fn write_literal(out: &mut String, kind: LitKind, text: &str, suffix_len: u32) {
    let split = text.len().saturating_sub(suffix_len as usize);
    let (inside, suffix) = text.split_at(split);
    if let LitKind::StrRaw(h) | LitKind::DocStrRaw(h) = kind
        && !blaze_expand::raw_str_fits(h, inside)
    {
        out.push('"');
        for ch in inside.escape_debug() {
            out.push(ch);
        }
        out.push('"');
        out.push_str(suffix);
        return;
    }
    let (prefix, hashes, quote) = match kind {
        LitKind::Byte => ("b", 0u8, "'"),
        LitKind::Char => ("", 0, "'"),
        LitKind::Integer | LitKind::Float | LitKind::Err => ("", 0, ""),
        LitKind::Str => ("", 0, "\""),
        LitKind::ByteStr => ("b", 0, "\""),
        LitKind::CStr => ("c", 0, "\""),
        LitKind::StrRaw(h) | LitKind::DocStrRaw(h) => ("r", h, "\""),
        LitKind::ByteStrRaw(h) => ("br", h, "\""),
        LitKind::CStrRaw(h) => ("cr", h, "\""),
    };
    out.push_str(prefix);
    for _ in 0..hashes {
        out.push('#');
    }
    out.push_str(quote);
    out.push_str(inside);
    out.push_str(quote);
    for _ in 0..hashes {
        out.push('#');
    }
    out.push_str(suffix);
}

/// Render a token slice `[start..end)` back into valid Rust source text.
fn render_tokens(stream: &TokenStream<'_>, start: usize, end: usize) -> String {
    let tokens = stream.tokens();
    let mut out = String::new();
    let mut i = start;
    let mut prev_joint = false;
    let mut prev_word: Option<&str> = None;
    while i < end && i < tokens.len() {
        let tok = &tokens[i];
        match tok.kind {
            TokenKind::Open(d) => {
                let space_before_open = match d {
                    Delim::Paren => matches!(
                        prev_word,
                        Some("if" | "while" | "match" | "for" | "return" | "in" | "as" | "let")
                    ),
                    _ => true,
                };
                if space_before_open
                    && !out.is_empty()
                    && !prev_joint
                    && !out.ends_with(['(', '[', '{', '<', ':'])
                {
                    out.push(' ');
                }
                out.push(match d {
                    Delim::Paren => '(',
                    Delim::Bracket => '[',
                    Delim::Brace => '{',
                    Delim::Invisible => ' ',
                });
                prev_joint = true;
                prev_word = None;
            }
            TokenKind::Close(d) => {
                out.push(match d {
                    Delim::Paren => ')',
                    Delim::Bracket => ']',
                    Delim::Brace => '}',
                    Delim::Invisible => ' ',
                });
                prev_joint = false;
                prev_word = None;
            }
            TokenKind::Punct { char: c, spacing } => {
                let is_leading_path_sep = c == ':'
                    && spacing == Spacing::Joint
                    && matches!(
                        prev_word,
                        Some(
                            "impl" | "for" | "as" | "where" | "in" | "return" | "match"
                                | "unsafe" | "const" | "let" | "fn" | "pub" | "use" | "type"
                                | "ref" | "mut" | "dyn" | "if" | "else" | "while"
                        )
                    );
                let colon_after_colon = c == ':' && !prev_joint && out.ends_with(':');
                if !out.is_empty()
                    && !prev_joint
                    && (colon_after_colon
                        || ((is_leading_path_sep || !matches!(c, ',' | ';' | ':' | '.' | '>' | '!' | '?'))
                            && !out.ends_with(['(', '[', '{', ':', '\'', '<', '&', '#'])))
                {
                    out.push(' ');
                }
                out.push(c);
                prev_joint = spacing == Spacing::Joint || matches!(c, '\'' | '#');
                prev_word = None;
            }
            TokenKind::Ident { raw, .. } => {
                if !out.is_empty()
                    && !prev_joint
                    && !out.ends_with(['(', '[', '{', '<', '\'', '.', '&', '#'])
                    && !out.ends_with("::")
                {
                    out.push(' ');
                }
                if raw == Raw::Yes {
                    out.push_str("r#");
                }
                let word = stream.text_at(i);
                out.push_str(word);
                prev_joint = false;
                prev_word = Some(word);
            }
            TokenKind::Literal { kind, suffix_len, .. } => {
                if !out.is_empty()
                    && !prev_joint
                    && !out.ends_with(['(', '[', '{', '<', ':', '\'', '.', '&', '#'])
                {
                    out.push(' ');
                }
                write_literal(&mut out, kind, stream.text_at(i), suffix_len);
                prev_joint = false;
                prev_word = None;
            }
        }
        i += 1;
    }
    out.trim().to_owned()
}

fn is_punct(stream: &TokenStream<'_>, at: usize, ch: char) -> bool {
    matches!(stream.tokens().get(at).map(|t| t.kind), Some(TokenKind::Punct { char: c, .. }) if c == ch)
}

fn is_ident(stream: &TokenStream<'_>, at: usize, want: &str) -> bool {
    matches!(stream.tokens().get(at).map(|t| t.kind), Some(TokenKind::Ident { .. }))
        && stream.text_at(at) == want
}

fn is_any_ident(stream: &TokenStream<'_>, at: usize) -> bool {
    matches!(stream.tokens().get(at).map(|t| t.kind), Some(TokenKind::Ident { .. }))
}

fn parse_attrs(stream: &TokenStream<'_>, i: &mut usize, end: usize) -> Option<Vec<RawAttr>> {
    let tokens = stream.tokens();
    let mut attrs = Vec::new();
    while *i < end && is_punct(stream, *i, '#') {
        // Inner attributes `#![...]` are unexpected on derive input: declined.
        if *i + 1 < end && is_punct(stream, *i + 1, '!') {
            return None;
        }
        if *i + 1 >= end
            || !matches!(tokens[*i + 1].kind, TokenKind::Open(Delim::Bracket))
        {
            return None;
        }
        let open_bracket = *i + 1;
        let close_bracket = stream.close_of(open_bracket)?;
        let mut p = open_bracket + 1;
        // Parse path segments (`serde`, `core::prelude::...`, etc.)
        let mut path = String::new();
        while p < close_bracket {
            if is_punct(stream, p, ':') && p + 1 < close_bracket && is_punct(stream, p + 1, ':') {
                path.push_str("::");
                p += 2;
            } else if is_any_ident(stream, p) {
                path.push_str(stream.text_at(p));
                p += 1;
            } else {
                break;
            }
        }
        let mut args = None;
        if p < close_bracket {
            if matches!(tokens[p].kind, TokenKind::Open(Delim::Paren)) {
                let close_p = stream.close_of(p)?;
                args = Some(render_tokens(stream, p + 1, close_p));
            } else if is_punct(stream, p, '=') {
                args = Some(render_tokens(stream, p + 1, close_bracket));
            }
        }
        attrs.push(RawAttr { path, args });
        *i = close_bracket + 1;
    }
    Some(attrs)
}

fn parse_visibility(stream: &TokenStream<'_>, i: &mut usize, end: usize) -> String {
    let start = *i;
    if *i < end && is_ident(stream, *i, "pub") {
        *i += 1;
        if *i < end && matches!(stream.tokens()[*i].kind, TokenKind::Open(Delim::Paren)) {
            if let Some(close) = stream.close_of(*i) {
                *i = close + 1;
            }
        }
        render_tokens(stream, start, *i)
    } else {
        String::new()
    }
}

/// Skip balanced tokens until top-level stop punctuation or `end`.
fn find_top_level(stream: &TokenStream<'_>, start: usize, end: usize, stop: &[char]) -> usize {
    let tokens = stream.tokens();
    let mut i = start;
    let mut angle_depth: usize = 0;
    while i < end {
        match tokens[i].kind {
            TokenKind::Open(_) => {
                if let Some(c) = stream.close_of(i) {
                    i = c + 1;
                    continue;
                }
            }
            TokenKind::Punct { char: '<', .. } => {
                angle_depth += 1;
            }
            TokenKind::Punct { char: '>', .. } => {
                if angle_depth > 0 {
                    angle_depth -= 1;
                } else if stop.contains(&'>') {
                    return i;
                }
            }
            TokenKind::Punct { char: c, .. } if angle_depth == 0 && stop.contains(&c) => {
                return i;
            }
            _ => {}
        }
        i += 1;
    }
    end
}

fn parse_generics(stream: &TokenStream<'_>, i: &mut usize, end: usize) -> Option<Vec<GenericParam>> {
    if *i >= end || !is_punct(stream, *i, '<') {
        return Some(Vec::new());
    }
    let close = find_top_level(stream, *i + 1, end, &['>']);
    if close >= end || !is_punct(stream, close, '>') {
        return None;
    }
    let mut params = Vec::new();
    let mut p = *i + 1;
    while p < close {
        // Attributes on generic params: declined.
        if is_punct(stream, p, '#') {
            return None;
        }
        let comma = find_top_level(stream, p, close, &[',']);
        let seg_end = comma;
        if p < seg_end {
            // Strip default value `= DefaultTy` from `decl`!
            let eq_pos = find_top_level(stream, p, seg_end, &['=']);
            let decl_end = eq_pos.min(seg_end);
            if is_punct(stream, p, '\'') && p + 1 < decl_end && is_any_ident(stream, p + 1) {
                let arg = format!("'{}", stream.text_at(p + 1));
                let decl = render_tokens(stream, p, decl_end);
                params.push(GenericParam { decl, arg, kind: GenericParamKind::Lifetime });
            } else if is_ident(stream, p, "const") && p + 1 < decl_end && is_any_ident(stream, p + 1)
            {
                let arg = stream.text_at(p + 1).to_owned();
                let decl = render_tokens(stream, p, decl_end);
                params.push(GenericParam { decl, arg, kind: GenericParamKind::Const });
            } else if is_any_ident(stream, p) {
                let arg = stream.text_at(p).to_owned();
                let decl = render_tokens(stream, p, decl_end);
                params.push(GenericParam { decl, arg, kind: GenericParamKind::Type });
            } else {
                return None;
            }
        }
        p = if comma < close { comma + 1 } else { close };
    }
    *i = close + 1;
    Some(params)
}

fn parse_where_clause(stream: &TokenStream<'_>, i: &mut usize, end: usize) -> Option<Vec<String>> {
    if *i >= end || !is_ident(stream, *i, "where") {
        return Some(Vec::new());
    }
    *i += 1;
    let tokens = stream.tokens();
    // Find the end of the where clause: `{` or `;` at top level.
    let mut clause_end = *i;
    let mut angle = 0usize;
    while clause_end < end {
        match tokens[clause_end].kind {
            TokenKind::Open(Delim::Brace) if angle == 0 => break,
            TokenKind::Open(_) => {
                if let Some(c) = stream.close_of(clause_end) {
                    clause_end = c + 1;
                    continue;
                }
            }
            TokenKind::Punct { char: ';', .. } if angle == 0 => break,
            TokenKind::Punct { char: '<', .. } => angle += 1,
            TokenKind::Punct { char: '>', .. } => angle = angle.saturating_sub(1),
            _ => {}
        }
        clause_end += 1;
    }

    let mut preds = Vec::new();
    let mut p = *i;
    while p < clause_end {
        let comma = find_top_level(stream, p, clause_end, &[',']);
        let text = render_tokens(stream, p, comma);
        if !text.is_empty() {
            preds.push(text);
        }
        p = if comma < clause_end { comma + 1 } else { clause_end };
    }
    *i = clause_end;
    Some(preds)
}

fn parse_named_fields(stream: &TokenStream<'_>, open_brace: usize) -> Option<Vec<ParsedField>> {
    let close = stream.close_of(open_brace)?;
    let mut fields = Vec::new();
    let mut p = open_brace + 1;
    while p < close {
        let attrs = parse_attrs(stream, &mut p, close)?;
        if p >= close {
            break;
        }
        let _vis = parse_visibility(stream, &mut p, close);
        if p >= close || !is_any_ident(stream, p) {
            return None;
        }
        let name = stream.text_at(p).to_owned();
        p += 1;
        if p >= close || !is_punct(stream, p, ':') {
            return None;
        }
        p += 1;
        let comma = find_top_level(stream, p, close, &[',']);
        // Strip field default `= expr` if present (RFC 3681).
        let eq = find_top_level(stream, p, comma, &['=']);
        let ty_end = eq.min(comma);
        let ty = render_tokens(stream, p, ty_end);
        if ty.is_empty() {
            return None;
        }
        fields.push(ParsedField { attrs, name: Some(name), ty, ty_range: (p, ty_end) });
        p = if comma < close { comma + 1 } else { close };
    }
    Some(fields)
}

fn parse_tuple_fields(stream: &TokenStream<'_>, open_paren: usize) -> Option<Vec<ParsedField>> {
    let close = stream.close_of(open_paren)?;
    let mut fields = Vec::new();
    let mut p = open_paren + 1;
    while p < close {
        let attrs = parse_attrs(stream, &mut p, close)?;
        if p >= close {
            break;
        }
        let _vis = parse_visibility(stream, &mut p, close);
        let comma = find_top_level(stream, p, close, &[',']);
        let ty = render_tokens(stream, p, comma);
        if ty.is_empty() {
            return None;
        }
        fields.push(ParsedField { attrs, name: None, ty, ty_range: (p, comma) });
        p = if comma < close { comma + 1 } else { close };
    }
    Some(fields)
}

fn parse_adt(stream: &TokenStream<'_>) -> Option<ParsedAdt> {
    let tokens = stream.tokens();
    let end = tokens.len();
    let mut i = 0;

    let attrs = parse_attrs(stream, &mut i, end)?;
    let vis = parse_visibility(stream, &mut i, end);
    if i >= end {
        return None;
    }

    let kind = if is_ident(stream, i, "struct") {
        i += 1;
        AdtKind::Struct
    } else if is_ident(stream, i, "enum") {
        i += 1;
        AdtKind::Enum
    } else {
        return None;
    };

    if i >= end || !is_any_ident(stream, i) {
        return None;
    }
    let name = stream.text_at(i).to_owned();
    i += 1;

    let generics = parse_generics(stream, &mut i, end)?;

    match kind {
        AdtKind::Struct => {
            // Tuple struct: `struct Foo<T>(...) where ...;`
            if i < end && matches!(tokens[i].kind, TokenKind::Open(Delim::Paren)) {
                let open_p = i;
                let close_p = stream.close_of(open_p)?;
                let fields = parse_tuple_fields(stream, open_p)?;
                i = close_p + 1;
                let where_predicates = parse_where_clause(stream, &mut i, end)?;
                let variant = ParsedVariant {
                    attrs: Vec::new(),
                    name: name.clone(),
                    shape: FieldsShape::Tuple,
                    fields,
                };
                return Some(ParsedAdt {
                    attrs,
                    vis,
                    kind,
                    name,
                    generics,
                    where_predicates,
                    variants: vec![variant],
                });
            }
            let where_predicates = parse_where_clause(stream, &mut i, end)?;
            if i < end && matches!(tokens[i].kind, TokenKind::Open(Delim::Brace)) {
                let fields = parse_named_fields(stream, i)?;
                let variant = ParsedVariant {
                    attrs: Vec::new(),
                    name: name.clone(),
                    shape: FieldsShape::Named,
                    fields,
                };
                Some(ParsedAdt {
                    attrs,
                    vis,
                    kind,
                    name,
                    generics,
                    where_predicates,
                    variants: vec![variant],
                })
            } else if i < end && is_punct(stream, i, ';') {
                let variant = ParsedVariant {
                    attrs: Vec::new(),
                    name: name.clone(),
                    shape: FieldsShape::Unit,
                    fields: Vec::new(),
                };
                Some(ParsedAdt {
                    attrs,
                    vis,
                    kind,
                    name,
                    generics,
                    where_predicates,
                    variants: vec![variant],
                })
            } else {
                None
            }
        }
        AdtKind::Enum => {
            let where_predicates = parse_where_clause(stream, &mut i, end)?;
            if i >= end || !matches!(tokens[i].kind, TokenKind::Open(Delim::Brace)) {
                return None;
            }
            let close = stream.close_of(i)?;
            let mut p = i + 1;
            let mut variants = Vec::new();
            while p < close {
                let v_attrs = parse_attrs(stream, &mut p, close)?;
                if p >= close {
                    break;
                }
                if !is_any_ident(stream, p) {
                    return None;
                }
                let v_name = stream.text_at(p).to_owned();
                p += 1;
                let (shape, fields) = if p < close
                    && matches!(tokens[p].kind, TokenKind::Open(Delim::Brace))
                {
                    let c = stream.close_of(p)?;
                    let fs = parse_named_fields(stream, p)?;
                    p = c + 1;
                    (FieldsShape::Named, fs)
                } else if p < close && matches!(tokens[p].kind, TokenKind::Open(Delim::Paren)) {
                    let c = stream.close_of(p)?;
                    let fs = parse_tuple_fields(stream, p)?;
                    p = c + 1;
                    (FieldsShape::Tuple, fs)
                } else {
                    (FieldsShape::Unit, Vec::new())
                };
                // Skip optional explicit discriminant `= expr` up to `,` or `close`.
                let comma = find_top_level(stream, p, close, &[',']);
                p = if comma < close { comma + 1 } else { close };
                variants.push(ParsedVariant { attrs: v_attrs, name: v_name, shape, fields });
            }
            Some(ParsedAdt {
                attrs,
                vis,
                kind,
                name,
                generics,
                where_predicates,
                variants,
            })
        }
    }
}

// =================================================================================================
// Case Conversion & Attribute Parsing Helpers
// =================================================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum RenameRule {
    None,
    Lower,
    Upper,
    Pascal,
    Camel,
    Snake,
    ScreamingSnake,
    Kebab,
    ScreamingKebab,
}

impl RenameRule {
    fn parse(s: &str) -> Option<Self> {
        match s {
            "lowercase" => Some(Self::Lower),
            "UPPERCASE" => Some(Self::Upper),
            "PascalCase" => Some(Self::Pascal),
            "camelCase" => Some(Self::Camel),
            "snake_case" => Some(Self::Snake),
            "SCREAMING_SNAKE_CASE" => Some(Self::ScreamingSnake),
            "kebab-case" => Some(Self::Kebab),
            "SCREAMING-KEBAB-CASE" => Some(Self::ScreamingKebab),
            _ => None,
        }
    }

    fn apply(self, ident: &str) -> String {
        let ident = ident.strip_prefix("r#").unwrap_or(ident);
        match self {
            Self::None => ident.to_owned(),
            Self::Lower => ident.to_ascii_lowercase(),
            Self::Upper => ident.to_ascii_uppercase(),
            Self::Pascal => to_pascal_case(ident),
            Self::Camel => {
                let p = to_pascal_case(ident);
                let mut chars = p.chars();
                match chars.next() {
                    Some(c) => {
                        let mut out = String::new();
                        out.push(c.to_ascii_lowercase());
                        out.push_str(chars.as_str());
                        out
                    }
                    None => String::new(),
                }
            }
            Self::Snake => to_snake_case(ident),
            Self::ScreamingSnake => to_snake_case(ident).to_ascii_uppercase(),
            Self::Kebab => to_snake_case(ident).replace('_', "-"),
            Self::ScreamingKebab => to_snake_case(ident).replace('_', "-").to_ascii_uppercase(),
        }
    }
}

fn to_snake_case(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 4);
    let chars: Vec<char> = s.chars().collect();
    for (i, &c) in chars.iter().enumerate() {
        if c == '-' {
            out.push('_');
            continue;
        }
        if c.is_ascii_uppercase() {
            if i > 0 {
                let prev = chars[i - 1];
                let next_lower = chars.get(i + 1).is_some_and(|n| n.is_ascii_lowercase());
                if prev != '_' && prev != '-' && (prev.is_ascii_lowercase() || prev.is_ascii_digit() || next_lower) {
                    out.push('_');
                }
            }
            out.push(c.to_ascii_lowercase());
        } else {
            out.push(c);
        }
    }
    out
}

fn to_pascal_case(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut cap = true;
    for c in s.chars() {
        if c == '_' || c == '-' {
            cap = true;
        } else if cap {
            out.push(c.to_ascii_uppercase());
            cap = false;
        } else {
            out.push(c);
        }
    }
    out
}

/// Split comma-separated attribute meta items at top-level (respecting quotes and parens).
#[inline(never)]
fn push_non_empty<'a>(items: &mut Vec<&'a str>, raw: &'a str) {
    let item = raw.trim();
    if !item.is_empty() {
        items.push(item);
    }
}

fn split_meta_items(s: &str) -> Vec<&str> {
    let mut items = Vec::new();
    let bytes = s.as_bytes();
    let mut start = 0usize;
    let mut depth = 0usize;
    let mut in_str = false;
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if in_str {
            if b == b'\\' && i + 1 < bytes.len() {
                i += 2;
            } else {
                if b == b'"' {
                    in_str = false;
                }
                i += 1;
            }
        } else {
            match b {
                b'"' => in_str = true,
                b'(' | b'[' | b'{' => depth += 1,
                b')' | b']' | b'}' => depth = depth.saturating_sub(1),
                b',' if depth == 0 => {
                    push_non_empty(&mut items, &s[start..i]);
                    start = i + 1;
                }
                _ => {}
            }
            i += 1;
        }
    }
    push_non_empty(&mut items, &s[start..]);
    items
}

fn unquote_str(s: &str) -> Option<String> {
    let s = s.trim();
    if s.len() < 2 || !s.starts_with('"') || !s.ends_with('"') {
        return None;
    }
    let inner = &s[1..s.len() - 1];
    let mut out = String::with_capacity(inner.len());
    let mut chars = inner.chars();
    while let Some(c) = chars.next() {
        if c == '\\' {
            match chars.next()? {
                'n' => out.push('\n'),
                'r' => out.push('\r'),
                't' => out.push('\t'),
                '\\' => out.push('\\'),
                '"' => out.push('"'),
                '\'' => out.push('\''),
                '0' => out.push('\0'),
                _ => return None, // an escape this reader does not read: declined
            }
        } else {
            out.push(c);
        }
    }
    Some(out)
}

fn quote_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for c in s.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn quote_bytes(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 3);
    out.push_str("b\"");
    for &b in s.as_bytes() {
        match b {
            b'\\' => out.push_str("\\\\"),
            b'"' => out.push_str("\\\""),
            b'\n' => out.push_str("\\n"),
            b'\r' => out.push_str("\\r"),
            b'\t' => out.push_str("\\t"),
            0x20..=0x7e => out.push(char::from(b)),
            _ => {
                let _ = write!(out, "\\x{b:02x}");
            }
        }
    }
    out.push('"');
    out
}

// =================================================================================================
// 1. `serde_derive` Comptime Patch (`Serialize` & `Deserialize`)
// =================================================================================================

#[derive(Default)]
struct SerdeContainerAttrs {
    rename: Option<String>,
    rename_all: RenameRule,
    transparent: bool,
    default: bool,
    deny_unknown_fields: bool,
    crate_path: Option<String>,
}

impl Default for RenameRule {
    fn default() -> Self {
        Self::None
    }
}

#[derive(Default)]
struct SerdeFieldAttrs {
    rename: Option<String>,
    default: bool,
    skip_serializing: bool,
    skip_deserializing: bool,
}

fn parse_serde_container_attrs(attrs: &[RawAttr]) -> Option<SerdeContainerAttrs> {
    let mut out = SerdeContainerAttrs::default();
    for attr in attrs {
        if attr.path != "serde" {
            continue;
        }
        let args = attr.args.as_deref()?;
        for item in split_meta_items(args) {
            if item == "transparent" {
                out.transparent = true;
            } else if item == "default" {
                out.default = true;
            } else if item == "deny_unknown_fields" {
                out.deny_unknown_fields = true;
            } else if let Some((k, v)) = item.split_once('=') {
                let k = k.trim();
                let v = v.trim();
                match k {
                    "rename" => out.rename = Some(unquote_str(v)?),
                    "rename_all" => out.rename_all = RenameRule::parse(&unquote_str(v)?)?,
                    "crate" => out.crate_path = Some(unquote_str(v)?),
                    _ => return None, // another serde container attribute: declined
                }
            } else {
                return None;
            }
        }
    }
    Some(out)
}

fn parse_serde_field_attrs(attrs: &[RawAttr]) -> Option<SerdeFieldAttrs> {
    let mut out = SerdeFieldAttrs::default();
    for attr in attrs {
        if attr.path != "serde" {
            continue;
        }
        let args = attr.args.as_deref()?;
        for item in split_meta_items(args) {
            if item == "default" {
                out.default = true;
            } else if item == "skip" {
                out.skip_serializing = true;
                out.skip_deserializing = true;
            } else if item == "skip_serializing" {
                out.skip_serializing = true;
            } else if item == "skip_deserializing" {
                out.skip_deserializing = true;
            } else if let Some((k, v)) = item.split_once('=') {
                let k = k.trim();
                let v = v.trim();
                match k {
                    "rename" => out.rename = Some(unquote_str(v)?),
                    _ => return None, // `with`, `serialize_with`, `default = "..."`, `flatten`, etc.: declined
                }
            } else {
                return None;
            }
        }
    }
    Some(out)
}

/// What serde's predicate read of an accepted input.
struct SerdePlan {
    adt: ParsedAdt,
    cattrs: SerdeContainerAttrs,
    variant_attrs: Vec<SerdeFieldAttrs>,
    field_attrs: Vec<Vec<SerdeFieldAttrs>>,
    is_deserialize: bool,
}

/// serde's predicate (module docs' table): every check the emitters rely on is made here.
fn plan_serde(stream: &TokenStream<'_>, is_deserialize: bool) -> Result<SerdePlan, Declined> {
    let adt = parse_adt(stream).ok_or(Declined::Unparsed)?;
    if adt.has_cfg_on_members() {
        return Err(Declined::CfgOnMembers);
    }
    let cattrs = parse_serde_container_attrs(&adt.attrs).ok_or(Declined::Attribute)?;
    // Real serde_derive handles borrowed `'de: 'a` lifetimes on Deserialize.
    if is_deserialize && adt.has_lifetimes() {
        return Err(Declined::Generics);
    }
    let mut variant_attrs = Vec::with_capacity(adt.variants.len());
    let mut field_attrs = Vec::with_capacity(adt.variants.len());
    for v in &adt.variants {
        if adt.kind == AdtKind::Enum {
            let va = parse_serde_field_attrs(&v.attrs).ok_or(Declined::Attribute)?;
            if va.default {
                return Err(Declined::Attribute);
            }
            variant_attrs.push(va);
        } else {
            variant_attrs.push(SerdeFieldAttrs::default());
        }
        let mut v_fattrs = Vec::with_capacity(v.fields.len());
        for f in &v.fields {
            v_fattrs.push(parse_serde_field_attrs(&f.attrs).ok_or(Declined::Attribute)?);
        }
        field_attrs.push(v_fattrs);
    }

    // `#[serde(transparent)]` only on single-field struct without skipping that field.
    if cattrs.transparent {
        if adt.kind != AdtKind::Struct || adt.variants[0].fields.len() != 1 {
            return Err(Declined::Shape);
        }
        if field_attrs[0][0].skip_serializing || field_attrs[0][0].skip_deserializing {
            return Err(Declined::Attribute);
        }
    }

    // Deserialize of an enum: externally tagged, no container `default`, at least one variant,
    // and every variant deserialized is a unit or a one-field newtype not skipped.
    if is_deserialize && adt.kind == AdtKind::Enum {
        if cattrs.default {
            return Err(Declined::Attribute);
        }
        if adt.variants.is_empty() {
            return Err(Declined::Shape);
        }
        for (vi, v) in adt.variants.iter().enumerate() {
            if variant_attrs[vi].skip_deserializing {
                continue;
            }
            match v.shape {
                FieldsShape::Unit => {}
                FieldsShape::Tuple if v.fields.len() == 1 && !field_attrs[vi][0].skip_deserializing => {}
                _ => return Err(Declined::Shape),
            }
        }
    }
    Ok(SerdePlan { adt, cattrs, variant_attrs, field_attrs, is_deserialize })
}

/// serde's emitter over an accepted plan; `None` only for a bug.
fn emit_serde(plan: &SerdePlan) -> Option<String> {
    let SerdePlan { adt, cattrs, variant_attrs, field_attrs, is_deserialize } = plan;
    let serde_path = cattrs.crate_path.as_deref().unwrap_or("_serde");
    let extern_crate = if cattrs.crate_path.is_none() {
        "#[allow(unused_extern_crates, clippy::useless_attribute)] extern crate serde as _serde;\n"
    } else {
        ""
    };

    let body = if !*is_deserialize {
        gen_serde_serialize(adt, cattrs, variant_attrs, field_attrs, serde_path)?
    } else {
        gen_serde_deserialize(adt, cattrs, variant_attrs, field_attrs, serde_path)?
    };

    Some(format!(
        "#[doc(hidden)] #[allow(non_upper_case_globals, unused_attributes, unused_qualifications)] const _: () = {{\n{extern_crate}{body}\n}};"
    ))
}

fn gen_serde_serialize(
    adt: &ParsedAdt,
    cattrs: &SerdeContainerAttrs,
    vattrs: &[SerdeFieldAttrs],
    fattrs: &[Vec<SerdeFieldAttrs>],
    sp: &str,
) -> Option<String> {
    let name = &adt.name;
    let container_wire = cattrs.rename.as_deref().unwrap_or(name);
    let impl_g = adt.impl_generics(None);
    let ty_g = adt.ty_generics();
    let ser_bound = format!("{sp}::Serialize");
    let where_c = adt.where_clause_with_bounds(&[&ser_bound]);

    let mut out = String::new();
    let _ = writeln!(
        out,
        "#[automatically_derived] impl{impl_g} {sp}::Serialize for {name}{ty_g}{where_c} {{"
    );
    let _ = writeln!(
        out,
        "    fn serialize<__S>(&self, __serializer: __S) -> ::core::result::Result<__S::Ok, __S::Error> where __S: {sp}::Serializer {{"
    );

    match adt.kind {
        AdtKind::Struct => {
            let v = &adt.variants[0];
            let fs = &fattrs[0];
            if cattrs.transparent {
                let access = match v.shape {
                    FieldsShape::Named => format!("&self.{}", v.fields[0].name.as_deref()?),
                    FieldsShape::Tuple => "&self.0".to_owned(),
                    FieldsShape::Unit => return None,
                };
                let _ = writeln!(out, "        {sp}::Serialize::serialize({access}, __serializer)");
            } else {
                match v.shape {
                    FieldsShape::Unit => {
                        let _ = writeln!(
                            out,
                            "        {sp}::Serializer::serialize_unit_struct(__serializer, {})",
                            quote_str(container_wire)
                        );
                    }
                    FieldsShape::Tuple => {
                        let active: Vec<usize> = (0..v.fields.len())
                            .filter(|&i| !fs[i].skip_serializing)
                            .collect();
                        if active.len() == 1 && v.fields.len() == 1 {
                            let _ = writeln!(
                                out,
                                "        {sp}::Serializer::serialize_newtype_struct(__serializer, {}, &self.0)",
                                quote_str(container_wire)
                            );
                        } else {
                            let _ = writeln!(
                                out,
                                "        let mut __state = {sp}::Serializer::serialize_tuple_struct(__serializer, {}, {})?;",
                                quote_str(container_wire),
                                active.len()
                            );
                            for idx in active {
                                let _ = writeln!(
                                    out,
                                    "        {sp}::ser::SerializeTupleStruct::serialize_field(&mut __state, &self.{idx})?;"
                                );
                            }
                            let _ = writeln!(
                                out,
                                "        {sp}::ser::SerializeTupleStruct::end(__state)"
                            );
                        }
                    }
                    FieldsShape::Named => {
                        let active_count = v.fields.iter().zip(fs.iter()).filter(|(_, f)| !f.skip_serializing).count();
                        let _ = writeln!(
                            out,
                            "        let mut __state = {sp}::Serializer::serialize_struct(__serializer, {}, {})?;",
                            quote_str(container_wire),
                            active_count
                        );
                        for (field, fa) in v.fields.iter().zip(fs.iter()).filter(|(_, f)| !f.skip_serializing) {
                            let raw = field.name.as_deref().unwrap_or("");
                            let wire = match fa.rename.as_deref() {
                                Some(r) => Cow::Borrowed(r),
                                None => Cow::Owned(cattrs.rename_all.apply(raw)),
                            };
                            let fname = field.name.as_deref()?;
                            let _ = writeln!(
                                out,
                                "        {sp}::ser::SerializeStruct::serialize_field(&mut __state, {}, &self.{fname})?;",
                                quote_str(&wire)
                            );
                        }
                        let _ = writeln!(out, "        {sp}::ser::SerializeStruct::end(__state)");
                    }
                }
            }
        }
        AdtKind::Enum => {
            if adt.variants.is_empty() {
                let _ = writeln!(out, "        match *self {{}}");
            } else {
                let _ = writeln!(out, "        match *self {{");
                for (vi, v) in adt.variants.iter().enumerate() {
                    let vname = &v.name;
                    let vwire = match vattrs[vi].rename.as_deref() {
                        Some(r) => Cow::Borrowed(r),
                        None => Cow::Owned(cattrs.rename_all.apply(vname)),
                    };
                    let fs = &fattrs[vi];
                    if vattrs[vi].skip_serializing {
                        let pat = match v.shape {
                            FieldsShape::Unit => format!("{name}::{vname}"),
                            FieldsShape::Tuple => format!("{name}::{vname}(..)"),
                            FieldsShape::Named => format!("{name}::{vname} {{ .. }}"),
                        };
                        let _ = writeln!(
                            out,
                            "            {pat} => ::core::result::Result::Err({sp}::ser::Error::custom(\"variant is skipped\")),"
                        );
                        continue;
                    }
                    match v.shape {
                        FieldsShape::Unit => {
                            let _ = writeln!(
                                out,
                                "            {name}::{vname} => {sp}::Serializer::serialize_unit_variant(__serializer, {}, {vi}u32, {}),",
                                quote_str(container_wire),
                                quote_str(&vwire)
                            );
                        }
                        FieldsShape::Tuple => {
                            let bindings: Vec<String> =
                                (0..v.fields.len()).map(|i| format!("ref __f{i}")).collect();
                            let active: Vec<usize> = (0..v.fields.len())
                                .filter(|&i| !fs[i].skip_serializing)
                                .collect();
                            if active.len() == 1 && v.fields.len() == 1 {
                                let _ = writeln!(
                                    out,
                                    "            {name}::{vname}(ref __f0) => {sp}::Serializer::serialize_newtype_variant(__serializer, {}, {vi}u32, {}, __f0),",
                                    quote_str(container_wire),
                                    quote_str(&vwire)
                                );
                            } else {
                                let _ = writeln!(
                                    out,
                                    "            {name}::{vname}({}) => {{",
                                    bindings.join(", ")
                                );
                                let _ = writeln!(
                                    out,
                                    "                let mut __state = {sp}::Serializer::serialize_tuple_variant(__serializer, {}, {vi}u32, {}, {})?;",
                                    quote_str(container_wire),
                                    quote_str(&vwire),
                                    active.len()
                                );
                                for idx in active {
                                    let _ = writeln!(
                                        out,
                                        "                {sp}::ser::SerializeTupleVariant::serialize_field(&mut __state, __f{idx})?;"
                                    );
                                }
                                let _ = writeln!(
                                    out,
                                    "                {sp}::ser::SerializeTupleVariant::end(__state)"
                                );
                                let _ = writeln!(out, "            }}");
                            }
                        }
                        FieldsShape::Named => {
                            let bindings: Vec<String> = v
                                .fields
                                .iter()
                                .enumerate()
                                .map(|(i, f)| {
                                    let fnm = f.name.as_deref().unwrap_or("");
                                    format!("{fnm}: ref __f{i}")
                                })
                                .collect();
                            let active: Vec<(usize, &str)> = (0..v.fields.len())
                                .filter(|&i| !fs[i].skip_serializing)
                                .map(|i| {
                                    let raw = v.fields[i].name.as_deref().unwrap_or("");
                                    let wire = fs[i].rename.as_deref().unwrap_or(raw);
                                    (i, wire)
                                })
                                .collect();
                            let _ = writeln!(
                                out,
                                "            {name}::{vname} {{ {} }} => {{",
                                bindings.join(", ")
                            );
                            let _ = writeln!(
                                out,
                                "                let mut __state = {sp}::Serializer::serialize_struct_variant(__serializer, {}, {vi}u32, {}, {})?;",
                                quote_str(container_wire),
                                quote_str(&vwire),
                                active.len()
                            );
                            for (idx, wire) in active {
                                let _ = writeln!(
                                    out,
                                    "                {sp}::ser::SerializeStructVariant::serialize_field(&mut __state, {}, __f{idx})?;",
                                    quote_str(&wire)
                                );
                            }
                            let _ = writeln!(
                                out,
                                "                {sp}::ser::SerializeStructVariant::end(__state)"
                            );
                            let _ = writeln!(out, "            }}");
                        }
                    }
                }
                let _ = writeln!(out, "        }}");
            }
        }
    }

    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "}}");
    Some(out)
}

fn gen_serde_deserialize(
    adt: &ParsedAdt,
    cattrs: &SerdeContainerAttrs,
    vattrs: &[SerdeFieldAttrs],
    fattrs: &[Vec<SerdeFieldAttrs>],
    sp: &str,
) -> Option<String> {
    let name = &adt.name;
    let container_wire = cattrs.rename.as_deref().unwrap_or(name);
    let impl_g = adt.impl_generics(Some("'de"));
    let ty_g = adt.ty_generics();
    let de_bound = format!("{sp}::Deserialize<'de>");
    let where_c = if cattrs.default {
        adt.where_clause_with_bounds(&[&de_bound, "::core::default::Default"])
    } else {
        adt.where_clause_with_bounds(&[&de_bound])
    };
    let marker_ty = if adt.generics.is_empty() {
        String::new()
    } else {
        format!("::core::marker::PhantomData<{name}{ty_g}>")
    };

    let mut out = String::new();
    if adt.kind == AdtKind::Struct
        && !cattrs.transparent
        && !cattrs.default
        && adt.variants[0].shape == FieldsShape::Named
        && fattrs[0].iter().any(|f| !f.skip_deserializing && !f.default)
    {
        emit_serde_missing_field_helper(&mut out, sp);
    }
    let _ = writeln!(
        out,
        "#[automatically_derived] impl{impl_g} {sp}::Deserialize<'de> for {name}{ty_g}{where_c} {{"
    );
    let _ = writeln!(
        out,
        "    fn deserialize<__D>(__deserializer: __D) -> ::core::result::Result<Self, __D::Error> where __D: {sp}::Deserializer<'de> {{"
    );

    match adt.kind {
        AdtKind::Struct => {
            let v = &adt.variants[0];
            let fs = &fattrs[0];
            if cattrs.transparent {
                let f = &v.fields[0];
                let _ = writeln!(
                    out,
                    "        let __v = <{} as {sp}::Deserialize<'de>>::deserialize(__deserializer)?;",
                    f.ty
                );
                match v.shape {
                    FieldsShape::Named => {
                        let fname = f.name.as_deref()?;
                        let _ = writeln!(out, "        ::core::result::Result::Ok({name} {{ {fname}: __v }})");
                    }
                    FieldsShape::Tuple => {
                        let _ = writeln!(out, "        ::core::result::Result::Ok({name}(__v))");
                    }
                    FieldsShape::Unit => return None,
                }
            } else {
                match v.shape {
                    FieldsShape::Unit => {
                        let _ = writeln!(out, "        struct __Visitor;");
                        let _ = writeln!(
                            out,
                            "        impl<'de> {sp}::de::Visitor<'de> for __Visitor {{"
                        );
                        let _ = writeln!(out, "            type Value = {name};");
                        let _ = writeln!(
                            out,
                            "            fn expecting(&self, f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {{ ::core::fmt::Formatter::write_str(f, {}) }}",
                            quote_str(&format!("unit struct {name}"))
                        );
                        let _ = writeln!(
                            out,
                            "            fn visit_unit<__E>(self) -> ::core::result::Result<Self::Value, __E> where __E: {sp}::de::Error {{ ::core::result::Result::Ok({name}) }}"
                        );
                        let _ = writeln!(out, "        }}");
                        let _ = writeln!(
                            out,
                            "        {sp}::Deserializer::deserialize_unit_struct(__deserializer, {}, __Visitor)",
                            quote_str(container_wire)
                        );
                    }
                    FieldsShape::Tuple => {
                        let active: Vec<usize> = (0..v.fields.len())
                            .filter(|&i| !fs[i].skip_deserializing)
                            .collect();
                        if active.len() == 1 && v.fields.len() == 1 && !fs[0].default && !cattrs.default {
                            if marker_ty.is_empty() {
                                let _ = writeln!(out, "        struct __Visitor;");
                            } else {
                                let _ = writeln!(out, "        struct __Visitor{ty_g}({marker_ty});");
                            }
                            let _ = writeln!(
                                out,
                                "        impl{impl_g} {sp}::de::Visitor<'de> for __Visitor{ty_g}{where_c} {{"
                            );
                            let _ = writeln!(out, "            type Value = {name}{ty_g};");
                            let _ = writeln!(
                                out,
                                "            fn expecting(&self, f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {{ ::core::fmt::Formatter::write_str(f, {}) }}",
                                quote_str(&format!("tuple struct {name}"))
                            );
                            let _ = writeln!(
                                out,
                                "            fn visit_newtype_struct<__E>(self, __e: __E) -> ::core::result::Result<Self::Value, __E::Error> where __E: {sp}::Deserializer<'de> {{ ::core::result::Result::Ok({name}(<{} as {sp}::Deserialize<'de>>::deserialize(__e)?)) }}",
                                v.fields[0].ty
                            );
                            let _ = writeln!(
                                out,
                                "            fn visit_seq<__A>(self, mut __seq: __A) -> ::core::result::Result<Self::Value, __A::Error> where __A: {sp}::de::SeqAccess<'de> {{ let __f0 = match {sp}::de::SeqAccess::next_element::<{}>(&mut __seq)? {{ ::core::option::Option::Some(v) => v, ::core::option::Option::None => return ::core::result::Result::Err({sp}::de::Error::invalid_length(0usize, &\"tuple struct {name} with 1 element\")), }}; ::core::result::Result::Ok({name}(__f0)) }}",
                                v.fields[0].ty
                            );
                            let _ = writeln!(out, "        }}");
                            let vinit = if marker_ty.is_empty() {
                                "__Visitor".to_owned()
                            } else {
                                "__Visitor(::core::marker::PhantomData)".to_owned()
                            };
                            let _ = writeln!(
                                out,
                                "        {sp}::Deserializer::deserialize_newtype_struct(__deserializer, {}, {vinit})",
                                quote_str(container_wire)
                            );
                        } else {
                            if marker_ty.is_empty() {
                                let _ = writeln!(out, "        struct __Visitor;");
                            } else {
                                let _ = writeln!(out, "        struct __Visitor{ty_g}({marker_ty});");
                            }
                            let _ = writeln!(
                                out,
                                "        impl{impl_g} {sp}::de::Visitor<'de> for __Visitor{ty_g}{where_c} {{"
                            );
                            let _ = writeln!(out, "            type Value = {name}{ty_g};");
                            let _ = writeln!(
                                out,
                                "            fn expecting(&self, f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {{ ::core::fmt::Formatter::write_str(f, {}) }}",
                                quote_str(&format!("tuple struct {name}"))
                            );
                            let _ = writeln!(
                                out,
                                "            fn visit_seq<__A>(self, mut __seq: __A) -> ::core::result::Result<Self::Value, __A::Error> where __A: {sp}::de::SeqAccess<'de> {{"
                            );
                            let mut elem_idx = 0usize;
                            for (i, f) in v.fields.iter().enumerate() {
                                if fs[i].skip_deserializing {
                                    let _ = writeln!(
                                        out,
                                        "                let __f{i}: {} = ::core::default::Default::default();",
                                        f.ty
                                    );
                                } else if fs[i].default || cattrs.default {
                                    let _ = writeln!(
                                        out,
                                        "                let __f{i}: {} = match {sp}::de::SeqAccess::next_element(&mut __seq)? {{ ::core::option::Option::Some(v) => v, ::core::option::Option::None => ::core::default::Default::default() }};",
                                        f.ty
                                    );
                                    elem_idx += 1;
                                } else {
                                    let _ = writeln!(
                                        out,
                                        "                let __f{i}: {} = match {sp}::de::SeqAccess::next_element(&mut __seq)? {{ ::core::option::Option::Some(v) => v, ::core::option::Option::None => return ::core::result::Result::Err({sp}::de::Error::invalid_length({elem_idx}usize, &\"tuple struct {name}\")) }};",
                                        f.ty
                                    );
                                    elem_idx += 1;
                                }
                            }
                            let args: Vec<String> =
                                (0..v.fields.len()).map(|i| format!("__f{i}")).collect();
                            let _ = writeln!(
                                out,
                                "                ::core::result::Result::Ok({name}({}))",
                                args.join(", ")
                            );
                            let _ = writeln!(out, "            }}");
                            let _ = writeln!(out, "        }}");
                            let vinit = if marker_ty.is_empty() {
                                "__Visitor".to_owned()
                            } else {
                                "__Visitor(::core::marker::PhantomData)".to_owned()
                            };
                            let _ = writeln!(
                                out,
                                "        {sp}::Deserializer::deserialize_tuple_struct(__deserializer, {}, {}, {vinit})",
                                quote_str(container_wire),
                                active.len()
                            );
                        }
                    }
                    FieldsShape::Named => {
                        gen_serde_struct_visitor(
                            &mut out,
                            adt,
                            cattrs,
                            v,
                            fs,
                            container_wire,
                            &impl_g,
                            &ty_g,
                            &where_c,
                            &marker_ty,
                            sp,
                        )?;
                    }
                }
            }
        }
        AdtKind::Enum => {
            // `plan_serde` declined an enum with no variants.
            gen_serde_enum_deserialize(
                &mut out,
                adt,
                cattrs,
                vattrs,
                container_wire,
                &impl_g,
                &ty_g,
                &where_c,
                &marker_ty,
                sp,
            )?;
        }
    }

    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "}}");
    Some(out)
}

#[allow(clippy::too_many_arguments)]
fn gen_serde_struct_visitor(
    out: &mut String,
    adt: &ParsedAdt,
    cattrs: &SerdeContainerAttrs,
    v: &ParsedVariant,
    fs: &[SerdeFieldAttrs],
    container_wire: &str,
    impl_g: &str,
    ty_g: &str,
    where_c: &str,
    marker_ty: &str,
    sp: &str,
) -> Option<()> {
    let name = &adt.name;
    let active: Vec<(usize, &str, Cow<'_, str>)> = (0..v.fields.len())
        .filter(|&i| !fs[i].skip_deserializing)
        .map(|i| {
            let raw = v.fields[i].name.as_deref().unwrap_or("");
            let wire = match fs[i].rename.as_deref() {
                Some(r) => Cow::Borrowed(r),
                None => Cow::Owned(cattrs.rename_all.apply(raw)),
            };
            (i, raw, wire)
        })
        .collect();

    // Field enum
    let _ = writeln!(out, "        #[allow(non_camel_case_types)] enum __Field {{");
    for (idx, _, _) in &active {
        let _ = writeln!(out, "            __f{idx},");
    }
    if !cattrs.deny_unknown_fields {
        let _ = writeln!(out, "            __ignore,");
    }
    let _ = writeln!(out, "        }}");

    let field_names_list: Vec<String> = active.iter().map(|(_, _, w)| quote_str(w)).collect();
    let _ = writeln!(
        out,
        "        const __FIELDS: &'static [&'static str] = &[{}];",
        field_names_list.join(", ")
    );

    // __Field Deserialize
    let _ = writeln!(
        out,
        "        impl<'de> {sp}::Deserialize<'de> for __Field {{ fn deserialize<__D>(__d: __D) -> ::core::result::Result<Self, __D::Error> where __D: {sp}::Deserializer<'de> {{"
    );
    let _ = writeln!(out, "            struct __FieldVisitor;");
    let _ = writeln!(
        out,
        "            impl<'de> {sp}::de::Visitor<'de> for __FieldVisitor {{ type Value = __Field; fn expecting(&self, f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {{ ::core::fmt::Formatter::write_str(f, \"field identifier\") }}"
    );
    let _ = writeln!(
        out,
        "                fn visit_u64<__E>(self, __v: u64) -> ::core::result::Result<Self::Value, __E> where __E: {sp}::de::Error {{ match __v {{"
    );
    for (seq_idx, &(idx, _, _)) in active.iter().enumerate() {
        let _ = writeln!(
            out,
            "                    {seq_idx}u64 => ::core::result::Result::Ok(__Field::__f{idx}),"
        );
    }
    if cattrs.deny_unknown_fields {
        let _ = writeln!(
            out,
            "                    _ => ::core::result::Result::Err({sp}::de::Error::invalid_value({sp}::de::Unexpected::Unsigned(__v), &{})),",
            quote_str(&format!("field index 0 <= i < {}", active.len()))
        );
    } else {
        let _ = writeln!(out, "                    _ => ::core::result::Result::Ok(__Field::__ignore),");
    }
    let _ = writeln!(out, "                }} }}");
    let _ = writeln!(
        out,
        "                fn visit_str<__E>(self, __v: &str) -> ::core::result::Result<Self::Value, __E> where __E: {sp}::de::Error {{ match __v {{"
    );
    for (idx, _, wire) in &active {
        let _ = writeln!(
            out,
            "                    {} => ::core::result::Result::Ok(__Field::__f{idx}),",
            quote_str(wire)
        );
    }
    if cattrs.deny_unknown_fields {
        let _ = writeln!(
            out,
            "                    _ => ::core::result::Result::Err({sp}::de::Error::unknown_field(__v, __FIELDS)),"
        );
    } else {
        let _ = writeln!(out, "                    _ => ::core::result::Result::Ok(__Field::__ignore),");
    }
    let _ = writeln!(out, "                }} }}");
    let _ = writeln!(
        out,
        "                fn visit_bytes<__E>(self, __v: &[u8]) -> ::core::result::Result<Self::Value, __E> where __E: {sp}::de::Error {{ match __v {{"
    );
    for (idx, _, wire) in &active {
        let _ = writeln!(
            out,
            "                    {} => ::core::result::Result::Ok(__Field::__f{idx}),",
            quote_bytes(wire)
        );
    }
    if cattrs.deny_unknown_fields {
        let _ = writeln!(
            out,
            "                    _ => match ::core::str::from_utf8(__v) {{ ::core::result::Result::Ok(__s) => ::core::result::Result::Err({sp}::de::Error::unknown_field(__s, __FIELDS)), ::core::result::Result::Err(_) => ::core::result::Result::Err({sp}::de::Error::invalid_value({sp}::de::Unexpected::Bytes(__v), &self)) }},"
        );
    } else {
        let _ = writeln!(out, "                    _ => ::core::result::Result::Ok(__Field::__ignore),");
    }
    let _ = writeln!(out, "                }} }}");
    let _ = writeln!(out, "            }}");
    let _ = writeln!(
        out,
        "            {sp}::Deserializer::deserialize_identifier(__d, __FieldVisitor)"
    );
    let _ = writeln!(out, "        }} }}");

    // Struct Visitor
    if marker_ty.is_empty() {
        let _ = writeln!(out, "        struct __Visitor;");
    } else {
        let _ = writeln!(out, "        struct __Visitor{ty_g}({marker_ty});");
    }
    let _ = writeln!(
        out,
        "        impl{impl_g} {sp}::de::Visitor<'de> for __Visitor{ty_g}{where_c} {{"
    );
    let _ = writeln!(out, "            type Value = {name}{ty_g};");
    let _ = writeln!(
        out,
        "            fn expecting(&self, f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {{ ::core::fmt::Formatter::write_str(f, {}) }}",
        quote_str(&format!("struct {name}"))
    );

    // visit_seq
    let _ = writeln!(
        out,
        "            fn visit_seq<__A>(self, mut __seq: __A) -> ::core::result::Result<Self::Value, __A::Error> where __A: {sp}::de::SeqAccess<'de> {{"
    );
    let mut seq_i = 0usize;
    for (i, f) in v.fields.iter().enumerate() {
        if fs[i].skip_deserializing {
            let _ = writeln!(
                out,
                "                let __f{i}: {} = ::core::default::Default::default();",
                f.ty
            );
        } else if fs[i].default || cattrs.default {
            let _ = writeln!(
                out,
                "                let __f{i}: {} = match {sp}::de::SeqAccess::next_element(&mut __seq)? {{ ::core::option::Option::Some(v) => v, ::core::option::Option::None => ::core::default::Default::default() }};",
                f.ty
            );
            seq_i += 1;
        } else {
            let _ = writeln!(
                out,
                "                let __f{i}: {} = match {sp}::de::SeqAccess::next_element(&mut __seq)? {{ ::core::option::Option::Some(v) => v, ::core::option::Option::None => return ::core::result::Result::Err({sp}::de::Error::invalid_length({seq_i}usize, &\"struct {name}\")) }};",
                f.ty
            );
            seq_i += 1;
        }
    }
    let ctor_fields: Vec<String> = v
        .fields
        .iter()
        .enumerate()
        .map(|(i, f)| format!("{}: __f{i}", f.name.as_deref().unwrap_or("")))
        .collect();
    let _ = writeln!(
        out,
        "                ::core::result::Result::Ok({name} {{ {} }})",
        ctor_fields.join(", ")
    );
    let _ = writeln!(out, "            }}");

    // visit_map
    let _ = writeln!(
        out,
        "            fn visit_map<__A>(self, mut __map: __A) -> ::core::result::Result<Self::Value, __A::Error> where __A: {sp}::de::MapAccess<'de> {{"
    );
    for (idx, _, _) in &active {
        let _ = writeln!(
            out,
            "                let mut __f{idx}: ::core::option::Option<{}> = ::core::option::Option::None;",
            v.fields[*idx].ty
        );
    }
    let _ = writeln!(
        out,
        "                while let ::core::option::Option::Some(__key) = {sp}::de::MapAccess::next_key::<__Field>(&mut __map)? {{"
    );
    let _ = writeln!(out, "                    match __key {{");
    for (idx, _, wire) in &active {
        let _ = writeln!(
            out,
            "                        __Field::__f{idx} => {{ if ::core::option::Option::is_some(&__f{idx}) {{ return ::core::result::Result::Err({sp}::de::Error::duplicate_field({})); }} __f{idx} = ::core::option::Option::Some({sp}::de::MapAccess::next_value(&mut __map)?); }}",
            quote_str(wire)
        );
    }
    if !cattrs.deny_unknown_fields {
        let _ = writeln!(
            out,
            "                        __Field::__ignore => {{ let _ = {sp}::de::MapAccess::next_value::<{sp}::de::IgnoredAny>(&mut __map)?; }}"
        );
    }
    let _ = writeln!(out, "                    }}");
    let _ = writeln!(out, "                }}");
    if cattrs.default {
        let _ = writeln!(
            out,
            "                let __default: Self::Value = ::core::default::Default::default();"
        );
    }
    for (i, f) in v.fields.iter().enumerate() {
        let raw = f.name.as_deref()?;
        if fs[i].skip_deserializing {
            let _ = writeln!(
                out,
                "                let __f{i}: {} = ::core::default::Default::default();",
                f.ty
            );
        } else if fs[i].default {
            let _ = writeln!(
                out,
                "                let __f{i} = match __f{i} {{ ::core::option::Option::Some(v) => v, ::core::option::Option::None => ::core::default::Default::default() }};"
            );
        } else if cattrs.default {
            let _ = writeln!(
                out,
                "                let __f{i} = match __f{i} {{ ::core::option::Option::Some(v) => v, ::core::option::Option::None => __default.{raw} }};"
            );
        } else {
            let wire = match fs[i].rename.as_deref() {
                Some(r) => Cow::Borrowed(r),
                None => Cow::Owned(cattrs.rename_all.apply(raw)),
            };
            let _ = writeln!(
                out,
                "                let __f{i} = match __f{i} {{ ::core::option::Option::Some(v) => v, ::core::option::Option::None => __missing_field::<_, __A::Error>({})? }};",
                quote_str(&wire)
            );
        }
    }
    let _ = writeln!(
        out,
        "                ::core::result::Result::Ok({name} {{ {} }})",
        ctor_fields.join(", ")
    );
    let _ = writeln!(out, "            }}");
    let _ = writeln!(out, "        }}");

    let vinit = if marker_ty.is_empty() {
        "__Visitor".to_owned()
    } else {
        "__Visitor(::core::marker::PhantomData)".to_owned()
    };
    let _ = writeln!(
        out,
        "        {sp}::Deserializer::deserialize_struct(__deserializer, {}, __FIELDS, {vinit})",
        quote_str(container_wire)
    );
    Some(())
}

/// Emit `serde::private::de::missing_field` semantics inline without depending on serde's
/// version-suffixed private module (`__privateNNN`) or expanding `forward_to_deserialize_any!`.
///
/// Missing map fields deserialize through `__MissingFieldDeserializer`: `deserialize_option`
/// calls `visitor.visit_none()` so `Option<T>` (and any `Option`-like type) deserializes as
/// `None` when omitted, while `deserialize_any` and every other `Deserializer` method returns
/// `Err(Error::missing_field(self.0))`.
fn emit_serde_missing_field_helper(out: &mut impl core::fmt::Write, sp: &str) {
    const FORWARD_UNARY: &[&str] = &[
        "deserialize_bool",
        "deserialize_i8",
        "deserialize_i16",
        "deserialize_i32",
        "deserialize_i64",
        "deserialize_i128",
        "deserialize_u8",
        "deserialize_u16",
        "deserialize_u32",
        "deserialize_u64",
        "deserialize_u128",
        "deserialize_f32",
        "deserialize_f64",
        "deserialize_char",
        "deserialize_str",
        "deserialize_string",
        "deserialize_bytes",
        "deserialize_byte_buf",
        "deserialize_unit",
        "deserialize_seq",
        "deserialize_map",
        "deserialize_identifier",
        "deserialize_ignored_any",
    ];
    let _ = writeln!(
        out,
        "#[allow(dead_code)] struct __MissingFieldDeserializer<__E>(&'static str, ::core::marker::PhantomData<__E>);"
    );
    let _ = writeln!(
        out,
        "#[automatically_derived] impl<'de, __E> {sp}::Deserializer<'de> for __MissingFieldDeserializer<__E> where __E: {sp}::de::Error {{"
    );
    let _ = writeln!(out, "    type Error = __E;");
    let _ = writeln!(
        out,
        "    fn deserialize_any<__W>(self, _v: __W) -> ::core::result::Result<__W::Value, __E> where __W: {sp}::de::Visitor<'de> {{ ::core::result::Result::Err({sp}::de::Error::missing_field(self.0)) }}"
    );
    let _ = writeln!(
        out,
        "    fn deserialize_option<__W>(self, __v: __W) -> ::core::result::Result<__W::Value, __E> where __W: {sp}::de::Visitor<'de> {{ {sp}::de::Visitor::visit_none(__v) }}"
    );
    for m in FORWARD_UNARY {
        let _ = writeln!(
            out,
            "    fn {m}<__W>(self, __v: __W) -> ::core::result::Result<__W::Value, __E> where __W: {sp}::de::Visitor<'de> {{ {sp}::Deserializer::deserialize_any(self, __v) }}"
        );
    }
    let _ = writeln!(
        out,
        "    fn deserialize_unit_struct<__W>(self, _: &'static str, __v: __W) -> ::core::result::Result<__W::Value, __E> where __W: {sp}::de::Visitor<'de> {{ {sp}::Deserializer::deserialize_any(self, __v) }}"
    );
    let _ = writeln!(
        out,
        "    fn deserialize_newtype_struct<__W>(self, _: &'static str, __v: __W) -> ::core::result::Result<__W::Value, __E> where __W: {sp}::de::Visitor<'de> {{ {sp}::Deserializer::deserialize_any(self, __v) }}"
    );
    let _ = writeln!(
        out,
        "    fn deserialize_tuple<__W>(self, _: usize, __v: __W) -> ::core::result::Result<__W::Value, __E> where __W: {sp}::de::Visitor<'de> {{ {sp}::Deserializer::deserialize_any(self, __v) }}"
    );
    let _ = writeln!(
        out,
        "    fn deserialize_tuple_struct<__W>(self, _: &'static str, _: usize, __v: __W) -> ::core::result::Result<__W::Value, __E> where __W: {sp}::de::Visitor<'de> {{ {sp}::Deserializer::deserialize_any(self, __v) }}"
    );
    let _ = writeln!(
        out,
        "    fn deserialize_struct<__W>(self, _: &'static str, _: &'static [&'static str], __v: __W) -> ::core::result::Result<__W::Value, __E> where __W: {sp}::de::Visitor<'de> {{ {sp}::Deserializer::deserialize_any(self, __v) }}"
    );
    let _ = writeln!(
        out,
        "    fn deserialize_enum<__W>(self, _: &'static str, _: &'static [&'static str], __v: __W) -> ::core::result::Result<__W::Value, __E> where __W: {sp}::de::Visitor<'de> {{ {sp}::Deserializer::deserialize_any(self, __v) }}"
    );
    let _ = writeln!(out, "}}");
    let _ = writeln!(
        out,
        "fn __missing_field<'de, __V, __E>(__field: &'static str) -> ::core::result::Result<__V, __E> where __V: {sp}::Deserialize<'de>, __E: {sp}::de::Error {{ {sp}::Deserialize::deserialize(__MissingFieldDeserializer(__field, ::core::marker::PhantomData)) }}"
    );
}

#[allow(clippy::too_many_arguments)]
fn gen_serde_enum_deserialize(
    out: &mut String,
    adt: &ParsedAdt,
    cattrs: &SerdeContainerAttrs,
    vattrs: &[SerdeFieldAttrs],
    container_wire: &str,
    impl_g: &str,
    ty_g: &str,
    where_c: &str,
    marker_ty: &str,
    sp: &str,
) -> Option<()> {
    // `plan_serde` accepted only externally tagged enums with no container `default` whose
    // deserialized variants are units or one-field newtypes.
    let name = &adt.name;
    let active_vars: Vec<(usize, Cow<'_, str>)> = (0..adt.variants.len())
        .filter(|&i| !vattrs[i].skip_deserializing)
        .map(|i| {
            let wire = match vattrs[i].rename.as_deref() {
                Some(r) => Cow::Borrowed(r),
                None => Cow::Owned(cattrs.rename_all.apply(&adt.variants[i].name)),
            };
            (i, wire)
        })
        .collect();

    let var_names: Vec<String> = active_vars.iter().map(|(_, w)| quote_str(w)).collect();
    let _ = writeln!(
        out,
        "        const __VARIANTS: &'static [&'static str] = &[{}];",
        var_names.join(", ")
    );
    let _ = writeln!(out, "        #[allow(non_camel_case_types)] enum __Field {{");
    for (vi, _) in &active_vars {
        let _ = writeln!(out, "            __v{vi},");
    }
    let _ = writeln!(out, "        }}");
    let _ = writeln!(
        out,
        "        impl<'de> {sp}::Deserialize<'de> for __Field {{ fn deserialize<__D>(__d: __D) -> ::core::result::Result<Self, __D::Error> where __D: {sp}::Deserializer<'de> {{"
    );
    let _ = writeln!(out, "            struct __FieldVisitor;");
    let _ = writeln!(
        out,
        "            impl<'de> {sp}::de::Visitor<'de> for __FieldVisitor {{ type Value = __Field; fn expecting(&self, f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {{ ::core::fmt::Formatter::write_str(f, \"variant identifier\") }}"
    );
    let _ = writeln!(
        out,
        "                fn visit_u64<__E>(self, __v: u64) -> ::core::result::Result<Self::Value, __E> where __E: {sp}::de::Error {{ match __v {{"
    );
    for (seq_idx, &(vi, _)) in active_vars.iter().enumerate() {
        let _ = writeln!(
            out,
            "                    {seq_idx}u64 => ::core::result::Result::Ok(__Field::__v{vi}),"
        );
    }
    let _ = writeln!(
        out,
        "                    _ => ::core::result::Result::Err({sp}::de::Error::invalid_value({sp}::de::Unexpected::Unsigned(__v), &{})),",
        quote_str(&format!("variant index 0 <= i < {}", active_vars.len()))
    );
    let _ = writeln!(out, "                }} }}");
    let _ = writeln!(
        out,
        "                fn visit_str<__E>(self, __v: &str) -> ::core::result::Result<Self::Value, __E> where __E: {sp}::de::Error {{ match __v {{"
    );
    for (vi, wire) in &active_vars {
        let _ = writeln!(
            out,
            "                    {} => ::core::result::Result::Ok(__Field::__v{vi}),",
            quote_str(wire)
        );
    }
    let _ = writeln!(
        out,
        "                    _ => ::core::result::Result::Err({sp}::de::Error::unknown_variant(__v, __VARIANTS)),"
    );
    let _ = writeln!(out, "                }} }}");
    let _ = writeln!(
        out,
        "                fn visit_bytes<__E>(self, __v: &[u8]) -> ::core::result::Result<Self::Value, __E> where __E: {sp}::de::Error {{ match __v {{"
    );
    for (vi, wire) in &active_vars {
        let _ = writeln!(
            out,
            "                    {} => ::core::result::Result::Ok(__Field::__v{vi}),",
            quote_bytes(wire)
        );
    }
    let _ = writeln!(
        out,
        "                    _ => match ::core::str::from_utf8(__v) {{ ::core::result::Result::Ok(__s) => ::core::result::Result::Err({sp}::de::Error::unknown_variant(__s, __VARIANTS)), ::core::result::Result::Err(_) => ::core::result::Result::Err({sp}::de::Error::invalid_value({sp}::de::Unexpected::Bytes(__v), &self)) }},"
    );
    let _ = writeln!(out, "                }} }}");
    let _ = writeln!(out, "            }}");
    let _ = writeln!(
        out,
        "            {sp}::Deserializer::deserialize_identifier(__d, __FieldVisitor)"
    );
    let _ = writeln!(out, "        }} }}");

    if marker_ty.is_empty() {
        let _ = writeln!(out, "        struct __Visitor;");
    } else {
        let _ = writeln!(out, "        struct __Visitor{ty_g}({marker_ty});");
    }
    let _ = writeln!(
        out,
        "        impl{impl_g} {sp}::de::Visitor<'de> for __Visitor{ty_g}{where_c} {{"
    );
    let _ = writeln!(out, "            type Value = {name}{ty_g};");
    let _ = writeln!(
        out,
        "            fn expecting(&self, f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {{ ::core::fmt::Formatter::write_str(f, {}) }}",
        quote_str(&format!("enum {name}"))
    );
    let _ = writeln!(
        out,
        "            fn visit_enum<__A>(self, __data: __A) -> ::core::result::Result<Self::Value, __A::Error> where __A: {sp}::de::EnumAccess<'de> {{"
    );
    let _ = writeln!(
        out,
        "                match {sp}::de::EnumAccess::variant::<__Field>(__data)? {{"
    );
    for &(vi, _) in &active_vars {
        let v = &adt.variants[vi];
        let vname = &v.name;
        match v.shape {
            FieldsShape::Unit => {
                let _ = writeln!(
                    out,
                    "                    (__Field::__v{vi}, __variant) => {{ {sp}::de::VariantAccess::unit_variant(__variant)?; ::core::result::Result::Ok({name}::{vname}) }}"
                );
            }
            FieldsShape::Tuple => {
                let _ = writeln!(
                    out,
                    "                    (__Field::__v{vi}, __variant) => ::core::result::Result::Ok({name}::{vname}({sp}::de::VariantAccess::newtype_variant::<{}>(__variant)?)),",
                    v.fields[0].ty
                );
            }
            FieldsShape::Named => return None,
        }
    }
    let _ = writeln!(out, "                }}");
    let _ = writeln!(out, "            }}");
    let _ = writeln!(out, "        }}");
    let vinit = if marker_ty.is_empty() {
        "__Visitor".to_owned()
    } else {
        "__Visitor(::core::marker::PhantomData)".to_owned()
    };
    let _ = writeln!(
        out,
        "        {sp}::Deserializer::deserialize_enum(__deserializer, {}, __VARIANTS, {vinit})",
        quote_str(container_wire)
    );
    Some(())
}

// =================================================================================================
// 2. `bytemuck_derive` Comptime Patch (`Zeroable`, `Pod`, `NoUninit`, `AnyBitPattern`, `TransparentWrapper`)
// =================================================================================================

/// The bytemuck derives the patch covers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BytemuckMacro {
    Zeroable,
    Pod,
    NoUninit,
    AnyBitPattern,
    TransparentWrapper,
}

/// bytemuck's predicate (module docs' table).
fn plan_bytemuck(stream: &TokenStream<'_>, macro_name: &str) -> Result<(ParsedAdt, BytemuckMacro), Declined> {
    let which = match macro_name {
        "Zeroable" => BytemuckMacro::Zeroable,
        "Pod" => BytemuckMacro::Pod,
        "NoUninit" => BytemuckMacro::NoUninit,
        "AnyBitPattern" => BytemuckMacro::AnyBitPattern,
        "TransparentWrapper" => BytemuckMacro::TransparentWrapper,
        _ => return Err(Declined::NotPatched),
    };
    let adt = parse_adt(stream).ok_or(Declined::Unparsed)?;
    if adt.kind != AdtKind::Struct {
        return Err(Declined::Shape);
    }
    if adt.has_cfg_on_members() {
        return Err(Declined::CfgOnMembers);
    }
    // Any `#[bytemuck(...)]` attribute is the real bytemuck_derive's.
    if adt.attrs.iter().any(|a| a.path == "bytemuck")
        || adt.variants[0].fields.iter().any(|f| f.attrs.iter().any(|a| a.path == "bytemuck"))
    {
        return Err(Declined::Attribute);
    }
    let repr_has = |want: &dyn Fn(&str) -> bool| adt.attrs.iter().any(|a| a.path == "repr" && a.args.as_deref().is_some_and(want));
    match which {
        BytemuckMacro::Zeroable => {}
        // `#[repr(C)]` or `#[repr(transparent)]` required.
        BytemuckMacro::Pod | BytemuckMacro::NoUninit | BytemuckMacro::AnyBitPattern => {
            if !repr_has(&|s| s.contains('C') || s.contains("transparent")) {
                return Err(Declined::Attribute);
            }
        }
        BytemuckMacro::TransparentWrapper => {
            if adt.variants[0].fields.len() != 1 {
                return Err(Declined::Shape);
            }
            if !repr_has(&|s| s.contains("transparent")) {
                return Err(Declined::Attribute);
            }
        }
    }
    Ok((adt, which))
}

/// bytemuck's emitter over an accepted plan.
fn emit_bytemuck(adt: &ParsedAdt, which: BytemuckMacro) -> Option<String> {
    let name = &adt.name;
    let fields = &adt.variants[0].fields;
    let impl_g = adt.impl_generics(None);
    let ty_g = adt.ty_generics();
    let macro_name = match which {
        BytemuckMacro::Zeroable => "Zeroable",
        BytemuckMacro::Pod => "Pod",
        BytemuckMacro::NoUninit => "NoUninit",
        BytemuckMacro::AnyBitPattern => "AnyBitPattern",
        BytemuckMacro::TransparentWrapper => "TransparentWrapper",
    };

    match macro_name {
        "Zeroable" => {
            let where_c = adt.where_clause_with_bounds(&["::bytemuck::Zeroable"]);
            let mut checks = String::new();
            for f in fields {
                let _ = writeln!(
                    checks,
                    "        fn __assert_z<T: ::bytemuck::Zeroable>() {{}} __assert_z::<{}>();",
                    f.ty
                );
            }
            Some(format!(
                "unsafe impl{impl_g} ::bytemuck::Zeroable for {name}{ty_g}{where_c} {{}}\nconst _: () = {{ fn __check{impl_g}(){where_c} {{\n{checks}    }} }};"
            ))
        }
        "Pod" | "NoUninit" | "AnyBitPattern" => {
            // `plan_bytemuck` required `#[repr(C)]` or `#[repr(transparent)]`.
            let trait_path = format!("::bytemuck::{macro_name}");
            let where_c = adt.where_clause_with_bounds(&[&trait_path]);
            let mut field_sum = String::from("0usize");
            let mut checks = String::new();
            for f in fields {
                let _ = write!(field_sum, " + ::core::mem::size_of::<{}>()", f.ty);
                let _ = writeln!(
                    checks,
                    "        fn __assert_t<T: {trait_path}>() {{}} __assert_t::<{}>();",
                    f.ty
                );
            }
            let pad_assert = if macro_name == "Pod" || macro_name == "NoUninit" {
                if adt.generics.is_empty() {
                    format!(
                        "const _: () = assert!(::core::mem::size_of::<{name}>() == ({field_sum}), \"bytemuck: struct has padding\");\n"
                    )
                } else {
                    String::new()
                }
            } else {
                String::new()
            };
            Some(format!(
                "{pad_assert}unsafe impl{impl_g} {trait_path} for {name}{ty_g}{where_c} {{}}\nconst _: () = {{ fn __check{impl_g}(){where_c} {{\n{checks}    }} }};"
            ))
        }
        "TransparentWrapper" => {
            // `plan_bytemuck` required one field and `#[repr(transparent)]`.
            let inner = &fields[0].ty;
            let where_c = adt.where_clause_with_bounds(&[]);
            Some(format!(
                "unsafe impl{impl_g} ::bytemuck::TransparentWrapper<{inner}> for {name}{ty_g}{where_c} {{}}"
            ))
        }
        _ => None,
    }
}

// =================================================================================================
// 3. `thiserror_impl` Comptime Patch (`#[derive(Error)]`)
// =================================================================================================

/// Skip a balanced `<...>` group starting at `start` in `stream[..end]`, returning the token
/// index immediately after the matching `>`. Delimiter groups (`()`, `[]`, `{}`), `->` arrows,
/// and literal tokens (such as `'>'`) are skipped atomically.
fn skip_angle_group(stream: &TokenStream<'_>, start: usize, end: usize) -> Option<usize> {
    if start >= end || !is_punct(stream, start, '<') {
        return None;
    }
    let tokens = stream.tokens();
    let mut depth = 0usize;
    let mut i = start;
    while i < end {
        match tokens.get(i)?.kind {
            TokenKind::Open(_) => {
                let close = stream.close_of(i)?;
                if close >= end {
                    return None;
                }
                i = close + 1;
                continue;
            }
            TokenKind::Punct { char: '-', spacing: Spacing::Joint }
                if i + 1 < end && is_punct(stream, i + 1, '>') =>
            {
                i += 2;
                continue;
            }
            TokenKind::Punct { char: '<', .. } => depth += 1,
            TokenKind::Punct { char: '>', .. } => {
                depth = depth.checked_sub(1)?;
                if depth == 0 {
                    return Some(i + 1);
                }
            }
            _ => {}
        }
        i += 1;
    }
    None
}

/// If `stream[start..end]` is a Rust `Type::Path` whose final segment is `Option<T>` with a
/// single type argument (e.g. `Option<io::Error>`, `core::option::Option<E>`,
/// `módulo::Option<E>`, `<Provider<'>'> as Factory>::Option<E>`, `Option<error_ty! { A, B }>`),
/// return the inner token range `(arg_start, arg_end)`.
///
/// Matches `thiserror_impl::expand::type_parameter_of_option` directly on tokens.
fn option_inner_range(
    stream: &TokenStream<'_>,
    start: usize,
    end: usize,
) -> Option<(usize, usize)> {
    if start >= end {
        return None;
    }
    let mut i = start;
    // Optional `<Type as Trait>::` QSelf or leading `::`.
    if is_punct(stream, i, '<') {
        i = skip_angle_group(stream, i, end)?;
        if i + 1 >= end || !is_punct(stream, i, ':') || !is_punct(stream, i + 1, ':') {
            return None;
        }
        i += 2;
    } else if i + 1 < end && is_punct(stream, i, ':') && is_punct(stream, i + 1, ':') {
        i += 2;
    }

    let (arg_start, mut arg_end) = loop {
        if i >= end || !is_any_ident(stream, i) {
            return None;
        }
        let ident = stream.text_at(i);
        i += 1;

        let mut saw_sep = false;
        if i + 1 < end && is_punct(stream, i, ':') && is_punct(stream, i + 1, ':') {
            saw_sep = true;
            i += 2;
        }

        if i < end && is_punct(stream, i, '<') {
            let open = i;
            let after = skip_angle_group(stream, open, end)?;
            if after == end {
                if ident != "Option" {
                    return None;
                }
                break (open + 1, after - 1);
            }
            if after + 1 >= end
                || !is_punct(stream, after, ':')
                || !is_punct(stream, after + 1, ':')
            {
                return None;
            }
            i = after + 2;
        } else if saw_sep {
            continue;
        } else {
            return None;
        }
    };

    if arg_end > arg_start && is_punct(stream, arg_end - 1, ',') {
        arg_end -= 1;
    }
    if arg_start >= arg_end {
        return None;
    }

    // Reject non-type generic arguments (lifetimes `'a` and const expressions/literals).
    let tokens = stream.tokens();
    match tokens.get(arg_start)?.kind {
        TokenKind::Literal { .. } | TokenKind::Open(Delim::Brace) => return None,
        TokenKind::Punct { char: '\'' | '-', .. } => return None,
        TokenKind::Ident { raw: Raw::No, .. }
            if matches!(stream.text_at(arg_start), "true" | "false") =>
        {
            return None;
        }
        _ => {}
    }

    // Verify a single type argument (no top-level `,` or `=`, while allowing them inside
    // nested `<...>`, `(...)`, `[...]`, and `{...}`).
    let mut j = arg_start;
    let mut angle_depth = 0usize;
    while j < arg_end {
        match tokens.get(j)?.kind {
            TokenKind::Open(_) => {
                let close = stream.close_of(j)?;
                if close >= arg_end {
                    return None;
                }
                j = close + 1;
                continue;
            }
            TokenKind::Punct { char: '-', spacing: Spacing::Joint }
                if j + 1 < arg_end && is_punct(stream, j + 1, '>') =>
            {
                j += 2;
                continue;
            }
            TokenKind::Punct { char: '<', .. } => angle_depth += 1,
            TokenKind::Punct { char: '>', .. } => angle_depth = angle_depth.checked_sub(1)?,
            TokenKind::Punct { char: ',' | '=', .. } if angle_depth == 0 => return None,
            _ => {}
        }
        j += 1;
    }
    if angle_depth != 0 {
        return None;
    }
    Some((arg_start, arg_end))
}

/// What thiserror's predicate read of an accepted input.
struct ThiserrorPlan {
    adt: ParsedAdt,
    /// One per variant (a struct's one).
    variants: Vec<ErrVariant>,
}

/// One variant as thiserror's predicate read it.
struct ErrVariant {
    /// The Display expression (a struct's) or match-arm body (an enum variant's).
    display: String,
    /// `#[error(transparent)]`: one field, whose `source` is the variant's.
    transparent: bool,
    /// The `#[from]` field (the only field).
    from: Option<usize>,
    /// The source field: `#[from]`, `#[source]`, else a field named `source`.
    source: Option<usize>,
}

/// thiserror's predicate (module docs' table): no type parameters, no field type thiserror
/// treats specially, no `#[backtrace]` or `#[cfg]`, an `#[error]` on each variant that
/// [`parse_thiserror_attr`] reads, at most one `#[from]`/`#[source]` per variant, `#[from]`
/// only on a one-field variant.
fn plan_thiserror(stream: &TokenStream<'_>) -> Result<ThiserrorPlan, Declined> {
    let adt = parse_adt(stream).ok_or(Declined::Unparsed)?;
    if adt.has_cfg_on_members() {
        return Err(Declined::CfgOnMembers);
    }
    // Generic error ADTs (e.g. `UnbuiltTransactionError<N: Network>`) do not necessarily bound
    // all type parameters with `Debug + Display`: real `thiserror-impl` bounds them exactly.
    if adt.generics.iter().any(|g| matches!(g.kind, GenericParamKind::Type)) {
        return Err(Declined::Generics);
    }
    // `thiserror` v2 auto-calls `.display()` on `Path`/`PathBuf` fields and uses `AsDynError`
    // autoref specialization for non-`Error` report/boxed-dyn wrappers (`eyre::Report`,
    // `anyhow::Error`, `Box<dyn Error>`).
    for v in &adt.variants {
        if v.fields.iter().any(|f| {
            f.ty.contains("Path")
                || f.ty.contains("Report")
                || f.ty.contains("eyre")
                || f.ty.contains("anyhow")
                || f.ty.contains("dyn")
        }) {
            return Err(Declined::FieldType);
        }
    }
    let has_backtrace = |attrs: &[RawAttr]| attrs.iter().any(|a| a.path == "backtrace");
    if has_backtrace(&adt.attrs) {
        return Err(Declined::Attribute);
    }
    if adt.kind == AdtKind::Enum && adt.variants.is_empty() {
        return Err(Declined::Shape);
    }
    let mut variants = Vec::with_capacity(adt.variants.len());
    for v in &adt.variants {
        let is_struct = adt.kind == AdtKind::Struct;
        if !is_struct && has_backtrace(&v.attrs) {
            return Err(Declined::Attribute);
        }
        let attrs = if is_struct { &adt.attrs } else { &v.attrs };
        let err_attr = attrs.iter().find(|a| a.path == "error").ok_or(Declined::Attribute)?;
        let (display, transparent) = parse_thiserror_attr(err_attr, v, is_struct)?;
        // `#[from]` / `#[source]` fields (explicit attrs take priority over implicit `source`).
        let mut from = None;
        let mut explicit_source = None;
        let mut implicit_source = None;
        for (i, f) in v.fields.iter().enumerate() {
            if has_backtrace(&f.attrs) {
                return Err(Declined::Attribute);
            }
            let is_from = f.attrs.iter().any(|a| a.path == "from");
            let has_source_attr = f.attrs.iter().any(|a| a.path == "source");
            if is_from {
                if v.fields.len() != 1 || explicit_source.is_some() {
                    return Err(Declined::Shape);
                }
                from = Some(i);
                explicit_source = Some(i);
            } else if has_source_attr {
                if explicit_source.is_some() {
                    return Err(Declined::Shape);
                }
                explicit_source = Some(i);
            } else if matches!(f.name.as_deref(), Some("source" | "r#source")) {
                implicit_source = Some(i);
            }
        }
        if transparent && v.fields[0].attrs.iter().any(|a| a.path == "source") {
            return Err(Declined::Attribute);
        }
        variants.push(ErrVariant { display, transparent, from, source: explicit_source.or(implicit_source) });
    }
    Ok(ThiserrorPlan { adt, variants })
}

/// thiserror's emitter over an accepted plan; `None` only for a bug.
fn emit_thiserror(plan: &ThiserrorPlan, stream: &TokenStream<'_>) -> Option<String> {
    let adt = &plan.adt;
    let name = &adt.name;
    let impl_g = adt.impl_generics(None);
    let ty_g = adt.ty_generics();
    let where_c = adt.where_clause_with_bounds(&[]);

    let mut display_arms = String::new();
    let mut source_arms = String::new();
    let mut from_impls = String::new();

    match adt.kind {
        AdtKind::Struct => {
            let v = &adt.variants[0];
            let ev = plan.variants.first()?;
            let _ = writeln!(display_arms, "        {}", ev.display);
            if let Some(i) = ev.from {
                let f = &v.fields[i];
                let opt_inner = option_inner_range(stream, f.ty_range.0, f.ty_range.1)
                    .map(|(s, e)| render_tokens(stream, s, e));
                let (from_ty, source_expr) = match opt_inner.as_deref() {
                    Some(inner) => (inner, "::core::option::Option::Some(__source)"),
                    None => (f.ty.as_str(), "__source"),
                };
                match v.shape {
                    FieldsShape::Named => {
                        let fname = f.name.as_deref()?;
                        let _ = writeln!(
                            from_impls,
                            "#[automatically_derived] impl{impl_g} ::core::convert::From<{from_ty}> for {name}{ty_g}{where_c} {{ fn from(__source: {from_ty}) -> Self {{ {name} {{ {fname}: {source_expr} }} }} }}",
                        );
                    }
                    FieldsShape::Tuple => {
                        let _ = writeln!(
                            from_impls,
                            "#[automatically_derived] impl{impl_g} ::core::convert::From<{from_ty}> for {name}{ty_g}{where_c} {{ fn from(__source: {from_ty}) -> Self {{ {name}({source_expr}) }} }}",
                        );
                    }
                    FieldsShape::Unit => return None,
                }
            }
            let source_field = ev.source.map(|i| (i, &v.fields[i]));
            if ev.transparent && v.fields.len() == 1 {
                let acc = match v.shape {
                    FieldsShape::Named => format!("&self.{}", v.fields[0].name.as_deref()?),
                    FieldsShape::Tuple => "&self.0".to_owned(),
                    FieldsShape::Unit => return None,
                };
                let _ = writeln!(
                    source_arms,
                    "        ::core::error::Error::source({acc})"
                );
            } else if let Some((idx, f)) = source_field {
                let acc = match v.shape {
                    FieldsShape::Named => format!("&self.{}", f.name.as_deref()?),
                    FieldsShape::Tuple => format!("&self.{idx}"),
                    FieldsShape::Unit => return None,
                };
                if option_inner_range(stream, f.ty_range.0, f.ty_range.1).is_some() {
                    let _ = writeln!(
                        source_arms,
                        "        match ({acc}).as_ref() {{ ::core::option::Option::Some(__e) => ::core::option::Option::Some(__e as &(dyn ::core::error::Error + 'static)), ::core::option::Option::None => ::core::option::Option::None }}"
                    );
                } else {
                    let _ = writeln!(
                        source_arms,
                        "        ::core::option::Option::Some({acc} as &(dyn ::core::error::Error + 'static))"
                    );
                }
            } else {
                let _ = writeln!(source_arms, "        ::core::option::Option::None");
            }
        }
        AdtKind::Enum => {
            let _ = writeln!(display_arms, "        match self {{");
            let _ = writeln!(source_arms, "        match self {{");
            for (vi, v) in adt.variants.iter().enumerate() {
                let ev = plan.variants.get(vi)?;
                let vname = &v.name;
                let pat = variant_ref_pattern(name, v);
                let _ = writeln!(display_arms, "            {pat} => {},", ev.display);

                if let Some(i) = ev.from {
                    let f = &v.fields[i];
                    let opt_inner = option_inner_range(stream, f.ty_range.0, f.ty_range.1)
                        .map(|(s, e)| render_tokens(stream, s, e));
                    let (from_ty, source_expr) = match opt_inner.as_deref() {
                        Some(inner) => (inner, "::core::option::Option::Some(__source)"),
                        None => (f.ty.as_str(), "__source"),
                    };
                    match v.shape {
                        FieldsShape::Named => {
                            let fname = f.name.as_deref()?;
                            let _ = writeln!(
                                from_impls,
                                "#[automatically_derived] impl{impl_g} ::core::convert::From<{from_ty}> for {name}{ty_g}{where_c} {{ fn from(__source: {from_ty}) -> Self {{ {name}::{vname} {{ {fname}: {source_expr} }} }} }}",
                            );
                        }
                        FieldsShape::Tuple => {
                            let _ = writeln!(
                                from_impls,
                                "#[automatically_derived] impl{impl_g} ::core::convert::From<{from_ty}> for {name}{ty_g}{where_c} {{ fn from(__source: {from_ty}) -> Self {{ {name}::{vname}({source_expr}) }} }}",
                            );
                        }
                        FieldsShape::Unit => return None,
                    }
                }
                let source_field = ev.source.map(|i| (i, &v.fields[i]));
                if ev.transparent && v.fields.len() == 1 {
                    let _ = writeln!(
                        source_arms,
                        "            {pat} => ::core::error::Error::source(__f0),"
                    );
                } else if let Some((idx, f)) = source_field {
                    if option_inner_range(stream, f.ty_range.0, f.ty_range.1).is_some() {
                        let _ = writeln!(
                            source_arms,
                            "            {pat} => match __f{idx}.as_ref() {{ ::core::option::Option::Some(__e) => ::core::option::Option::Some(__e as &(dyn ::core::error::Error + 'static)), ::core::option::Option::None => ::core::option::Option::None }},"
                        );
                    } else {
                        let _ = writeln!(
                            source_arms,
                            "            {pat} => ::core::option::Option::Some(__f{idx} as &(dyn ::core::error::Error + 'static)),"
                        );
                    }
                } else {
                    let _ = writeln!(
                        source_arms,
                        "            {pat} => ::core::option::Option::None,"
                    );
                }
            }
            let _ = writeln!(display_arms, "        }}");
            let _ = writeln!(source_arms, "        }}");
        }
    }

    let err_where = adt.where_clause_with_bounds(&["::core::fmt::Debug", "::core::fmt::Display"]);
    let disp_where = adt.where_clause_with_bounds(&["::core::fmt::Display"]);
    Some(format!(
        "#[automatically_derived] impl{impl_g} ::core::fmt::Display for {name}{ty_g}{disp_where} {{\n    fn fmt(&self, __f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {{\n{display_arms}    }}\n}}\n#[automatically_derived] impl{impl_g} ::core::error::Error for {name}{ty_g}{err_where} {{\n    fn source(&self) -> ::core::option::Option<&(dyn ::core::error::Error + 'static)> {{\n{source_arms}    }}\n}}\n{from_impls}"
    ))
}

fn variant_ref_pattern(enum_name: &str, v: &ParsedVariant) -> String {
    let vname = &v.name;
    match v.shape {
        FieldsShape::Unit => format!("{enum_name}::{vname}"),
        FieldsShape::Tuple => {
            let binds: Vec<String> = (0..v.fields.len()).map(|i| format!("__f{i}")).collect();
            format!("{enum_name}::{vname}({})", binds.join(", "))
        }
        FieldsShape::Named => {
            let binds: Vec<String> = v
                .fields
                .iter()
                .enumerate()
                .map(|(i, f)| format!("{}: __f{i}", f.name.as_deref().unwrap_or("")))
                .collect();
            format!("{enum_name}::{vname} {{ {} }}", binds.join(", "))
        }
    }
}

/// Parse `#[error("...")]` or `#[error(transparent)]` into a Rust Display expression: part of
/// thiserror's predicate. Declines extra format args (`#[error("...", x)]`), format specs
/// (`{0:?}`), and placeholders naming no field.
fn parse_thiserror_attr(
    attr: &RawAttr,
    v: &ParsedVariant,
    is_struct: bool,
) -> Result<(String, bool), Declined> {
    let args = attr.args.as_deref().ok_or(Declined::Attribute)?.trim();
    if args == "transparent" {
        if v.fields.len() != 1 {
            return Err(Declined::Shape);
        }
        let target = if is_struct {
            match (v.shape, v.fields[0].name.as_deref()) {
                (FieldsShape::Named, Some(field)) => format!("&self.{field}"),
                (FieldsShape::Tuple, _) => "&self.0".to_owned(),
                (FieldsShape::Named | FieldsShape::Unit, _) => return Err(Declined::Shape),
            }
        } else {
            "__f0".to_owned()
        };
        return Ok((format!("::core::fmt::Display::fmt({target}, __f)"), true));
    }
    // Single string literal with optional `{0}` or `{field_name}` placeholders (no extra args).
    format_thiserror(args, v, is_struct).ok_or(Declined::Format)
}

/// The Display expression of thiserror's format string `args`; `None`: one it does not render.
fn format_thiserror(args: &str, v: &ParsedVariant, is_struct: bool) -> Option<(String, bool)> {
    let fmt_str = unquote_str(args)?;
    let mut new_fmt = String::new();
    let mut fmt_args: Vec<String> = Vec::new();
    let bytes = fmt_str.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'{' {
            if i + 1 < bytes.len() && bytes[i + 1] == b'{' {
                new_fmt.push_str("{{");
                i += 2;
                continue;
            }
            let close = fmt_str[i + 1..].find('}')? + i + 1;
            let key = &fmt_str[i + 1..close];
            // Any format spec (`:` like `{0:?}` or `{x:#}`): declined.
            if key.is_empty() || key.contains(':') || key.contains('.') {
                return None;
            }
            let expr = if let Ok(idx) = key.parse::<usize>() {
                if idx >= v.fields.len() {
                    return None;
                }
                if is_struct { format!("self.{idx}") } else { format!("__f{idx}") }
            } else {
                let pos = v.fields.iter().position(|f| f.name.as_deref() == Some(key))?;
                if is_struct { format!("self.{key}") } else { format!("__f{pos}") }
            };
            new_fmt.push_str("{}");
            fmt_args.push(expr);
            i = close + 1;
        } else if bytes[i] == b'}' {
            if i + 1 < bytes.len() && bytes[i + 1] == b'}' {
                new_fmt.push_str("}}");
                i += 2;
                continue;
            }
            return None;
        } else {
            let ch = fmt_str[i..].chars().next()?;
            new_fmt.push(ch);
            i += ch.len_utf8();
        }
    }
    if fmt_args.is_empty() {
        Some((
            format!("::core::fmt::Formatter::write_str(__f, {})", quote_str(&new_fmt)),
            false,
        ))
    } else {
        Some((
            format!(
                "::core::write!(__f, {}, {})",
                quote_str(&new_fmt),
                fmt_args.join(", ")
            ),
            false,
        ))
    }
}

// =================================================================================================
// 4. `derive_more` / `derive_more_impl` Comptime Patch
// =================================================================================================

fn has_derive_more_attr(attrs: &[RawAttr]) -> bool {
    attrs.iter().any(|a| {
        matches!(
            a.path.as_str(),
            "from" | "into" | "deref" | "deref_mut" | "as_ref" | "as_mut" | "display" | "is_variant" | "constructor"
        )
    })
}

/// The derive_more derives the patch covers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum DeriveMoreMacro {
    From,
    Into,
    Deref,
    DerefMut,
    AsRef,
    AsMut,
    Constructor,
    Display,
    IsVariant,
}

/// derive_more's predicate (module docs' table): no derive_more attribute anywhere, no
/// `#[cfg]` on members, and the shape each derive's emitter writes.
fn plan_derive_more(stream: &TokenStream<'_>, macro_name: &str) -> Result<(ParsedAdt, DeriveMoreMacro), Declined> {
    let which = match macro_name {
        "From" => DeriveMoreMacro::From,
        "Into" => DeriveMoreMacro::Into,
        "Deref" => DeriveMoreMacro::Deref,
        "DerefMut" => DeriveMoreMacro::DerefMut,
        "AsRef" => DeriveMoreMacro::AsRef,
        "AsMut" => DeriveMoreMacro::AsMut,
        "Constructor" => DeriveMoreMacro::Constructor,
        "Display" => DeriveMoreMacro::Display,
        "IsVariant" => DeriveMoreMacro::IsVariant,
        _ => return Err(Declined::NotPatched),
    };
    let adt = parse_adt(stream).ok_or(Declined::Unparsed)?;
    if adt.has_cfg_on_members() {
        return Err(Declined::CfgOnMembers);
    }
    if has_derive_more_attr(&adt.attrs) || adt.variants.iter().any(|v| has_derive_more_attr(&v.attrs) || v.fields.iter().any(|f| has_derive_more_attr(&f.attrs))) {
        return Err(Declined::Attribute);
    }
    let one_field_struct = adt.kind == AdtKind::Struct && adt.variants[0].fields.len() == 1;
    let fits = match which {
        // A one-field struct, or an enum whose variants each hold one field of a type no other
        // variant holds.
        DeriveMoreMacro::From => match adt.kind {
            AdtKind::Struct => one_field_struct,
            AdtKind::Enum => {
                let mut seen: Vec<&str> = Vec::new();
                adt.variants.iter().all(|v| {
                    let fresh = v.fields.len() == 1 && !seen.contains(&v.fields[0].ty.as_str());
                    if fresh {
                        seen.push(v.fields[0].ty.as_str());
                    }
                    fresh
                })
            }
        },
        DeriveMoreMacro::Into | DeriveMoreMacro::Deref | DeriveMoreMacro::DerefMut | DeriveMoreMacro::AsRef | DeriveMoreMacro::AsMut => one_field_struct,
        DeriveMoreMacro::Constructor => adt.kind == AdtKind::Struct,
        // A one-field struct, or an enum of unit variants only.
        DeriveMoreMacro::Display => one_field_struct || (adt.kind == AdtKind::Enum && adt.variants.iter().all(|v| v.shape == FieldsShape::Unit)),
        DeriveMoreMacro::IsVariant => adt.kind == AdtKind::Enum,
    };
    if !fits {
        return Err(Declined::Shape);
    }
    Ok((adt, which))
}

/// derive_more's emitter over an accepted plan; `None` only for a bug.
fn emit_derive_more(adt: &ParsedAdt, which: DeriveMoreMacro) -> Option<String> {
    let name = &adt.name;
    let impl_g = adt.impl_generics(None);
    let ty_g = adt.ty_generics();
    let where_c = adt.where_clause_with_bounds(&[]);

    match which {
        DeriveMoreMacro::From => match adt.kind {
            AdtKind::Struct => {
                let v = &adt.variants[0];
                let f = &v.fields[0];
                let body = match v.shape {
                    FieldsShape::Tuple => format!("{name}(__v)"),
                    FieldsShape::Named => format!("{name} {{ {}: __v }}", f.name.as_deref()?),
                    FieldsShape::Unit => return None,
                };
                Some(format!(
                    "#[automatically_derived] impl{impl_g} ::core::convert::From<{}> for {name}{ty_g}{where_c} {{ #[inline] fn from(__v: {}) -> Self {{ {body} }} }}",
                    f.ty, f.ty
                ))
            }
            AdtKind::Enum => {
                // `plan_derive_more`: every variant holds one field of a type no other holds.
                let mut out = String::new();
                for v in &adt.variants {
                    let ty = v.fields.first()?.ty.as_str();
                    let vname = &v.name;
                    let body = match v.shape {
                        FieldsShape::Tuple => format!("{name}::{vname}(__v)"),
                        FieldsShape::Named => {
                            format!("{name}::{vname} {{ {}: __v }}", v.fields[0].name.as_deref()?)
                        }
                        FieldsShape::Unit => return None,
                    };
                    let _ = writeln!(
                        out,
                        "#[automatically_derived] impl{impl_g} ::core::convert::From<{ty}> for {name}{ty_g}{where_c} {{ #[inline] fn from(__v: {ty}) -> Self {{ {body} }} }}"
                    );
                }
                Some(out)
            }
        },
        DeriveMoreMacro::Into => {
            let v = &adt.variants[0];
            let f = &v.fields[0];
            let acc = match v.shape {
                FieldsShape::Tuple => "__v.0".to_owned(),
                FieldsShape::Named => format!("__v.{}", f.name.as_deref()?),
                FieldsShape::Unit => return None,
            };
            Some(format!(
                "#[automatically_derived] impl{impl_g} ::core::convert::From<{name}{ty_g}> for {}{where_c} {{ #[inline] fn from(__v: {name}{ty_g}) -> Self {{ {acc} }} }}",
                f.ty
            ))
        }
        DeriveMoreMacro::Deref => {
            let v = &adt.variants[0];
            let f = &v.fields[0];
            let acc = match v.shape {
                FieldsShape::Tuple => "&self.0".to_owned(),
                FieldsShape::Named => format!("&self.{}", f.name.as_deref()?),
                FieldsShape::Unit => return None,
            };
            Some(format!(
                "#[automatically_derived] impl{impl_g} ::core::ops::Deref for {name}{ty_g}{where_c} {{ type Target = {}; #[inline] fn deref(&self) -> &Self::Target {{ {acc} }} }}",
                f.ty
            ))
        }
        DeriveMoreMacro::DerefMut => {
            let v = &adt.variants[0];
            let acc = match v.shape {
                FieldsShape::Tuple => "&mut self.0".to_owned(),
                FieldsShape::Named => format!("&mut self.{}", v.fields[0].name.as_deref()?),
                FieldsShape::Unit => return None,
            };
            Some(format!(
                "#[automatically_derived] impl{impl_g} ::core::ops::DerefMut for {name}{ty_g}{where_c} {{ #[inline] fn deref_mut(&mut self) -> &mut Self::Target {{ {acc} }} }}"
            ))
        }
        DeriveMoreMacro::AsRef => {
            let v = &adt.variants[0];
            let f = &v.fields[0];
            let acc = match v.shape {
                FieldsShape::Tuple => "&self.0".to_owned(),
                FieldsShape::Named => format!("&self.{}", f.name.as_deref()?),
                FieldsShape::Unit => return None,
            };
            Some(format!(
                "#[automatically_derived] impl{impl_g} ::core::convert::AsRef<{}> for {name}{ty_g}{where_c} {{ #[inline] fn as_ref(&self) -> &{} {{ {acc} }} }}",
                f.ty, f.ty
            ))
        }
        DeriveMoreMacro::AsMut => {
            let v = &adt.variants[0];
            let f = &v.fields[0];
            let acc = match v.shape {
                FieldsShape::Tuple => "&mut self.0".to_owned(),
                FieldsShape::Named => format!("&mut self.{}", f.name.as_deref()?),
                FieldsShape::Unit => return None,
            };
            Some(format!(
                "#[automatically_derived] impl{impl_g} ::core::convert::AsMut<{}> for {name}{ty_g}{where_c} {{ #[inline] fn as_mut(&mut self) -> &mut {} {{ {acc} }} }}",
                f.ty, f.ty
            ))
        }
        DeriveMoreMacro::Constructor => {
            let v = &adt.variants[0];
            let vis = if adt.vis.is_empty() { "" } else { &adt.vis };
            let params: Vec<String> = v
                .fields
                .iter()
                .enumerate()
                .map(|(i, f)| match f.name.as_deref() {
                    Some(pname) => format!("{pname}: {}", f.ty),
                    None => format!("__f{i}: {}", f.ty),
                })
                .collect();
            let body: Cow<'_, str> = match v.shape {
                FieldsShape::Unit => Cow::Borrowed(name.as_str()),
                FieldsShape::Tuple => {
                    let mut body = format!("{name}(");
                    for i in 0..v.fields.len() {
                        if i > 0 {
                            body.push_str(", ");
                        }
                        let _ = write!(body, "__f{i}");
                    }
                    body.push(')');
                    Cow::Owned(body)
                }
                FieldsShape::Named => {
                    let mut body = format!("{name} {{ ");
                    for (i, f) in v.fields.iter().enumerate() {
                        if i > 0 {
                            body.push_str(", ");
                        }
                        body.push_str(f.name.as_deref().unwrap_or(""));
                    }
                    body.push_str(" }");
                    Cow::Owned(body)
                }
            };
            Some(format!(
                "#[automatically_derived] impl{impl_g} {name}{ty_g}{where_c} {{ #[inline] {vis} const fn new({}) -> Self {{ {body} }} }}",
                params.join(", ")
            ))
        }
        DeriveMoreMacro::Display => {
            let disp_where = adt.where_clause_with_bounds(&["::core::fmt::Display"]);
            match adt.kind {
                AdtKind::Struct if adt.variants[0].fields.len() == 1 => {
                    let v = &adt.variants[0];
                    let acc = match v.shape {
                        FieldsShape::Tuple => "&self.0".to_owned(),
                        FieldsShape::Named => format!("&self.{}", v.fields[0].name.as_deref()?),
                        FieldsShape::Unit => return None,
                    };
                    Some(format!(
                        "#[automatically_derived] impl{impl_g} ::core::fmt::Display for {name}{ty_g}{disp_where} {{ fn fmt(&self, __f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {{ ::core::fmt::Display::fmt({acc}, __f) }} }}"
                    ))
                }
                AdtKind::Enum if adt.variants.iter().all(|v| v.shape == FieldsShape::Unit) => {
                    let mut arms = String::new();
                    for v in &adt.variants {
                        let _ = writeln!(
                            arms,
                            "            {name}::{} => ::core::fmt::Formatter::write_str(__f, {}),",
                            v.name,
                            quote_str(&v.name)
                        );
                    }
                    Some(format!(
                        "#[automatically_derived] impl{impl_g} ::core::fmt::Display for {name}{ty_g}{where_c} {{ fn fmt(&self, __f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {{ match self {{\n{arms}        }} }} }}"
                    ))
                }
                _ => None,
            }
        }
        DeriveMoreMacro::IsVariant => {
            let vis = if adt.vis.is_empty() { "" } else { &adt.vis };
            let mut methods = String::new();
            for v in &adt.variants {
                let fn_name = format!("is_{}", to_snake_case(&v.name));
                let pat = match v.shape {
                    FieldsShape::Unit => format!("{name}::{}", v.name),
                    FieldsShape::Tuple => format!("{name}::{}(..)", v.name),
                    FieldsShape::Named => format!("{name}::{} {{ .. }}", v.name),
                };
                let _ = writeln!(
                    methods,
                    "    #[inline] {vis} const fn {fn_name}(&self) -> bool {{ ::core::matches!(self, {pat}) }}"
                );
            }
            Some(format!(
                "#[automatically_derived] impl{impl_g} {name}{ty_g}{where_c} {{\n{methods}}}"
            ))
        }
    }
}

// =================================================================================================
// 5. `strum_macros` Comptime Patch (`AsRefStr`, `IntoStaticStr`, `EnumCount`, `Display`)
// =================================================================================================

fn parse_strum_container_rule(attrs: &[RawAttr]) -> Option<RenameRule> {
    let mut rule = RenameRule::None;
    for a in attrs {
        if a.path != "strum" {
            continue;
        }
        let args = a.args.as_deref()?;
        for item in split_meta_items(args) {
            if let Some((k, v)) = item.split_once('=') {
                if k.trim() == "serialize_all" {
                    rule = RenameRule::parse(&unquote_str(v)?)?;
                } else {
                    return None;
                }
            } else {
                return None;
            }
        }
    }
    Some(rule)
}

fn parse_strum_variant_name(attrs: &[RawAttr], fallback_name: &str, rule: RenameRule) -> Option<String> {
    let mut custom = None;
    for a in attrs {
        if a.path != "strum" {
            continue;
        }
        let args = a.args.as_deref()?;
        for item in split_meta_items(args) {
            if let Some((k, v)) = item.split_once('=') {
                if k.trim() == "serialize" || k.trim() == "to_string" {
                    custom = Some(unquote_str(v)?);
                } else {
                    return None;
                }
            } else {
                return None;
            }
        }
    }
    Some(custom.unwrap_or_else(|| rule.apply(fallback_name)))
}

/// The strum derives the patch covers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum StrumMacro {
    AsRefStr,
    IntoStaticStr,
    EnumCount,
    Display,
}

/// What strum's predicate read of an accepted input: each variant's string.
struct StrumPlan {
    adt: ParsedAdt,
    which: StrumMacro,
    names: Vec<String>,
}

/// strum's predicate (module docs' table): an enum, no `#[cfg]` on variants, strum attributes
/// only `serialize_all = "<rule>"` on the enum and `serialize`/`to_string = "..."` on variants.
fn plan_strum(stream: &TokenStream<'_>, macro_name: &str) -> Result<StrumPlan, Declined> {
    let which = match macro_name {
        "AsRefStr" => StrumMacro::AsRefStr,
        "IntoStaticStr" => StrumMacro::IntoStaticStr,
        "EnumCount" => StrumMacro::EnumCount,
        "Display" => StrumMacro::Display,
        _ => return Err(Declined::NotPatched),
    };
    let adt = parse_adt(stream).ok_or(Declined::Unparsed)?;
    if adt.kind != AdtKind::Enum {
        return Err(Declined::Shape);
    }
    if adt.has_cfg_on_members() {
        return Err(Declined::CfgOnMembers);
    }
    let rule = parse_strum_container_rule(&adt.attrs).ok_or(Declined::Attribute)?;
    // EnumCount writes no variant's string, so reads no variant's attributes.
    let mut names = Vec::with_capacity(adt.variants.len());
    if which != StrumMacro::EnumCount {
        for v in &adt.variants {
            names.push(parse_strum_variant_name(&v.attrs, &v.name, rule).ok_or(Declined::Attribute)?);
        }
    }
    Ok(StrumPlan { adt, which, names })
}

/// strum's emitter over an accepted plan (it cannot fail).
fn emit_strum(plan: &StrumPlan) -> String {
    let adt = &plan.adt;
    let name = &adt.name;
    let impl_g = adt.impl_generics(None);
    let ty_g = adt.ty_generics();
    let where_c = adt.where_clause_with_bounds(&[]);

    let mut arms = String::new();
    for (v, s) in adt.variants.iter().zip(plan.names.iter()) {
        let pat = match v.shape {
            FieldsShape::Unit => format!("{name}::{}", v.name),
            FieldsShape::Tuple => format!("{name}::{}(..)", v.name),
            FieldsShape::Named => format!("{name}::{} {{ .. }}", v.name),
        };
        let _ = writeln!(arms, "            {pat} => {},", quote_str(s));
    }

    match plan.which {
        StrumMacro::AsRefStr => format!(
            "#[automatically_derived] impl{impl_g} ::core::convert::AsRef<str> for {name}{ty_g}{where_c} {{ fn as_ref(&self) -> &'static str {{ match self {{\n{arms}        }} }} }}"
        ),
        StrumMacro::IntoStaticStr => format!(
            "#[automatically_derived] impl{impl_g} ::core::convert::From<{name}{ty_g}> for &'static str{where_c} {{ fn from(__v: {name}{ty_g}) -> &'static str {{ match __v {{\n{arms}        }} }} }}\n#[automatically_derived] impl{impl_g} ::core::convert::From<&{name}{ty_g}> for &'static str{where_c} {{ fn from(__v: &{name}{ty_g}) -> &'static str {{ match __v {{\n{arms}        }} }} }}"
        ),
        StrumMacro::Display => format!(
            "#[automatically_derived] impl{impl_g} ::core::fmt::Display for {name}{ty_g}{where_c} {{ fn fmt(&self, __f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {{ ::core::fmt::Formatter::write_str(__f, match self {{\n{arms}        }}) }} }}"
        ),
        StrumMacro::EnumCount => {
            let count = adt.variants.len();
            format!(
                "#[automatically_derived] impl{impl_g} ::strum::EnumCount for {name}{ty_g}{where_c} {{ const COUNT: usize = {count}usize; }}"
            )
        }
    }
}

// =================================================================================================
// 6. `paste` Comptime Patch (`paste! { ... }`)
// =================================================================================================

/// paste's predicate (module docs' table; `$crate`, `crate::` and invisible groups were
/// declined by [`plan`] already): every `[< ... >]` group holds only idents and string or
/// integer literals, each followed by `:lower`/`:upper`/`:snake`/`:camel` modifiers, and pastes
/// to a non-empty word. Its answer: the pasted words, in the order the emitter meets them.
fn plan_paste(stream: &TokenStream<'_>) -> Result<Vec<String>, Declined> {
    let mut pasted = Vec::new();
    collect_paste(stream, 0, stream.tokens().len(), &mut pasted)?;
    Ok(pasted)
}

/// Whether the bracket group `open..=close` is a paste group `[< ... >]`.
fn is_paste_group(stream: &TokenStream<'_>, open: usize, close: usize) -> bool {
    open + 2 < close && is_punct(stream, open + 1, '<') && is_punct(stream, close - 1, '>')
}

/// [`plan_paste`]'s walk over `start..end`: the groups the emitter's walk meets, in its order.
fn collect_paste(stream: &TokenStream<'_>, start: usize, end: usize, pasted: &mut Vec<String>) -> Result<(), Declined> {
    let tokens = stream.tokens();
    let mut i = start;
    while i < end {
        match tokens[i].kind {
            TokenKind::Open(d) => {
                let close = stream.close_of(i).ok_or(Declined::Unparsed)?;
                if matches!(d, Delim::Bracket) && is_paste_group(stream, i, close) {
                    pasted.push(eval_paste_group(stream, i + 2, close - 1).ok_or(Declined::PasteSyntax)?);
                } else {
                    collect_paste(stream, i + 1, close, pasted)?;
                }
                i = close + 1;
            }
            _ => i += 1,
        }
    }
    Ok(())
}

/// paste's emitter over an accepted plan's words; `None` only for a bug (a group met that
/// the plan did not paste, or one it pasted left unmet).
fn emit_paste(stream: &TokenStream<'_>, pasted: &[String]) -> Option<String> {
    let mut out = String::new();
    let mut groups = pasted.iter();
    expand_paste_range(stream, 0, stream.tokens().len(), &mut out, &mut groups)?;
    if groups.next().is_some() {
        return None;
    }
    Some(out)
}

fn expand_paste_range(stream: &TokenStream<'_>, start: usize, end: usize, out: &mut String, groups: &mut core::slice::Iter<'_, String>) -> Option<()> {
    let tokens = stream.tokens();
    let mut i = start;
    let mut prev_joint = false;
    while i < end {
        match tokens[i].kind {
            TokenKind::Open(Delim::Bracket) => {
                let close = stream.close_of(i)?;
                // A paste group `[< ... >]`: its word, pasted by the plan.
                if is_paste_group(stream, i, close) {
                    let pasted = groups.next()?;
                    if !out.is_empty()
                        && !prev_joint
                        && !out.ends_with(['(', '[', '{', '<', ':', '\'', '.', '&', '#', ' '])
                    {
                        out.push(' ');
                    }
                    out.push_str(pasted);
                    prev_joint = false;
                    i = close + 1;
                    continue;
                }
                out.push('[');
                expand_paste_range(stream, i + 1, close, out, groups)?;
                out.push(']');
                prev_joint = false;
                i = close + 1;
            }
            TokenKind::Open(d) => {
                let close = stream.close_of(i)?;
                let (o, c) = match d {
                    Delim::Paren => ('(', ')'),
                    Delim::Brace => ('{', '}'),
                    Delim::Bracket => ('[', ']'),
                    Delim::Invisible => return None,
                };
                out.push(o);
                expand_paste_range(stream, i + 1, close, out, groups)?;
                out.push(c);
                prev_joint = false;
                i = close + 1;
            }
            TokenKind::Close(_) => {
                prev_joint = false;
                i += 1;
            }
            TokenKind::Punct { char: ch, spacing } => {
                if !out.is_empty()
                    && !prev_joint
                    && !matches!(ch, ',' | ';' | ':' | '.' | '>' | '!' | '?')
                    && !out.ends_with(['(', '[', '{', ':', '\'', '<', '&', '#', ' '])
                {
                    out.push(' ');
                }
                out.push(ch);
                if spacing == Spacing::Alone && matches!(ch, ',' | ';') {
                    out.push(' ');
                }
                prev_joint = spacing == Spacing::Joint || matches!(ch, '\'' | '#');
                i += 1;
            }
            TokenKind::Ident { .. } => {
                if !out.is_empty()
                    && !prev_joint
                    && !out.ends_with(['(', '[', '{', '<', ':', '\'', '.', '&', '#', ' '])
                {
                    out.push(' ');
                }
                out.push_str(stream.text_at(i));
                prev_joint = false;
                i += 1;
            }
            TokenKind::Literal { kind, suffix_len, .. } => {
                if !out.is_empty()
                    && !prev_joint
                    && !out.ends_with(['(', '[', '{', '<', ':', '\'', '.', '&', '#', ' '])
                {
                    out.push(' ');
                }
                write_literal(out, kind, stream.text_at(i), suffix_len);
                prev_joint = false;
                i += 1;
            }
        }
    }
    Some(())
}

fn eval_paste_group(stream: &TokenStream<'_>, start: usize, end: usize) -> Option<String> {
    let tokens = stream.tokens();
    let mut out = String::new();
    let mut i = start;
    while i < end {
        let mut part = match tokens[i].kind {
            TokenKind::Ident { .. } => stream.text_at(i).strip_prefix("r#").unwrap_or(stream.text_at(i)).to_owned(),
            TokenKind::Literal { kind, .. } => {
                let t = stream.text_at(i);
                match kind {
                    LitKind::Str | LitKind::StrRaw(_) | LitKind::DocStrRaw(_) => t.to_owned(),
                    LitKind::Integer => t.to_owned(),
                    _ => return None,
                }
            }
            _ => return None, // other paste syntax (like nested groups): declined
        };
        i += 1;
        // Apply `:modifier` chain (`:lower`, `:upper`, `:snake`, `:camel`).
        while i + 1 < end && is_punct(stream, i, ':') && is_any_ident(stream, i + 1) {
            match stream.text_at(i + 1) {
                "lower" => part = part.to_ascii_lowercase(),
                "upper" => part = part.to_ascii_uppercase(),
                "snake" => part = to_snake_case(&part),
                "camel" => part = to_pascal_case(&part),
                _ => return None,
            }
            i += 2;
        }
        out.push_str(&part);
    }
    if out.is_empty() {
        return None;
    }
    Some(out)
}

// =================================================================================================
// Unit Tests (Including Live `rustc` Compilation & Execution Proof!)
// =================================================================================================

#[cfg(test)]
mod tests {
    use blaze_expand::{Edition, ProcCall, ProcKind, lex};
    use blaze_own::testing::heap;

    use super::*;

    fn expand_code(krate: &str, kind: ProcKind, mac: &str, input: &str) -> Option<String> {
        let alloc = heap().alloc();
        let stream = lex(input, Edition::E2021, alloc).expect("test input lexes");
        let call = ProcCall {
            kind,
            input: &stream,
            attr_args: None,
            file: Ok("/workspace/src/lib.rs"),
            call_path: blaze_expand::CallPath::Written,
        };
        // `None`: the predicate declined (the real macro's input). A patch bug fails the test.
        match route(krate, kind, mac, &call, Edition::E2021, alloc) {
            Ok(Route::Patch(prod)) => Some(render_tokens(&prod.tokens, 0, prod.tokens.len())),
            Ok(Route::Real(_)) => None,
            Err(bug) => panic!("{bug}"),
        }
    }

    /// The predicate's reason for `input`, or `None` when it accepts.
    fn declined(krate: &str, kind: ProcKind, mac: &str, input: &str) -> Option<Declined> {
        let stream = lex(input, Edition::E2021, heap().alloc()).expect("test input lexes");
        plan(krate, kind, mac, &stream).err()
    }

    /// The route is decided once, by the predicate alone: each declined input below names its
    /// reason before any emitter runs, and an accepted one is expanded by the patch with no
    /// second route. The control: the same macro on a covered input is accepted (so the
    /// decline is the input's shape, not the macro). A patch whose emitter fails after the
    /// predicate accepted is a `PatchBug`, never `Route::Real`: shown by planting a plan the
    /// emitter cannot write (a paste plan with one word too few).
    #[test]
    fn the_route_is_decided_by_the_predicate_and_a_patch_failure_is_a_bug() {
        let d = ProcKind::Derive;
        let cases: [(&str, ProcKind, &str, &str, Declined); 12] = [
            ("serde_derive", d, "Serialize", "pub struct S<T>(T, $crate::X);", Declined::HygieneSensitive),
            ("serde_derive", d, "Serialize", "pub union U { a: u32 }", Declined::Unparsed),
            ("serde_derive", d, "Serialize", "pub struct S { #[cfg(x)] a: u32 }", Declined::CfgOnMembers),
            ("serde_derive", d, "Serialize", "#[serde(tag = \"t\")] pub enum E { A { x: u32 } }", Declined::Attribute),
            ("serde_derive", d, "Deserialize", "pub struct S<'a> { a: &'a str }", Declined::Generics),
            ("serde_derive", d, "Deserialize", "pub enum E { A { x: u32 } }", Declined::Shape),
            ("thiserror_impl", d, "Error", "#[error(\"x\")] pub struct E { source: Box<dyn std::error::Error> }", Declined::FieldType),
            ("thiserror_impl", d, "Error", "#[error(\"{0:?}\")] pub struct E(u32);", Declined::Format),
            ("bytemuck_derive", d, "Pod", "pub struct P { a: u32 }", Declined::Attribute),
            ("derive_more", d, "Deref", "pub struct Two(u32, u32);", Declined::Shape),
            ("strum_macros", d, "AsRefStr", "pub struct NotEnum;", Declined::Shape),
            ("paste", ProcKind::FnLike, "paste", "fn [<a {b}>]() {}", Declined::PasteSyntax),
        ];
        for (krate, kind, mac, input, want) in cases {
            assert_eq!(declined(krate, kind, mac, input), Some(want), "{krate}::{mac} on {input}");
            assert!(expand_code(krate, kind, mac, input).is_none(), "declined means the real macro's: {input}");
        }
        assert_eq!(declined("serde_derive", d, "Flatten", "pub struct S;"), Some(Declined::NotPatched));
        // The control: covered inputs of the same macros are accepted.
        assert_eq!(declined("serde_derive", d, "Deserialize", "pub enum E { A, B(u32) }"), None);
        assert_eq!(declined("derive_more", d, "Deref", "pub struct One(u32);"), None);
        assert_eq!(declined("paste", ProcKind::FnLike, "paste", "fn [<a b:upper>]() {}"), None);

        // An accepted plan whose emitter cannot finish is a bug, not a decline.
        let stream = lex("fn [<a b>]() {} fn [<c d>]() {}", Edition::E2021, heap().alloc()).expect("lexes");
        let mut planned = plan("paste", ProcKind::FnLike, "paste", &stream).expect("accepted");
        let Planned::Paste(words) = &mut planned.what else { panic!("a paste plan") };
        assert_eq!(words.len(), 2);
        words.pop();
        assert!(emit(&planned, &stream).is_none(), "the planted plan cannot be written");
    }

    #[test]
    fn serde_derive_structs_enums_attrs_and_exotic_fallback() {
        // 1. Struct with rename_all + default + skip + generic
        let item = r#"
            #[serde(rename_all = "camelCase", deny_unknown_fields)]
            pub struct User<T> {
                pub user_id: u64,
                #[serde(rename = "fullName")]
                pub name: String,
                #[serde(default)]
                pub score: T,
                #[serde(skip)]
                pub cached: bool,
            }
        "#;
        let ser = expand_code("serde_derive", ProcKind::Derive, "Serialize", item)
            .expect("Serialize expands at comptime");
        assert!(ser.contains("serialize_struct"));
        assert!(ser.contains("\"userId\""));
        assert!(ser.contains("\"fullName\""));
        assert!(!ser.contains("\"cached\""));

        let de = expand_code("serde_derive", ProcKind::Derive, "Deserialize", item)
            .expect("Deserialize expands at comptime");
        assert!(de.contains("deserialize_struct"));
        assert!(de.contains("unknown_field"));
        assert!(de.contains("\"userId\""));
        assert!(de.contains("\"fullName\""));

        // 2. Transparent newtype struct
        let trans = "#[serde(transparent)] pub struct Wrapper(pub u32);";
        let ser_t = expand_code("serde_derive", ProcKind::Derive, "Serialize", trans).unwrap();
        let de_t = expand_code("serde_derive", ProcKind::Derive, "Deserialize", trans).unwrap();
        assert!(ser_t.contains("&self.0"));
        assert!(de_t.contains("Wrapper(__v)"));

        // 3. Externally tagged enum
        let en = r#"
            #[serde(rename_all = "snake_case")]
            pub enum Event {
                Ping,
                Payload(u64),
            }
        "#;
        let ser_e = expand_code("serde_derive", ProcKind::Derive, "Serialize", en).unwrap();
        let de_e = expand_code("serde_derive", ProcKind::Derive, "Deserialize", en).unwrap();
        assert!(ser_e.contains("\"ping\""));
        assert!(ser_e.contains("\"payload\""));
        assert!(de_e.contains("deserialize_enum"));

        // 4. Exotic serde attribute: declined by the predicate (the real macro's).
        let exotic = r#"
            #[serde(tag = "type")]
            pub enum Tagged { A { x: u32 } }
        "#;
        assert!(expand_code("serde_derive", ProcKind::Derive, "Serialize", exotic).is_none());
        assert!(expand_code("serde_derive", ProcKind::Derive, "Deserialize", exotic).is_none());

        // 5. Lifetimes on Deserialize cleanly fall back to serde_derive!
        let borrowed = "pub struct Borrowed<'a> { pub s: &'a str }";
        assert!(expand_code("serde_derive", ProcKind::Derive, "Serialize", borrowed).is_some());
        assert!(expand_code("serde_derive", ProcKind::Derive, "Deserialize", borrowed).is_none());
    }

    #[test]
    fn serde_missing_field_uses_missing_field_deserializer() {
        let item = r#"
            pub struct ReleaseBinary {
                pub url: String,
                pub sha256: String,
                pub signature: Option<String>,
            }
        "#;
        let de = expand_code("serde_derive", ProcKind::Derive, "Deserialize", item)
            .expect("Deserialize expands at comptime");
        assert!(de.contains("struct __MissingFieldDeserializer"), "must emit __MissingFieldDeserializer:\n{de}");
        assert!(de.contains("fn deserialize_option"), "must implement deserialize_option:\n{de}");
        assert!(de.contains("visit_none"), "deserialize_option must call visit_none:\n{de}");
        assert!(de.contains("fn deserialize_u128"), "must forward deserialize_u128 to deserialize_any:\n{de}");
        assert!(de.contains("__missing_field"), "visit_map must route missing fields through __missing_field:\n{de}");
        assert!(
            !de.contains("return :: core :: result :: Result :: Err (_serde :: de :: Error :: missing_field"),
            "visit_map must not bypass MissingFieldDeserializer with unconditional missing_field error:\n{de}"
        );

        let defaulted = r#"
            #[serde(default)]
            pub struct AllDefaulted {
                pub a: u32,
                pub b: Option<String>,
            }
        "#;
        let de_def = expand_code("serde_derive", ProcKind::Derive, "Deserialize", defaulted)
            .expect("Deserialize with #[serde(default)] expands");
        assert!(
            !de_def.contains("__MissingFieldDeserializer"),
            "structs with #[serde(default)] need not emit __MissingFieldDeserializer:\n{de_def}"
        );
    }

    #[test]
    fn comptime_patch_previous_version_is_distinct() {
        assert_ne!(
            COMPTIME_PATCH_VERSION,
            b"blaze-comptime-patch-v4",
            "v5 expansion unwraps Option<E> source fields in thiserror_impl and must not share v4's digest domain"
        );
        assert_eq!(COMPTIME_PATCH_VERSION, b"blaze-comptime-patch-v5");
    }

    #[test]
    fn serde_deserialize_field_and_variant_visitors_support_u64_and_bytes() {
        let enum_item = r#"
            pub enum StaticFileSegment {
                Headers,
                Transactions,
                Receipts,
            }
        "#;
        let enum_de = expand_code("serde_derive", ProcKind::Derive, "Deserialize", enum_item)
            .expect("enum Deserialize expands");
        assert!(
            enum_de.contains("fn visit_u64 <__E>(self, __v: u64)")
                && enum_de.contains("0u64 =>::core::result::Result::Ok(__Field::__v0)")
                && enum_de.contains("1u64 =>::core::result::Result::Ok(__Field::__v1)")
                && enum_de.contains("2u64 =>::core::result::Result::Ok(__Field::__v2)")
                && enum_de.contains("variant index 0 <= i < 3"),
            "enum __FieldVisitor must implement visit_u64 for binary deserializers (e.g. bincode):\n{enum_de}"
        );
        assert!(
            enum_de.contains("fn visit_bytes <__E>(self, __v:& [u8])")
                && enum_de.contains("b\"Headers\" =>::core::result::Result::Ok(__Field::__v0)"),
            "enum __FieldVisitor must implement visit_bytes:\n{enum_de}"
        );

        let struct_item = r#"
            #[serde(deny_unknown_fields)]
            pub struct SegmentRange {
                pub start: u64,
                pub end: u64,
            }
        "#;
        let struct_de = expand_code("serde_derive", ProcKind::Derive, "Deserialize", struct_item)
            .expect("struct Deserialize expands");
        assert!(
            struct_de.contains("fn visit_u64 <__E>(self, __v: u64)")
                && struct_de.contains("0u64 =>::core::result::Result::Ok(__Field::__f0)")
                && struct_de.contains("1u64 =>::core::result::Result::Ok(__Field::__f1)")
                && struct_de.contains("field index 0 <= i < 2"),
            "struct __FieldVisitor must implement visit_u64:\n{struct_de}"
        );
        assert!(
            struct_de.contains("fn visit_bytes <__E>(self, __v:& [u8])")
                && struct_de.contains("b\"start\" =>::core::result::Result::Ok(__Field::__f0)"),
            "struct __FieldVisitor must implement visit_bytes:\n{struct_de}"
        );
    }

    #[test]
    fn bytemuck_thiserror_derive_more_strum_and_paste_expand_cleanly() {
        // bytemuck_derive
        let pod_item = "#[repr(C)] #[derive(Clone, Copy)] pub struct Header { pub a: u32, pub b: u32 }";
        let pod = expand_code("bytemuck_derive", ProcKind::Derive, "Pod", pod_item).unwrap();
        assert!(pod.contains("unsafe impl ::bytemuck::Pod for Header"));
        assert!(pod.contains("size_of::<Header>()"));

        // thiserror_impl
        let err_item = r#"
            #[derive(Debug)]
            pub enum MyErr {
                #[error("missing item {0}")]
                Missing(u32),
                #[error("io failed")]
                Io(#[from] std::io::Error),
                #[error(transparent)]
                Other(std::fmt::Error),
            }
        "#;
        let err_exp = expand_code("thiserror-impl", ProcKind::Derive, "Error", err_item).unwrap();
        assert!(err_exp.contains("impl ::core::fmt::Display for MyErr"));
        assert!(err_exp.contains("impl ::core::error::Error for MyErr"));
        assert!(err_exp.contains("::core::convert::From") && err_exp.contains("std::io::Error") && err_exp.contains("for MyErr"));

        // derive_more
        let dm_item = "pub struct UserId(pub u64);";
        let dm_from = expand_code("derive_more", ProcKind::Derive, "From", dm_item).unwrap();
        assert!(dm_from.contains("::core::convert::From") && dm_from.contains("u64"));
        assert!(expand_code("derive_more", ProcKind::Derive, "Deref", dm_item).unwrap().contains("type Target = u64"));
        assert!(expand_code("derive_more", ProcKind::Derive, "Constructor", dm_item).unwrap().contains("pub const fn new"));

        let dm_enum = "pub enum State { Idle, ActiveNow(u32) }";
        let is_v = expand_code("derive_more_impl", ProcKind::Derive, "IsVariant", dm_enum).unwrap();
        assert!(is_v.contains("pub const fn is_idle"));
        assert!(is_v.contains("pub const fn is_active_now"));

        // strum_macros
        let strum_item = r#"
            #[strum(serialize_all = "kebab-case")]
            pub enum Color {
                DarkRed,
                #[strum(serialize = "ocean")]
                DeepBlue,
            }
        "#;
        let s_ref = expand_code("strum_macros", ProcKind::Derive, "AsRefStr", strum_item).unwrap();
        assert!(s_ref.contains("\"dark-red\""));
        assert!(s_ref.contains("\"ocean\""));
        let s_cnt = expand_code("strum_macros", ProcKind::Derive, "EnumCount", strum_item).unwrap();
        assert!(s_cnt.contains("const COUNT: usize = 2usize"));

        // paste!
        let p = expand_code("paste", ProcKind::FnLike, "paste", "fn [<get_ FooBar:snake>]() -> u32 { 42 }").unwrap();
        assert!(p.contains("fn get_foo_bar"), "got: {p}");
    }

    #[test]
    fn thiserror_option_source_fields_and_declines() {
        // 1. Struct with explicit `#[source] Option<E>` (matches sqlx-core ResolveError).
        let resolve_err = r#"
            #[derive(Debug)]
            #[error("{message}")]
            pub struct ResolveError {
                message: String,
                #[source]
                source: Option<io::Error>,
            }
        "#;
        let exp = expand_code("thiserror-impl", ProcKind::Derive, "Error", resolve_err)
            .expect("struct explicit #[source] Option<E> expands");
        assert!(
            exp.contains("match (&self.source).as_ref()")
                && exp.contains("::core::option::Option::Some(__e) =>::core::option::Option::Some(__e as &(dyn ::core::error::Error + 'static))"),
            "must unwrap Option<E> via .as_ref() instead of casting &Option<E>:\n{exp}"
        );
        assert!(
            !exp.contains("&self.source as &(dyn"),
            "must not cast &Option<E> directly to &dyn Error:\n{exp}"
        );

        // 2. Struct with implicit `source: Option<E>` (no `#[source]` attr).
        let implicit_err = r#"
            #[derive(Debug)]
            #[error("{message}")]
            pub struct ImplicitErr {
                message: String,
                source: Option<std::io::Error>,
            }
        "#;
        let exp_imp = expand_code("thiserror_impl", ProcKind::Derive, "Error", implicit_err)
            .expect("struct implicit source: Option<E> expands");
        assert!(
            exp_imp.contains("match (&self.source).as_ref()"),
            "implicit source: Option<E> must unwrap Option:\n{exp_imp}"
        );

        // 3. Tuple struct with `#[source] Option<E>`.
        let tuple_err = r#"
            #[derive(Debug)]
            #[error("wrapped")]
            pub struct TupleOptErr(#[source] Option<std::io::Error>);
        "#;
        let exp_tup = expand_code("thiserror_impl", ProcKind::Derive, "Error", tuple_err)
            .expect("tuple struct #[source] Option<E> expands");
        assert!(
            exp_tup.contains("match (&self.0).as_ref()"),
            "tuple struct #[source] Option<E> must unwrap &self.0:\n{exp_tup}"
        );

        // 4. Enum with named explicit `#[source]`, named implicit `source`, tuple `#[source]`,
        //    and qualified `core::option::Option` / `::core::option::Option` / `std::option::Option`.
        let enum_opt = r#"
            #[derive(Debug)]
            pub enum OptEnumErr {
                #[error("named {msg}")]
                Named {
                    msg: String,
                    #[source]
                    cause: core::option::Option<std::io::Error>,
                },
                #[error("implicit")]
                Implicit {
                    source: ::core::option::Option<std::io::Error>,
                },
                #[error("tuple")]
                Tuple(#[source] std::option::Option<std::io::Error>),
                #[error("abs")]
                Abs(#[source] ::std::option::Option<std::io::Error>),
                #[error("none")]
                Empty,
            }
        "#;
        let exp_enum = expand_code("thiserror_impl", ProcKind::Derive, "Error", enum_opt)
            .expect("enum Option<E> source variants expand");
        assert!(
            exp_enum.contains("match __f1.as_ref()")
                && exp_enum.contains("match __f0.as_ref()"),
            "enum variants must unwrap Option<E> via __fN.as_ref():\n{exp_enum}"
        );
        assert!(
            !exp_enum.contains("__f0 as &(dyn") && !exp_enum.contains("__f1 as &(dyn"),
            "enum variants must not cast &Option<E> directly:\n{exp_enum}"
        );

        // 5. Explicit `#[source]` takes precedence over a later field named `source`.
        let prec_err = r#"
            #[derive(Debug)]
            #[error("prec")]
            pub struct PrecErr {
                #[source]
                cause: Option<std::io::Error>,
                source: String,
            }
        "#;
        let exp_prec = expand_code("thiserror_impl", ProcKind::Derive, "Error", prec_err)
            .expect("explicit #[source] before field named source expands");
        assert!(
            exp_prec.contains("match (&self.cause).as_ref()")
                && !exp_prec.contains("&self.source"),
            "explicit #[source] must beat later implicit `source` field:\n{exp_prec}"
        );

        // 6. Helper unit checks directly on lexed tokens: Unicode paths, literals inside
        //    qualified paths, braced macros, non-Option types, and const/lifetime args.
        let alloc = heap().alloc();
        let opt_inner = |src: &str| -> Option<String> {
            let stream = lex(src, Edition::E2021, alloc).unwrap();
            let (s, e) = option_inner_range(&stream, 0, stream.len())?;
            Some(render_tokens(&stream, s, e))
        };
        assert_eq!(opt_inner("Option<io::Error>").as_deref(), Some("io::Error"));
        assert_eq!(opt_inner("core::option::Option<Foo<A, B>>").as_deref(), Some("Foo <A, B>"));
        assert_eq!(opt_inner("::std::option::Option<E,>").as_deref(), Some("E"));
        assert_eq!(opt_inner("Option<&'static io::Error>").as_deref(), Some("&'static io::Error"));
        assert_eq!(opt_inner("Option<r#Error>").as_deref(), Some("r#Error"));
        assert_eq!(opt_inner("Option<r#true>").as_deref(), Some("r#true"));
        assert_eq!(opt_inner("módulo::Option<std::io::Error>").as_deref(), Some("std::io::Error"));
        assert_eq!(opt_inner("<Provider as Factory>::Option<io::Error>").as_deref(), Some("io::Error"));
        assert_eq!(opt_inner("<Provider<'>'> as Factory>::Option<std::io::Error>").as_deref(), Some("std::io::Error"));
        assert_eq!(opt_inner("<Foo<A, B> as Bar<C>>::sub::Option<E>").as_deref(), Some("E"));
        assert_eq!(opt_inner("Outer<T>::Option<E>").as_deref(), Some("E"));
        assert_eq!(opt_inner("Option<error_ty! { A, B }>").as_deref(), Some("error_ty! {A, B}"));
        assert_eq!(opt_inner("Option<error_ty! { A = 1, B = 2 }>").as_deref(), Some("error_ty! {A = 1, B = 2}"));
        assert_eq!(opt_inner("Box<Option<io::Error>>"), None);
        assert_eq!(opt_inner("&Option<io::Error>"), None);
        assert_eq!(opt_inner("MyOption<io::Error>"), None);
        assert_eq!(opt_inner("<Provider as Factory>::MyOption<io::Error>"), None);
        assert_eq!(opt_inner("Option<A, B>"), None);
        assert_eq!(opt_inner("fn() -> Option<io::Error>"), None);
        assert_eq!(opt_inner("Option<3>"), None);
        assert_eq!(opt_inner("Option<-1>"), None);
        assert_eq!(opt_inner("Option<{ 1 + 1 }>"), None);
        assert_eq!(opt_inner("Option<true>"), None);
        assert_eq!(opt_inner("Option<false>"), None);
        assert_eq!(opt_inner("Option<'a>"), None);
        assert_eq!(opt_inner("Option<'c'>"), None);
        assert_eq!(opt_inner("Option<\"x\">"), None);
        assert_eq!(opt_inner("Option<b\"x\">"), None);
        assert_eq!(opt_inner("Option<b'x'>"), None);
        assert_eq!(opt_inner("Option<c\"x\">"), None);
        assert_eq!(opt_inner("Option<r#\"x\"#>"), None);

        // 6a. Unicode module path and char literal `'>'` inside qualified path expand directly.
        let unicode_opt = r#"#[derive(Debug)] #[error("unicode")] pub struct UnicodeOpt { #[source] source: módulo::Option<std::io::Error> }"#;
        let exp_unicode = expand_code("thiserror_impl", ProcKind::Derive, "Error", unicode_opt)
            .expect("Unicode module path Option expands directly");
        assert!(
            exp_unicode.contains("match (&self.source).as_ref()"),
            "módulo::Option<E> must unwrap via .as_ref():\n{exp_unicode}"
        );
        let lit_qpath_opt = r#"#[derive(Debug)] #[error("lit qpath")] pub struct LitQPathOpt { #[source] source: <Provider<'>'> as Factory>::Option<std::io::Error> }"#;
        let exp_lit_qpath = expand_code("thiserror_impl", ProcKind::Derive, "Error", lit_qpath_opt)
            .expect("qualified path with '>' literal expands directly");
        assert!(
            exp_lit_qpath.contains("match (&self.source).as_ref()"),
            "<Provider<'>'> as Factory>::Option<E> must unwrap via .as_ref():\n{exp_lit_qpath}"
        );

        // 6b. Custom `struct Option<const N: usize>` used as `#[source]` / `#[from]` must NOT
        //     be unwrapped as `core::option::Option`.
        let const_opt_err = r#"
            #[derive(Debug)]
            #[error("const opt")]
            pub struct ConstOptErr {
                #[from]
                source: Option<3>,
            }
        "#;
        let exp_const_opt = expand_code("thiserror_impl", ProcKind::Derive, "Error", const_opt_err)
            .expect("const-generic Option<3> expands as a plain error type");
        assert!(
            exp_const_opt.contains("::core::convert::From <Option <3>> for ConstOptErr")
                && exp_const_opt.contains("::core::option::Option::Some(&self.source as &(dyn ::core::error::Error + 'static))")
                && !exp_const_opt.contains(".as_ref()"),
            "Option<3> must not be unwrapped as Option:\n{exp_const_opt}"
        );

        // 6c. Reference-valued sources (`&'static E` and `Option<&'static E>`, `#[source]` & `#[from]`)
        //     expand directly because `core::error::Error` is implemented for `&T`.
        let ref_src = r#"#[derive(Debug)] #[error("ref")] pub struct RefSrc { #[source] source: &'static std::io::Error }"#;
        let exp_ref_src = expand_code("thiserror_impl", ProcKind::Derive, "Error", ref_src)
            .expect("&'static E source expands directly");
        assert!(
            exp_ref_src.contains("::core::option::Option::Some(&self.source as &(dyn ::core::error::Error + 'static))"),
            "direct &'static E source must cast &self.source:\n{exp_ref_src}"
        );
        let opt_ref_src = r#"#[derive(Debug)] #[error("opt ref")] pub struct OptRefSrc { #[source] source: Option<&'static std::io::Error> }"#;
        let exp_opt_ref = expand_code("thiserror_impl", ProcKind::Derive, "Error", opt_ref_src)
            .expect("Option<&'static E> source expands directly");
        assert!(
            exp_opt_ref.contains("match (&self.source).as_ref()"),
            "Option<&'static E> source must unwrap via .as_ref():\n{exp_opt_ref}"
        );
        let from_opt_ref = r#"#[derive(Debug)] #[error("from opt ref")] pub struct FromOptRef { #[from] source: Option<&'static std::io::Error> }"#;
        let exp_from_opt_ref = expand_code("thiserror_impl", ProcKind::Derive, "Error", from_opt_ref)
            .expect("#[from] Option<&'static E> expands directly");
        assert!(
            exp_from_opt_ref.contains("::core::convert::From <&'static std::io::Error> for FromOptRef")
                && exp_from_opt_ref.contains("match (&self.source).as_ref()"),
            "#[from] Option<&'static E> must impl From<&'static E> and unwrap source():\n{exp_from_opt_ref}"
        );

        // 7. `#[from] Option<E>` expands directly (wrapping `Some(__source)` in `From<E>`
        //    and unwrapping via `.as_ref()` in `Error::source`) for structs and enums.
        let from_opt_named = r#"
            #[derive(Debug)]
            #[error("from named")]
            pub struct FromOptNamed {
                #[from]
                source: Option<std::io::Error>,
            }
        "#;
        let exp_from_named = expand_code("thiserror_impl", ProcKind::Derive, "Error", from_opt_named)
            .expect("struct #[from] Option<E> expands");
        assert!(
            exp_from_named.contains("::core::convert::From <std::io::Error> for FromOptNamed")
                && exp_from_named.contains("FromOptNamed {source: ::core::option::Option::Some(__source)}")
                && exp_from_named.contains("match (&self.source).as_ref()"),
            "struct #[from] Option<E> must impl From<E> wrapping Some and unwrap source():\n{exp_from_named}"
        );

        let from_opt_tuple = r#"
            #[derive(Debug)]
            #[error("from tuple")]
            pub struct FromOptTuple(#[from] core::option::Option<std::io::Error>);
        "#;
        let exp_from_tuple = expand_code("thiserror_impl", ProcKind::Derive, "Error", from_opt_tuple)
            .expect("tuple struct #[from] Option<E> expands");
        assert!(
            exp_from_tuple.contains("::core::convert::From <std::io::Error> for FromOptTuple")
                && exp_from_tuple.contains("FromOptTuple(::core::option::Option::Some(__source))")
                && exp_from_tuple.contains("match (&self.0).as_ref()"),
            "tuple struct #[from] Option<E> must impl From<E> wrapping Some and unwrap source():\n{exp_from_tuple}"
        );

        let from_opt_enum = r#"
            #[derive(Debug)]
            pub enum FromOptEnum {
                #[error("io")]
                Io { #[from] source: Option<std::io::Error> },
                #[error("fmt")]
                Fmt(#[from] std::option::Option<std::fmt::Error>),
            }
        "#;
        let exp_from_enum = expand_code("thiserror_impl", ProcKind::Derive, "Error", from_opt_enum)
            .expect("enum #[from] Option<E> expands");
        assert!(
            exp_from_enum.contains("::core::convert::From <std::io::Error> for FromOptEnum")
                && exp_from_enum.contains("FromOptEnum::Io {source: ::core::option::Option::Some(__source)}")
                && exp_from_enum.contains("::core::convert::From <std::fmt::Error> for FromOptEnum")
                && exp_from_enum.contains("FromOptEnum::Fmt(::core::option::Option::Some(__source))")
                && exp_from_enum.contains("match __f0.as_ref()"),
            "enum #[from] Option<E> must impl From<E> wrapping Some and unwrap source():\n{exp_from_enum}"
        );

        // 8. Transparent custom `Option`, nested `Option<Option<E>>`, qualified assoc `Option`,
        //    and braced macro arg inside `Option<...>` all expand directly on the comptime path.
        let trans_opt = r#"#[derive(Debug)] #[error(transparent)] pub struct TransOpt(Option<Leaf>);"#;
        let exp_trans = expand_code("thiserror_impl", ProcKind::Derive, "Error", trans_opt)
            .expect("#[error(transparent)] wrapping custom Option expands directly");
        assert!(
            exp_trans.contains("::core::error::Error::source(&self.0)"),
            "transparent custom Option must delegate directly to Error::source(&self.0):\n{exp_trans}"
        );

        let nested_opt = r#"#[derive(Debug)] #[error("nested")] pub struct NestedOpt { #[source] source: Option<CustomOpt::Option<Leaf>> }"#;
        let exp_nested = expand_code("thiserror_impl", ProcKind::Derive, "Error", nested_opt)
            .expect("nested Option<CustomOpt::Option<Leaf>> expands directly");
        assert!(
            exp_nested.contains("match (&self.source).as_ref()"),
            "nested Option must unwrap only outer Option layer:\n{exp_nested}"
        );

        let qpath_opt = r#"#[derive(Debug)] #[error("qpath")] pub struct QPathOpt { #[source] source: <Provider as Factory>::Option<std::io::Error> }"#;
        let exp_qpath = expand_code("thiserror_impl", ProcKind::Derive, "Error", qpath_opt)
            .expect("qualified associated-type Option expands directly");
        assert!(
            exp_qpath.contains("match (&self.source).as_ref()"),
            "qualified associated-type Option must unwrap via .as_ref():\n{exp_qpath}"
        );

        let braced_macro_opt = r#"#[derive(Debug)] #[error("macro")] pub struct MacroOpt { #[source] source: Option<error_ty! { A, B }> }"#;
        let exp_macro = expand_code("thiserror_impl", ProcKind::Derive, "Error", braced_macro_opt)
            .expect("Option<error_ty! { A, B }> expands directly");
        assert!(
            exp_macro.contains("match (&self.source).as_ref()"),
            "Option with braced macro arg must unwrap via .as_ref():\n{exp_macro}"
        );

        // 9. Declined by the predicate, so the real `thiserror-impl` runs them:
        //    - `Option<Box<dyn Error>>` / `Option<&'static dyn Error>`
        //    - `#[error(transparent)]` with invalid `#[source]`
        let declined_inputs = [
            (r#"#[derive(Debug)] #[error("dyn")] pub struct DynOpt { #[source] source: Option<Box<dyn std::error::Error + Send + Sync>> }"#, Declined::FieldType),
            (r#"#[derive(Debug)] #[error("dyn ref")] pub struct DynRefOpt { #[source] source: Option<&'static dyn std::error::Error> }"#, Declined::FieldType),
            (r#"#[derive(Debug)] #[error(transparent)] pub struct TransWithSource(#[source] std::io::Error);"#, Declined::Attribute),
        ];
        for (src, why) in declined_inputs {
            assert_eq!(declined("thiserror_impl", ProcKind::Derive, "Error", src), Some(why), "{src}");
            assert!(
                expand_code("thiserror_impl", ProcKind::Derive, "Error", src).is_none(),
                "expected the predicate to decline (real thiserror-impl) for:\n{src}"
            );
        }
    }

    /// The patch's expansions, written into one program with the items they derive for and a
    /// `main` that uses them, parse as Rust items with no syntax error (blaze's own outline,
    /// every body parsed). That they also type-check and run as `main` asserts is proved where
    /// blaze's front end can check them, not here: this crate cannot depend on it (the program
    /// and its asserts are the fixture; no rustc runs, rule 1).
    #[test]
    fn generated_expansions_parse_as_items() {
        let alloc = heap().alloc();
        let expand_raw = |krate: &str, kind: ProcKind, mac: &str, src: &str| -> String {
            let stream = lex(src, Edition::E2021, alloc).unwrap();
            let call = ProcCall {
                kind,
                input: &stream,
                attr_args: None,
                file: Ok("/workspace/src/lib.rs"),
                call_path: blaze_expand::CallPath::Written,
            };
            let Ok(Route::Patch(prod)) = route(krate, kind, mac, &call, Edition::E2021, alloc) else {
                panic!("expected comptime patch expansion for {krate}::{mac}");
            };
            render_tokens(&prod.tokens, 0, prod.tokens.len())
        };

        let dm_struct = "pub struct Port(pub u16);";
        let dm_from = expand_raw("derive_more", ProcKind::Derive, "From", dm_struct);
        let dm_deref = expand_raw("derive_more", ProcKind::Derive, "Deref", dm_struct);
        let dm_ctor = expand_raw("derive_more", ProcKind::Derive, "Constructor", dm_struct);
        let dm_disp = expand_raw("derive_more", ProcKind::Derive, "Display", dm_struct);

        let err_enum_def = "
            #[derive(Debug)]
            pub enum AppErr {
                Missing(u32),
                BadKey { key: &'static str },
            }
        ";
        let err_enum_annotated = r#"
            #[derive(Debug)]
            pub enum AppErr {
                #[error("missing {0}")]
                Missing(u32),
                #[error("bad key {key}")]
                BadKey { key: &'static str },
            }
        "#;
        let err_impl = expand_raw("thiserror_impl", ProcKind::Derive, "Error", err_enum_annotated);

        let strum_def = "pub enum Kind { FastPath, SlowFallback }";
        let strum_annotated = r#"
            #[strum(serialize_all = "kebab-case")]
            pub enum Kind { FastPath, SlowFallback }
        "#;
        let strum_as_ref = expand_raw("strum_macros", ProcKind::Derive, "AsRefStr", strum_annotated);
        let strum_into_str = expand_raw("strum_macros", ProcKind::Derive, "IntoStaticStr", strum_annotated);
        let is_var = expand_raw("derive_more", ProcKind::Derive, "IsVariant", strum_def);

        let pasted = expand_raw("paste", ProcKind::FnLike, "paste", "fn [<compute_ Answer:snake>]() -> u32 { 42 }");

        let serde_bin_def = "pub struct ReleaseBinary { pub url: String, pub signature: Option<String> }";
        let serde_bin_annotated = r#"#[serde(crate = "mini_serde")] pub struct ReleaseBinary { pub url: String, pub signature: Option<String> }"#;
        let serde_bin_de = expand_raw("serde_derive", ProcKind::Derive, "Deserialize", serde_bin_annotated);

        let serde_env_def = "pub struct Envelope<T> { pub payload: Option<T>, pub count: u128 }";
        let serde_env_annotated = r#"#[serde(crate = "mini_serde")] pub struct Envelope<T> { pub payload: Option<T>, pub count: u128 }"#;
        let serde_env_de = expand_raw("serde_derive", ProcKind::Derive, "Deserialize", serde_env_annotated);

        let program = format!(
            r#"
mod mini_serde {{
    pub mod de {{
        #[derive(Debug, PartialEq, Eq)]
        pub enum ErrKind {{
            Missing(&'static str),
            Dup(&'static str),
            Other,
        }}
        pub trait Error: Sized {{
            fn missing_field(field: &'static str) -> Self;
            fn duplicate_field(field: &'static str) -> Self;
            fn invalid_length(_len: usize, _exp: &dyn core::fmt::Display) -> Self;
            fn custom<T: core::fmt::Display>(_msg: T) -> Self;
        }}
        impl Error for ErrKind {{
            fn missing_field(field: &'static str) -> Self {{ ErrKind::Missing(field) }}
            fn duplicate_field(field: &'static str) -> Self {{ ErrKind::Dup(field) }}
            fn invalid_length(_len: usize, _exp: &dyn core::fmt::Display) -> Self {{ ErrKind::Other }}
            fn custom<T: core::fmt::Display>(_msg: T) -> Self {{ ErrKind::Other }}
        }}
        pub trait Visitor<'de>: Sized {{
            type Value;
            fn expecting(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result;
            fn visit_u64<E: Error>(self, _v: u64) -> Result<Self::Value, E> {{ Err(E::custom("u64")) }}
            fn visit_str<E: Error>(self, _v: &str) -> Result<Self::Value, E> {{ Err(E::custom("str")) }}
            fn visit_bytes<E: Error>(self, _v: &[u8]) -> Result<Self::Value, E> {{ Err(E::custom("bytes")) }}
            fn visit_u128<E: Error>(self, _v: u128) -> Result<Self::Value, E> {{ Err(E::custom("u128")) }}
            fn visit_none<E: Error>(self) -> Result<Self::Value, E> {{ Err(E::custom("none")) }}
            fn visit_some<D: super::Deserializer<'de>>(self, _d: D) -> Result<Self::Value, D::Error> {{ Err(D::Error::custom("some")) }}
            fn visit_seq<A: SeqAccess<'de>>(self, _seq: A) -> Result<Self::Value, A::Error> {{ Err(A::Error::custom("seq")) }}
            fn visit_map<A: MapAccess<'de>>(self, _map: A) -> Result<Self::Value, A::Error> {{ Err(A::Error::custom("map")) }}
        }}
        pub trait SeqAccess<'de> {{
            type Error: Error;
            fn next_element<T: super::Deserialize<'de>>(&mut self) -> Result<Option<T>, Self::Error>;
        }}
        pub trait MapAccess<'de> {{
            type Error: Error;
            fn next_key<K: super::Deserialize<'de>>(&mut self) -> Result<Option<K>, Self::Error>;
            fn next_value<V: super::Deserialize<'de>>(&mut self) -> Result<V, Self::Error>;
        }}
        pub struct IgnoredAny;
        impl<'de> super::Deserialize<'de> for IgnoredAny {{
            fn deserialize<D: super::Deserializer<'de>>(_d: D) -> Result<Self, D::Error> {{ Ok(IgnoredAny) }}
        }}
    }}
    pub trait Deserialize<'de>: Sized {{
        fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error>;
    }}
    pub trait Deserializer<'de>: Sized {{
        type Error: de::Error;
        fn deserialize_any<V: de::Visitor<'de>>(self, v: V) -> Result<V::Value, Self::Error>;
        fn deserialize_bool<V: de::Visitor<'de>>(self, v: V) -> Result<V::Value, Self::Error> {{ self.deserialize_any(v) }}
        fn deserialize_i8<V: de::Visitor<'de>>(self, v: V) -> Result<V::Value, Self::Error> {{ self.deserialize_any(v) }}
        fn deserialize_i16<V: de::Visitor<'de>>(self, v: V) -> Result<V::Value, Self::Error> {{ self.deserialize_any(v) }}
        fn deserialize_i32<V: de::Visitor<'de>>(self, v: V) -> Result<V::Value, Self::Error> {{ self.deserialize_any(v) }}
        fn deserialize_i64<V: de::Visitor<'de>>(self, v: V) -> Result<V::Value, Self::Error> {{ self.deserialize_any(v) }}
        fn deserialize_i128<V: de::Visitor<'de>>(self, _v: V) -> Result<V::Value, Self::Error> {{ Err(de::Error::custom("i128 unsupported")) }}
        fn deserialize_u8<V: de::Visitor<'de>>(self, v: V) -> Result<V::Value, Self::Error> {{ self.deserialize_any(v) }}
        fn deserialize_u16<V: de::Visitor<'de>>(self, v: V) -> Result<V::Value, Self::Error> {{ self.deserialize_any(v) }}
        fn deserialize_u32<V: de::Visitor<'de>>(self, v: V) -> Result<V::Value, Self::Error> {{ self.deserialize_any(v) }}
        fn deserialize_u64<V: de::Visitor<'de>>(self, v: V) -> Result<V::Value, Self::Error> {{ self.deserialize_any(v) }}
        fn deserialize_u128<V: de::Visitor<'de>>(self, _v: V) -> Result<V::Value, Self::Error> {{ Err(de::Error::custom("u128 unsupported")) }}
        fn deserialize_f32<V: de::Visitor<'de>>(self, v: V) -> Result<V::Value, Self::Error> {{ self.deserialize_any(v) }}
        fn deserialize_f64<V: de::Visitor<'de>>(self, v: V) -> Result<V::Value, Self::Error> {{ self.deserialize_any(v) }}
        fn deserialize_char<V: de::Visitor<'de>>(self, v: V) -> Result<V::Value, Self::Error> {{ self.deserialize_any(v) }}
        fn deserialize_str<V: de::Visitor<'de>>(self, v: V) -> Result<V::Value, Self::Error> {{ self.deserialize_any(v) }}
        fn deserialize_string<V: de::Visitor<'de>>(self, v: V) -> Result<V::Value, Self::Error> {{ self.deserialize_any(v) }}
        fn deserialize_bytes<V: de::Visitor<'de>>(self, v: V) -> Result<V::Value, Self::Error> {{ self.deserialize_any(v) }}
        fn deserialize_byte_buf<V: de::Visitor<'de>>(self, v: V) -> Result<V::Value, Self::Error> {{ self.deserialize_any(v) }}
        fn deserialize_option<V: de::Visitor<'de>>(self, v: V) -> Result<V::Value, Self::Error> {{ self.deserialize_any(v) }}
        fn deserialize_unit<V: de::Visitor<'de>>(self, v: V) -> Result<V::Value, Self::Error> {{ self.deserialize_any(v) }}
        fn deserialize_unit_struct<V: de::Visitor<'de>>(self, _: &'static str, v: V) -> Result<V::Value, Self::Error> {{ self.deserialize_any(v) }}
        fn deserialize_newtype_struct<V: de::Visitor<'de>>(self, _: &'static str, v: V) -> Result<V::Value, Self::Error> {{ self.deserialize_any(v) }}
        fn deserialize_seq<V: de::Visitor<'de>>(self, v: V) -> Result<V::Value, Self::Error> {{ self.deserialize_any(v) }}
        fn deserialize_tuple<V: de::Visitor<'de>>(self, _: usize, v: V) -> Result<V::Value, Self::Error> {{ self.deserialize_any(v) }}
        fn deserialize_tuple_struct<V: de::Visitor<'de>>(self, _: &'static str, _: usize, v: V) -> Result<V::Value, Self::Error> {{ self.deserialize_any(v) }}
        fn deserialize_map<V: de::Visitor<'de>>(self, v: V) -> Result<V::Value, Self::Error> {{ self.deserialize_any(v) }}
        fn deserialize_struct<V: de::Visitor<'de>>(self, _: &'static str, _: &'static [&'static str], v: V) -> Result<V::Value, Self::Error> {{ self.deserialize_any(v) }}
        fn deserialize_enum<V: de::Visitor<'de>>(self, _: &'static str, _: &'static [&'static str], v: V) -> Result<V::Value, Self::Error> {{ self.deserialize_any(v) }}
        fn deserialize_identifier<V: de::Visitor<'de>>(self, v: V) -> Result<V::Value, Self::Error> {{ self.deserialize_any(v) }}
        fn deserialize_ignored_any<V: de::Visitor<'de>>(self, v: V) -> Result<V::Value, Self::Error> {{ self.deserialize_any(v) }}
    }}
    impl<'de> Deserialize<'de> for String {{
        fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {{
            struct V;
            impl<'de> de::Visitor<'de> for V {{
                type Value = String;
                fn expecting(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {{ f.write_str("str") }}
                fn visit_str<E: de::Error>(self, v: &str) -> Result<String, E> {{ Ok(v.to_owned()) }}
            }}
            d.deserialize_string(V)
        }}
    }}
    impl<'de> Deserialize<'de> for u128 {{
        fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {{
            struct V;
            impl<'de> de::Visitor<'de> for V {{
                type Value = u128;
                fn expecting(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {{ f.write_str("u128") }}
                fn visit_u128<E: de::Error>(self, v: u128) -> Result<u128, E> {{ Ok(v) }}
            }}
            d.deserialize_u128(V)
        }}
    }}
    impl<'de, T: Deserialize<'de>> Deserialize<'de> for Option<T> {{
        fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {{
            struct V<T>(core::marker::PhantomData<T>);
            impl<'de, T: Deserialize<'de>> de::Visitor<'de> for V<T> {{
                type Value = Option<T>;
                fn expecting(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {{ f.write_str("opt") }}
                fn visit_none<E: de::Error>(self) -> Result<Option<T>, E> {{ Ok(None) }}
                fn visit_some<D: Deserializer<'de>>(self, d: D) -> Result<Option<T>, D::Error> {{ T::deserialize(d).map(Some) }}
            }}
            d.deserialize_option(V(core::marker::PhantomData))
        }}
    }}
    #[derive(Clone, Copy)]
    pub enum Val {{ Str(&'static str), U128(u128) }}
    struct ValDe(Val);
    impl<'de> Deserializer<'de> for ValDe {{
        type Error = de::ErrKind;
        fn deserialize_any<V: de::Visitor<'de>>(self, v: V) -> Result<V::Value, Self::Error> {{
            match self.0 {{
                Val::Str(s) => v.visit_str(s),
                Val::U128(n) => v.visit_u128(n),
            }}
        }}
        fn deserialize_u128<V: de::Visitor<'de>>(self, v: V) -> Result<V::Value, Self::Error> {{ self.deserialize_any(v) }}
        fn deserialize_option<V: de::Visitor<'de>>(self, v: V) -> Result<V::Value, Self::Error> {{ v.visit_some(self) }}
    }}
    struct KeyDe(&'static str);
    impl<'de> Deserializer<'de> for KeyDe {{
        type Error = de::ErrKind;
        fn deserialize_any<V: de::Visitor<'de>>(self, v: V) -> Result<V::Value, Self::Error> {{ v.visit_str(self.0) }}
    }}
    pub struct MapDe<'a> {{ entries: &'a [(&'static str, Val)], idx: usize }}
    impl<'a> MapDe<'a> {{
        pub fn new(entries: &'a [(&'static str, Val)]) -> Self {{ Self {{ entries, idx: 0 }} }}
    }}
    impl<'de, 'a> de::MapAccess<'de> for MapDe<'a> {{
        type Error = de::ErrKind;
        fn next_key<K: Deserialize<'de>>(&mut self) -> Result<Option<K>, Self::Error> {{
            if self.idx >= self.entries.len() {{ return Ok(None); }}
            K::deserialize(KeyDe(self.entries[self.idx].0)).map(Some)
        }}
        fn next_value<V: Deserialize<'de>>(&mut self) -> Result<V, Self::Error> {{
            let val = self.entries[self.idx].1;
            self.idx += 1;
            V::deserialize(ValDe(val))
        }}
    }}
    impl<'de, 'a> Deserializer<'de> for MapDe<'a> {{
        type Error = de::ErrKind;
        fn deserialize_any<V: de::Visitor<'de>>(self, v: V) -> Result<V::Value, Self::Error> {{ v.visit_map(self) }}
    }}
}}
{dm_struct}
{dm_from}
{dm_deref}
{dm_ctor}
{dm_disp}
{err_enum_def}
{err_impl}
{strum_def}
{strum_as_ref}
{strum_into_str}
{is_var}
{pasted}
{serde_bin_def}
{serde_bin_de}
{serde_env_def}
{serde_env_de}

fn main() {{
    let p = Port::new(8080);
    let p2: Port = 8080u16.into();
    assert_eq!(*p, 8080);
    assert_eq!(*p2, 8080);
    assert_eq!(format!("{{p}}"), "8080");

    let e1 = AppErr::Missing(7);
    let e2 = AppErr::BadKey {{ key: "foo" }};
    assert_eq!(format!("{{e1}}"), "missing 7");
    assert_eq!(format!("{{e2}}"), "bad key foo");
    assert!(std::error::Error::source(&e1).is_none());

    let k = Kind::FastPath;
    assert_eq!(k.as_ref(), "fast-path");
    let s: &'static str = k.into();
    assert_eq!(s, "fast-path");
    assert!(Kind::FastPath.is_fast_path());
    assert!(!Kind::FastPath.is_slow_fallback());
    assert_eq!(compute_answer(), 42);

    // Omitted Option<String> deserializes as None; present deserializes as Some.
    let min = <ReleaseBinary as mini_serde::Deserialize>::deserialize(
        mini_serde::MapDe::new(&[("url", mini_serde::Val::Str("https://example.com"))])
    ).expect("missing Option<String> must succeed as None");
    assert_eq!(min.url, "https://example.com");
    assert_eq!(min.signature, None);

    let full = <ReleaseBinary as mini_serde::Deserialize>::deserialize(
        mini_serde::MapDe::new(&[
            ("url", mini_serde::Val::Str("https://example.com")),
            ("signature", mini_serde::Val::Str("sig123")),
        ])
    ).expect("present Option<String> must succeed as Some");
    assert_eq!(full.signature.as_deref(), Some("sig123"));

    // Omitted required String still returns Missing("url").
    let missing_req = <ReleaseBinary as mini_serde::Deserialize>::deserialize(
        mini_serde::MapDe::new(&[])
    );
    assert!(matches!(missing_req, Err(mini_serde::de::ErrKind::Missing("url"))));

    // Generic Option<T> omitted succeeds as None; omitted u128 returns Missing("count") (not unsupported).
    let env_ok = <Envelope<String> as mini_serde::Deserialize>::deserialize(
        mini_serde::MapDe::new(&[("count", mini_serde::Val::U128(42))])
    ).expect("missing generic Option<T> must succeed as None");
    assert_eq!(env_ok.payload, None);
    assert_eq!(env_ok.count, 42);

    let env_missing_u128 = <Envelope<String> as mini_serde::Deserialize>::deserialize(
        mini_serde::MapDe::new(&[])
    );
    assert!(matches!(env_missing_u128, Err(mini_serde::de::ErrKind::Missing("count"))));
}}
"#
        );

        let mut scratch = blaze_file_items::OutlineScratch::new_in(alloc);
        let outline = scratch.outline_with(&program, blaze_surface::Edition::E2021, blaze_file_items::Bodies::Parsed, alloc);
        let errors: Vec<&str> = outline.errors().iter().map(|error| outline.message(error)).collect();
        assert!(errors.is_empty(), "the patch's expansions do not parse: {errors:?}\n--- SOURCE ---\n{program}");
        assert!(program.contains("fn compute_answer"), "paste's expansion is in the program:\n{program}");
    }
}
