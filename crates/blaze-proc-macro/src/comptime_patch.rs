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
//! except the identity patch decline `$crate`, `crate::` and invisible groups [HygieneSensitive], items the parser does
//! not read: unions, inner attributes, attributes on generic parameters [Unparsed], and
//! `#[cfg]`/`#[cfg_attr]` on a variant or field [CfgOnMembers] (paste: only the first).
//!
//! | Macro | Accepts |
//! |---|---|
//! | `multiversion_no_op` `multiversion` | after package verification, copies every input token unchanged and ignores the arguments |
//! | serde `Serialize` | structs and enums, including adjacent and untagged representations and internal tags on unit and named variants; renames, skips, custom serializers and explicit bounds |
//! | serde `Deserialize` | structs and externally tagged enums; renames, aliases, defaults, supported borrowed fields, skips, field-level custom deserializers and explicit bounds |
//! | bytemuck `Zeroable` | structs and fieldless enums with a primitive repr [Shape, Attribute]; enums assert a zero discriminant; container `#[bytemuck(crate = "...")]` |
//! | bytemuck `Pod`, `NoUninit`, `AnyBitPattern` | structs; `Pod` needs C or transparent repr, `NoUninit` also accepts packed [Attribute]; generic `Pod` or `NoUninit` requires packing to one byte or transparent layout [Generics] |
//! | bytemuck `TransparentWrapper` | a one-field struct [Shape] with transparent repr [Attribute] |
//! | thiserror `Error` | generic and concrete structs/enums; declines field types naming `Path`, `PathBuf`, `Report`, `eyre`, `anyhow` or `dyn` [FieldType]; one `#[error(..)]` on the struct or each variant, with transparent forwarding or simple field interpolation [Attribute, Format]; `#[from]` supports one source field and an optional backtrace field [Shape] |
//! | derive_more `From` | no derive_more attribute anywhere [Attribute]; a one-field struct, or an enum whose variants each hold one field of a type no other variant holds [Shape] |
//! | derive_more `Into`, `Deref`, `DerefMut`, `AsRef`, `AsMut` | no derive_more attribute [Attribute]; a one-field struct [Shape] |
//! | derive_more `Constructor` | no derive_more attribute [Attribute]; a struct [Shape] |
//! | derive_more `Display` | no derive_more attribute [Attribute]; a one-field struct or an enum of unit variants [Shape] |
//! | derive_more `IsVariant` | no derive_more attribute [Attribute]; an enum [Shape] |
//! | derive_more `Add`, `Sub` | a concrete struct with fields [Shape, Generics]; no derive_more attributes [Attribute] |
//! | strum `EnumCount`, `VariantNames`, `AsRefStr`, `IntoStaticStr`, `Display` | enums [Shape]; supported serialization names and case rules [Attribute]; literal Display names [Format] |
//! | strum `EnumString`, `EnumIter`, `FromRepr` | fieldless enums [Shape]; supported name attributes and integer representations [Attribute] |
//! | clap `Parser`, `Subcommand`, `Args`, `ValueEnum` | concrete command structs and enums, with supported argument types and builder settings [Shape, Generics, Attribute] |
//! | tokio `main`, `test` | input-free async functions with supported runtime settings [Shape, Generics, Attribute] |
//! | zerocopy derives | field trait bounds and compile-time layout assertions, with concrete sized layouts for `KnownLayout` and `IntoBytes` [Shape, Generics, Attribute] |
//! | num_enum derives | fieldless integer-repr enums with at most one default variant [Shape, Generics, Attribute] |
//! | tracing `instrument` | sync and async functions with supported span fields and return events [Shape, Attribute] |
//! | `async_trait` | traits with async declarations and trait impls with supported async signatures [Shape, Generics, Attribute] |
//! | `pin_project` | named or tuple structs with argument-free pin projection [Shape, Attribute] |
//! | paste `paste!` | each `[< .. >]` group of idents and string or integer literals, each with `:lower`/`:upper`/`:snake`/`:camel` modifiers only, pasting to a non-empty word [PasteSyntax] |
//!
//! See [`crate::patches::PATCH_REGISTRY`] for the ecosystem patch registry.

#![forbid(unsafe_code)]

use core::fmt::Write as _;
use std::borrow::Cow;

use blaze_expand::{
    Delim, Edition, LitKind, ProcCall, ProcKind, Produced, Raw, Reads, Spacing, SyntaxExtents, TokenKind,
    TokenOrigin, TokenStream, Transparency, lex,
};
use blaze_own::Alloc;
use blaze_expand::GuardedVec;
use crate::guarded::Scratch;

use crate::patches::{
    PatchKind, async_trait, proc_macro_version_entry, registry_entry, tracing_attrs,
    clap_derive::plan_clap,
    derive_more::{DeriveMoreMacro, emit_derive_more, plan_derive_more},
    num_enum_derive::{NumEnumPlan, emit_num_enum, plan_num_enum},
    pin_project::{PinProjectPlan, emit_pin_project, plan_pin_project},
    strum_macros::{StrumPlan, emit_strum, plan_strum},
    tokio_macros::{emit_tokio, plan_tokio},
    zerocopy_derive::{ZerocopyPlan, emit_zerocopy, plan_zerocopy},
};

/// Versioned digest domain used when caching pure comptime-patch expansions.
pub const COMPTIME_PATCH_VERSION: &[u8] = b"blaze-comptime-patch-v11";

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
    /// Proc-macro crate registrations served by the synthetic export catalog.
    pub elided_crates: u64,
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
    /// A custom attribute expression has no valid extent.
    Expression(blaze_expand::ExtentError),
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
    /// Generic parameters the patch cannot cover, such as a layout with potentially
    /// instantiation-dependent padding.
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
    Lex(blaze_expand::LexError),
}

impl core::fmt::Display for PatchBug {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "the comptime patch of `{}` macro `{}` accepted the input and then failed: ", self.krate, self.macro_name)?;
        match self.step {
            PatchStep::Emit => f.write_str("its emitter met a shape its predicate accepted and it cannot write")?,
            PatchStep::Lex(error) => write!(f, "the text it wrote does not lex: {error}")?,
        }
        f.write_str(" (a bug in comptime_patch.rs)")
    }
}

/// A macro whose export can be synthesized without loading its proc-macro module.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PatchedExport {
    pub kind: ProcKind,
    pub name: &'static str,
    pub helpers: &'static [&'static str],
}

const fn derive_export(name: &'static str, helpers: &'static [&'static str]) -> PatchedExport {
    PatchedExport { kind: ProcKind::Derive, name, helpers }
}

const fn attr_export(name: &'static str, helpers: &'static [&'static str]) -> PatchedExport {
    PatchedExport { kind: ProcKind::Attr, name, helpers }
}

struct PatchCatalog {
    names: &'static [&'static str],
    exports: &'static [PatchedExport],
    unpatched_derives: &'static [&'static str],
    unpatched_attrs: &'static [&'static str],
}

const fn patch(
    names: &'static [&'static str],
    exports: &'static [PatchedExport],
    unpatched_derives: &'static [&'static str],
    unpatched_attrs: &'static [&'static str],
) -> PatchCatalog {
    PatchCatalog { names, exports, unpatched_derives, unpatched_attrs }
}

const CATALOGS: &[PatchCatalog] = &[
    patch(&["serde_derive"], &[
        derive_export("Serialize", &["serde"]),
        derive_export("Deserialize", &["serde"]),
    ], &[], &[]),
    patch(&["thiserror-impl", "thiserror_impl"], &[
        derive_export("Error", &["error", "from", "source", "backtrace"]),
    ], &[], &[]),
    patch(&["bytemuck_derive"], &[
        derive_export("Zeroable", &["bytemuck"]),
        derive_export("Pod", &["bytemuck"]),
        derive_export("NoUninit", &["bytemuck"]),
        derive_export("AnyBitPattern", &["bytemuck"]),
        derive_export("TransparentWrapper", &["bytemuck"]),
    ], &["CheckedBitPattern", "Contiguous", "ByteEq", "ByteHash"], &[]),
    patch(&["derive_more", "derive_more_impl"], &[
        derive_export("From", &["from"]),
        derive_export("Into", &["into"]),
        derive_export("Deref", &["deref"]),
        derive_export("DerefMut", &["deref_mut"]),
        derive_export("AsRef", &["as_ref"]),
        derive_export("AsMut", &["as_mut"]),
        derive_export("Constructor", &[]),
        derive_export("Display", &["display"]),
        derive_export("IsVariant", &["is_variant"]),
        derive_export("Add", &["add"]),
        derive_export("Sub", &["sub"]),
    ], &[
        "BitAnd", "BitOr", "BitXor", "AddAssign", "SubAssign",
        "BitAndAssign", "BitOrAssign", "BitXorAssign", "Debug", "Binary", "Octal",
        "LowerHex", "UpperHex", "LowerExp", "UpperExp", "Pointer", "Eq", "PartialEq",
        "Error", "FromStr", "Index", "IndexMut", "IntoIterator", "Mul", "Div", "Rem",
        "Shr", "Shl", "MulAssign", "DivAssign", "RemAssign", "ShrAssign", "ShlAssign",
        "Not", "Neg", "Sum", "Product", "TryFrom", "TryInto", "TryUnwrap", "Unwrap",
    ], &[]),
    patch(&["strum_macros"], &[
        derive_export("AsRefStr", &["strum"]),
        derive_export("IntoStaticStr", &["strum"]),
        derive_export("EnumCount", &["strum"]),
        derive_export("Display", &["strum"]),
        derive_export("EnumString", &["strum"]),
        derive_export("EnumIter", &["strum"]),
        derive_export("VariantNames", &["strum"]),
        derive_export("FromRepr", &["strum"]),
    ], &[
        "EnumVariantNames", "EnumMessage", "EnumProperty",
        "EnumDiscriminants", "VariantArray", "AsStaticStr",
        "ToString", "EnumIs", "EnumTryAs", "EnumTable",
    ], &[]),
    patch(&["clap_derive"], &[
        derive_export("ValueEnum", &["value", "clap"]),
        derive_export("Parser", &["command", "arg", "group", "clap", "structopt"]),
        derive_export("Subcommand", &["command", "arg", "group", "clap"]),
        derive_export("Args", &["command", "arg", "group", "clap"]),
    ], &[], &[]),
    patch(&["tokio-macros", "tokio_macros"], &[
        attr_export("main", &[]), attr_export("test", &[]),
        attr_export("main_rt", &[]), attr_export("test_rt", &[]),
    ], &[], &["main_fail", "test_fail", "select_priv_declare_output_enum", "select_priv_clean_pattern"]),
    patch(&["zerocopy-derive", "zerocopy_derive"], &[
        derive_export("FromBytes", &["zerocopy"]),
        derive_export("IntoBytes", &["zerocopy"]),
        derive_export("Immutable", &["zerocopy"]),
        derive_export("KnownLayout", &["zerocopy"]),
        derive_export("Unaligned", &["zerocopy"]),
    ], &["TryFromBytes", "FromZeros", "ByteEq", "ByteHash", "SplitAt"], &[]),
    patch(&["num_enum_derive"], &[
        derive_export("TryFromPrimitive", &["num_enum"]),
        derive_export("IntoPrimitive", &["num_enum"]),
        derive_export("FromPrimitive", &["num_enum", "default"]),
    ], &["UnsafeFromPrimitive", "Default"], &[]),
    patch(&[IDENTITY_CRATE], &[attr_export("multiversion", &[])], &[], &[]),
    patch(&["tracing-attributes", "tracing_attributes"], &[attr_export("instrument", &[])], &[], &[]),
    patch(&["async-trait", "async_trait"], &[attr_export("async_trait", &[])], &[], &[]),
    patch(&["pin-project-internal", "pin_project_internal"],
        &[attr_export("pin_project", &["pin"])], &[], &["pinned_drop"]
    ),
    patch(&["paste"], &[PatchedExport { kind: ProcKind::FnLike, name: "paste", helpers: &[] }], &[], &[]),
];

/// Canonical names and aliases in catalog order.
pub const SUPPORTED_CRATES: &[&str] = &{
    const COUNT: usize = {
        let mut count = 0;
        let mut entries = CATALOGS;
        while let [entry, rest @ ..] = entries {
            count += entry.names.len();
            entries = rest;
        }
        count
    };
    let mut names = [""; COUNT];
    let mut remaining: &mut [&str] = &mut names;
    let mut entries = CATALOGS;
    while let [entry, rest @ ..] = entries {
        let (group, tail) = remaining.split_at_mut(entry.names.len());
        group.copy_from_slice(entry.names);
        remaining = tail;
        entries = rest;
    }
    names
};

fn catalog(normalized: &str) -> Option<&'static PatchCatalog> {
    let registered = registry_entry(PatchKind::ProcMacro, normalized)?;
    if registered.crate_name == IDENTITY_CRATE && normalized != IDENTITY_CRATE {
        return None;
    }
    CATALOGS.iter().find(|entry| entry.names.contains(&registered.crate_name))
}

/// Exports implemented by the canonical patch registry.
pub fn patched_exports(crate_name: &str) -> Option<&'static [PatchedExport]> {
    let (name, version) = crate_label(crate_name);
    if name == IDENTITY_CRATE && !version.map_or(false, |release| total_macro_release(name, release)) {
        return None;
    }
    let exports = catalog(name)?.exports;
    if let Some(version) = version {
        // A release can cover a prefix of the crate's exports. Their order is checked against
        // the registry, so synthetic export indices remain the same for every supported release.
        let entry = proc_macro_version_entry(name, version)?;
        return exports.get(..entry.items_or_cfgs.len());
    }
    Some(exports)
}

fn crate_label(label: &str) -> (&str, Option<&str>) {
    let label = label.trim();
    match label.split_once(char::is_whitespace) {
        Some((name, version)) => (name, Some(version.trim())),
        None => (label, None),
    }
}

const IDENTITY_CRATE: &str = "multiversion_no_op";
/// SHA-256 of the published multiversion_no_op 1.0.0 archive, including the manifest.
pub const IDENTITY_ARCHIVE: &str = "743fb55ba31b18fb1ecef6bdc9aa2743314978ac084044301a7eee33fb99a20d";

pub(crate) fn is_identity_macro(label: &str) -> bool {
    let name = crate_label(label).0;
    name.len() == IDENTITY_CRATE.len()
        && registry_entry(PatchKind::ProcMacro, name).map_or(false, |entry| entry.crate_name == IDENTITY_CRATE)
}

/// Whether every invocation in this release has a total expansion.
pub fn total_macro_release(name: &str, version: &str) -> bool {
    name == IDENTITY_CRATE && version == "1.0.0"
}

/// A complete export set with no input predicate, including generated calls.
/// Only an exact archive can bypass inspection of the consumers.
pub fn total_macro_archive(name: &str, version: &str, checksum: &str) -> bool {
    total_macro_release(name, version) && checksum == IDENTITY_ARCHIVE
}

/// Synthetic module exports with indices in catalog order.
pub(crate) fn patched_module_exports(
    crate_name: &str, shared: blaze_own::SharedAlloc<'static>,
) -> Option<crate::guarded::SharedGuarded<'static, blaze_own::cap::Vec<crate::module::Exported>>> {
    let exports = patched_exports(crate_name)?;
    let mut out = crate::guarded::shared_guard(blaze_own::cap::Vec::new(), shared);
    with alloc = shared.local() {
        for (index, export) in exports.iter().enumerate() {
            out.0.push(crate::module::Exported {
                index: u32::try_from(index).ok()?,
                kind: export.kind,
                name: export.name.to_owned(),
                helpers: export.helpers.iter().map(|helper| (*helper).to_owned()).collect(),
            });
        }
    }
    Some(out)
}

/// Normalize a crate name or `"name version"` label into a canonical underscore-separated crate name.
pub fn normalize_crate_name(label_or_name: &str) -> String {
    let (base, _) = crate_label(label_or_name);
    base.replace('-', "_")
}

/// Return `true` if `crate_name` (or `"name version"` label) is in the default comptime patch catalog.
pub fn is_patched_crate(crate_name: &str) -> bool {
    // The CLI discovers candidate names before the lock and pack are available.
    crate_name == IDENTITY_CRATE || patched_exports(crate_name).is_some()
}

/// Return `true` if `(crate_name, kind, macro_name)` has a built-in comptime patch handler.
pub fn has_patch(crate_name: &str, kind: ProcKind, macro_name: &str) -> bool {
    patched_exports(crate_name).map_or(false, |exports| {
        exports.iter().any(|export| export.kind == kind && export.name == macro_name)
    })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ElisionDeclined {
    Lex(blaze_expand::LexError),
    Stream(blaze_expand::StreamError),
    NotPatchedCrate,
    Disabled,
    UnpatchedMacro,
    UnsupportedItem(Declined),
    DynamicMacroExpansion,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ElisionVerdict {
    Elided { checked_calls: u64 },
    Required { reason: ElisionDeclined },
}

/// Controls for testing whether the coverage oracle detects unsafe elision.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ElisionPlant {
    None,
    IgnoreUnknownSerdeAttr,
    IgnoreUnknownAttr,
    ElideBlindly,
}

/// Checks written macro calls across the consumer sources supplied by the graph.
pub fn check_sources_elision(
    crate_name: &str,
    sources: &[(&str, Edition)],
    alloc: Alloc<'_>,
) -> ElisionVerdict {
    check_sources_elision_with_plant(crate_name, sources, ElisionPlant::None, alloc)
}

pub fn check_sources_elision_with_plant(
    crate_name: &str,
    sources: &[(&str, Edition)],
    plant: ElisionPlant,
    alloc: Alloc<'_>,
) -> ElisionVerdict {
    // Scanning consumers cannot establish which implementation defines the attribute.
    if is_identity_macro(crate_name) {
        return ElisionVerdict::Required { reason: ElisionDeclined::NotPatchedCrate };
    }
    let normalized = normalize_crate_name(crate_name);
    let Some(catalog) = catalog(&normalized) else {
        return ElisionVerdict::Required { reason: ElisionDeclined::NotPatchedCrate };
    };
    let Some(covered) = patched_exports(crate_name) else {
        return ElisionVerdict::Required { reason: ElisionDeclined::NotPatchedCrate };
    };
    if plant == ElisionPlant::ElideBlindly {
        return ElisionVerdict::Elided { checked_calls: 0 };
    }
    let mut checked_calls = 0;
    for &(source, edition) in sources {
        let tokens = match lex(source, edition, alloc) {
            Ok(tokens) => tokens,
            Err(error) => return ElisionVerdict::Required { reason: ElisionDeclined::Lex(error) },
        };
        match check_source_elision(crate_name, catalog, covered, &tokens, edition, plant, alloc) {
            Ok(calls) => checked_calls += calls,
            Err(reason) => return ElisionVerdict::Required { reason },
        }
    }
    ElisionVerdict::Elided { checked_calls }
}

impl PatchCatalog {
    fn mentions_macro(&self, tokens: &TokenStream<'_>, range: core::ops::Range<usize>) -> bool {
        range.into_iter().any(|at| {
            if !is_any_ident(tokens, at) {
                return false;
            }
            let name = tokens.text_at(at).trim_start_matches("r#");
            self.unpatched_derives.contains(&name) || self.unpatched_attrs.contains(&name)
                || self.exports.iter().any(|export| export.name == name)
        })
    }
}

fn check_source_elision(
    label: &str,
    catalog: &PatchCatalog,
    covered: &[PatchedExport],
    tokens: &TokenStream<'_>,
    edition: Edition,
    plant: ElisionPlant,
    alloc: Alloc<'_>,
) -> Result<u64, ElisionDeclined> {
    use ElisionDeclined::{DynamicMacroExpansion, UnpatchedMacro, UnsupportedItem};
    let unparsed = UnsupportedItem(Declined::Unparsed);
    let crate_name = normalize_crate_name(label);
    let uncovered_derive = |name| catalog.unpatched_derives.contains(&name)
        || catalog.exports.iter().any(|export| export.kind == ProcKind::Derive && export.name == name)
            && !covered.iter().any(|export| export.kind == ProcKind::Derive && export.name == name);
    let mut checked_calls = 0;
    let mut helper_scope_end = 0;
    let mut at = 0;
    while at < tokens.len() {
        if is_any_ident(tokens, at) && is_punct(tokens, at + 1, '!') {
            let name = tokens.text_at(at).trim_start_matches("r#");
            // include! can read generated sources whose contents were unavailable to this scan.
            if name == "include" {
                return Err(DynamicMacroExpansion);
            }
            let open = at + if name == "macro_rules" { 3 } else { 2 };
            if let Some(close) = tokens.close_of(open) {
                if covered.iter().any(|export| export.kind == ProcKind::FnLike && export.name == name) {
                    let body = tokens.copy_in(open + 1..close, alloc).map_err(ElisionDeclined::Stream)?;
                    let planned = plan(label, ProcKind::FnLike, name, &body).map_err(UnsupportedItem)?;
                    let expanded = emit(&planned, &body).ok_or(unparsed)?;
                    let output = lex(&expanded, edition, alloc).map_err(ElisionDeclined::Lex)?;
                    if (0..output.len()).any(|i| is_punct(&output, i, '#') || is_punct(&output, i, '!')) {
                        return Err(DynamicMacroExpansion);
                    }
                    checked_calls += 1;
                } else if name != "macro_rules" || catalog.mentions_macro(tokens, open + 1..close) {
                    return Err(DynamicMacroExpansion);
                }
                at = close + 1;
                continue;
            }
        }

        if is_ident(tokens, at, "use") || is_ident(tokens, at, "extern") {
            let end = (at + 1..tokens.len()).find(|&i| is_punct(tokens, i, ';')).unwrap_or(tokens.len());
            if (at + 1..end).any(|i| is_any_ident(tokens, i) && {
                let name = tokens.text_at(i).trim_start_matches("r#");
                uncovered_derive(name) || catalog.unpatched_attrs.contains(&name)
            }) {
                return Err(UnpatchedMacro);
            }
            if (at + 1..end).any(|i| is_ident(tokens, i, "as"))
                && (catalog.mentions_macro(tokens, at + 1..end)
                    || (at + 1..end).any(|i| is_ident(tokens, i, &crate_name)))
            {
                return Err(DynamicMacroExpansion);
            }
        }

        if !is_punct(tokens, at, '#') {
            at += 1;
            continue;
        }
        let start = at;
        let mut derives = with alloc = alloc { GuardedVec::empty() };
        let mut attrs = with alloc = alloc { GuardedVec::empty() };
        while is_punct(tokens, at, '#') {
            let attr_start = at;
            let inner = is_punct(tokens, at + 1, '!');
            let open = at + if inner { 2 } else { 1 };
            if !matches!(tokens.tokens().get(open).map(|token| token.kind), Some(TokenKind::Open(Delim::Bracket))) {
                return Err(unparsed);
            }
            let close = tokens.close_of(open).ok_or(unparsed)?;
            if is_ident(tokens, open + 1, "cfg_attr") {
                return Err(DynamicMacroExpansion);
            }
            if !inner && is_ident(tokens, open + 1, "derive") {
                let args = open + 2;
                if !matches!(tokens.tokens().get(args).map(|token| token.kind), Some(TokenKind::Open(Delim::Paren))) {
                    return Err(unparsed);
                }
                let args_end = tokens.close_of(args).filter(|end| *end + 1 == close).ok_or(unparsed)?;
                let mut next = args + 1;
                while next < args_end {
                    let (owner, name, tail) = attribute_path(tokens, next, args_end).ok_or(unparsed)?;
                    if tail != args_end && !is_punct(tokens, tail, ',') {
                        return Err(unparsed);
                    }
                    if uncovered_derive(name) {
                        return Err(UnpatchedMacro);
                    }
                    if covered.iter().any(|export| export.kind == ProcKind::Derive && export.name == name) {
                        derives.push((name, attr_start..close + 1));
                    } else if owner.is_some()
                        || !matches!(name, "Clone" | "Copy" | "Debug" | "Default" | "Eq" | "Hash"
                            | "Ord" | "PartialEq" | "PartialOrd")
                    {
                        return Err(DynamicMacroExpansion);
                    }
                    next = tail + 1;
                }
            } else {
                attrs.push((attr_start, open, close, inner));
            }
            at = close + 1;
            if inner {
                break;
            }
        }
        let mut macro_attr = None;
        for &(attr_start, open, close, inner) in attrs.iter() {
            let (owner, name, args_at) = attribute_path(tokens, open + 1, close)
                .ok_or(DynamicMacroExpansion)?;
            let builtin_test = owner.is_none() && name == "test" && args_at == close
                && !async_function(tokens, at);
            if !inner && !builtin_test && owner.map_or(true, |owner| attr_owner(&crate_name, owner)) {
                if catalog.unpatched_attrs.contains(&name) {
                    return Err(UnpatchedMacro);
                }
                if covered.iter().any(|export| export.kind == ProcKind::Attr && export.name == name) {
                    if macro_attr.replace((name, attr_start..close + 1, args_at..close)).is_some() {
                        return Err(DynamicMacroExpansion);
                    }
                    continue;
                }
            }
            let helper = helper_attr(name) && (!derives.is_empty() || attr_start < helper_scope_end);
            if !(builtin_test || owner.is_none() && (passive_attr(name) || helper))
                && plant != ElisionPlant::IgnoreUnknownAttr
            {
                return Err(DynamicMacroExpansion);
            }
        }
        if derives.is_empty() && macro_attr.is_none() {
            continue;
        }

        let end = attributed_item_end(tokens, at).ok_or(unparsed)?;
        if !derives.is_empty() || macro_attr.as_ref().map_or(false, |(name, _, _)| *name == "pin_project") {
            helper_scope_end = end.max(helper_scope_end);
        }
        if let Some((name, removed, args)) = macro_attr {
            if !derives.is_empty() {
                return Err(DynamicMacroExpansion);
            }
            let args = if args.is_empty() {
                None
            } else {
                if !matches!(tokens.tokens().get(args.start).map(|t| t.kind), Some(TokenKind::Open(Delim::Paren)))
                    || tokens.close_of(args.start) != Some(args.end - 1)
                {
                    return Err(UnsupportedItem(Declined::Attribute));
                }
                let args = tokens.copy_in(args.start + 1..args.end - 1, alloc).map_err(ElisionDeclined::Stream)?;
                if (0..args.len()).any(|i| is_any_ident(&args, i) && is_punct(&args, i + 1, '!')) {
                    return Err(DynamicMacroExpansion);
                }
                Some(args)
            };
            let item = item_without_attr(tokens, start..end, removed, alloc).map_err(ElisionDeclined::Stream)?;
            plan_with_attr(label, ProcKind::Attr, name, args.as_ref(), &item).map_err(UnsupportedItem)?;
            checked_calls += 1;
        }
        for (name, removed) in derives.iter().cloned() {
            let item = item_without_attr(tokens, start..end, removed, alloc).map_err(ElisionDeclined::Stream)?;
            if plant == ElisionPlant::IgnoreUnknownSerdeAttr && crate_name == "serde_derive" {
                plan_serde_with_plant(&item, name == "Deserialize", true).map_err(UnsupportedItem)?;
            } else {
                plan(label, ProcKind::Derive, name, &item).map_err(UnsupportedItem)?;
            }
            checked_calls += 1;
        }
        // Continue through the body to check macro calls and nested items as well.
    }
    Ok(checked_calls)
}

fn item_without_attr<'a>(
    tokens: &TokenStream<'_>,
    item: core::ops::Range<usize>,
    removed: core::ops::Range<usize>,
    alloc: Alloc<'a>,
) -> Result<TokenStream<'a>, blaze_expand::StreamError> {
    let mut result = TokenStream::new_in(alloc);
    for i in (item.start..removed.start).chain(removed.end..item.end) {
        result.push_from(tokens, i)?;
    }
    Ok(result)
}

fn attribute_path<'t>(tokens: &'t TokenStream<'_>, mut at: usize, end: usize) -> Option<(Option<&'t str>, &'t str, usize)> {
    let absolute = is_pair(tokens, at, ':', ':');
    if absolute {
        at += 2;
    }
    if at >= end || !is_any_ident(tokens, at) {
        return None;
    }
    let first = tokens.text_at(at).trim_start_matches("r#");
    let mut name = first;
    at += 1;
    let mut qualified = absolute;
    while at < end && is_punct(tokens, at, ':') {
        if at + 2 >= end || !is_pair(tokens, at, ':', ':') || !is_any_ident(tokens, at + 2) {
            return None;
        }
        name = tokens.text_at(at + 2).trim_start_matches("r#");
        at += 3;
        qualified = true;
    }
    Some((qualified.then_some(first), name, at))
}

fn attr_owner(crate_name: &str, owner: &str) -> bool {
    owner == crate_name
        || matches!((crate_name, owner), ("tokio_macros", "tokio")
            | ("tracing_attributes", "tracing") | ("pin_project_internal", "pin_project"))
}

fn passive_attr(name: &str) -> bool {
    matches!(name, "allow" | "deny" | "expect" | "forbid" | "warn"
        | "cfg" | "doc" | "feature" | "no_core" | "no_std" | "no_main" | "repr"
        | "inline" | "cold" | "must_use" | "macro_export" | "macro_use"
        | "deprecated" | "ignore" | "should_panic"
        | "track_caller" | "non_exhaustive" | "automatically_derived")
}

fn helper_attr(name: &str) -> bool {
    matches!(name, "serde" | "bytemuck" | "error" | "source" | "from" | "backtrace"
        | "strum" | "default"
        | "arg" | "command" | "value" | "clap" | "group" | "structopt"
        | "zerocopy" | "num_enum" | "pin" | "add" | "sub" | "into"
        | "deref" | "deref_mut" | "as_ref" | "as_mut" | "display" | "is_variant" | "constructor"
        | "zeroable" | "transparent")
}

fn item_qualifiers(tokens: &TokenStream<'_>, mut at: usize) -> (usize, bool) {
    parse_visibility(tokens, &mut at, tokens.len());
    let mut asynchronous = false;
    while is_any_ident(tokens, at) {
        match tokens.text_at(at) {
            "async" => asynchronous = true,
            "const" | "unsafe" | "default" => {}
            "extern" => {
                if matches!(tokens.tokens().get(at + 1).map(|t| t.kind), Some(TokenKind::Literal { .. })) {
                    at += 1;
                }
            }
            _ => break,
        }
        at += 1;
    }
    (at, asynchronous)
}

fn async_function(tokens: &TokenStream<'_>, at: usize) -> bool {
    let (at, asynchronous) = item_qualifiers(tokens, at);
    asynchronous && is_ident(tokens, at, "fn")
}

fn attributed_item_end(tokens: &TokenStream<'_>, at: usize) -> Option<usize> {
    let (mut at, _) = item_qualifiers(tokens, at);
    let len = tokens.len();
    if is_any_ident(tokens, at) && matches!(tokens.text_at(at), "fn" | "trait" | "impl") {
        let mut depth = 0usize;
        at += 1;
        while let Some(token) = tokens.tokens().get(at) {
            match token.kind {
                TokenKind::Open(Delim::Brace) if depth == 0 => return Some(tokens.close_of(at)? + 1),
                TokenKind::Open(_) => at = tokens.close_of(at)?,
                TokenKind::Punct { char: ';', .. } if depth == 0 => return Some(at + 1),
                TokenKind::Punct { char: '<', .. } => depth += 1,
                TokenKind::Punct { char: '>', .. } if !arrow_end(tokens, at) => depth = depth.saturating_sub(1),
                TokenKind::Ident { .. } | TokenKind::Literal { .. } | TokenKind::Punct { .. } | TokenKind::Close(_) => {}
            }
            at += 1;
        }
        return None;
    }
    if !["struct", "enum", "union"].iter().any(|kind| is_ident(tokens, at, kind))
        || !is_any_ident(tokens, at + 1)
    {
        return None;
    }
    at += 2;
    parse_generics(tokens, &mut at, len)?;
    if matches!(tokens.tokens().get(at).map(|token| token.kind), Some(TokenKind::Open(Delim::Paren))) {
        at = tokens.close_of(at)? + 1;
    }
    parse_where_clause(tokens, &mut at, len)?;
    if is_punct(tokens, at, ';') {
        Some(at + 1)
    } else if matches!(tokens.tokens().get(at).map(|token| token.kind), Some(TokenKind::Open(Delim::Brace))) {
        Some(tokens.close_of(at)? + 1)
    } else {
        None
    }
}

/// Returns `true` for expansion contexts, invisible fragments and crate paths whose hygiene
/// the patch cannot preserve when it re-lexes output.
pub(crate) fn has_hygiene_sensitive_tokens(stream: &TokenStream<'_>) -> bool {
    let tokens = stream.tokens();
    for (i, token) in tokens.iter().enumerate() {
        if token.ctx.node().is_some() {
            return true;
        }
        match token.kind {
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
                    && matches!(tokens.get(i + 1).map(|t| t.kind), Some(TokenKind::Ident { .. }))
                    && stream.text_at(i + 1) == "crate" =>
            {
                return true;
            }
            TokenKind::Ident { .. } | TokenKind::Literal { .. } | TokenKind::Punct { .. }
            | TokenKind::Open(_) | TokenKind::Close(_) => {}
        }
    }
    false
}

// Bound scratch tables and generated source independently of the runtime bridge.
pub(crate) const MAX_PATCH_BYTES: usize = 8 << 20;
const MAX_PATCH_TOKENS: usize = 1 << 18;

fn well_formed_tokens(stream: &TokenStream<'_>) -> bool {
    if stream.len() > MAX_PATCH_TOKENS || stream.contexts().len() > MAX_PATCH_TOKENS
        || stream.text_table().len() > MAX_PATCH_BYTES
    {
        return false;
    }
    let Ok(table) = core::str::from_utf8(stream.text_table()) else { return false };
    let mut remaining = MAX_PATCH_BYTES;
    let mut groups = with alloc = stream.allocator() { Scratch::new() };
    for token in stream.tokens() {
        // Charge each reference, including repeated ranges of the same text.
        let Ok(start) = usize::try_from(token.text.at) else { return false };
        let Ok(len) = usize::try_from(token.text.len) else { return false };
        let Some(end) = start.checked_add(len) else { return false };
        let Some(text) = table.get(start..end) else { return false };
        let Some(left) = remaining.checked_sub(text.len()) else { return false };
        remaining = left;
        match token.kind {
            TokenKind::Open(_) if groups.len() >= 256 => return false,
            TokenKind::Open(delim) => with alloc = stream.allocator() { groups.push(delim) },
            TokenKind::Close(delim) if groups.pop() != Some(delim) => return false,
            TokenKind::Literal { kind, suffix_len, .. } => {
                let Ok(suffix_len) = usize::try_from(suffix_len) else { return false };
                if !text.len().checked_sub(suffix_len).map_or(false, |split| text.is_char_boundary(split)) {
                    return false;
                }
                if let LitKind::StrRaw(h) | LitKind::DocStrRaw(h) | LitKind::ByteStrRaw(h) | LitKind::CStrRaw(h) = kind {
                    let Some(left) = remaining.checked_sub(2 * usize::from(h)) else { return false };
                    remaining = left;
                }
            }
            TokenKind::Ident { .. } | TokenKind::Punct { .. } | TokenKind::Close(_) => {}
        }
    }
    groups.is_empty()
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
    let plan = match plan_with_attr(crate_name, kind, macro_name, call.attr_args, call.input) {
        Ok(plan) => plan,
        Err(declined) => return Ok(Route::Real(declined)),
    };
    let bug = |step| PatchBug { krate: normalize_crate_name(crate_name), macro_name: macro_name.to_owned(), step };
    if matches!(plan.what, Planned::Identity) {
        // Rendering and lexing an identity expansion loses hygiene and joint spacing.
        let mut out = with alloc = alloc {
            crate::record::new_produced(call.input.clone_in(alloc), Reads::new_in(alloc))
        };
        for at in 0..out.tokens.len() {
            out.origins.push(TokenOrigin::Input(u32::try_from(at).map_err(|_| bug(PatchStep::Emit))?));
        }
        return Ok(Route::Patch(out));
    }
    if let Planned::Paste(words) = &plan.what {
        return emit_paste(call.input, words, alloc).map(Route::Patch).ok_or_else(|| bug(PatchStep::Emit));
    }
    let code = emit(&plan, call.input).ok_or_else(|| bug(PatchStep::Emit))?;
    let produced = lex_to_produced(&code, edition, alloc).map_err(|error| bug(PatchStep::Lex(error)))?;
    Ok(Route::Patch(produced))
}

/// An input a patch's predicate accepted, with what the predicate read of it: all the emitter
/// takes. Built only by [`plan`].
pub struct Plan<'a> {
    what: Planned<'a>,
}

enum Planned<'a> {
    Identity,
    Serde(SerdePlan<'a>),
    Bytemuck(BytemuckPlan<'a>),
    Thiserror(ThiserrorPlan<'a>),
    DeriveMore(ParsedAdt<'a>, DeriveMoreMacro),
    Strum(StrumPlan<'a>),
    Source(String),
    Zerocopy(ZerocopyPlan<'a>),
    NumEnum(NumEnumPlan<'a>),
    PinProject(PinProjectPlan<'a>),
    Paste(Scratch<'a, String>),
}

/// The patch's predicate: whether it covers `input` for `(crate_name, kind, macro_name)`,
/// total over every input (see the module docs' table per macro).
pub fn plan<'a>(crate_name: &str, kind: ProcKind, macro_name: &str, input: &TokenStream<'a>) -> Result<Plan<'a>, Declined> {
    plan_with_attr(crate_name, kind, macro_name, None, input)
}

/// Checks a macro's input and its optional attribute arguments before expansion.
pub fn plan_with_attr<'a>(
    crate_name: &str,
    kind: ProcKind,
    macro_name: &str,
    attr_args: Option<&TokenStream<'_>>,
    input: &TokenStream<'a>,
) -> Result<Plan<'a>, Declined> {
    if !has_patch(crate_name, kind, macro_name) {
        return Err(Declined::NotPatched);
    }
    if !well_formed_tokens(input) {
        return Err(Declined::Unparsed);
    }
    if attr_args.map_or(false, |args| !well_formed_tokens(args)) {
        return Err(Declined::Attribute);
    }
    if is_identity_macro(crate_name) {
        return Ok(Plan { what: Planned::Identity });
    }
    if has_hygiene_sensitive_tokens(input) || attr_args.map_or(false, has_hygiene_sensitive_tokens) {
        return Err(Declined::HygieneSensitive);
    }
    let norm = normalize_crate_name(crate_name);
    let (_, version) = crate_label(crate_name);
    let what = match (norm.as_str(), kind, macro_name) {
        ("serde_derive", ProcKind::Derive, "Serialize") => Planned::Serde(plan_serde(input, false)?),
        ("serde_derive", ProcKind::Derive, "Deserialize") => Planned::Serde(plan_serde(input, true)?),
        ("bytemuck_derive", ProcKind::Derive, m) => Planned::Bytemuck(plan_bytemuck(input, m)?),
        ("thiserror_impl", ProcKind::Derive, "Error") => Planned::Thiserror(plan_thiserror(input)?),
        ("derive_more" | "derive_more_impl", ProcKind::Derive, m) => {
            let (adt, which) = plan_derive_more(input, m)?;
            Planned::DeriveMore(adt, which)
        }
        ("strum_macros", ProcKind::Derive, m) => Planned::Strum(plan_strum(input, m)?),
        ("clap_derive", ProcKind::Derive, m) => Planned::Source(plan_clap(input, m, version)?),
        ("tokio_macros", ProcKind::Attr, m) => Planned::Source(emit_tokio(&plan_tokio(input, m, attr_args)?)),
        ("zerocopy_derive", ProcKind::Derive, m) => Planned::Zerocopy(plan_zerocopy(input, m, version)?),
        ("num_enum_derive", ProcKind::Derive, m) => Planned::NumEnum(plan_num_enum(input, m)?),
        ("tracing_attributes", ProcKind::Attr, "instrument") => Planned::Source(tracing_attrs::plan_instrument(input, attr_args, version)?),
        ("async_trait", ProcKind::Attr, "async_trait") => Planned::Source(async_trait::plan_async_trait(input, attr_args)?),
        ("pin_project_internal", ProcKind::Attr, "pin_project") => Planned::PinProject(plan_pin_project(input, attr_args, version)?),
        ("paste", ProcKind::FnLike, "paste") => Planned::Paste(plan_paste(input)?),
        (_, ProcKind::Attr | ProcKind::Derive | ProcKind::FnLike, _) => return Err(Declined::NotPatched),
    };
    // Source plans already know the exact output size. Decline before the
    // caller commits to the patch and treats emission failure as a bug.
    if matches!(&what, Planned::Source(code) if code.len() > MAX_PATCH_BYTES) {
        return Err(Declined::Shape);
    }
    Ok(Plan { what })
}

/// The emitter: the text of an accepted plan. `None` is a bug (a shape the predicate accepted
/// that the emitter cannot write), which [`route`] names.
fn emit(plan: &Plan<'_>, input: &TokenStream<'_>) -> Option<String> {
    let code = match &plan.what {
        Planned::Identity => Some(render_tokens(input, 0, input.len())),
        Planned::Serde(p) => emit_serde(p, input.allocator()),
        Planned::Bytemuck(p) => emit_bytemuck(p),
        Planned::Thiserror(p) => emit_thiserror(p, input),
        Planned::DeriveMore(adt, which) => emit_derive_more(adt, *which),
        Planned::Strum(p) => Some(emit_strum(p)),
        Planned::Source(code) => Some(code.clone()),
        Planned::Zerocopy(p) => Some(emit_zerocopy(p)),
        Planned::NumEnum(p) => Some(emit_num_enum(p)),
        Planned::PinProject(p) => Some(emit_pin_project(p)),
        Planned::Paste(pasted) => {
            let out = emit_paste(input, pasted, input.allocator())?;
            Some(render_tokens(&out.tokens, 0, out.tokens.len()))
        }
    }?;
    (code.len() <= MAX_PATCH_BYTES).then_some(code)
}

fn lex_to_produced<'a>(code: &str, edition: Edition, alloc: Alloc<'a>) -> Result<Produced<'a>, blaze_expand::LexError> {
    let tokens = lex(code, edition, alloc)?;
    let mut out = with alloc = alloc { crate::record::new_produced(tokens, Reads::new_in(alloc)) };
    for _ in 0..out.tokens.len() {
        out.origins.push(TokenOrigin::Made(Transparency::Transparent));
    }
    Ok(out)
}

// =================================================================================================
// Zero-Dep Linear ADT & Attribute Parser over `blaze_expand::TokenStream`
// =================================================================================================

#[derive(Clone, Debug)]
pub(crate) struct RawAttr {
    /// Leading path segments joined by `::` (e.g. `"serde"`, `"repr"`, `"error"`, `"from"`).
    pub(crate) path: String,
    /// Raw text inside `(...)` if parenthesized, or after `=` if name-value.
    pub(crate) args: Option<String>,
    pub(crate) is_list: bool,
}

impl RawAttr {
    pub(crate) fn meta_items(&self) -> Option<impl Iterator<Item = &str>> {
        if !self.is_list {
            return None;
        }
        let args = self.args.as_deref()?.trim();
        let mut rest = args;
        for (index, item) in split_meta_items(args).enumerate() {
            if index != 0 {
                rest = rest.strip_prefix(',')?.trim_start();
            }
            rest = rest.strip_prefix(item)?.trim_start();
        }
        (rest.is_empty() || (rest == "," && rest.len() < args.len())).then_some(split_meta_items(args))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum AdtKind {
    Struct,
    Enum,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum FieldsShape {
    Named,
    Tuple,
    Unit,
}

#[derive(Clone, Debug)]
pub(crate) struct ParsedField<'a> {
    pub(crate) attrs: GuardedVec<'a, RawAttr>,
    pub(crate) name: Option<String>,
    pub(crate) ty: String,
    pub(crate) ty_range: (usize, usize),
}

#[derive(Clone, Debug)]
pub(crate) struct ParsedVariant<'a> {
    pub(crate) attrs: GuardedVec<'a, RawAttr>,
    pub(crate) name: String,
    pub(crate) shape: FieldsShape,
    pub(crate) fields: GuardedVec<'a, ParsedField<'a>>,
    pub(crate) discriminant: Option<String>,
}

#[derive(Clone, Debug)]
pub(crate) struct GenericParam {
    /// Full parameter declaration without defaults (e.g. `'a`, `T: Clone`, `const N: usize`).
    pub(crate) decl: String,
    /// Argument form for `Type<...>` (e.g. `'a`, `T`, `N`).
    pub(crate) arg: String,
    pub(crate) kind: GenericParamKind,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum GenericParamKind {
    Lifetime,
    Type,
    Const,
}

#[derive(Clone, Debug)]
pub(crate) struct ParsedAdt<'a> {
    pub(crate) attrs: GuardedVec<'a, RawAttr>,
    pub(crate) vis: String,
    pub(crate) kind: AdtKind,
    pub(crate) name: String,
    pub(crate) generics: GuardedVec<'a, GenericParam>,
    pub(crate) where_predicates: GuardedVec<'a, String>,
    /// For structs: a single variant with `name == adt.name`. For enums: all variants.
    pub(crate) variants: GuardedVec<'a, ParsedVariant<'a>>,
}

impl ParsedAdt<'_> {
    pub(crate) fn impl_generics(&self, extra_lifetime: Option<&str>) -> String {
        if self.generics.is_empty() && extra_lifetime.is_none() {
            return String::new();
        }
        let mut out = String::from("<");
        let mut first = true;
        if let Some(lt) = extra_lifetime {
            out.push_str(lt);
            first = false;
        }
        for g in self.generics.iter() {
            if !first {
                out.push_str(", ");
            }
            out.push_str(&g.decl);
            first = false;
        }
        out.push('>');
        out
    }

    pub(crate) fn ty_generics(&self) -> String {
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

    pub(crate) fn where_clause_with_bounds(&self, extra_type_bounds: &[&str]) -> String {
        let mut preds = self.where_predicates.clone();
        for g in self.generics.iter() {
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

    pub(crate) fn check_attributes(&self) -> Result<(), Declined> {
        let members = || self.variants.iter().flat_map(|variant| {
            variant.attrs.iter().chain(variant.fields.iter().flat_map(|field| field.attrs.iter()))
        });
        if members().any(|attr| matches!(attr.path.as_str(), "cfg" | "cfg_attr")) {
            return Err(Declined::CfgOnMembers);
        }
        if self.attrs.iter().chain(members()).any(|attr| {
            attr.path != "derive" && !passive_attr(&attr.path) && !helper_attr(&attr.path)
        }) {
            return Err(Declined::Attribute);
        }
        Ok(())
    }
}

/// Render a single `TokenKind::Literal` back to valid Rust source syntax (including quotes).
fn write_literal(out: &mut String, kind: LitKind, text: &str, suffix_len: u32) {
    // Validated by well_formed_tokens. Keep a malformed literal intact if called directly.
    let split = usize::try_from(suffix_len).ok().and_then(|len| text.len().checked_sub(len));
    let (inside, suffix) = match split {
        Some(at) if text.is_char_boundary(at) => text.split_at(at),
        Some(_) | None => (text, ""),
    };
    if matches!(kind, LitKind::StrRaw(h) | LitKind::DocStrRaw(h) if !blaze_expand::raw_str_fits(h, inside)) {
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

/// The lexer exposes adjacency for every pair of punctuation tokens, even
/// when they do not spell a Rust operator. A number touching a dot can also
/// change tokenization. Use token kinds, since rendered text may end in a quote or
/// raw-string hash that was never a punctuation token.
fn must_separate_punct(prev: TokenKind, next: char) -> bool {
    match prev {
        TokenKind::Punct { spacing, .. } => spacing != Spacing::Joint && next != '\'',
        TokenKind::Literal { kind: LitKind::Integer | LitKind::Float, .. } => next == '.',
        TokenKind::Literal { .. } | TokenKind::Ident { .. }
        | TokenKind::Open(_) | TokenKind::Close(_) => false,
    }
}

/// Render a token slice `[start..end)` back into valid Rust source text.
pub(crate) fn render_tokens(stream: &TokenStream<'_>, start: usize, end: usize) -> String {
    let tokens = stream.tokens();
    let mut out = String::new();
    let mut previous = None;
    let mut prev_joint = false;
    let mut prev_word: Option<&str> = None;
    for (i, tok) in tokens.iter().enumerate().take(end).skip(start) {
        match tok.kind {
            TokenKind::Open(d) => {
                let space_before_open = match d {
                    Delim::Paren => matches!(
                        prev_word,
                        Some("if" | "while" | "match" | "for" | "return" | "in" | "as" | "let")
                    ),
                    Delim::Bracket | Delim::Brace | Delim::Invisible => true,
                };
                if space_before_open
                    && !out.is_empty()
                    && !prev_joint
                    && !out.ends_with(['(', '[', '{', '<', ':', '#'])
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
                let must_separate = previous.map_or(false, |kind| must_separate_punct(kind, c));
                if !out.is_empty()
                    && !prev_joint
                    && (must_separate
                        || ((is_leading_path_sep || !matches!(c, ',' | ';' | ':' | '.' | '>' | '!' | '?'))
                            && !out.ends_with(['(', '[', '{', ':', '\'', '<', '&', '#'])))
                {
                    out.push(' ');
                }
                out.push(c);
                prev_joint = spacing == Spacing::Joint;
                prev_word = None;
            }
            TokenKind::Ident { raw, .. } => {
                if !out.is_empty()
                    && !prev_joint
                    && (!out.ends_with(['(', '[', '{', '<', '\'', '.', '&', '#'])
                        || matches!(previous, Some(TokenKind::Literal { .. })))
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
                    && (!out.ends_with(['(', '[', '{', '<', ':', '\'', '.', '&'])
                        || matches!(previous, Some(TokenKind::Literal { .. })))
                {
                    out.push(' ');
                }
                write_literal(&mut out, kind, stream.text_at(i), suffix_len);
                prev_joint = false;
                prev_word = None;
            }
        }
        previous = Some(tok.kind);
    }
    out.trim().to_owned()
}

pub(crate) fn is_punct(stream: &TokenStream<'_>, at: usize, ch: char) -> bool {
    matches!(stream.tokens().get(at).map(|t| t.kind), Some(TokenKind::Punct { char: c, .. }) if c == ch)
}

pub(crate) fn is_pair(stream: &TokenStream<'_>, at: usize, first: char, second: char) -> bool {
    matches!(stream.tokens().get(at).map(|t| t.kind),
        Some(TokenKind::Punct { char: ch, spacing: Spacing::Joint }) if ch == first)
        && is_punct(stream, at + 1, second)
}

fn arrow_end(stream: &TokenStream<'_>, at: usize) -> bool {
    at.checked_sub(1).map_or(false, |before| is_pair(stream, before, '-', '>'))
}

pub(crate) fn is_ident(stream: &TokenStream<'_>, at: usize, want: &str) -> bool {
    matches!(stream.tokens().get(at).map(|t| t.kind), Some(TokenKind::Ident { .. }))
        && stream.text_at(at) == want
}

pub(crate) fn is_any_ident(stream: &TokenStream<'_>, at: usize) -> bool {
    matches!(stream.tokens().get(at).map(|t| t.kind), Some(TokenKind::Ident { .. }))
}

pub(crate) fn parse_attrs<'a>(stream: &TokenStream<'a>, i: &mut usize, end: usize) -> Option<GuardedVec<'a, RawAttr>> {
    let tokens = stream.tokens();
    let mut attrs = with alloc = stream.allocator() { GuardedVec::empty() };
    while *i < end && is_punct(stream, *i, '#') {
        // Inner attributes `#![...]` are unexpected on derive input: declined.
        if *i + 1 < end && is_punct(stream, *i + 1, '!') {
            return None;
        }
        if *i + 1 >= end
            || !matches!(tokens.get(*i + 1)?.kind, TokenKind::Open(Delim::Bracket))
        {
            return None;
        }
        let open_bracket = *i + 1;
        let close_bracket = stream.close_of(open_bracket).filter(|close| *close < end)?;
        let (_, _, p) = attribute_path(stream, open_bracket + 1, close_bracket)?;
        let path = render_tokens(stream, open_bracket + 1, p);
        let mut args = None;
        let mut is_list = false;
        if p < close_bracket {
            if matches!(tokens.get(p)?.kind, TokenKind::Open(Delim::Paren)) {
                let close_p = stream.close_of(p)?;
                if close_p + 1 != close_bracket {
                    return None;
                }
                args = Some(render_tokens(stream, p + 1, close_p));
                is_list = true;
            } else if is_punct(stream, p, '=') && p + 1 < close_bracket {
                args = Some(render_tokens(stream, p + 1, close_bracket));
            } else {
                return None;
            }
        }
        attrs.push(RawAttr { path, args, is_list });
        *i = close_bracket + 1;
    }
    Some(attrs)
}

pub(crate) fn parse_visibility(stream: &TokenStream<'_>, i: &mut usize, end: usize) -> String {
    let start = *i;
    if *i < end && is_ident(stream, *i, "pub") {
        *i += 1;
        if *i < end && matches!(stream.tokens().get(*i).map(|t| t.kind), Some(TokenKind::Open(Delim::Paren))) {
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
pub(crate) fn find_top_level(stream: &TokenStream<'_>, start: usize, end: usize, stop: &[char]) -> usize {
    let tokens = stream.tokens();
    let mut i = start;
    let mut angle_depth: usize = 0;
    while i < end {
        let Some(token) = tokens.get(i) else { return end };
        match token.kind {
            TokenKind::Open(_) => {
                if let Some(c) = stream.close_of(i) {
                    i = c + 1;
                    continue;
                }
            }
            TokenKind::Punct { char: '<', .. } => {
                angle_depth += 1;
            }
            TokenKind::Punct { char: '>', .. } if !arrow_end(stream, i) => {
                if angle_depth > 0 {
                    angle_depth -= 1;
                } else if stop.contains(&'>') {
                    return i;
                }
            }
            TokenKind::Punct { char: c, .. } if c != '>' && angle_depth == 0 && stop.contains(&c) => {
                return i;
            }
            TokenKind::Ident { .. } | TokenKind::Literal { .. } | TokenKind::Punct { .. } | TokenKind::Close(_) => {}
        }
        i += 1;
    }
    end
}

pub(crate) fn parse_generics<'a>(stream: &TokenStream<'a>, i: &mut usize, end: usize) -> Option<GuardedVec<'a, GenericParam>> {
    if *i >= end || !is_punct(stream, *i, '<') {
        return Some(with alloc = stream.allocator() { GuardedVec::empty() });
    }
    let close = find_top_level(stream, *i + 1, end, &['>']);
    if close >= end || !is_punct(stream, close, '>') {
        return None;
    }
    let mut params = with alloc = stream.allocator() { GuardedVec::empty() };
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
                let arg = render_tokens(stream, p, p + 2);
                let decl = render_tokens(stream, p, decl_end);
                params.push(GenericParam { decl, arg, kind: GenericParamKind::Lifetime });
            } else if is_ident(stream, p, "const") && p + 1 < decl_end && is_any_ident(stream, p + 1)
            {
                let arg = render_tokens(stream, p + 1, p + 2);
                let decl = render_tokens(stream, p, decl_end);
                params.push(GenericParam { decl, arg, kind: GenericParamKind::Const });
            } else if is_any_ident(stream, p) {
                let arg = render_tokens(stream, p, p + 1);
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

pub(crate) fn parse_where_clause<'a>(stream: &TokenStream<'a>, i: &mut usize, end: usize) -> Option<GuardedVec<'a, String>> {
    if *i >= end || !is_ident(stream, *i, "where") {
        return Some(with alloc = stream.allocator() { GuardedVec::empty() });
    }
    *i += 1;
    let tokens = stream.tokens();
    // Find the end of the where clause: `{` or `;` at top level.
    let mut clause_end = *i;
    let mut angle = 0usize;
    while clause_end < end {
        match tokens.get(clause_end)?.kind {
            TokenKind::Open(Delim::Brace) if angle == 0 => break,
            TokenKind::Open(_) => {
                if let Some(c) = stream.close_of(clause_end) {
                    clause_end = c + 1;
                    continue;
                }
            }
            TokenKind::Punct { char: ';', .. } if angle == 0 => break,
            TokenKind::Punct { char: '<', .. } => angle += 1,
            TokenKind::Punct { char: '>', .. } if !arrow_end(stream, clause_end) => angle = angle.saturating_sub(1),
            TokenKind::Ident { .. } | TokenKind::Literal { .. } | TokenKind::Punct { .. } | TokenKind::Close(_) => {}
        }
        clause_end += 1;
    }

    let mut preds = with alloc = stream.allocator() { GuardedVec::empty() };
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

fn parse_fields<'a>(stream: &TokenStream<'a>, open: usize, close: usize, shape: FieldsShape) -> Option<GuardedVec<'a, ParsedField<'a>>> {
    let mut fields = with alloc = stream.allocator() { GuardedVec::empty() };
    let mut p = open + 1;
    while p < close {
        let attrs = parse_attrs(stream, &mut p, close)?;
        if p >= close {
            return None;
        }
        parse_visibility(stream, &mut p, close);
        let name = if shape == FieldsShape::Named {
            if p + 1 >= close || !is_any_ident(stream, p) || !is_punct(stream, p + 1, ':') {
                return None;
            }
            p += 2;
            Some(render_tokens(stream, p - 2, p - 1))
        } else {
            None
        };
        let comma = find_top_level(stream, p, close, &[',']);
        // A comparison in a default expression can look like an unclosed generic
        // and hide later fields from an unsafe derive's per-field checks.
        if find_top_level(stream, p, comma, &['=']) != comma {
            return None;
        }
        let ty_end = comma;
        let ty = render_tokens(stream, p, ty_end);
        if ty.is_empty() {
            return None;
        }
        fields.push(ParsedField { attrs, name, ty, ty_range: (p, ty_end) });
        p = if comma < close { comma + 1 } else { close };
    }
    Some(fields)
}

pub(crate) fn parse_adt<'a>(stream: &TokenStream<'a>) -> Option<ParsedAdt<'a>> {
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
    let name = render_tokens(stream, i, i + 1);
    i += 1;

    let generics = parse_generics(stream, &mut i, end)?;

    // A tuple struct declares its fields before the where clause.
    let tuple = if kind == AdtKind::Struct && i < end && matches!(tokens.get(i)?.kind, TokenKind::Open(Delim::Paren)) {
        let close = stream.close_of(i)?;
        let fields = parse_fields(stream, i, close, FieldsShape::Tuple)?;
        i = close + 1;
        Some(fields)
    } else {
        None
    };
    let where_predicates = parse_where_clause(stream, &mut i, end)?;
    let variants = match kind {
        AdtKind::Struct => {
            let (shape, fields) = if i + 1 == end && is_punct(stream, i, ';') {
                match tuple {
                    Some(fields) => (FieldsShape::Tuple, fields),
                    None => (FieldsShape::Unit, with alloc = stream.allocator() { GuardedVec::empty() }),
                }
            } else if tuple.is_none() && i < end && matches!(tokens.get(i)?.kind, TokenKind::Open(Delim::Brace))
                && stream.close_of(i)? + 1 == end
            {
                (FieldsShape::Named, parse_fields(stream, i, end - 1, FieldsShape::Named)?)
            } else {
                return None;
            };
            let mut variants = with alloc = stream.allocator() { GuardedVec::empty() };
            variants.push(ParsedVariant {
                attrs: with alloc = stream.allocator() { GuardedVec::empty() },
                name: name.clone(),
                shape,
                fields,
                discriminant: None,
            });
            variants
        }
        AdtKind::Enum => {
            if i >= end || !matches!(tokens.get(i)?.kind, TokenKind::Open(Delim::Brace)) {
                return None;
            }
            let close = stream.close_of(i)?;
            if close + 1 != end {
                return None;
            }
            let mut p = i + 1;
            let mut variants = with alloc = stream.allocator() { GuardedVec::empty() };
            let mut extents = None;
            while p < close {
                let v_attrs = parse_attrs(stream, &mut p, close)?;
                if p >= close {
                    return None;
                }
                if !is_any_ident(stream, p) {
                    return None;
                }
                let v_name = render_tokens(stream, p, p + 1);
                p += 1;
                let shape = match tokens.get(p).map(|token| token.kind) {
                    Some(TokenKind::Open(Delim::Brace)) if p < close => FieldsShape::Named,
                    Some(TokenKind::Open(Delim::Paren)) if p < close => FieldsShape::Tuple,
                    None | Some(TokenKind::Open(_) | TokenKind::Close(_) | TokenKind::Punct { .. }
                        | TokenKind::Ident { .. } | TokenKind::Literal { .. }) => FieldsShape::Unit,
                };
                let fields = if shape == FieldsShape::Unit {
                    with alloc = stream.allocator() { GuardedVec::empty() }
                } else {
                    let c = stream.close_of(p)?;
                    let fields = parse_fields(stream, p, c, shape)?;
                    p = c + 1;
                    fields
                };
                let (discriminant, comma) = if is_punct(stream, p, '=') && p + 1 < close {
                    let alloc = stream.allocator();
                    let extents = extents.get_or_insert_with(|| SyntaxExtents::new(stream, alloc));
                    let comma = extents.expression_end(p + 1, alloc).ok()?;
                    if comma <= p + 1 || comma > close {
                        return None;
                    }
                    (Some(render_tokens(stream, p + 1, comma)), comma)
                } else {
                    (None, p)
                };
                if comma > close || (comma != close && !is_punct(stream, comma, ',')) {
                    return None;
                }
                p = if comma < close { comma + 1 } else { close };
                variants.push(ParsedVariant { attrs: v_attrs, name: v_name, shape, fields, discriminant });
            }
            variants
        }
    };
    // Emitters can repeat the item name, generics, bounds and helper paths
    // for every field, variant and inferred generic bound. Bound that product
    // before generating text.
    let sites = variants.iter().try_fold(1 + generics.len(), |n, v| n.checked_add(1 + v.fields.len()))?;
    let mut remaining = MAX_PATCH_BYTES / sites;
    for token in tokens {
        remaining = remaining.checked_sub(usize::try_from(token.text.len).ok()?)?.checked_sub(1)?;
    }
    Some(ParsedAdt { attrs, vis, kind, name, generics, where_predicates, variants })
}

// =================================================================================================
// Case Conversion & Attribute Parsing Helpers
// =================================================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum RenameRule {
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
    pub(crate) fn parse(s: &str) -> Option<Self> {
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

    pub(crate) fn apply(self, ident: &str) -> String {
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

/// Write a separated sequence directly into one source buffer.
pub(crate) fn join_source<T: AsRef<str>>(items: impl Iterator<Item = T>, separator: &str) -> String {
    let mut source = String::new();
    for (index, item) in items.enumerate() {
        if index != 0 {
            source.push_str(separator);
        }
        source.push_str(item.as_ref());
    }
    source
}

pub(crate) fn to_snake_case(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 4);
    let mut chars = s.chars().peekable();
    let mut previous = None;
    while let Some(c) = chars.next() {
        let before = previous.replace(c);
        if c == '-' {
            out.push('_');
            continue;
        }
        if c.is_ascii_uppercase() {
            if let Some(prev) = before {
                let next_lower = chars.peek().map_or(false, |n| n.is_ascii_lowercase());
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

pub(crate) fn to_pascal_case(s: &str) -> String {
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
fn split_meta_items(s: &str) -> impl Iterator<Item = &str> {
    let mut depth = 0usize;
    let mut in_str = false;
    let mut escaped = false;
    s.split(move |ch| {
        if in_str {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                in_str = false;
            }
        } else {
            match ch {
                '"' => in_str = true,
                '(' | '[' | '{' => depth += 1,
                ')' | ']' | '}' => depth = depth.saturating_sub(1),
                ',' if depth == 0 => return true,
                _ => {}
            }
        }
        false
    }).map(str::trim).filter(|item| !item.is_empty())
}

pub(crate) fn unquote_str(s: &str) -> Option<String> {
    let s = s.trim();
    let inner = s.strip_prefix('"')?.strip_suffix('"')?;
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
        } else if c == '"' {
            return None;
        } else {
            out.push(c);
        }
    }
    Some(out)
}

pub(crate) fn quote_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for c in s.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\0' => out.push_str("\\0"),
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

#[derive(Clone, Default)]
struct SerdeContainerAttrs {
    rename: Option<String>,
    rename_all: RenameRule,
    rename_all_fields: RenameRule,
    transparent: bool,
    default: bool,
    default_path: Option<String>,
    deny_unknown_fields: bool,
    crate_path: Option<String>,
    bound: SerdeBounds,
    tag: Option<String>,
    content: Option<String>,
    untagged: bool,
}

impl Default for RenameRule {
    fn default() -> Self {
        Self::None
    }
}

#[derive(Clone, Default)]
struct SerdeBounds {
    serialize: Option<String>,
    deserialize: Option<String>,
}

/// Only splice simple paths into generated Rust. More complex expression paths
/// require the original derive's parser.
fn attribute_path_value(value: &str) -> Option<String> {
    let value = unquote_str(value)?;
    let value = value.trim();
    let path = value.strip_prefix("::").unwrap_or(value);
    for part in path.split("::") {
        let part = part.trim();
        let mut chars = part.strip_prefix("r#").unwrap_or(part).chars();
        if !chars.next().map_or(false, |c| c == '_' || c.is_alphabetic())
            || !chars.all(|c| c == '_' || c.is_alphanumeric())
        {
            return None;
        }
    }
    Some(value.to_owned())
}

impl SerdeBounds {
    fn parse(&mut self, item: &str) -> Option<()> {
        let simple_bounds = |value: &str| {
            let text = unquote_str(value)?;
            let simple = text.chars().all(|c| c.is_alphanumeric() || c.is_whitespace()
                || matches!(c, '_' | ':' | ',' | '+' | '\'' | '<' | '>' | '=' | '?'));
            simple.then_some(text)
        };
        let tail = item.strip_prefix("bound")?.trim_start();
        if let Some(value) = tail.strip_prefix('=') {
            if self.serialize.is_some() || self.deserialize.is_some() {
                return None;
            }
            let bound = simple_bounds(value)?;
            self.serialize = Some(bound.clone());
            self.deserialize = Some(bound);
        } else {
            let args = tail.strip_prefix('(')?.strip_suffix(')')?;
            for entry in split_meta_items(args) {
                let (direction, value) = entry.split_once('=')?;
                let bound = Some(simple_bounds(value)?);
                match direction.trim() {
                    "serialize" if self.serialize.is_none() => self.serialize = bound,
                    "deserialize" if self.deserialize.is_none() => self.deserialize = bound,
                    _ => return None,
                }
            }
        }
        Some(())
    }

    fn get(&self, deserialize: bool) -> Option<&str> {
        if deserialize { self.deserialize.as_deref() } else { self.serialize.as_deref() }
    }
}

#[derive(Clone, Default)]
struct SerdeFieldAttrs<'a> {
    rename: Option<String>,
    rename_all: RenameRule,
    aliases: Option<GuardedVec<'a, String>>,
    default: bool,
    default_path: Option<String>,
    skip_serializing: bool,
    skip_deserializing: bool,
    skip_serializing_if: Option<String>,
    serialize_with: Option<String>,
    deserialize_with: Option<String>,
    borrow: Option<String>,
    bound: SerdeBounds,
    other: bool,
    untagged: bool,
}

fn parse_serde_container_attrs(attrs: &[RawAttr], ignore_unknown: bool) -> Option<SerdeContainerAttrs> {
    let mut out = SerdeContainerAttrs::default();
    for attr in attrs {
        if attr.path != "serde" {
            continue;
        }
        for item in attr.meta_items()? {
            if item == "transparent" {
                out.transparent = true;
            } else if item == "default" {
                out.default = true;
            } else if item == "deny_unknown_fields" {
                out.deny_unknown_fields = true;
            } else if item == "untagged" {
                out.untagged = true;
            } else if item.strip_prefix("bound").map_or(false, |tail| tail.trim_start().starts_with(['=', '(']))
            {
                out.bound.parse(item)?;
            } else if let Some((k, v)) = item.split_once('=') {
                let k = k.trim();
                let v = v.trim();
                match k {
                    "rename" => out.rename = Some(unquote_str(v)?),
                    "rename_all" => out.rename_all = RenameRule::parse(&unquote_str(v)?)?,
                    "rename_all_fields" => out.rename_all_fields = RenameRule::parse(&unquote_str(v)?)?,
                    "default" => {
                        out.default = true;
                        out.default_path = Some(attribute_path_value(v)?);
                    }
                    "crate" => out.crate_path = Some(attribute_path_value(v)?),
                    "tag" => out.tag = Some(unquote_str(v)?),
                    "content" => out.content = Some(unquote_str(v)?),
                    _ if ignore_unknown => {}
                    _ => return None,
                }
            } else if !ignore_unknown {
                return None;
            }
        }
    }
    Some(out)
}

fn parse_serde_field_attrs<'a>(alloc: Alloc<'a>, attrs: &[RawAttr], variant: bool, ignore_unknown: bool) -> Option<SerdeFieldAttrs<'a>> {
    let mut out = SerdeFieldAttrs::default();
    for attr in attrs {
        if attr.path != "serde" {
            continue;
        }
        for item in attr.meta_items()? {
            if item == "default" && !variant {
                out.default = true;
            } else if item == "skip" {
                out.skip_serializing = true;
                out.skip_deserializing = true;
            } else if item == "skip_serializing" {
                out.skip_serializing = true;
            } else if item == "skip_deserializing" {
                out.skip_deserializing = true;
            } else if item == "borrow" && !variant {
                out.borrow = Some(String::new());
            } else if item == "other" && variant {
                out.other = true;
            } else if item == "untagged" && variant {
                out.untagged = true;
            } else if item.strip_prefix("bound").map_or(false, |tail| tail.trim_start().starts_with(['=', '(']))
            {
                out.bound.parse(item)?;
            } else if let Some((k, v)) = item.split_once('=') {
                let k = k.trim();
                let v = v.trim();
                match k {
                    "rename" => out.rename = Some(unquote_str(v)?),
                    "rename_all" if variant => out.rename_all = RenameRule::parse(&unquote_str(v)?)?,
                    "alias" => out.aliases.get_or_insert_with(|| with alloc = alloc { GuardedVec::empty() }).push(unquote_str(v)?),
                    "default" if !variant => {
                        out.default = true;
                        out.default_path = Some(attribute_path_value(v)?);
                    }
                    "skip_serializing_if" if !variant => out.skip_serializing_if = Some(attribute_path_value(v)?),
                    "borrow" if !variant => out.borrow = Some(unquote_str(v)?),
                    "serialize_with" => out.serialize_with = Some(attribute_path_value(v)?),
                    "deserialize_with" => out.deserialize_with = Some(attribute_path_value(v)?),
                    "with" => {
                        let module = attribute_path_value(v)?;
                        out.serialize_with = Some(format!("{module}::serialize"));
                        out.deserialize_with = Some(format!("{module}::deserialize"));
                    }
                    _ if ignore_unknown => {}
                    _ => return None,
                }
            } else if !ignore_unknown {
                return None;
            }
        }
    }
    Some(out)
}

/// What serde's predicate read of an accepted input.
struct SerdePlan<'a> {
    adt: ParsedAdt<'a>,
    cattrs: SerdeContainerAttrs,
    variant_attrs: GuardedVec<'a, SerdeFieldAttrs<'a>>,
    field_attrs: GuardedVec<'a, GuardedVec<'a, SerdeFieldAttrs<'a>>>,
    is_deserialize: bool,
}

fn serde_type_mentions(ty: &str, name: &str) -> bool {
    ty.split(|c: char| !c.is_alphanumeric() && !matches!(c, '_' | '\'' | '#'))
        .any(|token| token == name)
}

fn serde_borrowed_lifetimes<'a, 'alloc, 'scratch>(
    alloc: Alloc<'scratch>,
    adt: &'a ParsedAdt<'alloc>,
    field: &ParsedField<'_>,
    attrs: &SerdeFieldAttrs<'_>,
) -> Option<GuardedVec<'scratch, &'a str>> {
    let ty = field.ty.trim();
    let implied = ty.strip_prefix('&').map_or(false, |target| {
        let target = target.trim_start();
        let target = target.split_once(' ').map_or(target, |(first, rest)| {
            if first.starts_with('\'') { rest.trim_start() } else { target }
        });
        target == "str" || target.chars().filter(|c| !c.is_whitespace()).eq("[u8]".chars())
    });
    if attrs.borrow.is_some() && serde_type_mentions(ty, "Cow") {
        // Serde installs a specialized, borrowing visitor for these fields.
        return None;
    }
    let available = collect_column(alloc, adt.generics.iter().filter_map(|g| {
        (g.kind == GenericParamKind::Lifetime && serde_type_mentions(ty, &g.arg))
            .then_some(g.arg.as_str())
    }));
    let Some(explicit) = attrs.borrow.as_deref() else {
        return Some(if implied { available } else { with alloc = alloc { GuardedVec::empty() } });
    };
    if explicit.is_empty() {
        return (!available.is_empty()).then_some(available);
    }
    let requested = explicit.split('+').map(str::trim);
    if requested.clone().any(|name| !available.contains(&name)) {
        return None;
    }
    Some(collect_column(alloc, available.iter().copied().filter(|name| implied || requested.clone().any(|item| item == *name))))
}

fn serde_default_expr(path: Option<&str>) -> String {
    format!("{}()", path.unwrap_or("::core::default::Default::default"))
}

fn serde_variant_field_rule(container: &SerdeContainerAttrs, variant: &SerdeFieldAttrs<'_>) -> RenameRule {
    if variant.rename_all == RenameRule::None { container.rename_all_fields } else { variant.rename_all }
}

fn serde_field_name(rule: RenameRule, field: &str) -> String {
    let field = field.strip_prefix("r#").unwrap_or(field);
    match rule {
        RenameRule::None | RenameRule::Lower | RenameRule::Snake => field.to_owned(),
        RenameRule::ScreamingSnake => field.to_ascii_uppercase(),
        RenameRule::Kebab => field.replace('_', "-"),
        RenameRule::ScreamingKebab => field.to_ascii_uppercase().replace('_', "-"),
        RenameRule::Camel | RenameRule::Pascal | RenameRule::Upper => rule.apply(field),
    }
}

fn serde_variant_name(rule: RenameRule, variant: &str) -> String {
    let variant = variant.strip_prefix("r#").unwrap_or(variant);
    match rule {
        RenameRule::Camel => {
            let mut chars = variant.chars();
            let first = chars.next().into_iter().map(|ch| ch.to_ascii_lowercase()).collect::<String>();
            first + chars.as_str()
        }
        RenameRule::Pascal => variant.to_owned(),
        RenameRule::Snake | RenameRule::ScreamingSnake | RenameRule::Kebab | RenameRule::ScreamingKebab => {
            let mut name = String::new();
            for (i, ch) in variant.chars().enumerate() {
                if i > 0 && ch.is_uppercase() {
                    name.push(if matches!(rule, RenameRule::Kebab | RenameRule::ScreamingKebab) { '-' } else { '_' });
                }
                name.push(if matches!(rule, RenameRule::ScreamingSnake | RenameRule::ScreamingKebab) {
                    ch.to_ascii_uppercase()
                } else {
                    ch.to_ascii_lowercase()
                });
            }
            name
        }
        RenameRule::None | RenameRule::Lower | RenameRule::Upper => rule.apply(variant),
    }
}

fn serde_where_clause(
    alloc: Alloc<'_>,
    adt: &ParsedAdt<'_>,
    container: &SerdeContainerAttrs,
    variants: &[SerdeFieldAttrs<'_>],
    fields: &[GuardedVec<'_, SerdeFieldAttrs<'_>>],
    deserialize: bool,
    sp: &str,
) -> String {
    let mut predicates = adt.where_predicates.clone();
    let mut add = |bound: &str| {
        let bound = bound.trim().trim_end_matches(',').trim_end();
        if !bound.is_empty() && !predicates.iter().any(|p| p == bound) {
            predicates.push(bound.to_owned());
        }
    };
    let container_bound = container.bound.get(deserialize);
    if let Some(bound) = container_bound {
        add(bound);
    } else if deserialize && container.default && container.default_path.is_none() {
        add(&format!("{}{}: ::core::default::Default", adt.name, adt.ty_generics()));
    }
    for ((v, va), variant_fields) in adt.variants.iter().zip(variants).zip(fields) {
        let variant_bound = va.bound.get(deserialize);
        if let Some(bound) = variant_bound {
            add(bound);
        }
        for (f, fa) in v.fields.iter().zip(variant_fields.iter()) {
            let field_bound = fa.bound.get(deserialize);
            if let Some(bound) = field_bound {
                add(bound);
            }
            if deserialize && !va.skip_deserializing && !fa.skip_deserializing {
                if let Some(lifetimes) = serde_borrowed_lifetimes(alloc, adt, f, fa) {
                    for lt in lifetimes.iter() {
                        add(&format!("'de: {lt}"));
                    }
                }
            }
            if container_bound.is_some() {
                continue;
            }
            for g in adt.generics.iter() {
                if g.kind != GenericParamKind::Type || !serde_type_mentions(&f.ty, &g.arg) {
                    continue;
                }
                if deserialize {
                    if !va.skip_deserializing && (fa.skip_deserializing || fa.default) && fa.default_path.is_none() {
                        add(&format!("{}: ::core::default::Default", g.arg));
                    }
                    if !va.skip_deserializing && !fa.skip_deserializing && fa.deserialize_with.is_none()
                        && va.deserialize_with.is_none()
                        && field_bound.is_none() && variant_bound.is_none()
                    {
                        add(&format!("{}: {sp}::Deserialize<'de>", g.arg));
                    }
                } else if !va.skip_serializing && !fa.skip_serializing && fa.serialize_with.is_none()
                    && va.serialize_with.is_none()
                    && field_bound.is_none() && variant_bound.is_none()
                {
                    add(&format!("{}: {sp}::Serialize", g.arg));
                }
            }
        }
    }
    if predicates.is_empty() { String::new() } else { format!(" where {}", predicates.join(", ")) }
}

fn serde_visitor_declaration(adt: &ParsedAdt<'_>) -> String {
    if adt.generics.is_empty() {
        String::from("struct __Visitor;")
    } else {
        format!(
            "struct __Visitor{}(::core::marker::PhantomData<{}{}>){};",
            adt.impl_generics(None), adt.name, adt.ty_generics(), adt.where_clause_with_bounds(&[]),
        )
    }
}

/// serde's predicate (module docs' table): every check the emitters rely on is made here.
fn plan_serde<'a>(stream: &TokenStream<'a>, is_deserialize: bool) -> Result<SerdePlan<'a>, Declined> {
    plan_serde_with_plant(stream, is_deserialize, false)
}

fn plan_serde_with_plant<'a>(stream: &TokenStream<'a>, is_deserialize: bool, ignore_unknown: bool) -> Result<SerdePlan<'a>, Declined> {
    let adt = parse_adt(stream).ok_or(Declined::Unparsed)?;
    adt.check_attributes()?;
    let cattrs = parse_serde_container_attrs(&adt.attrs, ignore_unknown).ok_or(Declined::Attribute)?;
    if adt.generics.iter().any(|g| {
        matches!(g.arg.as_str(), "'de" | "'__blaze_ser" | "__A" | "__D" | "__E" | "__S"
            | "__Visitor" | "__Field")
    }) {
        return Err(Declined::Generics);
    }
    if !bytemuck_repr(&adt.attrs).map_or(false, |repr| repr.packed.is_none())
        || adt.where_predicates.iter().any(|bound| serde_type_mentions(bound, "Self"))
        || adt.generics.iter().any(|param| serde_type_mentions(&param.decl, "Self"))
    {
        return Err(Declined::Attribute);
    }
    if (adt.kind == AdtKind::Enum && cattrs.default)
        || (adt.kind == AdtKind::Struct && cattrs.rename_all_fields != RenameRule::None)
        || (cattrs.content.is_some() && (cattrs.tag.is_none() || cattrs.content == cattrs.tag))
        || (cattrs.untagged && cattrs.tag.is_some())
        || (adt.kind == AdtKind::Struct && (cattrs.tag.is_some() || cattrs.untagged))
        || (is_deserialize && (cattrs.tag.is_some() || cattrs.untagged))
    {
        return Err(Declined::Attribute);
    }
    let alloc = stream.allocator();
    let mut variant_attrs = with alloc = alloc { GuardedVec::empty() };
    let mut field_attrs = with alloc = alloc { GuardedVec::empty() };
    for v in adt.variants.iter() {
        if adt.kind == AdtKind::Enum {
            let va = parse_serde_field_attrs(alloc, &v.attrs, true, ignore_unknown).ok_or(Declined::Attribute)?;
            if va.other || (is_deserialize && (va.untagged || va.deserialize_with.is_some())) {
                return Err(Declined::Attribute);
            }
            if cattrs.tag.is_some() && cattrs.content.is_none() && !va.untagged
                && (v.shape == FieldsShape::Tuple || va.serialize_with.is_some())
            {
                return Err(Declined::Shape);
            }
            variant_attrs.push(va);
        } else {
            variant_attrs.push(SerdeFieldAttrs::default());
        }
        let mut v_fattrs = with alloc = alloc { GuardedVec::empty() };
        for f in v.fields.iter() {
            let fa = parse_serde_field_attrs(alloc, &f.attrs, false, ignore_unknown).ok_or(Declined::Attribute)?;
            if (fa.skip_serializing_if.is_some() && v.shape == FieldsShape::Tuple && v.fields.len() == 1)
                || serde_type_mentions(&f.ty, "Self")
                || (is_deserialize && serde_type_mentions(&f.ty, "'static") && f.ty.trim_start().starts_with('&'))
            {
                return Err(Declined::Attribute);
            }
            if fa.borrow.is_some() && serde_borrowed_lifetimes(alloc, &adt, f, &fa).is_none() {
                return Err(Declined::Attribute);
            }
            v_fattrs.push(fa);
        }
        field_attrs.push(v_fattrs);
    }

    // `#[serde(transparent)]` only on single-field struct without skipping that field.
    if cattrs.transparent {
        if adt.kind != AdtKind::Struct || adt.variants.first().ok_or(Declined::Shape)?.fields.len() != 1 {
            return Err(Declined::Shape);
        }
        let field = field_attrs.first().and_then(|fields| fields.first()).ok_or(Declined::Shape)?;
        if field.skip_serializing || field.skip_deserializing || field.skip_serializing_if.is_some() {
            return Err(Declined::Attribute);
        }
    }

    // A skipped field of a newtype variant changes its effective representation.
    if is_deserialize && adt.kind == AdtKind::Enum {
        if adt.variants.is_empty() {
            return Err(Declined::Shape);
        }
        for (vi, v) in adt.variants.iter().enumerate() {
            if variant_attrs.get(vi).ok_or(Declined::Shape)?.skip_deserializing {
                continue;
            }
            if v.shape == FieldsShape::Tuple && v.fields.len() == 1
                && field_attrs.get(vi).and_then(|fields| fields.first()).ok_or(Declined::Shape)?.skip_deserializing
            {
                return Err(Declined::Shape);
            }
        }
    }
    Ok(SerdePlan { adt, cattrs, variant_attrs, field_attrs, is_deserialize })
}

// Generic bounds can be repeated in every generated visitor. Keep a failed
// write sticky so no truncated expansion can reach the lexer.
#[derive(Default)]
struct PatchText {
    code: String,
    failed: bool,
}

impl core::fmt::Write for PatchText {
    fn write_str(&mut self, text: &str) -> core::fmt::Result {
        if self.failed || text.len() > MAX_PATCH_BYTES - self.code.len()
            || self.code.try_reserve(text.len()).is_err()
        {
            self.failed = true;
            return Err(core::fmt::Error);
        }
        self.code.push_str(text);
        Ok(())
    }
}

impl PatchText {
    fn finish(self) -> Option<String> {
        (!self.failed).then_some(self.code)
    }
}

fn collect_column<'a, T>(alloc: Alloc<'a>, items: impl Iterator<Item = T>) -> GuardedVec<'a, T> {
    let mut column = with alloc = alloc { GuardedVec::empty() };
    for item in items {
        column.push(item);
    }
    column
}

/// serde's emitter over an accepted plan.
fn emit_serde(plan: &SerdePlan<'_>, alloc: Alloc<'_>) -> Option<String> {
    let SerdePlan { adt, cattrs, variant_attrs, field_attrs, is_deserialize } = plan;
    let serde_path = cattrs.crate_path.as_deref().unwrap_or("_serde");
    let extern_crate = if cattrs.crate_path.is_none() {
        "extern crate serde as _serde;\n"
    } else {
        ""
    };

    let body = if !*is_deserialize {
        gen_serde_serialize(alloc, adt, cattrs, variant_attrs, field_attrs, serde_path)?
    } else {
        gen_serde_deserialize(alloc, adt, cattrs, variant_attrs, field_attrs, serde_path)?
    };

    let mut out = PatchText::default();
    write!(out, "#[doc(hidden)] const _: () = {{\n{extern_crate}{body}\n}};").ok()?;
    out.finish()
}

fn gen_serde_serialize<'a>(
    alloc: Alloc<'_>,
    adt: &ParsedAdt<'a>,
    cattrs: &SerdeContainerAttrs,
    vattrs: &[SerdeFieldAttrs<'a>],
    fattrs: &[GuardedVec<'a, SerdeFieldAttrs<'a>>],
    sp: &str,
) -> Option<String> {
    let name = &adt.name;
    let container_wire = quote_str(cattrs.rename.as_deref().unwrap_or(name.trim_start_matches("r#")));
    let impl_g = adt.impl_generics(None);
    let ty_g = adt.ty_generics();
    let where_c = serde_where_clause(alloc, adt, cattrs, vattrs, fattrs, false, sp);
    let ctx = SerdeSer { adt, where_c: &where_c, sp };
    let mut out = PatchText::default();
    if cattrs.content.is_some() {
        let _ = writeln!(out, r#"
struct __AdjacentTag(&'static str, u32, &'static str);
impl {sp}::Serialize for __AdjacentTag {{
    fn serialize<__S: {sp}::Serializer>(&self, serializer: __S) -> ::core::result::Result<__S::Ok, __S::Error> {{
        {sp}::Serializer::serialize_unit_variant(serializer, self.0, self.1, self.2)
    }}
}}
"#);
    }
    let _ = writeln!(out, "#[automatically_derived] impl{impl_g} {sp}::Serialize for {name}{ty_g}{where_c} {{");
    let _ = writeln!(out, "    fn serialize<__S: {sp}::Serializer>(&self, __serializer: __S) -> ::core::result::Result<__S::Ok, __S::Error> {{");

    if adt.kind == AdtKind::Enum {
        let _ = writeln!(out, "        match self {{");
    }
    for (i, variant) in adt.variants.iter().enumerate() {
        let va = vattrs.get(i)?;
        let fa = fattrs.get(i)?;
        let is_enum = adt.kind == AdtKind::Enum;
        let accesses = collect_column(alloc, variant.fields.iter().enumerate().map(|(field_i, item)| {
            if is_enum { format!("__f{field_i}") }
            else if let Some(field) = &item.name { format!("&self.{field}") }
            else { format!("&self.{field_i}") }
        }));
        let data = SerdeSerFields { variant, attrs: fa, access: &accesses,
            rename: if is_enum { serde_variant_field_rule(cattrs, va) } else { cattrs.rename_all } };
        if !is_enum {
            if cattrs.transparent {
                let path = fa.first()?.serialize_with.as_deref().map(str::to_owned)
                    .unwrap_or_else(|| format!("{sp}::Serialize::serialize"));
                let _ = writeln!(out, "        {path}({}, __serializer)", accesses.first()?);
            } else {
                ctx.payload(&mut out, &data, &container_wire, SerdeSerMode::Struct)?;
            }
            continue;
        }
        let pattern = variant_ref_pattern(name, variant);
        let wire = quote_str(&va.rename.clone()
            .unwrap_or_else(|| serde_variant_name(cattrs.rename_all, &variant.name)));
        let _ = writeln!(out, "            {pattern} => {{");
        if va.skip_serializing {
            let _ = writeln!(out, "        ::core::result::Result::Err({sp}::ser::Error::custom(\"variant is skipped\"))");
        } else if cattrs.untagged || va.untagged {
            ctx.variant_payload(&mut out, &data, &container_wire, SerdeSerMode::Untagged, va)?;
        } else if let Some(tag) = cattrs.tag.as_deref() {
            let tag = quote_str(tag);
            if let Some(content) = cattrs.content.as_deref() {
                let content = quote_str(content);
                let is_unit = data.is_unit() && va.serialize_with.is_none();
                let _ = writeln!(out, "        let mut __outer = {sp}::Serializer::serialize_struct(__serializer, {container_wire}, {})?;", if is_unit { 1 } else { 2 });
                let _ = writeln!(out, "        {sp}::ser::SerializeStruct::serialize_field(&mut __outer, {tag}, &__AdjacentTag({container_wire}, {i}u32, {wire}))?;");
                if !is_unit {
                    let mut body = PatchText::default();
                    let payload_accesses = collect_column(alloc, (0..variant.fields.len()).map(|j| format!("self.0.{j}")));
                    let payload = SerdeSerFields { access: &payload_accesses, ..data };
                    ctx.variant_payload(&mut body, &payload, &container_wire, SerdeSerMode::Untagged, va)?;
                    let types = variant.fields.iter().map(|f| f.ty.as_str());
                    let wrapped = ctx.wrapper(&mut out, "__AdjacentPayload", types, &accesses, &body.finish()?)?;
                    let _ = writeln!(out, "        {sp}::ser::SerializeStruct::serialize_field(&mut __outer, {content}, {wrapped})?;");
                }
                let _ = writeln!(out, "        {sp}::ser::SerializeStruct::end(__outer)");
            } else {
                ctx.payload(&mut out, &data, &container_wire, SerdeSerMode::Internal { tag: &tag, wire: &wire })?;
            }
        } else {
            ctx.variant_payload(&mut out, &data, &container_wire, SerdeSerMode::External { index: i, wire: &wire }, va)?;
        }
        let _ = writeln!(out, "            }}");
    }
    if adt.kind == AdtKind::Enum {
        let _ = writeln!(out, "        }}");
    }
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "}}");
    out.finish()
}

#[derive(Clone, Copy)]
enum SerdeSerMode<'a> {
    Struct,
    External { index: usize, wire: &'a str },
    Internal { tag: &'a str, wire: &'a str },
    Untagged,
}

struct SerdeSerFields<'a, 'alloc> {
    variant: &'a ParsedVariant<'alloc>,
    attrs: &'a [SerdeFieldAttrs<'alloc>],
    access: &'a [String],
    rename: RenameRule,
}

impl SerdeSerFields<'_, '_> {
    fn is_unit(&self) -> bool {
        self.variant.shape == FieldsShape::Unit
            || (self.variant.shape == FieldsShape::Tuple && matches!(self.attrs, [attr] if attr.skip_serializing))
    }
}

struct SerdeSer<'a, 'alloc> {
    adt: &'a ParsedAdt<'alloc>,
    where_c: &'a str,
    sp: &'a str,
}

impl SerdeSer<'_, '_> {
    fn wrapper<'t>(
        &self,
        out: &mut PatchText,
        wrapper: &str,
        types: impl ExactSizeIterator<Item = &'t str>,
        accesses: &[String],
        body: &str,
    ) -> Option<String> {
        let Self { adt, where_c, sp } = self;
        let name = &adt.name;
        let ty_g = adt.ty_generics();
        let original_where = adt.where_clause_with_bounds(&[]);
        let lifetime = (types.len() != 0).then_some("'__blaze_ser");
        let decl_g = adt.impl_generics(lifetime);
        let use_g = if lifetime.is_none() { ty_g.clone() } else if ty_g.is_empty() {
            String::from("<'__blaze_ser>")
        } else {
            format!("<'__blaze_ser, {}", ty_g.strip_prefix('<')?)
        };
        let field_types: String = types.map(|ty| format!("&'__blaze_ser {ty},")).collect();
        let values: String = accesses.iter().map(|expr| format!("{expr},")).collect();
        let _ = writeln!(out, r#"
struct {wrapper}{decl_g}(({field_types}), ::core::marker::PhantomData<{name}{ty_g}>){original_where};
impl{decl_g} {sp}::Serialize for {wrapper}{use_g}{where_c} {{
    fn serialize<__S: {sp}::Serializer>(&self, __serializer: __S) -> ::core::result::Result<__S::Ok, __S::Error> {{
        {body}
    }}
}}
"#);
        // Type arguments used solely in the marker cannot be inferred from payload fields.
        let generic_args = if ty_g.is_empty() { String::new() } else if lifetime.is_none() {
            format!("::{ty_g}")
        } else {
            format!("::<'_, {}", ty_g.strip_prefix('<')?)
        };
        Some(format!("&{wrapper}{generic_args}(({values}), ::core::marker::PhantomData)"))
    }

    fn field_access(&self, out: &mut PatchText, data: &SerdeSerFields<'_, '_>, i: usize) -> Option<String> {
        let access = data.access.get(i)?;
        if let Some(custom) = data.attrs.get(i)?.serialize_with.as_deref() {
            self.wrapper(out, &format!("__SerializeField{i}"), core::iter::once(data.variant.fields.get(i)?.ty.as_str()),
                core::slice::from_ref(access), &format!("{custom}(self.0.0, __serializer)"))
        } else {
            Some(access.clone())
        }
    }

    fn variant_payload(
        &self,
        out: &mut PatchText,
        data: &SerdeSerFields<'_, '_>,
        container_wire: &str,
        mode: SerdeSerMode<'_>,
        attrs: &SerdeFieldAttrs<'_>,
    ) -> Option<()> {
        let sp = self.sp;
        if let Some(custom) = attrs.serialize_with.as_deref() {
            match mode {
                SerdeSerMode::Untagged => {
                    let mut args = data.access.join(", ");
                    if !args.is_empty() { args.push_str(", "); }
                    let _ = writeln!(out, "        {custom}({args}__serializer)");
                }
                SerdeSerMode::External { index, wire } => {
                    let types = data.variant.fields.iter().map(|field| field.ty.as_str());
                    let args: String = (0..types.len()).map(|i| format!("self.0.{i}, ")).collect();
                    let wrapped = self.wrapper(out, "__SerializeVariant", types, data.access,
                        &format!("{custom}({args}__serializer)"))?;
                    let _ = writeln!(out, "        {sp}::Serializer::serialize_newtype_variant(__serializer, {container_wire}, {index}u32, {wire}, {wrapped})");
                }
                SerdeSerMode::Struct | SerdeSerMode::Internal { .. } => return None,
            }
            Some(())
        } else {
            self.payload(out, data, container_wire, mode)
        }
    }

    fn payload(
        &self,
        out: &mut PatchText,
        data: &SerdeSerFields<'_, '_>,
        container_wire: &str,
        mode: SerdeSerMode<'_>,
    ) -> Option<()> {
        let sp = self.sp;
        if data.is_unit() && !matches!(mode, SerdeSerMode::Internal { .. }) {
            let args = match mode {
                SerdeSerMode::Struct => format!("unit_struct(__serializer, {container_wire})"),
                SerdeSerMode::External { index, wire } => format!("unit_variant(__serializer, {container_wire}, {index}u32, {wire})"),
                SerdeSerMode::Untagged => String::from("unit(__serializer)"),
                SerdeSerMode::Internal { .. } => return None,
            };
            let _ = writeln!(out, "        {sp}::Serializer::serialize_{args}");
            return Some(());
        }
        if data.variant.shape == FieldsShape::Tuple && data.attrs.len() == 1 {
            let value = self.field_access(out, data, 0)?;
            let expression = match mode {
                SerdeSerMode::Struct => format!("{sp}::Serializer::serialize_newtype_struct(__serializer, {container_wire}, {value})"),
                SerdeSerMode::External { index, wire } => format!("{sp}::Serializer::serialize_newtype_variant(__serializer, {container_wire}, {index}u32, {wire}, {value})"),
                SerdeSerMode::Untagged => format!("{sp}::Serialize::serialize({value}, __serializer)"),
                SerdeSerMode::Internal { .. } => return None,
            };
            let _ = writeln!(out, "        {expression}");
            return Some(());
        }
        let mut len = String::from("0usize");
        for (i, fa) in data.attrs.iter().enumerate() {
            if fa.skip_serializing { continue; }
            if let Some(path) = fa.skip_serializing_if.as_deref() {
                let _ = writeln!(out, "        let __skip{i} = {path}({});", data.access.get(i)?);
                let _ = write!(len, " + if __skip{i} {{ 0 }} else {{ 1 }}");
            } else {
                len.push_str(" + 1");
            }
        }
        let named = data.variant.shape != FieldsShape::Tuple;
        let (kind, args) = match (named, mode) {
            (true, SerdeSerMode::External { index, wire }) => ("StructVariant", format!("struct_variant(__serializer, {container_wire}, {index}u32, {wire}, {len})")),
            (false, SerdeSerMode::External { index, wire }) => ("TupleVariant", format!("tuple_variant(__serializer, {container_wire}, {index}u32, {wire}, {len})")),
            (false, SerdeSerMode::Struct) => ("TupleStruct", format!("tuple_struct(__serializer, {container_wire}, {len})")),
            (false, SerdeSerMode::Untagged) => ("Tuple", format!("tuple(__serializer, {len})")),
            (true, SerdeSerMode::Internal { .. }) => ("Struct", format!("struct(__serializer, {container_wire}, 1 + {len})")),
            (true, SerdeSerMode::Struct | SerdeSerMode::Untagged) => ("Struct", format!("struct(__serializer, {container_wire}, {len})")),
            (false, SerdeSerMode::Internal { .. }) => return None,
        };
        let method = format!("{sp}::ser::Serialize{kind}");
        let _ = writeln!(out, "        let mut __state = {sp}::Serializer::serialize_{args}?;");
        if let SerdeSerMode::Internal { tag, wire } = mode {
            let _ = writeln!(out, "        {method}::serialize_field(&mut __state, {tag}, {wire})?;");
        }
        for (i, (field, fa)) in data.variant.fields.iter().zip(data.attrs).enumerate() {
            if fa.skip_serializing { continue; }
            let key = field.name.as_deref().map(|raw| {
                quote_str(&fa.rename.clone().unwrap_or_else(|| serde_field_name(data.rename, raw)))
            });
            if fa.skip_serializing_if.is_some() {
                let _ = writeln!(out, "        if !__skip{i} {{");
            }
            let value = self.field_access(out, data, i)?;
            let args = key.as_deref().map_or_else(|| value.clone(), |key| format!("{key}, {value}"));
            let _ = writeln!(out, "        {method}::serialize_field(&mut __state, {args})?;");
            if fa.skip_serializing_if.is_some() {
                let _ = writeln!(out, "        }}");
                if let Some(key) = key {
                    let _ = writeln!(out, "        else {{ {method}::skip_field(&mut __state, {key})?; }}");
                }
            }
        }
        let _ = writeln!(out, "        {method}::end(__state)");
        Some(())
    }
}

fn gen_serde_deserialize(
    alloc: Alloc<'_>,
    adt: &ParsedAdt<'_>,
    cattrs: &SerdeContainerAttrs,
    vattrs: &[SerdeFieldAttrs<'_>],
    fattrs: &[GuardedVec<'_, SerdeFieldAttrs<'_>>],
    sp: &str,
) -> Option<String> {
    let name = &adt.name;
    let container_wire = cattrs.rename.as_deref().unwrap_or(name.trim_start_matches("r#"));
    let impl_g = adt.impl_generics(Some("'de"));
    let ty_g = adt.ty_generics();
    let where_c = serde_where_clause(alloc, adt, cattrs, vattrs, fattrs, true, sp);
    let marker_ty = if adt.generics.is_empty() {
        String::new()
    } else {
        format!("::core::marker::PhantomData<{name}{ty_g}>")
    };

    let mut out = PatchText::default();
    let original_where = adt.where_clause_with_bounds(&[]);
    let decl_g = adt.impl_generics(None);
    for (vi, variant) in adt.variants.iter().enumerate() {
        for (i, (field, attrs)) in variant.fields.iter().zip(fattrs.get(vi)?.iter()).enumerate() {
            let Some(path) = attrs.deserialize_with.as_deref() else { continue };
            if attrs.skip_deserializing || vattrs.get(vi)?.skip_deserializing {
                continue;
            }
            let ty = &field.ty;
            let wrapper = format!("__BlazeDeserialize{vi}Field{i}");
            let _ = writeln!(out, r#"
struct {wrapper}{decl_g}({ty}, ::core::marker::PhantomData<{name}{ty_g}>){original_where};
impl{impl_g} {sp}::Deserialize<'de> for {wrapper}{ty_g}{where_c} {{
    fn deserialize<__D: {sp}::Deserializer<'de>>(__deserializer: __D) -> ::core::result::Result<Self, __D::Error> {{
        ::core::result::Result::Ok(Self({path}(__deserializer)?, ::core::marker::PhantomData))
    }}
}}
"#);
        }
    }
    if !cattrs.transparent
        && !cattrs.default
        && adt.variants.iter().zip(vattrs).zip(fattrs).any(|((v, va), fs)| {
            !va.skip_deserializing && v.shape == FieldsShape::Named
                && fs.iter().any(|f| !f.skip_deserializing && !f.default && f.deserialize_with.is_none())
        })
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
            let v = adt.variants.first()?;
            let fs = fattrs.first()?;
            if cattrs.transparent {
                let f = v.fields.first()?;
                let deserialize = serde_deserialize_value(&f.ty, fs.first()?, sp);
                let _ = writeln!(
                    out,
                    "        let __v = {deserialize}(__deserializer)?;"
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
                        let active = fs.iter().filter(|attr| !attr.skip_deserializing).count();
                        if active == 1 && v.fields.len() == 1 && !fs.first()?.default && !cattrs.default {
                            let _ = writeln!(out, "        {}", serde_visitor_declaration(adt));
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
                            let deserialize = serde_deserialize_value(&v.fields.first()?.ty, fs.first()?, sp);
                            let next = serde_next_element(sp, &ty_g, 0, 0, fs.first()?);
                            let _ = writeln!(
                                out,
                                "            fn visit_newtype_struct<__E>(self, __e: __E) -> ::core::result::Result<Self::Value, __E::Error> where __E: {sp}::Deserializer<'de> {{ ::core::result::Result::Ok({name}({deserialize}(__e)?)) }}"
                            );
                            let absent = format!("return ::core::result::Result::Err({sp}::de::Error::invalid_length(0usize, &self))");
                            let _ = writeln!(
                                out,
                                "            fn visit_seq<__A>(self, mut __seq: __A) -> ::core::result::Result<Self::Value, __A::Error> where __A: {sp}::de::SeqAccess<'de> {{ let __f0 = match {next} {{ ::core::option::Option::Some(v) => v, ::core::option::Option::None => {absent}, }}; ::core::result::Result::Ok({name}(__f0)) }}"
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
                            let _ = writeln!(out, "        {}", serde_visitor_declaration(adt));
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
                            if cattrs.default {
                                let default = serde_default_expr(cattrs.default_path.as_deref());
                                let _ = writeln!(out, "                let __default: Self::Value = {default};");
                            }
                            let mut elem_idx = 0usize;
                            for (i, (f, attr)) in v.fields.iter().zip(fs.iter()).enumerate() {
                                let next = serde_next_element(sp, &ty_g, 0, i, attr);
                                let default = if cattrs.default && !attr.default {
                                    format!("__default.{i}")
                                } else {
                                    serde_default_expr(attr.default_path.as_deref())
                                };
                                if attr.skip_deserializing {
                                    let _ = writeln!(
                                        out,
                                        "                let __f{i}: {} = {default};",
                                        f.ty
                                    );
                                } else if attr.default || cattrs.default {
                                    let _ = writeln!(
                                        out,
                                        "                let __f{i}: {} = match {next} {{ ::core::option::Option::Some(v) => v, ::core::option::Option::None => {default} }};",
                                        f.ty
                                    );
                                    elem_idx += 1;
                                } else {
                                    let _ = writeln!(
                                        out,
                                        "                let __f{i}: {} = match {next} {{ ::core::option::Option::Some(v) => v, ::core::option::Option::None => return ::core::result::Result::Err({sp}::de::Error::invalid_length({elem_idx}usize, &self)) }};",
                                        f.ty
                                    );
                                    elem_idx += 1;
                                }
                            }
                            let args = join_source(
                                (0..v.fields.len()).map(|i| format!("__f{i}")), ", ");
                            let _ = writeln!(
                                out,
                                "                ::core::result::Result::Ok({name}({}))",
                                args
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
                                active
                            );
                        }
                    }
                    FieldsShape::Named => {
                        gen_serde_struct_visitor(
                            alloc,
                            &mut out,
                            adt,
                            cattrs,
                            v,
                            fs,
                            container_wire,
                            &impl_g,
                            &ty_g,
                            &where_c,
                            None,
                            sp,
                        )?;
                    }
                }
            }
        }
        AdtKind::Enum => {
            // `plan_serde` declined an enum with no variants.
            gen_serde_enum_deserialize(
                alloc,
                &mut out,
                adt,
                cattrs,
                vattrs,
                fattrs,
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
    out.finish()
}

fn serde_deserialize_value(ty: &str, attrs: &SerdeFieldAttrs<'_>, sp: &str) -> String {
    attrs.deserialize_with.clone().unwrap_or_else(|| format!("<{ty} as {sp}::Deserialize<'de>>::deserialize"))
}

fn serde_next_element(sp: &str, ty_g: &str, variant: usize, field: usize, attrs: &SerdeFieldAttrs<'_>) -> String {
    if attrs.deserialize_with.is_some() {
        format!("{sp}::de::SeqAccess::next_element::<__BlazeDeserialize{variant}Field{field}{ty_g}>(&mut __seq)?.map(|value| value.0)")
    } else {
        format!("{sp}::de::SeqAccess::next_element(&mut __seq)?")
    }
}

enum SerdeIdentifier {
    Field { deny_unknown: bool },
    Variant,
}

// Serde numbers only active members. Each wire name and its aliases refer to the
// same original index, including when a skipped field leaves a gap.
fn emit_serde_identifier(
    out: &mut PatchText,
    sp: &str,
    kind: SerdeIdentifier,
    active: &[(usize, Cow<'_, str>)],
    attrs: &[SerdeFieldAttrs<'_>],
) -> Option<()> {
    let (noun, prefix, list, ignore) = match kind {
        SerdeIdentifier::Field { deny_unknown } => ("field", "Field", "__FIELDS", !deny_unknown),
        SerdeIdentifier::Variant => ("variant", "Variant", "__VARIANTS", false),
    };
    let mut names = String::new();
    for (idx, wire) in active {
        if !names.is_empty() { names.push_str(", "); }
        names.push_str(&quote_str(wire));
        for alias in attrs.get(*idx)?.aliases.as_deref().unwrap_or_default().iter() {
            names.push_str(", ");
            names.push_str(&quote_str(alias));
        }
    }
    let emit_names = |out: &mut PatchText| {
        let _ = writeln!(out, "        const {list}: &'static [&'static str] = &[{}];", names);
    };
    if matches!(kind, SerdeIdentifier::Variant) {
        emit_names(out);
    }
    let _ = writeln!(out, "        enum __Field {{");
    for (idx, _) in active {
        let _ = writeln!(out, "            {prefix}{idx},");
    }
    if ignore {
        let _ = writeln!(out, "            Ignore,");
    }
    let _ = writeln!(out, "        }}");
    if matches!(kind, SerdeIdentifier::Field { .. }) {
        emit_names(out);
    }
    // __Field Deserialize
    let _ = writeln!(
        out,
        "        impl<'de> {sp}::Deserialize<'de> for __Field {{ fn deserialize<__D>(__d: __D) -> ::core::result::Result<Self, __D::Error> where __D: {sp}::Deserializer<'de> {{"
    );
    let _ = writeln!(out, "            struct __FieldVisitor;");
    let _ = writeln!(
        out,
        "            impl<'de> {sp}::de::Visitor<'de> for __FieldVisitor {{ type Value = __Field; fn expecting(&self, f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {{ ::core::fmt::Formatter::write_str(f, \"{noun} identifier\") }}"
    );
    let _ = writeln!(
        out,
        "                fn visit_u64<__E>(self, __v: u64) -> ::core::result::Result<Self::Value, __E> where __E: {sp}::de::Error {{ match __v {{"
    );
    for (seq_idx, &(idx, _)) in active.iter().enumerate() {
        let _ = writeln!(
            out,
            "                    {seq_idx}u64 => ::core::result::Result::Ok(__Field::{prefix}{idx}),"
        );
    }
    if !ignore {
        let _ = writeln!(
            out,
            "                    _ => ::core::result::Result::Err({sp}::de::Error::invalid_value({sp}::de::Unexpected::Unsigned(__v), &{})),",
            quote_str(&format!("{noun} index 0 <= i < {}", active.len()))
        );
    } else {
        let _ = writeln!(out, "                    _ => ::core::result::Result::Ok(__Field::Ignore),");
    }
    let _ = writeln!(out, "                }} }}");
    for (method, ty, bytes) in [("visit_str", "&str", false), ("visit_bytes", "&[u8]", true)] {
        let _ = writeln!(
            out,
            "                fn {method}<__E>(self, __v: {ty}) -> ::core::result::Result<Self::Value, __E> where __E: {sp}::de::Error {{ match __v {{"
        );
        let quote: fn(&str) -> String = if bytes { quote_bytes } else { quote_str };
        for (idx, wire) in active {
            let names = core::iter::once(wire.as_ref()).chain(attrs.get(*idx)?.aliases.as_deref().unwrap_or_default().iter().map(String::as_str));
            let _ = writeln!(
                out,
                "                    {} => ::core::result::Result::Ok(__Field::{prefix}{idx}),",
                join_source(names.map(quote), " | ")
            );
        }
        if ignore {
            let _ = writeln!(out, "                    _ => ::core::result::Result::Ok(__Field::Ignore),");
        } else if bytes {
            let _ = writeln!(
                out,
                "                    _ => match ::core::str::from_utf8(__v) {{ ::core::result::Result::Ok(__s) => ::core::result::Result::Err({sp}::de::Error::unknown_{noun}(__s, {list})), ::core::result::Result::Err(_) => ::core::result::Result::Err({sp}::de::Error::invalid_value({sp}::de::Unexpected::Bytes(__v), &self)) }},"
            );
        } else {
            let _ = writeln!(out, "                    _ => ::core::result::Result::Err({sp}::de::Error::unknown_{noun}(__v, {list})),");
        }
        let _ = writeln!(out, "                }} }}");
    }
    let _ = writeln!(out, "            }}");
    let _ = writeln!(
        out,
        "            {sp}::Deserializer::deserialize_identifier(__d, __FieldVisitor)"
    );
    let _ = writeln!(out, "        }} }}");
    Some(())
}

fn gen_serde_struct_visitor(
    alloc: Alloc<'_>,
    out: &mut PatchText,
    adt: &ParsedAdt<'_>,
    cattrs: &SerdeContainerAttrs,
    v: &ParsedVariant<'_>,
    fs: &[SerdeFieldAttrs<'_>],
    container_wire: &str,
    impl_g: &str,
    ty_g: &str,
    where_c: &str,
    variant_index: Option<usize>,
    sp: &str,
) -> Option<()> {
    let name = &adt.name;
    let vi = variant_index.unwrap_or(0);
    let ctor = if variant_index.is_some() { format!("{name}::{}", v.name) } else { name.clone() };
    let active = collect_column(alloc, v.fields.iter().zip(fs.iter()).enumerate()
        .filter(|(_, (_, attr))| !attr.skip_deserializing)
        .map(|(i, (field, attr))| {
            let raw = field.name.as_deref().unwrap_or("");
            let wire = match attr.rename.as_deref() {
                Some(r) => Cow::Borrowed(r),
                None => Cow::Owned(serde_field_name(cattrs.rename_all, raw)),
            };
            (i, wire)
        })
    );

    let identifier = SerdeIdentifier::Field { deny_unknown: cattrs.deny_unknown_fields };
    emit_serde_identifier(out, sp, identifier, &active, fs)?;

    // Struct Visitor
    let _ = writeln!(out, "        {}", serde_visitor_declaration(adt));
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
    if cattrs.default {
        let default = serde_default_expr(cattrs.default_path.as_deref());
        let _ = writeln!(out, "                let __default: Self::Value = {default};");
    }
    let mut seq_i = 0usize;
    for (i, (f, attr)) in v.fields.iter().zip(fs.iter()).enumerate() {
        let next = serde_next_element(sp, ty_g, vi, i, attr);
        let default = if cattrs.default && !attr.default {
            format!("__default.{}", f.name.as_deref()?)
        } else {
            serde_default_expr(attr.default_path.as_deref())
        };
        if attr.skip_deserializing {
            let _ = writeln!(
                out,
                "                let __f{i}: {} = {default};",
                f.ty
            );
        } else if attr.default || cattrs.default {
            let _ = writeln!(
                out,
                "                let __f{i}: {} = match {next} {{ ::core::option::Option::Some(v) => v, ::core::option::Option::None => {default} }};",
                f.ty
            );
            seq_i += 1;
        } else {
            let _ = writeln!(
                out,
                "                let __f{i}: {} = match {next} {{ ::core::option::Option::Some(v) => v, ::core::option::Option::None => return ::core::result::Result::Err({sp}::de::Error::invalid_length({seq_i}usize, &self)) }};",
                f.ty
            );
            seq_i += 1;
        }
    }
    let ctor_fields = join_source(v
        .fields
        .iter()
        .enumerate()
        .map(|(i, f)| format!("{}: __f{i}", f.name.as_deref().unwrap_or(""))), ", ");
    let _ = writeln!(
        out,
        "                ::core::result::Result::Ok({ctor} {{ {} }})",
        ctor_fields
    );
    let _ = writeln!(out, "            }}");

    // visit_map
    let _ = writeln!(
        out,
        "            fn visit_map<__A>(self, mut __map: __A) -> ::core::result::Result<Self::Value, __A::Error> where __A: {sp}::de::MapAccess<'de> {{"
    );
    for (idx, _) in active.iter() {
        let _ = writeln!(
            out,
            "                let mut __f{idx}: ::core::option::Option<{}> = ::core::option::Option::None;",
            v.fields.get(*idx)?.ty
        );
    }
    let _ = writeln!(
        out,
        "                while let ::core::option::Option::Some(__key) = {sp}::de::MapAccess::next_key::<__Field>(&mut __map)? {{"
    );
    let _ = writeln!(out, "                    match __key {{");
    for (idx, wire) in active.iter() {
        let value = if fs.get(*idx)?.deserialize_with.is_some() {
            format!("{sp}::de::MapAccess::next_value::<__BlazeDeserialize{vi}Field{idx}{ty_g}>(&mut __map)?.0")
        } else {
            format!("{sp}::de::MapAccess::next_value(&mut __map)?")
        };
        let _ = writeln!(
            out,
            "                        __Field::Field{idx} => {{ if ::core::option::Option::is_some(&__f{idx}) {{ return ::core::result::Result::Err({sp}::de::Error::duplicate_field({})); }} __f{idx} = ::core::option::Option::Some({value}); }}",
            quote_str(wire)
        );
    }
    if !cattrs.deny_unknown_fields {
        let _ = writeln!(
            out,
            "                        __Field::Ignore => {{ let _ = {sp}::de::MapAccess::next_value::<{sp}::de::IgnoredAny>(&mut __map)?; }}"
        );
    }
    let _ = writeln!(out, "                    }}");
    let _ = writeln!(out, "                }}");
    if cattrs.default {
        let default = serde_default_expr(cattrs.default_path.as_deref());
        let _ = writeln!(
            out,
            "                let __default: Self::Value = {default};"
        );
    }
    for (i, (f, attr)) in v.fields.iter().zip(fs.iter()).enumerate() {
        let raw = f.name.as_deref()?;
        let default = if cattrs.default && !attr.default {
            format!("__default.{raw}")
        } else {
            serde_default_expr(attr.default_path.as_deref())
        };
        if attr.skip_deserializing {
            let _ = writeln!(
                out,
                "                let __f{i}: {} = {default};",
                f.ty
            );
        } else if attr.default {
            let _ = writeln!(
                out,
                "                let __f{i} = match __f{i} {{ ::core::option::Option::Some(v) => v, ::core::option::Option::None => {default} }};"
            );
        } else if cattrs.default {
            let _ = writeln!(
                out,
                "                let __f{i} = match __f{i} {{ ::core::option::Option::Some(v) => v, ::core::option::Option::None => __default.{raw} }};"
            );
        } else {
            let wire = match attr.rename.as_deref() {
                Some(r) => Cow::Borrowed(r),
                None => Cow::Owned(serde_field_name(cattrs.rename_all, raw)),
            };
            let absent = if attr.deserialize_with.is_some() {
                format!("return ::core::result::Result::Err({sp}::de::Error::missing_field({}))", quote_str(&wire))
            } else {
                format!("__missing_field::<_, __A::Error>({})?", quote_str(&wire))
            };
            let _ = writeln!(
                out,
                "                let __f{i} = match __f{i} {{ ::core::option::Option::Some(v) => v, ::core::option::Option::None => {absent} }};"
            );
        }
    }
    let _ = writeln!(
        out,
        "                ::core::result::Result::Ok({ctor} {{ {} }})",
        ctor_fields
    );
    let _ = writeln!(out, "            }}");
    let _ = writeln!(out, "        }}");

    let vinit = if adt.generics.is_empty() {
        "__Visitor".to_owned()
    } else {
        "__Visitor(::core::marker::PhantomData)".to_owned()
    };
    if variant_index.is_some() {
        let _ = writeln!(out, "        {sp}::de::VariantAccess::struct_variant(__variant, __FIELDS, {vinit})");
    } else {
        let _ = writeln!(
            out,
            "        {sp}::Deserializer::deserialize_struct(__deserializer, {}, __FIELDS, {vinit})",
            quote_str(container_wire)
        );
    }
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
        "struct __MissingFieldDeserializer<__E>(&'static str, ::core::marker::PhantomData<__E>);"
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
    let extra_args = [
        ("deserialize_unit_struct", "_: &'static str, "),
        ("deserialize_newtype_struct", "_: &'static str, "),
        ("deserialize_tuple", "_: usize, "),
        ("deserialize_tuple_struct", "_: &'static str, _: usize, "),
        ("deserialize_struct", "_: &'static str, _: &'static [&'static str], "),
        ("deserialize_enum", "_: &'static str, _: &'static [&'static str], "),
    ];
    for (method, args) in FORWARD_UNARY.iter().map(|&m| (m, "")).chain(extra_args) {
        let _ = writeln!(
            out,
            "    fn {method}<__W>(self, {args}__v: __W) -> ::core::result::Result<__W::Value, __E> where __W: {sp}::de::Visitor<'de> {{ {sp}::Deserializer::deserialize_any(self, __v) }}"
        );
    }
    let _ = writeln!(out, "}}");
    let _ = writeln!(
        out,
        "fn __missing_field<'de, __V, __E>(__field: &'static str) -> ::core::result::Result<__V, __E> where __V: {sp}::Deserialize<'de>, __E: {sp}::de::Error {{ {sp}::Deserialize::deserialize(__MissingFieldDeserializer(__field, ::core::marker::PhantomData)) }}"
    );
}

fn gen_serde_enum_deserialize(
    alloc: Alloc<'_>,
    out: &mut PatchText,
    adt: &ParsedAdt<'_>,
    cattrs: &SerdeContainerAttrs,
    vattrs: &[SerdeFieldAttrs<'_>],
    fattrs: &[GuardedVec<'_, SerdeFieldAttrs<'_>>],
    container_wire: &str,
    impl_g: &str,
    ty_g: &str,
    where_c: &str,
    marker_ty: &str,
    sp: &str,
) -> Option<()> {
    // Externally tagged enums use VariantAccess for all four variant shapes.
    let name = &adt.name;
    let active_vars = collect_column(alloc, adt.variants.iter().zip(vattrs).enumerate()
        .filter(|(_, (_, attr))| !attr.skip_deserializing)
        .map(|(i, (variant, attr))| {
            let wire = match attr.rename.as_deref() {
                Some(r) => Cow::Borrowed(r),
                None => Cow::Owned(serde_variant_name(cattrs.rename_all, &variant.name)),
            };
            (i, wire)
        })
    );

    emit_serde_identifier(out, sp, SerdeIdentifier::Variant, &active_vars, vattrs)?;

    let _ = writeln!(out, "        {}", serde_visitor_declaration(adt));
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
    for &(vi, _) in active_vars.iter() {
        let v = adt.variants.get(vi)?;
        let vname = &v.name;
        match v.shape {
            FieldsShape::Unit => {
                let _ = writeln!(
                    out,
                    "                    (__Field::Variant{vi}, __variant) => {{ {sp}::de::VariantAccess::unit_variant(__variant)?; ::core::result::Result::Ok({name}::{vname}) }}"
                );
            }
            FieldsShape::Tuple if v.fields.len() == 1 => {
                let (ty, access) = if fattrs.get(vi)?.first()?.deserialize_with.is_some() {
                    (format!("__BlazeDeserialize{vi}Field0{ty_g}"), ".0")
                } else {
                    (v.fields.first()?.ty.clone(), "")
                };
                let _ = writeln!(
                    out,
                    "                    (__Field::Variant{vi}, __variant) => ::core::result::Result::Ok({name}::{vname}({sp}::de::VariantAccess::newtype_variant::<{ty}>(__variant)?{access})),"
                );
            }
            FieldsShape::Tuple => {
                let fs = fattrs.get(vi)?;
                let n = fs.iter().filter(|fa| !fa.skip_deserializing).count();
                let _ = writeln!(out, "                    (__Field::Variant{vi}, __variant) => {{");
                let _ = writeln!(out, "        {}", serde_visitor_declaration(adt));
                let _ = writeln!(out, "        impl{impl_g} {sp}::de::Visitor<'de> for __Visitor{ty_g}{where_c} {{");
                let _ = writeln!(out, "            type Value = {name}{ty_g};");
                let _ = writeln!(out, "            fn expecting(&self, f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {{ ::core::fmt::Formatter::write_str(f, {}) }}",
                    quote_str(&format!("tuple variant {name}::{vname}")));
                let _ = writeln!(out, "            fn visit_seq<__A>(self, mut __seq: __A) -> ::core::result::Result<Self::Value, __A::Error> where __A: {sp}::de::SeqAccess<'de> {{");
                let mut seq_index = 0;
                let mut values = String::new();
                for (i, (field, fa)) in v.fields.iter().zip(fs.iter()).enumerate() {
                    let default = serde_default_expr(fa.default_path.as_deref());
                    let expression = if fa.skip_deserializing {
                        default
                    } else {
                        let absent = if fa.default { default } else {
                            format!("return ::core::result::Result::Err({sp}::de::Error::invalid_length({seq_index}, &self))")
                        };
                        seq_index += 1;
                        let next = serde_next_element(sp, ty_g, vi, i, fa);
                        format!("match {next} {{ ::core::option::Option::Some(v) => v, ::core::option::Option::None => {absent} }}")
                    };
                    let _ = writeln!(out, "                let __f{i}: {} = {expression};", field.ty);
                    if i != 0 { values.push_str(", "); }
                    let _ = write!(values, "__f{i}");
                }
                let _ = writeln!(out, "                ::core::result::Result::Ok({name}::{vname}({}))", values);
                let _ = writeln!(out, "            }} }}");
                let init = if marker_ty.is_empty() { "__Visitor" } else { "__Visitor(::core::marker::PhantomData)" };
                let _ = writeln!(out, "        {sp}::de::VariantAccess::tuple_variant(__variant, {n}, {init}) }}");
            }
            FieldsShape::Named => {
                let _ = writeln!(out, "                    (__Field::Variant{vi}, __variant) => {{");
                let mut fields_container = cattrs.clone();
                fields_container.rename_all = serde_variant_field_rule(cattrs, vattrs.get(vi)?);
                gen_serde_struct_visitor(alloc, out, adt, &fields_container, v, fattrs.get(vi)?,
                    &v.name, impl_g, ty_g, where_c, Some(vi), sp)?;
                let _ = writeln!(out, "                    }}");
            }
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

struct BytemuckPlan<'a> {
    adt: ParsedAdt<'a>,
    which: BytemuckMacro,
    crate_path: String,
    discriminant_type: Option<&'static str>,
}

#[derive(Default)]
pub(crate) struct BytemuckRepr {
    pub(crate) c: bool,
    pub(crate) transparent: bool,
    pub(crate) packed: Option<u32>,
    pub(crate) align: Option<u32>,
    pub(crate) integer: Option<&'static str>,
}

pub(crate) fn bytemuck_repr(attrs: &[RawAttr]) -> Option<BytemuckRepr> {
    let mut repr = BytemuckRepr::default();
    const INTEGERS: &[&str] = &[
        "u8", "u16", "u32", "u64", "u128", "usize",
        "i8", "i16", "i32", "i64", "i128", "isize",
    ];
    let size = |args: &str| {
        let value = args.trim().strip_suffix(')')?.trim().parse::<u32>().ok()?;
        (value.is_power_of_two() && value <= 1 << 29).then_some(value)
    };
    for attr in attrs.iter().filter(|a| a.path == "repr") {
        for item in attr.meta_items()? {
            match item {
                "Rust" => {}
                "C" if !repr.c => repr.c = true,
                "transparent" if !repr.transparent => repr.transparent = true,
                "packed" if repr.packed.is_none() => repr.packed = Some(1),
                _ => {
                    if let Some(&integer) = INTEGERS.iter().find(|&&integer| integer == item) {
                        if repr.integer.replace(integer).is_some() {
                            return None;
                        }
                    } else {
                        let (meta, args) = item.split_once('(')?;
                        match meta.trim() {
                            "packed" if repr.packed.is_none() => repr.packed = Some(size(args)?),
                            "align" if repr.align.is_none() => repr.align = Some(size(args)?),
                            _ => return None,
                        }
                    }
                }
            }
        }
    }
    Some(repr)
}

fn bytemuck_crate_path(attrs: &[RawAttr]) -> Option<String> {
    let mut path = None;
    for attr in attrs.iter().filter(|a| a.path == "bytemuck") {
        for item in attr.meta_items()? {
            let (key, value) = item.split_once('=')?;
            if key.trim() != "crate" || path.is_some() {
                return None;
            }
            path = Some(attribute_path_value(value)?);
        }
    }
    Some(path.unwrap_or_else(|| "::bytemuck".to_owned()))
}

/// bytemuck's predicate (module docs' table).
fn plan_bytemuck<'a>(stream: &TokenStream<'a>, macro_name: &str) -> Result<BytemuckPlan<'a>, Declined> {
    let which = match macro_name {
        "Zeroable" => BytemuckMacro::Zeroable,
        "Pod" => BytemuckMacro::Pod,
        "NoUninit" => BytemuckMacro::NoUninit,
        "AnyBitPattern" => BytemuckMacro::AnyBitPattern,
        "TransparentWrapper" => BytemuckMacro::TransparentWrapper,
        _ => return Err(Declined::NotPatched),
    };
    let adt = parse_adt(stream).ok_or(Declined::Unparsed)?;
    adt.check_attributes()?;
    let unsupported = |attrs: &[RawAttr]| {
        attrs.iter().any(|a| matches!(a.path.as_str(), "bytemuck" | "zeroable" | "transparent"))
    };
    if adt.attrs.iter().any(|a| matches!(a.path.as_str(), "zeroable" | "transparent"))
        || adt.variants.iter().any(|v| unsupported(&v.attrs) || v.fields.iter().any(|f| unsupported(&f.attrs))) {
        return Err(Declined::Attribute);
    }
    let crate_path = bytemuck_crate_path(&adt.attrs).ok_or(Declined::Attribute)?;
    let repr = bytemuck_repr(&adt.attrs).ok_or(Declined::Attribute)?;
    // Enum casts in the const assertion preserve computed and implicit discriminants.
    // Layout is supplied by the primitive repr, so a zero-valued unit variant proves
    // that the all-zero byte pattern is valid.
    if adt.kind == AdtKind::Enum {
        if which != BytemuckMacro::Zeroable || adt.variants.is_empty()
            || adt.variants.iter().any(|v| v.shape != FieldsShape::Unit)
        {
            return Err(Declined::Shape);
        }
        if !adt.generics.is_empty() {
            return Err(Declined::Generics);
        }
        let discriminant_type = Some(repr.integer.ok_or(Declined::Attribute)?);
        return Ok(BytemuckPlan { adt, which, crate_path, discriminant_type });
    }
    let fields = &adt.variants.first().ok_or(Declined::Shape)?.fields;
    if fields.iter().any(|field| {
        (field.ty_range.0..field.ty_range.1).any(|at| is_ident(stream, at, "Self"))
    }) {
        return Err(Declined::FieldType);
    }
    match which {
        BytemuckMacro::Zeroable | BytemuckMacro::AnyBitPattern => {}
        BytemuckMacro::Pod | BytemuckMacro::NoUninit => {
            if !repr.c && !repr.transparent
                && !(which == BytemuckMacro::NoUninit && repr.packed.is_some())
            {
                return Err(Declined::Attribute);
            }
            if !adt.generics.is_empty() && !repr.transparent
                && !(repr.packed == Some(1) && repr.align.is_none())
            {
                // Instantiation-independent padding cannot be checked with a const assertion.
                return Err(Declined::Generics);
            }
        }
        BytemuckMacro::TransparentWrapper => {
            if fields.len() != 1 {
                return Err(Declined::Shape);
            }
            if !repr.transparent {
                return Err(Declined::Attribute);
            }
        }
    }
    Ok(BytemuckPlan { adt, which, crate_path, discriminant_type: None })
}

/// bytemuck's emitter over an accepted plan.
fn emit_bytemuck(plan: &BytemuckPlan<'_>) -> Option<String> {
    let BytemuckPlan { adt, which, crate_path, discriminant_type } = plan;
    let name = &adt.name;
    let fields = &adt.variants.first()?.fields;
    let impl_g = adt.impl_generics(None);
    let ty_g = adt.ty_generics();
    let macro_name = match which {
        BytemuckMacro::Zeroable => "Zeroable",
        BytemuckMacro::Pod => "Pod",
        BytemuckMacro::NoUninit => "NoUninit",
        BytemuckMacro::AnyBitPattern => "AnyBitPattern",
        BytemuckMacro::TransparentWrapper => "TransparentWrapper",
    };

    let trait_path = format!("{crate_path}::{macro_name}");
    if *which == BytemuckMacro::TransparentWrapper {
        let inner = &fields.first()?.ty;
        let where_c = adt.where_clause_with_bounds(&[]);
        return Some(format!("unsafe impl{impl_g} {trait_path}<{inner}> for {name}{ty_g}{where_c} {{}}"));
    }
    let where_c = adt.where_clause_with_bounds(&[&trait_path]);
    let mut out = String::new();
    if let Some(discriminant_type) = discriminant_type {
        let zero = join_source(adt.variants.iter().map(|variant| {
            format!("({name}::{} as {discriminant_type}) == 0", variant.name)
        }), " || ");
        let _ = writeln!(out, "const _: () = ::core::assert!({zero}, \"bytemuck: no zero discriminant\");");
    }
    if matches!(which, BytemuckMacro::Pod | BytemuckMacro::NoUninit) && adt.generics.is_empty() {
        let mut field_sum = String::from("0usize");
        for field in fields.iter() {
            let _ = write!(field_sum, " + ::core::mem::size_of::<{}>()", field.ty);
        }
        let _ = writeln!(out,
            "const _: () = ::core::assert!(::core::mem::size_of::<{name}>() == ({field_sum}), \"bytemuck: struct has padding\");");
    }
    let _ = writeln!(out, "unsafe impl{impl_g} {trait_path} for {name}{ty_g}{where_c} {{}}");
    if *which == BytemuckMacro::AnyBitPattern {
        let _ = writeln!(out, "unsafe impl{impl_g} {crate_path}::Zeroable for {name}{ty_g}{where_c} {{}}");
    }
    let _ = writeln!(out, "const _: () = {{ fn __check{impl_g}(){where_c} {{");
    if *which == BytemuckMacro::Pod {
        let _ = writeln!(out, "fn __assert_pod_super<__T: {crate_path}::Zeroable + ::core::marker::Copy>() {{}} __assert_pod_super::<{name}{ty_g}>();");
    }
    let _ = writeln!(out, "fn __assert_field<__T: {trait_path}>() {{}}");
    for field in fields.iter() {
        let _ = writeln!(out, "__assert_field::<{}>();", field.ty);
    }
    let _ = writeln!(out, "}} }};");
    Some(out)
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
            TokenKind::Ident { .. } | TokenKind::Literal { .. } | TokenKind::Punct { .. } | TokenKind::Close(_) => {}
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
pub(crate) fn option_inner_range(
    stream: &TokenStream<'_>,
    start: usize,
    end: usize,
) -> Option<(usize, usize)> {
    generic_inner_range(stream, start, end, "Option")
}

pub(crate) fn generic_inner_range(
    stream: &TokenStream<'_>,
    start: usize,
    end: usize,
    name: &str,
) -> Option<(usize, usize)> {
    if start >= end {
        return None;
    }
    let mut i = start;
    // Optional `<Type as Trait>::` QSelf or leading `::`.
    if is_punct(stream, i, '<') {
        i = skip_angle_group(stream, i, end)?;
        if i + 1 >= end || !is_pair(stream, i, ':', ':') {
            return None;
        }
        i += 2;
    } else if i + 1 < end && is_pair(stream, i, ':', ':') {
        i += 2;
    }

    let (arg_start, mut arg_end) = loop {
        if i >= end || !is_any_ident(stream, i) {
            return None;
        }
        let ident = stream.text_at(i);
        i += 1;

        let mut saw_sep = false;
        if i + 1 < end && is_pair(stream, i, ':', ':') {
            saw_sep = true;
            i += 2;
        }

        if i < end && is_punct(stream, i, '<') {
            let open = i;
            let after = skip_angle_group(stream, open, end)?;
            if after == end {
                if ident != name {
                    return None;
                }
                break (open + 1, after - 1);
            }
            if after + 1 >= end
                || !is_pair(stream, after, ':', ':')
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
        TokenKind::Open(Delim::Paren | Delim::Bracket | Delim::Invisible)
        | TokenKind::Close(_) | TokenKind::Punct { .. } | TokenKind::Ident { .. } => {}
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
            TokenKind::Ident { .. } | TokenKind::Literal { .. } | TokenKind::Punct { .. } | TokenKind::Close(_) => {}
        }
        j += 1;
    }
    if angle_depth != 0 {
        return None;
    }
    Some((arg_start, arg_end))
}

/// What thiserror's predicate read of an accepted input.
struct ThiserrorPlan<'a> {
    adt: ParsedAdt<'a>,
    /// One per variant (a struct's one).
    variants: GuardedVec<'a, ErrVariant<'a>>,
}

/// One variant as thiserror's predicate read it.
struct ErrVariant<'a> {
    /// The Display expression (a struct's) or match-arm body (an enum variant's).
    display: String,
    /// `#[error(transparent)]`: one field, whose `source` is the variant's.
    transparent: bool,
    /// The `#[from]` field, optionally accompanied by a backtrace.
    from: Option<usize>,
    /// The source field: `#[from]`, `#[source]`, else a field named `source`.
    source: Option<usize>,
    /// Selected backtrace field, with explicitness retained for enum forwarding.
    backtrace: Option<(usize, bool)>,
    display_fields: GuardedVec<'a, usize>,
}

/// thiserror's predicate (module docs' table): validate the fields used for display,
/// source chaining, and backtrace capture before emitting their implementations.
fn plan_thiserror<'a>(stream: &TokenStream<'a>) -> Result<ThiserrorPlan<'a>, Declined> {
    let adt = parse_adt(stream).ok_or(Declined::Unparsed)?;
    adt.check_attributes()?;
    // `thiserror` v2 auto-calls `.display()` on `Path`/`PathBuf` fields and uses `AsDynError`
    // autoref specialization for non-`Error` report/boxed-dyn wrappers (`eyre::Report`,
    // `anyhow::Error`, `Box<dyn Error>`).
    for v in adt.variants.iter() {
        if v.fields.iter().any(|f| {
            (f.ty_range.0..f.ty_range.1).any(|at| {
                is_any_ident(stream, at)
                    && matches!(stream.text_at(at), "Path" | "PathBuf" | "Report" | "eyre" | "anyhow" | "dyn")
            })
        }) {
            return Err(Declined::FieldType);
        }
    }
    let field_only = |attrs: &[RawAttr]| {
        attrs.iter().any(|a| matches!(a.path.as_str(), "backtrace" | "source" | "from"))
    };
    if field_only(&adt.attrs) {
        return Err(Declined::Attribute);
    }
    if adt.kind == AdtKind::Enum && adt.variants.is_empty() {
        return Err(Declined::Shape);
    }
    let mut variants = with alloc = stream.allocator() { GuardedVec::empty() };
    for v in adt.variants.iter() {
        let is_struct = adt.kind == AdtKind::Struct;
        if !is_struct && field_only(&v.attrs) {
            return Err(Declined::Attribute);
        }
        let attrs = if is_struct { &adt.attrs } else { &v.attrs };
        let mut errors = attrs.iter().filter(|a| a.path == "error");
        let err_attr = errors.next().ok_or(Declined::Attribute)?;
        if errors.next().is_some() {
            return Err(Declined::Attribute);
        }
        let (display, transparent, display_fields) = parse_thiserror_attr(stream.allocator(), err_attr, v, is_struct)?;
        // `#[from]` / `#[source]` fields (explicit attrs take priority over implicit `source`).
        let mut from = None;
        let mut explicit_source = None;
        let mut implicit_source = None;
        let mut explicit_backtrace = None;
        let mut implicit_backtrace = None;
        for (i, f) in v.fields.iter().enumerate() {
            for helper in ["from", "source", "backtrace"] {
                let mut attrs = f.attrs.iter().filter(|a| a.path == helper);
                if matches!(attrs.next(), Some(a) if a.args.is_some()) || attrs.next().is_some() {
                    return Err(Declined::Attribute);
                }
            }
            if f.attrs.iter().any(|a| a.path == "error") {
                return Err(Declined::Attribute);
            }
            let has_backtrace = f.attrs.iter().any(|a| a.path == "backtrace");
            if has_backtrace && explicit_backtrace.replace(i).is_some() {
                return Err(Declined::Attribute);
            }
            let (start, end) = f.ty_range;
            if is_ident(stream, end.checked_sub(1).ok_or(Declined::Shape)?, "Backtrace")
                && (start..end).all(|at| is_any_ident(stream, at) || is_punct(stream, at, ':'))
                && implicit_backtrace.is_none()
            {
                implicit_backtrace = Some(i);
            }
            let is_from = f.attrs.iter().any(|a| a.path == "from");
            let has_source_attr = f.attrs.iter().any(|a| a.path == "source");
            if is_from {
                if explicit_source.is_some() {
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
        if transparent && v.fields.first().ok_or(Declined::Shape)?.attrs.iter().any(|a| a.path == "source") {
            return Err(Declined::Attribute);
        }
        let source = explicit_source.or(implicit_source);
        let backtrace = explicit_backtrace.map(|i| (i, true)).or_else(|| implicit_backtrace.map(|i| (i, false)));
        if let Some(from) = from {
            let extra_backtrace = matches!(backtrace, Some((i, _)) if i != from);
            if v.fields.len() != 1 + usize::from(extra_backtrace) {
                return Err(Declined::Shape);
            }
        }
        variants.push(ErrVariant { display, transparent, from, source, backtrace, display_fields });
    }
    Ok(ThiserrorPlan { adt, variants })
}

fn thiserror_from_impl(
    stream: &TokenStream<'_>,
    adt: &ParsedAdt<'_>,
    variant: &ParsedVariant<'_>,
    error: &ErrVariant<'_>,
) -> Option<String> {
    let from = error.from?;
    let field = variant.fields.get(from)?;
    let opt_inner = option_inner_range(stream, field.ty_range.0, field.ty_range.1)
        .map(|(s, e)| render_tokens(stream, s, e));
    let (from_ty, source_expr) = match opt_inner.as_deref() {
        Some(inner) => (inner, "::core::option::Option::Some(__source)"),
        None => (field.ty.as_str(), "__source"),
    };
    let fields = join_source(variant.fields.iter().enumerate().map(|(i, field)| {
        let value = if i == from {
            source_expr
        } else if option_inner_range(stream, field.ty_range.0, field.ty_range.1).is_some() {
            "::core::option::Option::Some(::std::backtrace::Backtrace::capture())"
        } else {
            "::core::convert::From::from(::std::backtrace::Backtrace::capture())"
        };
        match field.name.as_deref() {
            Some(name) => format!("{name}: {value}"),
            None => value.to_owned(),
        }
    }), ", ");
    let name = &adt.name;
    let ctor = if adt.kind == AdtKind::Enum {
        format!("{name}::{}", variant.name)
    } else {
        name.clone()
    };
    let body = match variant.shape {
        FieldsShape::Named => format!("{ctor} {{ {fields} }}"),
        FieldsShape::Tuple => format!("{ctor}({fields})"),
        FieldsShape::Unit => return None,
    };
    let impl_g = adt.impl_generics(None);
    let ty_g = adt.ty_generics();
    let where_c = adt.where_clause_with_bounds(&[]);
    Some(format!(
        "#[automatically_derived] impl{impl_g} ::core::convert::From<{from_ty}> for {name}{ty_g}{where_c} {{ fn from(__source: {from_ty}) -> Self {{ {body} }} }}\n",
    ))
}

fn thiserror_where(adt: &ParsedAdt<'_>, inferred: impl IntoIterator<Item = String>) -> String {
    let mut predicates = adt.where_predicates.clone();
    for bound in inferred {
        if !predicates.contains(&bound) {
            predicates.push(bound);
        }
    }
    if predicates.is_empty() { String::new() } else { format!(" where {}", predicates.join(", ")) }
}

fn thiserror_type_is_generic(adt: &ParsedAdt<'_>, stream: &TokenStream<'_>, range: (usize, usize)) -> bool {
    !adt.generics.is_empty()
        && (range.0..range.1).any(|at| {
            is_ident(stream, at, "Self") || adt.generics.iter().any(|g| {
                if let Some(lifetime) = g.arg.strip_prefix('\'') {
                    at > range.0 && is_punct(stream, at - 1, '\'') && is_ident(stream, at, lifetime)
                } else {
                    is_ident(stream, at, &g.arg)
                }
            })
        })
}

fn thiserror_provide(plan: &ThiserrorPlan<'_>, stream: &TokenStream<'_>) -> Option<String> {
    let adt = &plan.adt;
    let mut out = String::new();
    if !plan.variants.iter().any(|v| v.backtrace.is_some()) {
        return Some(out);
    }
    let _ = writeln!(out,
        "fn provide<'__blaze_request>(&'__blaze_request self, __request: &mut ::core::error::Request<'__blaze_request>) {{");
    let is_enum = adt.kind == AdtKind::Enum;
    if is_enum {
        let _ = writeln!(out, "match self {{");
    }
    for (variant, error) in adt.variants.iter().zip(plan.variants.iter()) {
        if is_enum {
            let _ = writeln!(out, "{} => {{", variant_ref_pattern(&adt.name, variant));
        }
        if let Some((backtrace, explicit)) = error.backtrace {
            let access = |i: usize, field: &ParsedField<'_>| {
                if is_enum {
                    format!("__f{i}")
                } else if let Some(name) = &field.name {
                    format!("&self.{name}")
                } else {
                    format!("&self.{i}")
                }
            };
            if let Some(source) = error.source.filter(|&source| !is_enum || !explicit || source == backtrace) {
                let f = variant.fields.get(source)?;
                let acc = access(source, f);
                if option_inner_range(stream, f.ty_range.0, f.ty_range.1).is_some() {
                    let _ = writeln!(out, "if let ::core::option::Option::Some(__source) = ({acc}).as_ref() {{ ::core::error::Error::provide(__source, __request); }}");
                } else {
                    let _ = writeln!(out, "::core::error::Error::provide({acc}, __request);");
                }
            }
            if Some(backtrace) != error.source {
                let f = variant.fields.get(backtrace)?;
                let acc = access(backtrace, f);
                if option_inner_range(stream, f.ty_range.0, f.ty_range.1).is_some() {
                    let _ = writeln!(out, "if let ::core::option::Option::Some(__trace) = ({acc}).as_ref() {{ __request.provide_ref::<::std::backtrace::Backtrace>(__trace); }}");
                } else {
                    let _ = writeln!(out, "__request.provide_ref::<::std::backtrace::Backtrace>({acc});");
                }
            }
        }
        if is_enum {
            let _ = writeln!(out, "}},");
        }
    }
    if is_enum {
        let _ = writeln!(out, "}}");
    }
    let _ = writeln!(out, "}}");
    Some(out)
}

/// thiserror's emitter over an accepted plan; `None` only for a bug.
fn emit_thiserror(plan: &ThiserrorPlan<'_>, stream: &TokenStream<'_>) -> Option<String> {
    let adt = &plan.adt;
    let name = &adt.name;
    let impl_g = adt.impl_generics(None);
    let ty_g = adt.ty_generics();
    let mut display_arms = String::new();
    let mut source_arms = String::new();
    let mut from_impls = String::new();
    let mut display_bounds = with alloc = stream.allocator() { GuardedVec::empty() };
    let mut error_bounds = with alloc = stream.allocator() { GuardedVec::empty() };
    for (v, ev) in adt.variants.iter().zip(plan.variants.iter()) {
        if ev.from.is_some() {
            from_impls.push_str(&thiserror_from_impl(stream, adt, v, ev)?);
        }
        for &idx in ev.display_fields.iter() {
            let field = v.fields.get(idx)?;
            if thiserror_type_is_generic(adt, stream, field.ty_range) {
                display_bounds.push(format!("{}: ::core::fmt::Display", field.ty));
            }
        }
        if let Some(idx) = if ev.transparent { Some(0) } else { ev.source } {
            let field = v.fields.get(idx)?;
            let range = if ev.transparent {
                field.ty_range
            } else {
                option_inner_range(stream, field.ty_range.0, field.ty_range.1).unwrap_or(field.ty_range)
            };
            if thiserror_type_is_generic(adt, stream, range) {
                let ty = render_tokens(stream, range.0, range.1);
                let static_bound = if ev.transparent { "" } else { " + 'static" };
                error_bounds.push(format!("{ty}: ::core::error::Error{static_bound}"));
            }
        }
    }

    match adt.kind {
        AdtKind::Struct => {
            let v = adt.variants.first()?;
            let ev = plan.variants.first()?;
            let _ = writeln!(display_arms, "        {}", ev.display);
            if ev.transparent && v.fields.len() == 1 {
                let acc = match v.shape {
                    FieldsShape::Named => format!("&self.{}", v.fields.first()?.name.as_deref()?),
                    FieldsShape::Tuple => "&self.0".to_owned(),
                    FieldsShape::Unit => return None,
                };
                let _ = writeln!(
                    source_arms,
                    "        ::core::error::Error::source({acc})"
                );
            } else if let Some(idx) = ev.source {
                let f = v.fields.get(idx)?;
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
                let pat = variant_ref_pattern(name, v);
                let _ = writeln!(display_arms, "            {pat} => {},", ev.display);
                if ev.transparent && v.fields.len() == 1 {
                    let _ = writeln!(
                        source_arms,
                        "            {pat} => ::core::error::Error::source(__f0),"
                    );
                } else if let Some(idx) = ev.source {
                    let f = v.fields.get(idx)?;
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

    if !adt.generics.is_empty() {
        error_bounds.push("Self: ::core::fmt::Debug + ::core::fmt::Display".to_owned());
    }
    let err_where = thiserror_where(adt, error_bounds.iter().cloned());
    let disp_where = thiserror_where(adt, display_bounds.iter().cloned());
    let provide = thiserror_provide(plan, stream)?;
    Some(format!(
        "#[automatically_derived] impl{impl_g} ::core::fmt::Display for {name}{ty_g}{disp_where} {{\n    fn fmt(&self, __f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {{\n{display_arms}    }}\n}}\n#[automatically_derived] impl{impl_g} ::core::error::Error for {name}{ty_g}{err_where} {{\n    fn source(&self) -> ::core::option::Option<&(dyn ::core::error::Error + 'static)> {{\n{source_arms}    }}\n{provide}}}\n{from_impls}"
    ))
}

fn variant_ref_pattern(enum_name: &str, v: &ParsedVariant<'_>) -> String {
    let vname = &v.name;
    match v.shape {
        FieldsShape::Unit => format!("{enum_name}::{vname}"),
        FieldsShape::Tuple => {
            let binds = join_source((0..v.fields.len()).map(|i| format!("__f{i}")), ", ");
            format!("{enum_name}::{vname}({})", binds)
        }
        FieldsShape::Named => {
            let binds = join_source(v
                .fields
                .iter()
                .enumerate()
                .map(|(i, f)| format!("{}: __f{i}", f.name.as_deref().unwrap_or(""))), ", ");
            format!("{enum_name}::{vname} {{ {} }}", binds)
        }
    }
}

/// Parse `#[error("...")]` or `#[error(transparent)]` into a Rust Display expression: part of
/// thiserror's predicate. Declines extra format args (`#[error("...", x)]`), format specs
/// (`{0:?}`), and placeholders naming no field.
fn parse_thiserror_attr<'a>(
    alloc: Alloc<'a>,
    attr: &RawAttr,
    v: &ParsedVariant<'_>,
    is_struct: bool,
) -> Result<(String, bool, GuardedVec<'a, usize>), Declined> {
    let args = attr.args.as_deref().ok_or(Declined::Attribute)?.trim();
    if args == "transparent" {
        let [field] = v.fields.as_slice() else {
            return Err(Declined::Shape);
        };
        let target = if is_struct {
            match (v.shape, field.name.as_deref()) {
                (FieldsShape::Named, Some(field)) => format!("&self.{field}"),
                (FieldsShape::Tuple, None) => "&self.0".to_owned(),
                (FieldsShape::Named, None) | (FieldsShape::Tuple, Some(_))
                | (FieldsShape::Unit, None | Some(_)) => return Err(Declined::Shape),
            }
        } else {
            "__f0".to_owned()
        };
        let mut fields = with alloc = alloc { GuardedVec::empty() };
        fields.push(0);
        return Ok((format!("::core::fmt::Display::fmt({target}, __f)"), true, fields));
    }
    // Single string literal with optional `{0}` or `{field_name}` placeholders (no extra args).
    format_thiserror(alloc, args, v, is_struct).ok_or(Declined::Format)
}

/// The Display expression of thiserror's format string `args`; `None`: one it does not render.
fn format_thiserror<'a>(alloc: Alloc<'a>, args: &str, v: &ParsedVariant<'_>, is_struct: bool) -> Option<(String, bool, GuardedVec<'a, usize>)> {
    let fmt_str = unquote_str(args)?;
    let mut new_fmt = String::new();
    let mut fmt_args = with alloc = alloc { GuardedVec::empty() };
    let mut display_fields = with alloc = alloc { GuardedVec::empty() };
    let mut chars = fmt_str.chars();
    while let Some(ch) = chars.next() {
        if ch == '{' {
            if chars.as_str().starts_with('{') {
                new_fmt.push_str("{{");
                chars.next()?;
                continue;
            }
            let (key, rest) = chars.as_str().split_once('}')?;
            chars = rest.chars();
            // Any format spec (`:` like `{0:?}` or `{x:#}`): declined.
            if key.is_empty() || key.contains(':') || key.contains('.') {
                return None;
            }
            let (idx, expr) = if let Ok(idx) = key.parse::<usize>() {
                if v.shape != FieldsShape::Tuple || idx >= v.fields.len() {
                    return None;
                }
                (idx, if is_struct { format!("self.{idx}") } else { format!("__f{idx}") })
            } else {
                let (pos, name) = v.fields.iter().enumerate().find_map(|(pos, field)| {
                    let name = field.name.as_deref()?;
                    (name == key || name.strip_prefix("r#") == Some(key)).then_some((pos, name))
                })?;
                (pos, if is_struct { format!("self.{name}") } else { format!("__f{pos}") })
            };
            if !display_fields.contains(&idx) {
                display_fields.push(idx);
            }
            new_fmt.push_str("{}");
            fmt_args.push(expr);
        } else if ch == '}' {
            if chars.next()? != '}' {
                return None;
            }
            new_fmt.push_str("}}");
        } else {
            new_fmt.push(ch);
        }
    }
    if fmt_args.is_empty() {
        Some((
            format!("::core::fmt::Formatter::write_str(__f, {})", quote_str(&new_fmt.replace("{{", "{").replace("}}", "}"))),
            false,
            display_fields,
        ))
    } else {
        Some((
            format!(
                "::core::write!(__f, {}, {})",
                quote_str(&new_fmt),
                fmt_args.join(", ")
            ),
            false,
            display_fields,
        ))
    }
}

// =================================================================================================
// 6. `paste` Comptime Patch (`paste! { ... }`)
// =================================================================================================

/// paste's predicate (module docs' table; `$crate`, `crate::` and invisible groups were
/// declined by [`plan`] already): every `[< ... >]` group holds only idents and string or
/// integer literals, each followed by `:lower`/`:upper`/`:snake`/`:camel` modifiers, and pastes
/// to a non-empty word. Its answer: the pasted words, in the order the emitter meets them.
fn plan_paste<'a>(stream: &TokenStream<'a>) -> Result<Scratch<'a, String>, Declined> {
    let mut pasted = with alloc = stream.allocator() { Scratch::new() };
    let mut remaining = MAX_PATCH_BYTES;
    walk_paste(stream, |start, end| {
        if end > start + 1 {
            let word = eval_paste_group(stream, start + 2, end - 2, &mut remaining)?;
            with alloc = stream.allocator() { pasted.push(word); }
        } else {
            remaining = remaining.checked_sub(stream.text_at(start).len())?;
        }
        Some(())
    }).ok_or(Declined::PasteSyntax)?;
    Ok(pasted)
}

/// Visit one input token or one entire paste group per step. Pair brackets once,
/// without recursing through arbitrarily deep user input.
fn walk_paste(stream: &TokenStream<'_>, mut visit: impl FnMut(usize, usize) -> Option<()>) -> Option<()> {
    let mut stack = with alloc = stream.allocator() { Scratch::new() };
    let mut ends = with alloc = stream.allocator() {
        let mut ends = Scratch::new();
        ends.resize(stream.len(), 0usize);
        ends
    };
    for (at, token) in stream.tokens().iter().enumerate() {
        if matches!(token.kind, TokenKind::Open(Delim::Bracket)) {
            // Attribute strings have separate concatenation rules in paste.
            if at > 0 && is_punct(stream, at - 1, '#') {
                return None;
            }
            with alloc = stream.allocator() { stack.push(at); }
        } else if matches!(token.kind, TokenKind::Close(Delim::Bracket)) {
            let open = stack.pop()?;
            if open + 2 < at && is_punct(stream, open + 1, '<') && is_punct(stream, at - 1, '>') {
                *ends.get_mut(open)? = at + 1;
            }
        }
    }
    let mut at = 0;
    while at < stream.len() {
        let end = (*ends.get(at)?).max(at + 1);
        visit(at, end)?;
        at = end;
    }
    Some(())
}

/// Copy untouched tokens verbatim. A text round trip changes spacing, spans and origins.
fn emit_paste<'a>(stream: &TokenStream<'_>, pasted: &[String], alloc: Alloc<'a>) -> Option<Produced<'a>> {
    let mut out = with alloc = alloc {
        crate::record::new_produced(TokenStream::new_in(alloc), Reads::new_in(alloc))
    };
    let mut groups = pasted.iter();
    walk_paste(stream, |start, end| {
        if end == start + 1 {
            out.tokens.push_from(stream, start).ok()?;
            out.origins.push(TokenOrigin::Input(u32::try_from(start).ok()?));
        } else {
            out.tokens.ident(groups.next()?, stream.tokens().get(start)?.ctx).ok()?;
            out.origins.push(TokenOrigin::Made(Transparency::Transparent));
        }
        Some(())
    })?;
    if groups.next().is_some() {
        return None;
    }
    Some(out)
}

fn eval_paste_group(stream: &TokenStream<'_>, start: usize, end: usize, remaining: &mut usize) -> Option<String> {
    let tokens = stream.tokens();
    let mut out = String::new();
    let mut i = start;
    while i < end {
        let mut part = match tokens.get(i)?.kind {
            TokenKind::Ident { .. } => stream.text_at(i).strip_prefix("r#").unwrap_or(stream.text_at(i)).to_owned(),
            TokenKind::Literal { kind, suffix_len: 0, .. } => {
                let t = stream.text_at(i);
                match kind {
                    LitKind::Str | LitKind::StrRaw(_) => t.replace('-', "_"),
                    LitKind::Integer => t.to_owned(),
                    LitKind::Byte | LitKind::Char | LitKind::Float | LitKind::ByteStr | LitKind::ByteStrRaw(_)
                    | LitKind::CStr | LitKind::CStrRaw(_) | LitKind::Err | LitKind::DocStrRaw(_) => return None,
                }
            }
            TokenKind::Punct { .. } | TokenKind::Open(_) | TokenKind::Close(_)
            | TokenKind::Literal { .. } => return None, // other paste syntax (like nested groups): declined
        };
        i += 1;
        if !part.bytes().all(|b| b == b'_' || b.is_ascii_alphanumeric()) {
            return None;
        }
        // Apply `:modifier` chain (`:lower`, `:upper`, `:snake`, `:camel`).
        while i + 1 < end && is_punct(stream, i, ':') && is_any_ident(stream, i + 1) {
            // Charge intermediate copies too, including repeated case conversions.
            *remaining = remaining.checked_sub(part.len())?;
            match stream.text_at(i + 1) {
                "lower" => part = part.to_ascii_lowercase(),
                "upper" => part = part.to_ascii_uppercase(),
                "snake" => {
                    let mut previous = '_';
                    let mut snake = String::new();
                    for ch in part.chars() {
                        if ch.is_ascii_uppercase() && previous != '_' {
                            snake.push('_');
                        }
                        snake.push(ch.to_ascii_lowercase());
                        previous = ch;
                    }
                    part = snake;
                }
                "camel" => {
                    let mut previous = '_';
                    let mut camel = String::new();
                    for ch in part.chars() {
                        if ch != '_' {
                            camel.push(if previous == '_' { ch.to_ascii_uppercase() }
                                else if previous.is_ascii_uppercase() { ch.to_ascii_lowercase() }
                                else { ch });
                        }
                        previous = ch;
                    }
                    part = camel;
                }
                _ => return None,
            }
            i += 2;
        }
        *remaining = remaining.checked_sub(part.len())?;
        out.push_str(&part);
    }
    if out.as_bytes().first()?.is_ascii_digit() {
        return None;
    }
    Some(out)
}

// =================================================================================================
// Unit Tests (Including Live `rustc` Compilation & Execution Proof!)
// =================================================================================================

#[cfg(test)]
mod elision_tests {
    use super::{
        Declined, Edition, ElisionDeclined, ElisionPlant, ElisionVerdict, check_sources_elision,
        check_sources_elision_with_plant,
    };
    use blaze_own::testing::heap;
    use blaze_sim::{Broken, Config, Tape, check, controls};

    fn scan(krate: &str, source: &str) -> ElisionVerdict {
        check_sources_elision(krate, &[(source, Edition::E2021)], heap().alloc())
    }

    #[test]
    fn elision_checks_source_and_module_items() {
        for (krate, source, calls) in [
            ("serde_derive", "mod m { #[derive(serde::Serialize, Deserialize)] struct S(u8); }", 2),
            ("thiserror_impl", "#[derive(Error)] #[error(\"failed\")] struct E;", 1),
            ("bytemuck_derive", "#[derive(Zeroable, Pod)] #[repr(C)] struct P(u32);", 2),
            ("paste", "mod m { paste::paste! { fn [<fun _ one>]() {} } }", 1),
        ] {
            assert_eq!(scan(krate, source), ElisionVerdict::Elided { checked_calls: calls });
        }
        assert_eq!(
            check_sources_elision(
                "serde-derive 1.0.228",
                &[
                    ("#[derive(Serialize)] struct First;", Edition::E2021),
                    ("#[derive(Deserialize)] struct Second { n: u32 }", Edition::E2024),
                ],
                heap().alloc(),
            ),
            ElisionVerdict::Elided { checked_calls: 2 },
        );
        for (krate, source, reason) in [
            ("other", "", ElisionDeclined::NotPatchedCrate),
            ("serde_derive", "#[derive(Serialize)] #[serde(remote = \"X\")] struct S;", ElisionDeclined::UnsupportedItem(Declined::Attribute)),
            ("serde_derive", "#[derive(Deserialize)] struct S { #[serde(getter = \"get\")] n: u8 }", ElisionDeclined::UnsupportedItem(Declined::Attribute)),
            ("bytemuck_derive", "#[derive(bytemuck::CheckedBitPattern)] struct S(u8);", ElisionDeclined::UnpatchedMacro),
            ("derive_more_impl", "#[derive(derive_more::Mul)] struct S(u8);", ElisionDeclined::UnpatchedMacro),
            ("strum_macros", "#[derive(strum_macros::EnumMessage)] enum E { A }", ElisionDeclined::UnpatchedMacro),
            ("serde_derive", "macro_rules! gen { () => { #[derive(Serialize)] struct S; } }", ElisionDeclined::DynamicMacroExpansion),
            ("serde_derive", "include!(\"generated.rs\");", ElisionDeclined::DynamicMacroExpansion),
            ("serde_derive", "#[cfg_attr(feature = \"x\", derive(Serialize))] struct S;", ElisionDeclined::DynamicMacroExpansion),
            ("serde_derive", "use serde::Serialize as S; #[derive(S)] struct A;", ElisionDeclined::DynamicMacroExpansion),
        ] {
            assert_eq!(scan(krate, source), ElisionVerdict::Required { reason }, "{source}");
        }
    }

    #[derive(Debug)]
    enum OracleFailure {
        UnsupportedAttribute,
        DynamicExpansion,
    }

    impl core::fmt::Display for OracleFailure {
        fn fmt(&self, out: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            match self {
                Self::UnsupportedAttribute => out.write_str("elided a derive with an unsupported serde attribute"),
                Self::DynamicExpansion => out.write_str("elided a crate used in a macro expansion"),
            }
        }
    }

    blaze_sim::plants! {
        impl ElisionPlant breaks OracleFailure {
            None,
            IgnoreUnknownSerdeAttr => OracleFailure::UnsupportedAttribute,
            IgnoreUnknownAttr => OracleFailure::DynamicExpansion,
            ElideBlindly => OracleFailure::DynamicExpansion,
        }
    }

    fn elision_case(tape: &Tape, plant: ElisionPlant) -> Result<(), Broken<OracleFailure>> {
        let scan = |input| check_sources_elision_with_plant(
            "serde_derive",
            &[(input, Edition::E2021)],
            plant,
            heap().alloc(),
        );
        let dynamic = if tape.coin("derive inside a macro definition") {
            "macro_rules! generated { () => { #[derive(Deserialize)] struct S; } } generated!();"
        } else {
            "include!(\"generated.rs\");"
        };
        let unsupported = if tape.coin("unsupported attribute on a field") {
            "#[derive(Deserialize)] struct S { #[serde(getter = \"get\")] field: u8 }"
        } else {
            "#[derive(Serialize)] #[serde(remote = \"External\")] struct S(u8);"
        };
        for (source, reason, failure) in [
            (dynamic, ElisionDeclined::DynamicMacroExpansion, OracleFailure::DynamicExpansion),
            ("#[custom] fn f() {} #[derive(Serialize)] struct S;", ElisionDeclined::DynamicMacroExpansion, OracleFailure::DynamicExpansion),
            (unsupported, ElisionDeclined::UnsupportedItem(Declined::Attribute), OracleFailure::UnsupportedAttribute),
        ] {
            let actual = scan(source);
            if matches!(actual, ElisionVerdict::Elided { .. }) {
                return Err(Broken::Oracle(failure));
            }
            assert_eq!(actual, ElisionVerdict::Required { reason });
        }
        assert_eq!(
            scan("#[derive(Serialize)] struct Covered(u8);"),
            ElisionVerdict::Elided { checked_calls: 1 },
        );
        Ok(())
    }

    #[test]
    fn elision_coverage_dst() {
        check(Config::cases(64), |tape| elision_case(tape, ElisionPlant::None));
    }

    #[test]
    fn elision_controls_detect_unsound_elision() {
        controls(Config::cases(64), elision_case);
    }
}

#[cfg(test)]
mod tests {
    use blaze_expand::{Edition, ProcCall, ProcKind, lex};
    use blaze_own::testing::heap;

    use crate::TestValue as _;
    use super::{
        COMPTIME_PATCH_VERSION, Declined, Planned, Raw, Route, Spacing, TokenKind, TokenOrigin,
        Transparency, emit, emit_paste, option_inner_range, plan, plan_paste, plan_tokio,
        render_tokens, route,
    };

    fn expand_code(krate: &str, kind: ProcKind, mac: &str, input: &str) -> Option<String> {
        let alloc = heap().alloc();
        let stream = lex(input, Edition::E2021, alloc).required("test input lexes");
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
        let stream = lex(input, Edition::E2021, heap().alloc()).required("test input lexes");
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
            ("serde_derive", d, "Deserialize", "#[serde(tag = \"t\")] pub enum E { A { x: u32 } }", Declined::Attribute),
            ("serde_derive", d, "Deserialize", "pub struct S<'de> { a: &'de str }", Declined::Generics),
            ("serde_derive", d, "Deserialize", "pub enum E { A(#[serde(skip)] u32) }", Declined::Shape),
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
        let stream = lex("fn [<a b>]() {} fn [<c d>]() {}", Edition::E2021, heap().alloc()).required("lexes");
        let mut planned = plan("paste", ProcKind::FnLike, "paste", &stream).required("accepted");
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
            .required("Serialize expands at comptime");
        assert!(ser.contains("serialize_struct"));
        assert!(ser.contains("\"userId\""));
        assert!(ser.contains("\"fullName\""));
        assert!(!ser.contains("\"cached\""));

        let de = expand_code("serde_derive", ProcKind::Derive, "Deserialize", item)
            .required("Deserialize expands at comptime");
        assert!(de.contains("deserialize_struct"));
        assert!(de.contains("unknown_field"));
        assert!(de.contains("\"userId\""));
        assert!(de.contains("\"fullName\""));

        // 2. Transparent newtype struct
        let trans = "#[serde(transparent)] pub struct Wrapper(pub u32);";
        let ser_t = expand_code("serde_derive", ProcKind::Derive, "Serialize", trans).required("expand macro");
        let de_t = expand_code("serde_derive", ProcKind::Derive, "Deserialize", trans).required("expand macro");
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
        let ser_e = expand_code("serde_derive", ProcKind::Derive, "Serialize", en).required("expand macro");
        let de_e = expand_code("serde_derive", ProcKind::Derive, "Deserialize", en).required("expand macro");
        assert!(ser_e.contains("\"ping\""));
        assert!(ser_e.contains("\"payload\""));
        assert!(de_e.contains("deserialize_enum"));

        // 4. Internal tagging is supported for serialization only.
        let exotic = r#"
            #[serde(tag = "type")]
            pub enum Tagged { A { x: u32 } }
        "#;
        let tagged = expand_code("serde_derive", ProcKind::Derive, "Serialize", exotic).required("expand macro");
        assert!(tagged.contains("\"type\"") && tagged.contains("\"A\""));
        assert!(expand_code("serde_derive", ProcKind::Derive, "Deserialize", exotic).is_none());
        let external = expand_code("serde_derive", ProcKind::Derive, "Deserialize", "enum E { A { x: u32 } }").required("expand macro");
        assert!(external.contains("struct_variant"));

        // 5. Borrowed strings constrain the deserializer's lifetime.
        let borrowed = "pub struct Borrowed<'a> { pub s: &'a str }";
        assert!(expand_code("serde_derive", ProcKind::Derive, "Serialize", borrowed).is_some());
        let de_borrowed = expand_code("serde_derive", ProcKind::Derive, "Deserialize", borrowed).required("expand macro");
        assert!(de_borrowed.replace(' ', "").contains("'de:'a"));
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
            .required("Deserialize expands at comptime");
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
            .required("Deserialize with #[serde(default)] expands");
        assert!(
            !de_def.contains("__MissingFieldDeserializer"),
            "structs with #[serde(default)] need not emit __MissingFieldDeserializer:\n{de_def}"
        );
    }

    #[test]
    fn comptime_patch_previous_version_is_distinct() {
        assert_ne!(
            COMPTIME_PATCH_VERSION,
            b"blaze-comptime-patch-v10",
        );
        assert_eq!(COMPTIME_PATCH_VERSION, b"blaze-comptime-patch-v11");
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
            .required("enum Deserialize expands");
        assert!(
            enum_de.contains("fn visit_u64 <__E>(self, __v: u64)")
                && enum_de.contains("0u64 => ::core::result::Result::Ok(__Field::Variant0)")
                && enum_de.contains("1u64 => ::core::result::Result::Ok(__Field::Variant1)")
                && enum_de.contains("2u64 => ::core::result::Result::Ok(__Field::Variant2)")
                && enum_de.contains("variant index 0 <= i < 3"),
            "enum __FieldVisitor must implement visit_u64 for binary deserializers (e.g. bincode):\n{enum_de}"
        );
        assert!(
            enum_de.contains("fn visit_bytes <__E>(self, __v: & [u8])")
                && enum_de.contains("b\"Headers\" => ::core::result::Result::Ok(__Field::Variant0)"),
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
            .required("struct Deserialize expands");
        assert!(
            struct_de.contains("fn visit_u64 <__E>(self, __v: u64)")
                && struct_de.contains("0u64 => ::core::result::Result::Ok(__Field::Field0)")
                && struct_de.contains("1u64 => ::core::result::Result::Ok(__Field::Field1)")
                && struct_de.contains("field index 0 <= i < 2"),
            "struct __FieldVisitor must implement visit_u64:\n{struct_de}"
        );
        assert!(
            struct_de.contains("fn visit_bytes <__E>(self, __v: & [u8])")
                && struct_de.contains("b\"start\" => ::core::result::Result::Ok(__Field::Field0)"),
            "struct __FieldVisitor must implement visit_bytes:\n{struct_de}"
        );
    }

    #[test]
    fn bytemuck_thiserror_derive_more_strum_and_paste_expand_cleanly() {
        // bytemuck_derive
        let pod_item = "#[repr(C)] #[derive(Clone, Copy)] pub struct Header { pub a: u32, pub b: u32 }";
        let pod = expand_code("bytemuck_derive", ProcKind::Derive, "Pod", pod_item).required("expand macro");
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
        let err_exp = expand_code("thiserror-impl", ProcKind::Derive, "Error", err_item).required("expand macro");
        assert!(err_exp.contains("impl ::core::fmt::Display for MyErr"));
        assert!(err_exp.contains("impl ::core::error::Error for MyErr"));
        assert!(err_exp.contains("::core::convert::From") && err_exp.contains("std::io::Error") && err_exp.contains("for MyErr"));

        // derive_more
        let dm_item = "pub struct UserId(pub u64);";
        let dm_from = expand_code("derive_more", ProcKind::Derive, "From", dm_item).required("expand macro");
        assert!(dm_from.contains("::core::convert::From") && dm_from.contains("u64"));
        assert!(expand_code("derive_more", ProcKind::Derive, "Deref", dm_item).required("expand macro").contains("type Target = u64"));
        assert!(expand_code("derive_more", ProcKind::Derive, "Constructor", dm_item).required("expand macro").contains("pub const fn new"));

        let dm_enum = "pub enum State { Idle, ActiveNow(u32) }";
        let is_v = expand_code("derive_more_impl", ProcKind::Derive, "IsVariant", dm_enum).required("expand macro");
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
        let s_ref = expand_code("strum_macros", ProcKind::Derive, "AsRefStr", strum_item).required("expand macro");
        assert!(s_ref.contains("\"dark-red\""));
        assert!(s_ref.contains("\"ocean\""));
        let s_cnt = expand_code("strum_macros", ProcKind::Derive, "EnumCount", strum_item).required("expand macro");
        assert!(s_cnt.contains("const COUNT: usize = 2usize"));

        // paste!
        let p = expand_code("paste", ProcKind::FnLike, "paste", "fn [<get_ FooBar:snake>]() -> u32 { 42 }").required("expand macro");
        assert!(p.contains("fn get_foo_bar"), "got: {p}");
    }

    #[test]
    fn bytemuck_layout_proofs_and_crate_override() {
        let derive = ProcKind::Derive;
        let pod = expand_code(
            "bytemuck_derive", derive, "Pod",
            r#"#[repr(C, align(8))] #[bytemuck(crate = "crate::bytes")] #[derive(Clone, Copy)] struct Header(u64, u64);"#,
        ).required("C representation and separate alignment modifier");
        assert!(pod.contains("unsafe impl crate::bytes::Pod for Header"), "{pod}");
        assert!(pod.contains("crate::bytes::Zeroable + ::core::marker::Copy"), "{pod}");
        assert!(pod.contains("__assert_field::<u64>"), "{pod}");
        assert!(pod.contains("size_of::<Header>()") && pod.contains("struct has padding"), "{pod}");

        let zero = expand_code(
            "bytemuck_derive", derive, "Zeroable",
            "#[repr(i16)] enum State { Before = -1, Zero, After }",
        ).required("primitive enum representation");
        assert!(zero.contains("State::Zero as i16") && zero.contains("no zero discriminant"), "{zero}");

        let wrapper = expand_code(
            "bytemuck_derive", derive, "TransparentWrapper",
            r#"#[repr(transparent)] #[bytemuck(crate = "::renamed")] struct Wrapped(u16);"#,
        ).required("transparent one-field struct");
        assert!(wrapper.contains("unsafe impl ::renamed::TransparentWrapper <u16> for Wrapped"), "{wrapper}");

        let any = expand_code(
            "bytemuck_derive", derive, "AnyBitPattern",
            "#[derive(Clone, Copy)] struct Any(u16, u32);",
        ).required("AnyBitPattern permits padding");
        assert!(any.contains("unsafe impl ::bytemuck::Zeroable for Any"), "{any}");

        for (mac, src, why) in [
            // The shift must not hide the non-Zeroable reference from the field check.
            ("Zeroable", "struct Bad { x: u8 = 1 << 2, y: &'static u8 }", Declined::Unparsed),
            ("Pod", "#[repr(NotC)] struct Bad(u16);", Declined::Attribute),
            ("Pod", "#[repr(align(8))] struct Bad(u16);", Declined::Attribute),
            ("Pod", "#[repr(C, packed(2))] struct Bad<T>(u8, T);", Declined::Generics),
            ("Zeroable", "#[repr(u32)] enum Bad { WithPayload(u32) }", Declined::Shape),
            ("Zeroable", "enum Bad { A }", Declined::Attribute),
            ("Zeroable", "#[bytemuck(unknown)] struct Bad(u16);", Declined::Attribute),
            ("Zeroable", "#[zeroable(bound = \"T: Copy\")] struct Bad<T>(T);", Declined::Attribute),
        ] {
            assert_eq!(declined("bytemuck_derive", derive, mac, src), Some(why), "{src}");
        }
    }

    #[test]
    fn thiserror_backtrace_and_precise_generic_bounds() {
        let derive = ProcKind::Derive;
        let generic = expand_code(
            "thiserror_impl", derive, "Error",
            r#"#[derive(Debug)] #[error("bad {value}")] struct Bad<T: Clone, U> where U: Clone {
                value: T, marker: ::core::marker::PhantomData<U>, #[backtrace] trace: ::std::backtrace::Backtrace,
            }"#,
        ).required("generic error with an independent trace");
        assert!(generic.contains("where U: Clone, T: ::core::fmt::Display"), "{generic}");
        assert!(generic.contains("Self: ::core::fmt::Debug + ::core::fmt::Display"), "{generic}");
        assert!(!generic.contains("U: ::core::fmt::Display"), "{generic}");
        assert!(generic.contains("provide_ref::<::std::backtrace::Backtrace>(&self.trace)"), "{generic}");

        let from = expand_code(
            "thiserror_impl", derive, "Error",
            r#"#[derive(Debug)] enum AppError<E> {
                #[error("local")] Local(#[from] E, #[backtrace] Option<Trace>),
                #[error("forwarded")] Forward { #[source] #[backtrace] inner: Wrapper<E> },
                #[error("other")] Other,
            }"#,
        ).required("From capture and shared source provision");
        assert!(from.contains("AppError::Local(__source, ::core::option::Option::Some(::std::backtrace::Backtrace::capture()))"), "{from}");
        assert!(from.contains("::core::error::Error::provide(__f0, __request)"), "{from}");
        assert!(from.contains("E: ::core::error::Error + 'static"), "{from}");
        assert!(from.contains("Wrapper <E>: ::core::error::Error + 'static"), "{from}");

        let unsupported = r#"#[error("invalid")] struct Bad(#[from] std::io::Error, u32);"#;
        assert_eq!(declined("thiserror_impl", derive, "Error", unsupported), Some(Declined::Shape));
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
            .required("struct explicit #[source] Option<E> expands");
        assert!(
            exp.contains("match (&self.source).as_ref()")
                && exp.contains("::core::option::Option::Some(__e) => ::core::option::Option::Some(__e as &(dyn ::core::error::Error + 'static))"),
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
            .required("struct implicit source: Option<E> expands");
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
            .required("tuple struct #[source] Option<E> expands");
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
            .required("enum Option<E> source variants expand");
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
            .required("explicit #[source] before field named source expands");
        assert!(
            exp_prec.contains("match (&self.cause).as_ref()")
                && !exp_prec.contains("&self.source"),
            "explicit #[source] must beat later implicit `source` field:\n{exp_prec}"
        );

        // 6. Helper unit checks directly on lexed tokens: Unicode paths, literals inside
        //    qualified paths, braced macros, non-Option types, and const/lifetime args.
        let alloc = heap().alloc();
        let opt_inner = |src: &str| -> Option<String> {
            let stream = lex(src, Edition::E2021, alloc).required("lex test tokens");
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
            .required("Unicode module path Option expands directly");
        assert!(
            exp_unicode.contains("match (&self.source).as_ref()"),
            "módulo::Option<E> must unwrap via .as_ref():\n{exp_unicode}"
        );
        let lit_qpath_opt = r#"#[derive(Debug)] #[error("lit qpath")] pub struct LitQPathOpt { #[source] source: <Provider<'>'> as Factory>::Option<std::io::Error> }"#;
        let exp_lit_qpath = expand_code("thiserror_impl", ProcKind::Derive, "Error", lit_qpath_opt)
            .required("qualified path with '>' literal expands directly");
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
            .required("const-generic Option<3> expands as a plain error type");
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
            .required("&'static E source expands directly");
        assert!(
            exp_ref_src.contains("::core::option::Option::Some(&self.source as &(dyn ::core::error::Error + 'static))"),
            "direct &'static E source must cast &self.source:\n{exp_ref_src}"
        );
        let opt_ref_src = r#"#[derive(Debug)] #[error("opt ref")] pub struct OptRefSrc { #[source] source: Option<&'static std::io::Error> }"#;
        let exp_opt_ref = expand_code("thiserror_impl", ProcKind::Derive, "Error", opt_ref_src)
            .required("Option<&'static E> source expands directly");
        assert!(
            exp_opt_ref.contains("match (&self.source).as_ref()"),
            "Option<&'static E> source must unwrap via .as_ref():\n{exp_opt_ref}"
        );
        let from_opt_ref = r#"#[derive(Debug)] #[error("from opt ref")] pub struct FromOptRef { #[from] source: Option<&'static std::io::Error> }"#;
        let exp_from_opt_ref = expand_code("thiserror_impl", ProcKind::Derive, "Error", from_opt_ref)
            .required("#[from] Option<&'static E> expands directly");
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
            .required("struct #[from] Option<E> expands");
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
            .required("tuple struct #[from] Option<E> expands");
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
            .required("enum #[from] Option<E> expands");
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
            .required("#[error(transparent)] wrapping custom Option expands directly");
        assert!(
            exp_trans.contains("::core::error::Error::source(&self.0)"),
            "transparent custom Option must delegate directly to Error::source(&self.0):\n{exp_trans}"
        );

        let nested_opt = r#"#[derive(Debug)] #[error("nested")] pub struct NestedOpt { #[source] source: Option<CustomOpt::Option<Leaf>> }"#;
        let exp_nested = expand_code("thiserror_impl", ProcKind::Derive, "Error", nested_opt)
            .required("nested Option<CustomOpt::Option<Leaf>> expands directly");
        assert!(
            exp_nested.contains("match (&self.source).as_ref()"),
            "nested Option must unwrap only outer Option layer:\n{exp_nested}"
        );

        let qpath_opt = r#"#[derive(Debug)] #[error("qpath")] pub struct QPathOpt { #[source] source: <Provider as Factory>::Option<std::io::Error> }"#;
        let exp_qpath = expand_code("thiserror_impl", ProcKind::Derive, "Error", qpath_opt)
            .required("qualified associated-type Option expands directly");
        assert!(
            exp_qpath.contains("match (&self.source).as_ref()"),
            "qualified associated-type Option must unwrap via .as_ref():\n{exp_qpath}"
        );

        let braced_macro_opt = r#"#[derive(Debug)] #[error("macro")] pub struct MacroOpt { #[source] source: Option<error_ty! { A, B }> }"#;
        let exp_macro = expand_code("thiserror_impl", ProcKind::Derive, "Error", braced_macro_opt)
            .required("Option<error_ty! { A, B }> expands directly");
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
            let stream = lex(src, Edition::E2021, alloc).required("lex test tokens");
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

        let mut scratch = blaze_zir::file_items::OutlineScratch::new_in(alloc);
        let outline = scratch.outline_with(&program, blaze_surface::Edition::E2021, blaze_zir::Bodies::Parsed, alloc);
        let errors: Vec<&str> = outline.errors().iter().map(|error| outline.message(error)).collect();
        assert!(errors.is_empty(), "the patch's expansions do not parse: {errors:?}\n--- SOURCE ---\n{program}");
        assert!(program.contains("fn compute_answer"), "paste's expansion is in the program:\n{program}");
    }

    #[test]
    fn rendered_numbers_and_punctuation_keep_token_boundaries() {
        let alloc = heap().alloc();
        for src in ["1 . 2", "1. 2", "1. f32", "1. . 2", "x & *p", "a + !b", "x :: y", "a -> b", "&'a T"] {
            let input = lex(src, Edition::E2021, alloc).required("lex test tokens");
            let rendered = render_tokens(&input, 0, input.len());
            let output = lex(&rendered, Edition::E2021, alloc).required("lex test tokens");
            assert_eq!(input.len(), output.len(), "{src} became {rendered}");
            for (at, token) in input.tokens().iter().enumerate() {
                assert_eq!(input.text_at(at), output.text_at(at), "{src} became {rendered}");
                if let TokenKind::Punct { spacing, .. } = token.kind {
                    assert_eq!(spacing == Spacing::Joint,
                        output.tokens()[at].kind.spacing() == Spacing::Joint, "{src} became {rendered}");
                }
            }
        }
    }

    #[test]
    fn patch_paths_and_arrows_require_joint_punctuation() {
        let alloc = heap().alloc();
        for (src, accepted) in [("std::option::Option<T>", true), ("std : : option::Option<T>", false)] {
            let input = lex(src, Edition::E2021, alloc).required("lex test tokens");
            assert_eq!(option_inner_range(&input, 0, input.len()).is_some(), accepted);
        }
        for (src, accepted) in [("async fn f() -> i32 { 0 }", true), ("async fn f() - > i32 { 0 }", false)] {
            let input = lex(src, Edition::E2021, alloc).required("lex test tokens");
            assert_eq!(plan_tokio(&input, "main", None).is_ok(), accepted);
        }
    }

    #[test]
    fn paste_and_render_tokens_preserve_alone_punct_boundaries() {
        let alloc = heap().alloc();
        let input = lex("before [<foo bar>] after", Edition::E2021, alloc).required("lex test tokens");
        let words = plan_paste(&input).required("plan paste");
        let output = emit_paste(&input, &words, alloc).required("emit paste");
        assert_eq!(output.tokens.text_at(1), "foobar");
        assert_eq!(output.origins.as_slice(), &[
            TokenOrigin::Input(0), TokenOrigin::Made(Transparency::Transparent), TokenOrigin::Input(7),
        ]);
        assert_eq!(
            declined("paste", ProcKind::FnLike, "paste", r#"[<foo "; bar">]"#),
            Some(Declined::PasteSyntax)
        );

        // `paste!` must not fuse `Spacing::Alone` `&` + `&` into short-circuit `&&`, and must
        // preserve `Spacing::Joint` `&&` and raw identifiers (`r#type`).
        let pasted = expand_code(
            "paste",
            ProcKind::FnLike,
            "paste",
            "fn [<run _ it>](r#type: bool) -> bool { false & &probe() && r#type }",
        )
        .required("paste expands bitwise-and-ref and raw ident");
        assert!(
            pasted.contains("& &probe()"),
            "Spacing::Alone `&` followed by `&` must not fuse into short-circuit `&&`: {pasted}"
        );
        let relexed = lex(&pasted, Edition::E2021, alloc).required("pasted output re-lexes");
        let has_alone_amp_pair = relexed.tokens().windows(2).any(|w| {
            matches!(
                (w[0].kind, w[1].kind),
                (
                    TokenKind::Punct { char: '&', spacing: Spacing::Alone },
                    TokenKind::Punct { char: '&', .. }
                )
            )
        });
        assert!(has_alone_amp_pair, "re-lexed paste output must keep first `&` as Alone: {pasted}");
        let has_joint_and = relexed.tokens().windows(2).any(|w| {
            matches!(
                (w[0].kind, w[1].kind),
                (
                    TokenKind::Punct { char: '&', spacing: Spacing::Joint },
                    TokenKind::Punct { char: '&', .. }
                )
            )
        });
        assert!(has_joint_and, "re-lexed paste output must preserve Joint `&&`: {pasted}");
        let has_raw_type = relexed.tokens().iter().enumerate().any(|(i, tok)| {
            matches!(tok.kind, TokenKind::Ident { raw: Raw::Yes, .. }) && relexed.text_at(i) == "type"
        });
        assert!(has_raw_type, "re-lexed paste output must preserve raw ident `r#type`: {pasted}");

        // `render_tokens` must preserve `Spacing::Alone` boundaries across all gluable punct
        // pairs (including Blaze's `|>` and `?:`) and keep `# "s"` separate from Rust 2024
        // guarded string prefix `#"s"`.
        let stream = lex(
            "false & &probe(); x < < y; a : : b; p | > q; r ? : s; #[attr] # \"s\"",
            Edition::E2024,
            alloc,
        )
        .required("lexes test tokens");
        let rendered = render_tokens(&stream, 0, stream.tokens().len());
        assert!(rendered.contains("& &probe()"), "render_tokens must not fuse `& &`: {rendered}");
        assert!(rendered.contains("#[attr]"), "render_tokens must keep `#[attr]` intact: {rendered}");
        assert!(rendered.contains("# \"s\""), "render_tokens must not fuse `# \"s\"`: {rendered}");
        let roundtrip = lex(&rendered, Edition::E2024, alloc).required("rendered tokens re-lex cleanly");
        let has_alone_pair = |first: char, second: char| {
            roundtrip.tokens().windows(2).any(|w| {
                matches!(
                    (w[0].kind, w[1].kind),
                    (
                        TokenKind::Punct { char: a, spacing: Spacing::Alone },
                        TokenKind::Punct { char: b, .. }
                    ) if a == first && b == second
                )
            })
        };
        assert!(has_alone_pair('&', '&'), "roundtrip must preserve Alone `& &`: {rendered}");
        assert!(has_alone_pair('<', '<'), "roundtrip must preserve Alone `< <`: {rendered}");
        assert!(has_alone_pair(':', ':'), "roundtrip must preserve Alone `: :`: {rendered}");
        assert!(has_alone_pair('|', '>'), "roundtrip must preserve Alone `| >`: {rendered}");
        assert!(has_alone_pair('?', ':'), "roundtrip must preserve Alone `? :`: {rendered}");
    }
}
