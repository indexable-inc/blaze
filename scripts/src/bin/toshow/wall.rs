//! Why a site is left as it is: each class one variant, printed `path:line  class  why`. A wall
//! is never an approximation taken quietly; the site keeps its `core::fmt` form and is listed.

use std::fmt;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Wall {
    /// A format spec blaze-text has no exact writer for (the spec as written).
    NoEquivalent(String),
    /// `{:N}` with no alignment: right for a number, left for anything else, and the text does
    /// not pin which the argument is.
    TypeDependent,
    /// A width or precision on a value whose type the text does not pin: a type's own
    /// `Display` may ignore the width (`write!`) or honour it (`f.pad`), so no column writer is
    /// exact.
    WidthOnUnknown,
    /// `format_args!` with an argument that is not a plain path, field or literal: the closure
    /// `show_with` takes runs each time it is shown, so the expression would be evaluated a
    /// different number of times.
    SideEffectOrder,
    /// `format!` where no binding of the allocator's name is in scope.
    NeedsAlloc,
    /// A site inside another macro's arguments (ast-grep sees tokens there, not syntax), or a
    /// `$` of a `macro_rules!` body.
    InMacro,
    /// The `fmt::Result` of a site is used as a value (bound, mapped, returned from a closure).
    ResultUsed,
    /// A `Formatter` method or use this has no form for (`alternate()`, `width()`,
    /// `debug_list()`, the formatter handed to a helper): its name.
    FormatterApi(String),
    /// A `?` left in the body that is not a converted write's.
    TryLeft,
    /// The impl can fail (`Err(fmt::Error)`): `Show` cannot.
    Fails,
    /// The impl's header names `Display` or `Debug` outside its trait (`T: Display`): the
    /// bound's users decide.
    GenericBound,
    /// `{:?}` of a value whose type the text does not pin while some type in the workspace has
    /// a hand-written `Debug`, which `Writes::debug`'s reflection would not use (the count).
    DebugGate(usize),
    /// A `Debug` builder this has no form for (`debug_list`, `debug_map`, `debug_set`, a
    /// builder not ended in one expression).
    DebugBuilder(String),
    /// Whether the impl honours a width is not known from its text, and the workspace has
    /// placeholders with a width or precision on values of unpinned type (the count).
    WidthSemantics(usize),
    /// A `debug_struct`/`debug_tuple` impl while the workspace has `{:#?}` or `dbg!` sites
    /// (the count): the builders print those pretty, blaze-text has no pretty form.
    PrettyUsers(usize),
    /// `f.pad(..)` beside other writes: `pad` cut and padded only its argument, the bridge's
    /// `Shown` would do the whole text.
    PadAmongWrites,
    /// A `write!` whose destination's type the text does not pin as a blaze `Put`.
    SinkUnknown,
    /// A `write!` into a `FixedString`: its `fmt::Write` refuses with an error the code may
    /// read, its `Put` remembers the refusal instead.
    FallibleSink,
    /// The format string does not parse (where, what).
    BadFormat(String),
    /// The format string is not a string literal (a `concat!`, a constant).
    NotLiteral,
    /// The fix holds `$` before a capital or a `$`, which ast-grep would read as a
    /// metavariable.
    DollarInFix,
    /// A multi-line fix at an indented place with a blank line: ast-grep would indent the
    /// blank line, leaving trailing whitespace.
    IndentedBlankLine,
    /// The crate does not depend on blaze-text.
    NoDep,
    /// A rewrite ast-grep did not apply (the node's kind or range differed from the scan's).
    Unmatched,
    /// `x.fmt(f)` where the file's imports do not say which trait's `fmt` it is.
    FmtMethodUnknown,
    /// A debug form reaching a type with a hand-written `Debug` (its name).
    DebugReaches(String),
    /// The file has no top-level `use` to put the import before.
    NoUse,
    /// A site in no function (a `const`, a `static`).
    OutsideFn,
    /// A site inside an inline `mod name { .. }`, where the file's top-level import is not in
    /// scope.
    InlineMod,
    /// `{:?}` of an unpinned value where std's `String`, `Vec` or collections may be reached:
    /// reflection would read their fields, not their `Debug`.
    DebugStd,
    /// An impl holding more than its one `fmt` (a constant, a second function).
    OtherItem,
    /// A `#[derive(Debug)]` kept: why the text cannot prove nothing needs it.
    DeriveKept(&'static str),
}

impl Wall {
    pub fn class(&self) -> &'static str {
        match self {
            Wall::NoEquivalent(_) => "no-equivalent",
            Wall::TypeDependent => "type-dependent",
            Wall::WidthOnUnknown => "width-on-unknown",
            Wall::SideEffectOrder => "side-effect-order",
            Wall::NeedsAlloc => "needs-alloc",
            Wall::InMacro => "in-macro",
            Wall::ResultUsed => "result-used",
            Wall::FormatterApi(_) => "formatter-api",
            Wall::TryLeft => "try-left",
            Wall::Fails => "fails",
            Wall::GenericBound => "generic-bound",
            Wall::DebugGate(_) => "debug-gate",
            Wall::DebugBuilder(_) => "debug-builder",
            Wall::WidthSemantics(_) => "width-semantics",
            Wall::PrettyUsers(_) => "pretty-users",
            Wall::PadAmongWrites => "pad-among-writes",
            Wall::SinkUnknown => "sink-unknown",
            Wall::FallibleSink => "fallible-sink",
            Wall::BadFormat(_) => "bad-format",
            Wall::NotLiteral => "not-literal",
            Wall::DollarInFix => "dollar-in-fix",
            Wall::IndentedBlankLine => "indented-blank-line",
            Wall::NoDep => "no-dep",
            Wall::Unmatched => "unmatched",
            Wall::FmtMethodUnknown => "fmt-method-unknown",
            Wall::DebugReaches(_) => "debug-reaches",
            Wall::NoUse => "no-use",
            Wall::OutsideFn => "outside-fn",
            Wall::InlineMod => "inline-mod",
            Wall::DebugStd => "debug-std",
            Wall::OtherItem => "other-item",
            Wall::DeriveKept(_) => "derive-kept",
        }
    }
}

/// The why, after the class.
impl fmt::Display for Wall {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Wall::NoEquivalent(spec) => write!(f, "`{spec}` has no exact blaze-text writer"),
            Wall::TypeDependent => f.write_str("a width with no alignment: its side depends on the argument's type, which the text does not pin"),
            Wall::WidthOnUnknown => f.write_str("a width or precision on a value of unpinned type (its `Display` may ignore it)"),
            Wall::SideEffectOrder => f.write_str("`format_args!` with an expression argument: the closure would evaluate it at each show"),
            Wall::NeedsAlloc => f.write_str("no binding of the allocator's name in scope: thread it (tobstd add-arg/settle)"),
            Wall::InMacro => f.write_str("inside another macro's tokens or a `macro_rules!` body"),
            Wall::ResultUsed => f.write_str("the `fmt::Result` is used as a value"),
            Wall::FormatterApi(name) => write!(f, "`{name}` of the formatter has no `Put` form"),
            Wall::TryLeft => f.write_str("a `?` that is not a converted write's"),
            Wall::Fails => f.write_str("the impl returns an error of its own; `Show` cannot fail"),
            Wall::GenericBound => f.write_str("the header bounds a parameter by `Display`/`Debug`"),
            Wall::DebugGate(n) => write!(f, "`{{:?}}` of an unpinned type while {n} hand-written `Debug` impls remain in the workspace (run `debug` everywhere first)"),
            Wall::DebugBuilder(what) => write!(f, "`{what}` has no form here"),
            Wall::WidthSemantics(n) => write!(f, "whether the impl honours a width is unknown, and {n} placeholders in the workspace put one on an unpinned value"),
            Wall::PrettyUsers(n) => write!(f, "a builder impl prints `{{:#?}}` pretty; {n} `{{:#?}}`/`dbg!` sites in the workspace would get the compact form"),
            Wall::PadAmongWrites => f.write_str("`f.pad(..)` beside other writes: `pad` cut and padded its argument only, `Shown` would do the whole text"),
            Wall::SinkUnknown => f.write_str("the destination's type is not pinned as a blaze `Put` by the text"),
            Wall::FallibleSink => f.write_str("a `FixedString` reports a refusal through `fmt::Write`'s error; as a `Put` it keeps it"),
            Wall::BadFormat(why) => write!(f, "the format string does not parse: {why}"),
            Wall::NotLiteral => f.write_str("the format string is not a string literal"),
            Wall::DollarInFix => f.write_str("a `$` ast-grep would read as a metavariable"),
            Wall::IndentedBlankLine => f.write_str("an indented multi-line rewrite with a blank line"),
            Wall::NoDep => f.write_str("the crate does not depend on blaze-text (add `blaze-text.workspace = true`)"),
            Wall::Unmatched => f.write_str("ast-grep did not apply the rewrite"),
            Wall::FmtMethodUnknown => f.write_str("`.fmt(f)` of a trait the file's imports do not name"),
            Wall::DebugReaches(ty) => write!(f, "a field's type `{ty}` has a hand-written `Debug` reflection would not use"),
            Wall::NoUse => f.write_str("no top-level `use` to put the import before"),
            Wall::OutsideFn => f.write_str("in no function (a `const` or `static`)"),
            Wall::InlineMod => f.write_str("inside an inline `mod { .. }`: the file's import is not in scope there"),
            Wall::DebugStd => f.write_str("`{:?}` of an unpinned value where std's `String`/`Vec`/collections may be reached: reflection reads their fields"),
            Wall::OtherItem => f.write_str("the impl holds another item beside `fmt`"),
            Wall::DeriveKept(why) => write!(f, "`#[derive(Debug)]` kept: {why}"),
        }
    }
}
