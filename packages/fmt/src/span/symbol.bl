//! Symbols and identifiers, following `compiler/rustc_span/src/symbol.rs` at rust-lang/rust
//! 12433c307 (MIT or Apache-2.0): its keywords, and which of them are reserved in which edition.
//!
//! A symbol is its interned text; two symbols are equal when their text is.

use core::fmt;

use super::edition::{Edition, session_edition};
use super::{DUMMY_SP, Span};

#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Symbol(&'static str);

impl Symbol {
    pub fn intern(s: &str) -> Symbol {
        Symbol(intern::Symbol::intern(s).as_str())
    }

    pub const fn new_static(s: &'static str) -> Symbol {
        Symbol(s)
    }

    pub fn as_str(&self) -> &str {
        self.0
    }

    fn is_special(self) -> bool {
        matches!(self.0, "$crate" | "{{root}}" | "_")
    }

    fn is_used_keyword_always(self) -> bool {
        matches!(
            self.0,
            "as" | "break"
                | "const"
                | "continue"
                | "crate"
                | "else"
                | "enum"
                | "extern"
                | "false"
                | "fn"
                | "for"
                | "if"
                | "impl"
                | "in"
                | "let"
                | "loop"
                | "match"
                | "mod"
                | "move"
                | "mut"
                | "pub"
                | "ref"
                | "return"
                | "self"
                | "Self"
                | "static"
                | "struct"
                | "super"
                | "trait"
                | "true"
                | "type"
                | "unsafe"
                | "use"
                | "where"
                | "while"
        )
    }

    fn is_unused_keyword_always(self) -> bool {
        matches!(
            self.0,
            "abstract"
                | "become"
                | "box"
                | "do"
                | "final"
                | "macro"
                | "override"
                | "priv"
                | "typeof"
                | "unsized"
                | "virtual"
                | "yield"
        )
    }

    fn is_used_keyword_conditional(self, edition: Edition) -> bool {
        matches!(self.0, "async" | "await" | "dyn") && edition >= Edition::Edition2018
    }

    fn is_unused_keyword_conditional(self, edition: Edition) -> bool {
        self.0 == "gen" && edition.at_least_rust_2024()
            || self.0 == "try" && edition.at_least_rust_2018()
    }

    pub fn is_reserved(self, edition: impl Copy + FnOnce() -> Edition) -> bool {
        self.is_special()
            || self.is_used_keyword_always()
            || self.is_unused_keyword_always()
            || self.is_used_keyword_conditional(edition())
            || self.is_unused_keyword_conditional(edition())
    }

    pub fn is_path_segment_keyword(self) -> bool {
        matches!(
            self.0,
            "super" | "self" | "Self" | "crate" | "{{root}}" | "$crate"
        )
    }

    pub fn is_bool_lit(self) -> bool {
        self == kw::True || self == kw::False
    }

    pub fn can_be_raw(self) -> bool {
        !self.0.is_empty() && self != kw::Underscore && !self.is_path_segment_keyword()
    }
}

impl fmt::Debug for Symbol {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.0, f)
    }
}

impl fmt::Display for Symbol {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self.0, f)
    }
}

/// An identifier with where it was written. As rustc's, two are equal when their names are
/// (and their hygiene contexts, which are all the root here): the span's position is not part of
/// it, so `use a::b as b` is a rename to the same name.
#[derive(Clone, Copy)]
pub struct Ident {
    pub name: Symbol,
    pub span: Span,
}

impl PartialEq for Ident {
    fn eq(&self, rhs: &Ident) -> bool {
        self.name == rhs.name
    }
}

impl Eq for Ident {}

impl core::hash::Hash for Ident {
    fn hash<H: core::hash::Hasher>(&self, state: &mut H) {
        self.name.hash(state);
    }
}

impl Ident {
    pub fn new(name: Symbol, span: Span) -> Ident {
        Ident { name, span }
    }

    pub fn with_dummy_span(name: Symbol) -> Ident {
        Ident::new(name, DUMMY_SP)
    }

    pub fn from_str(s: &str) -> Ident {
        Ident::with_dummy_span(Symbol::intern(s))
    }

    pub fn as_str(&self) -> &str {
        self.name.as_str()
    }

    pub fn is_special(self) -> bool {
        self.name.is_special()
    }

    pub fn is_used_keyword(self) -> bool {
        self.name.is_used_keyword_always()
            || self.name.is_used_keyword_conditional(session_edition())
    }

    pub fn is_unused_keyword(self) -> bool {
        self.name.is_unused_keyword_always()
            || self.name.is_unused_keyword_conditional(session_edition())
    }

    pub fn is_reserved(self) -> bool {
        self.name.is_reserved(session_edition)
    }

    pub fn is_path_segment_keyword(self) -> bool {
        self.name.is_path_segment_keyword()
    }

    pub fn is_raw_guess(self) -> bool {
        self.name.can_be_raw() && self.is_reserved()
    }

    pub fn without_first_quote(self) -> Ident {
        Ident::new(
            Symbol::intern(self.as_str().trim_start_matches('\'')),
            self.span,
        )
    }
}

impl fmt::Debug for Ident {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)?;
        fmt::Debug::fmt(&self.span, f)
    }
}

impl fmt::Display for Ident {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_raw_guess() {
            f.write_str("r#")?;
        }
        fmt::Display::fmt(&self.name, f)
    }
}

/// The keywords and special identifiers, as `rustc_span::symbol::kw` names them.
#[expect(non_upper_case_globals, reason = "keyword constants follow rustc_span::symbol::kw")]
pub mod kw {
    use super::Symbol;

    pub const DollarCrate: Symbol = Symbol::new_static("$crate");
    pub const PathRoot: Symbol = Symbol::new_static("{{root}}");
    pub const Underscore: Symbol = Symbol::new_static("_");
    pub const As: Symbol = Symbol::new_static("as");
    pub const Break: Symbol = Symbol::new_static("break");
    pub const Const: Symbol = Symbol::new_static("const");
    pub const Continue: Symbol = Symbol::new_static("continue");
    pub const Crate: Symbol = Symbol::new_static("crate");
    pub const Else: Symbol = Symbol::new_static("else");
    pub const Enum: Symbol = Symbol::new_static("enum");
    pub const Extern: Symbol = Symbol::new_static("extern");
    pub const False: Symbol = Symbol::new_static("false");
    pub const Fn: Symbol = Symbol::new_static("fn");
    pub const For: Symbol = Symbol::new_static("for");
    pub const If: Symbol = Symbol::new_static("if");
    pub const Impl: Symbol = Symbol::new_static("impl");
    pub const In: Symbol = Symbol::new_static("in");
    pub const Let: Symbol = Symbol::new_static("let");
    pub const Loop: Symbol = Symbol::new_static("loop");
    pub const Match: Symbol = Symbol::new_static("match");
    pub const Mod: Symbol = Symbol::new_static("mod");
    pub const Move: Symbol = Symbol::new_static("move");
    pub const Mut: Symbol = Symbol::new_static("mut");
    pub const Pub: Symbol = Symbol::new_static("pub");
    pub const Ref: Symbol = Symbol::new_static("ref");
    pub const Return: Symbol = Symbol::new_static("return");
    pub const SelfLower: Symbol = Symbol::new_static("self");
    pub const SelfUpper: Symbol = Symbol::new_static("Self");
    pub const Static: Symbol = Symbol::new_static("static");
    pub const Struct: Symbol = Symbol::new_static("struct");
    pub const Super: Symbol = Symbol::new_static("super");
    pub const Trait: Symbol = Symbol::new_static("trait");
    pub const True: Symbol = Symbol::new_static("true");
    pub const Type: Symbol = Symbol::new_static("type");
    pub const Unsafe: Symbol = Symbol::new_static("unsafe");
    pub const Use: Symbol = Symbol::new_static("use");
    pub const Where: Symbol = Symbol::new_static("where");
    pub const While: Symbol = Symbol::new_static("while");
    pub const Abstract: Symbol = Symbol::new_static("abstract");
    pub const Become: Symbol = Symbol::new_static("become");
    pub const Box: Symbol = Symbol::new_static("box");
    pub const Do: Symbol = Symbol::new_static("do");
    pub const Final: Symbol = Symbol::new_static("final");
    pub const Macro: Symbol = Symbol::new_static("macro");
    pub const Override: Symbol = Symbol::new_static("override");
    pub const Priv: Symbol = Symbol::new_static("priv");
    pub const Typeof: Symbol = Symbol::new_static("typeof");
    pub const Unsized: Symbol = Symbol::new_static("unsized");
    pub const Virtual: Symbol = Symbol::new_static("virtual");
    pub const Yield: Symbol = Symbol::new_static("yield");
    pub const Async: Symbol = Symbol::new_static("async");
    pub const Await: Symbol = Symbol::new_static("await");
    pub const Dyn: Symbol = Symbol::new_static("dyn");
    pub const Gen: Symbol = Symbol::new_static("gen");
    pub const Try: Symbol = Symbol::new_static("try");
    pub const StaticLifetime: Symbol = Symbol::new_static("'static");
    pub const UnderscoreLifetime: Symbol = Symbol::new_static("'_");
    pub const Auto: Symbol = Symbol::new_static("auto");
    pub const Builtin: Symbol = Symbol::new_static("builtin");
    pub const Catch: Symbol = Symbol::new_static("catch");
    pub const Default: Symbol = Symbol::new_static("default");
    pub const MacroRules: Symbol = Symbol::new_static("macro_rules");
    pub const Pin: Symbol = Symbol::new_static("pin");
    pub const Raw: Symbol = Symbol::new_static("raw");
    pub const Reuse: Symbol = Symbol::new_static("reuse");
    pub const Safe: Symbol = Symbol::new_static("safe");
    pub const Union: Symbol = Symbol::new_static("union");
    pub const Yeet: Symbol = Symbol::new_static("yeet");
}

/// The pre-interned symbols rustfmt names.
#[expect(non_upper_case_globals, reason = "symbol names are also their interned spellings")]
pub mod sym {
    use super::Symbol;

    pub const C: Symbol = Symbol::new_static("C");
    pub const allow: Symbol = Symbol::new_static("allow");
    pub const attribute: Symbol = Symbol::new_static("attribute");
    pub const automatically_derived: Symbol = Symbol::new_static("automatically_derived");
    pub const block: Symbol = Symbol::new_static("block");
    pub const bool: Symbol = Symbol::new_static("bool");
    pub const char: Symbol = Symbol::new_static("char");
    pub const deny: Symbol = Symbol::new_static("deny");
    pub const deprecated: Symbol = Symbol::new_static("deprecated");
    pub const drop: Symbol = Symbol::new_static("drop");
    pub const expect: Symbol = Symbol::new_static("expect");
    pub const forbid: Symbol = Symbol::new_static("forbid");
    pub const hidden: Symbol = Symbol::new_static("hidden");
    pub const keyword: Symbol = Symbol::new_static("keyword");
    pub const note: Symbol = Symbol::new_static("note");
    pub const proc_macro: Symbol = Symbol::new_static("proc_macro");
    pub const proc_macro_attribute: Symbol = Symbol::new_static("proc_macro_attribute");
    pub const proc_macro_derive: Symbol = Symbol::new_static("proc_macro_derive");
    pub const rustc_doc_primitive: Symbol = Symbol::new_static("rustc_doc_primitive");
    pub const str: Symbol = Symbol::new_static("str");
    pub const warn: Symbol = Symbol::new_static("warn");
    pub const cfg: Symbol = Symbol::new_static("cfg");
    pub const cfg_attr: Symbol = Symbol::new_static("cfg_attr");
    pub const derive: Symbol = Symbol::new_static("derive");
    pub const doc: Symbol = Symbol::new_static("doc");
    pub const expr: Symbol = Symbol::new_static("expr");
    pub const expr_2021: Symbol = Symbol::new_static("expr_2021");
    pub const f128: Symbol = Symbol::new_static("f128");
    pub const f16: Symbol = Symbol::new_static("f16");
    pub const f32: Symbol = Symbol::new_static("f32");
    pub const f64: Symbol = Symbol::new_static("f64");
    pub const guard: Symbol = Symbol::new_static("guard");
    pub const i128: Symbol = Symbol::new_static("i128");
    pub const i16: Symbol = Symbol::new_static("i16");
    pub const i32: Symbol = Symbol::new_static("i32");
    pub const i64: Symbol = Symbol::new_static("i64");
    pub const i8: Symbol = Symbol::new_static("i8");
    pub const ident: Symbol = Symbol::new_static("ident");
    pub const isize: Symbol = Symbol::new_static("isize");
    pub const item: Symbol = Symbol::new_static("item");
    pub const lifetime: Symbol = Symbol::new_static("lifetime");
    pub const literal: Symbol = Symbol::new_static("literal");
    pub const macro_use: Symbol = Symbol::new_static("macro_use");
    pub const meta: Symbol = Symbol::new_static("meta");
    pub const pat: Symbol = Symbol::new_static("pat");
    pub const pat_param: Symbol = Symbol::new_static("pat_param");
    pub const path: Symbol = Symbol::new_static("path");
    pub const rustfmt: Symbol = Symbol::new_static("rustfmt");
    pub const skip: Symbol = Symbol::new_static("skip");
    pub const stmt: Symbol = Symbol::new_static("stmt");
    pub const tt: Symbol = Symbol::new_static("tt");
    pub const ty: Symbol = Symbol::new_static("ty");
    pub const u128: Symbol = Symbol::new_static("u128");
    pub const u16: Symbol = Symbol::new_static("u16");
    pub const u32: Symbol = Symbol::new_static("u32");
    pub const u64: Symbol = Symbol::new_static("u64");
    pub const u8: Symbol = Symbol::new_static("u8");
    pub const underscore_imports: Symbol = Symbol::new_static("underscore_imports");
    pub const usize: Symbol = Symbol::new_static("usize");
    pub const vis: Symbol = Symbol::new_static("vis");

    pub const empty: Symbol = Symbol::new_static("");
}
