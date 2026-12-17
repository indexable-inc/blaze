//! A macro's definition as the item layer keeps it (docs/plan/design/bottom.md, the
//! `MacroDef` row): its words ([`MacroKind`], the builtin names, [`ProcKind`], [`Transparency`],
//! [`DefSite`]), each defined once for name resolution and for blaze-expand (rule 30), and the
//! [`MacroDef`] record, written once and read in place ([`MacroDefView`]).
//!
//! The record holds everything blaze-expand's `MacroDefinition` holds. Its token streams (a
//! declarative macro's rules, a `macro m(..)`'s parameters) are records of their own, named here
//! by their digest ([`MacroDefHead::body`], [`MacroDefHead::params`]): a resolver that reads a
//! macro's kind, name and flags never reads its tokens, and two definitions with one body share
//! its record.

// `fmt` is named by the `words!` macro of kind.rs, expanded in this module.
use core::fmt;

use blaze_format::{FormatError, Writer, WriterOpts};
use blaze_id::{ContentId, CrateItemKey, ItemKey, Portable};
use blaze_own::Alloc;

use crate::scratch::ScratchVec;

use crate::column::{
    Column, NONE, RecordBytes, Strings, Text, at_of_record, check_text, field_at,
    finish_with, key_of_word, key_word, text_of,
};
use crate::error::BuildError;
use crate::kind::{CallShape, Edition, Place, PlaceTag, check_byte_enum};

/// The builtin function-like macros, by name.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
#[repr(u8)]
pub enum BuiltinFn {
    FormatArgs = 0,
    FormatArgsNl = 1,
    ConstFormatArgs = 2,
    Concat = 3,
    Stringify = 4,
    /// `core::panic!` and `std::panic!`: `$crate` tells them apart.
    Panic = 5,
    Unreachable = 6,
    Cfg = 7,
    Env = 8,
    OptionEnv = 9,
    IncludeStr = 10,
    IncludeBytes = 11,
    Line = 12,
    Column = 13,
    File = 14,
    ModulePath = 15,
    CompileError = 16,
    Include = 17,
    Assert = 18,
    ConcatBytes = 19,
    Asm = 20,
    GlobalAsm = 21,
    NakedAsm = 22,
    CfgSelect = 23,
    TraceMacros = 24,
    LogSyntax = 25,
    /// core's `pattern_type!(T is PAT)` (library/core/src/pat.rs): written
    /// `builtin # pattern_type(T is PAT)`, the form the parser reads a pattern type in.
    PatternType = 26,
}

impl BuiltinFn {
    /// Every value, in byte order: an array, so `for x in T::ALL` yields values.
    pub const ALL: [Self; 27] = [
        Self::FormatArgs,
        Self::FormatArgsNl,
        Self::ConstFormatArgs,
        Self::Concat,
        Self::Stringify,
        Self::Panic,
        Self::Unreachable,
        Self::Cfg,
        Self::Env,
        Self::OptionEnv,
        Self::IncludeStr,
        Self::IncludeBytes,
        Self::Line,
        Self::Column,
        Self::File,
        Self::ModulePath,
        Self::CompileError,
        Self::Include,
        Self::Assert,
        Self::ConcatBytes,
        Self::Asm,
        Self::GlobalAsm,
        Self::NakedAsm,
        Self::CfgSelect,
        Self::TraceMacros,
        Self::LogSyntax,
        Self::PatternType,
    ];

    /// The value whose byte is `byte`, if any.
    pub const fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            0 => Some(Self::FormatArgs),
            1 => Some(Self::FormatArgsNl),
            2 => Some(Self::ConstFormatArgs),
            3 => Some(Self::Concat),
            4 => Some(Self::Stringify),
            5 => Some(Self::Panic),
            6 => Some(Self::Unreachable),
            7 => Some(Self::Cfg),
            8 => Some(Self::Env),
            9 => Some(Self::OptionEnv),
            10 => Some(Self::IncludeStr),
            11 => Some(Self::IncludeBytes),
            12 => Some(Self::Line),
            13 => Some(Self::Column),
            14 => Some(Self::File),
            15 => Some(Self::ModulePath),
            16 => Some(Self::CompileError),
            17 => Some(Self::Include),
            18 => Some(Self::Assert),
            19 => Some(Self::ConcatBytes),
            20 => Some(Self::Asm),
            21 => Some(Self::GlobalAsm),
            22 => Some(Self::NakedAsm),
            23 => Some(Self::CfgSelect),
            24 => Some(Self::TraceMacros),
            25 => Some(Self::LogSyntax),
            26 => Some(Self::PatternType),
            _ => None,
        }
    }

    /// Its byte, as a record holds it.
    pub const fn byte(self) -> u8 {
        match self {
            Self::FormatArgs => 0,
            Self::FormatArgsNl => 1,
            Self::ConstFormatArgs => 2,
            Self::Concat => 3,
            Self::Stringify => 4,
            Self::Panic => 5,
            Self::Unreachable => 6,
            Self::Cfg => 7,
            Self::Env => 8,
            Self::OptionEnv => 9,
            Self::IncludeStr => 10,
            Self::IncludeBytes => 11,
            Self::Line => 12,
            Self::Column => 13,
            Self::File => 14,
            Self::ModulePath => 15,
            Self::CompileError => 16,
            Self::Include => 17,
            Self::Assert => 18,
            Self::ConcatBytes => 19,
            Self::Asm => 20,
            Self::GlobalAsm => 21,
            Self::NakedAsm => 22,
            Self::CfgSelect => 23,
            Self::TraceMacros => 24,
            Self::LogSyntax => 25,
            Self::PatternType => 26,
        }
    }

    /// Its name, as an error or a report prints it.
    pub const fn name(self) -> &'static str {
        match self {
            Self::FormatArgs => "format_args",
            Self::FormatArgsNl => "format_args_nl",
            Self::ConstFormatArgs => "const_format_args",
            Self::Concat => "concat",
            Self::Stringify => "stringify",
            Self::Panic => "panic",
            Self::Unreachable => "unreachable",
            Self::Cfg => "cfg",
            Self::Env => "env",
            Self::OptionEnv => "option_env",
            Self::IncludeStr => "include_str",
            Self::IncludeBytes => "include_bytes",
            Self::Line => "line",
            Self::Column => "column",
            Self::File => "file",
            Self::ModulePath => "module_path",
            Self::CompileError => "compile_error",
            Self::Include => "include",
            Self::Assert => "assert",
            Self::ConcatBytes => "concat_bytes",
            Self::Asm => "asm",
            Self::GlobalAsm => "global_asm",
            Self::NakedAsm => "naked_asm",
            Self::CfgSelect => "cfg_select",
            Self::TraceMacros => "trace_macros",
            Self::LogSyntax => "log_syntax",
            Self::PatternType => "pattern_type",
        }
    }
}

impl fmt::Display for BuiltinFn {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

// SAFETY: a value is its one byte, the same on every host and in every snapshot; it
// names nothing interned.
unsafe impl Portable for BuiltinFn {}

// SAFETY: `#[repr(u8)]` and fieldless: one byte, no padding, no reference. `check`
// accepts exactly the bytes of the declared variants, so every byte it accepts is a
// valid value; `PLAIN` and `SHALLOW_PLAIN` stay false, so no byte is read unchecked.
unsafe impl blaze_format::Record for BuiltinFn {
    const SCHEMA: blaze_format::SchemaHash = blaze_format::schema_of(&[
        blaze_format::Part::Str("BuiltinFn"),
        blaze_format::Part::U64(1),
        blaze_format::Part::Str("FormatArgs"),
        blaze_format::Part::U64(0),
        blaze_format::Part::Str("FormatArgsNl"),
        blaze_format::Part::U64(1),
        blaze_format::Part::Str("ConstFormatArgs"),
        blaze_format::Part::U64(2),
        blaze_format::Part::Str("Concat"),
        blaze_format::Part::U64(3),
        blaze_format::Part::Str("Stringify"),
        blaze_format::Part::U64(4),
        blaze_format::Part::Str("Panic"),
        blaze_format::Part::U64(5),
        blaze_format::Part::Str("Unreachable"),
        blaze_format::Part::U64(6),
        blaze_format::Part::Str("Cfg"),
        blaze_format::Part::U64(7),
        blaze_format::Part::Str("Env"),
        blaze_format::Part::U64(8),
        blaze_format::Part::Str("OptionEnv"),
        blaze_format::Part::U64(9),
        blaze_format::Part::Str("IncludeStr"),
        blaze_format::Part::U64(10),
        blaze_format::Part::Str("IncludeBytes"),
        blaze_format::Part::U64(11),
        blaze_format::Part::Str("Line"),
        blaze_format::Part::U64(12),
        blaze_format::Part::Str("Column"),
        blaze_format::Part::U64(13),
        blaze_format::Part::Str("File"),
        blaze_format::Part::U64(14),
        blaze_format::Part::Str("ModulePath"),
        blaze_format::Part::U64(15),
        blaze_format::Part::Str("CompileError"),
        blaze_format::Part::U64(16),
        blaze_format::Part::Str("Include"),
        blaze_format::Part::U64(17),
        blaze_format::Part::Str("Assert"),
        blaze_format::Part::U64(18),
        blaze_format::Part::Str("ConcatBytes"),
        blaze_format::Part::U64(19),
        blaze_format::Part::Str("Asm"),
        blaze_format::Part::U64(20),
        blaze_format::Part::Str("GlobalAsm"),
        blaze_format::Part::U64(21),
        blaze_format::Part::Str("NakedAsm"),
        blaze_format::Part::U64(22),
        blaze_format::Part::Str("CfgSelect"),
        blaze_format::Part::U64(23),
        blaze_format::Part::Str("TraceMacros"),
        blaze_format::Part::U64(24),
        blaze_format::Part::Str("LogSyntax"),
        blaze_format::Part::U64(25),
        blaze_format::Part::Str("PatternType"),
        blaze_format::Part::U64(26),
    ]);

    fn check(bytes: &[u8], buffer: &[u8]) -> Result<(), FormatError> {
        check_byte_enum(bytes, buffer, Self::from_byte, "a byte that is no builtin function-like macro")
    }
}

impl BuiltinFn {
    /// The builtin a library definition names: the argument of its `#[rustc_builtin_macro(..)]`,
    /// or the macro's own name when the attribute has none. The library's `core::panic!` is
    /// `rustc_builtin_macro(core_panic)` and `std::panic!` is `rustc_builtin_macro(std_panic)`:
    /// both are [`BuiltinFn::Panic`], whose expansion names `$crate::panic::panic_2015` or
    /// `panic_2021`, and `$crate` is the defining crate, so one form serves both.
    pub fn of_library(name: &str) -> Option<BuiltinFn> {
        match name {
            "core_panic" | "std_panic" => Some(BuiltinFn::Panic),
            _ => BuiltinFn::ALL.into_iter().find(|it| it.name() == name),
        }
    }
}

/// The builtin attribute macros, by name.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
#[repr(u8)]
pub enum BuiltinAttr {
    Test = 0,
    Bench = 1,
    TestCase = 2,
    GlobalAllocator = 3,
    CfgEval = 4,
    Derive = 5,
    DeriveConst = 6,
    AllocErrorHandler = 7,
}

impl BuiltinAttr {
    /// Every value, in byte order: an array, so `for x in T::ALL` yields values.
    pub const ALL: [Self; 8] = [
        Self::Test,
        Self::Bench,
        Self::TestCase,
        Self::GlobalAllocator,
        Self::CfgEval,
        Self::Derive,
        Self::DeriveConst,
        Self::AllocErrorHandler,
    ];

    /// The value whose byte is `byte`, if any.
    pub const fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            0 => Some(Self::Test),
            1 => Some(Self::Bench),
            2 => Some(Self::TestCase),
            3 => Some(Self::GlobalAllocator),
            4 => Some(Self::CfgEval),
            5 => Some(Self::Derive),
            6 => Some(Self::DeriveConst),
            7 => Some(Self::AllocErrorHandler),
            _ => None,
        }
    }

    /// Its byte, as a record holds it.
    pub const fn byte(self) -> u8 {
        match self {
            Self::Test => 0,
            Self::Bench => 1,
            Self::TestCase => 2,
            Self::GlobalAllocator => 3,
            Self::CfgEval => 4,
            Self::Derive => 5,
            Self::DeriveConst => 6,
            Self::AllocErrorHandler => 7,
        }
    }

    /// Its name, as an error or a report prints it.
    pub const fn name(self) -> &'static str {
        match self {
            Self::Test => "test",
            Self::Bench => "bench",
            Self::TestCase => "test_case",
            Self::GlobalAllocator => "global_allocator",
            Self::CfgEval => "cfg_eval",
            Self::Derive => "derive",
            Self::DeriveConst => "derive_const",
            Self::AllocErrorHandler => "alloc_error_handler",
        }
    }
}

impl fmt::Display for BuiltinAttr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

// SAFETY: a value is its one byte, the same on every host and in every snapshot; it
// names nothing interned.
unsafe impl Portable for BuiltinAttr {}

// SAFETY: `#[repr(u8)]` and fieldless: one byte, no padding, no reference. `check`
// accepts exactly the bytes of the declared variants, so every byte it accepts is a
// valid value; `PLAIN` and `SHALLOW_PLAIN` stay false, so no byte is read unchecked.
unsafe impl blaze_format::Record for BuiltinAttr {
    const SCHEMA: blaze_format::SchemaHash = blaze_format::schema_of(&[
        blaze_format::Part::Str("BuiltinAttr"),
        blaze_format::Part::U64(1),
        blaze_format::Part::Str("Test"),
        blaze_format::Part::U64(0),
        blaze_format::Part::Str("Bench"),
        blaze_format::Part::U64(1),
        blaze_format::Part::Str("TestCase"),
        blaze_format::Part::U64(2),
        blaze_format::Part::Str("GlobalAllocator"),
        blaze_format::Part::U64(3),
        blaze_format::Part::Str("CfgEval"),
        blaze_format::Part::U64(4),
        blaze_format::Part::Str("Derive"),
        blaze_format::Part::U64(5),
        blaze_format::Part::Str("DeriveConst"),
        blaze_format::Part::U64(6),
        blaze_format::Part::Str("AllocErrorHandler"),
        blaze_format::Part::U64(7),
    ]);

    fn check(bytes: &[u8], buffer: &[u8]) -> Result<(), FormatError> {
        check_byte_enum(bytes, buffer, Self::from_byte, "a byte that is no builtin attribute macro")
    }
}

/// The builtin derives, by name.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
#[repr(u8)]
pub enum BuiltinDerive {
    Copy = 0,
    Clone = 1,
    Default = 2,
    Debug = 3,
    Hash = 4,
    Ord = 5,
    PartialOrd = 6,
    Eq = 7,
    PartialEq = 8,
    /// `#[derive(ConstParamTy)]`: an impl of `core::marker::ConstParamTy_`.
    ConstParamTy = 9,
}

impl BuiltinDerive {
    /// Every value, in byte order: an array, so `for x in T::ALL` yields values.
    pub const ALL: [Self; 10] = [
        Self::Copy,
        Self::Clone,
        Self::Default,
        Self::Debug,
        Self::Hash,
        Self::Ord,
        Self::PartialOrd,
        Self::Eq,
        Self::PartialEq,
        Self::ConstParamTy,
    ];

    /// The value whose byte is `byte`, if any.
    pub const fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            0 => Some(Self::Copy),
            1 => Some(Self::Clone),
            2 => Some(Self::Default),
            3 => Some(Self::Debug),
            4 => Some(Self::Hash),
            5 => Some(Self::Ord),
            6 => Some(Self::PartialOrd),
            7 => Some(Self::Eq),
            8 => Some(Self::PartialEq),
            9 => Some(Self::ConstParamTy),
            _ => None,
        }
    }

    /// Its byte, as a record holds it.
    pub const fn byte(self) -> u8 {
        match self {
            Self::Copy => 0,
            Self::Clone => 1,
            Self::Default => 2,
            Self::Debug => 3,
            Self::Hash => 4,
            Self::Ord => 5,
            Self::PartialOrd => 6,
            Self::Eq => 7,
            Self::PartialEq => 8,
            Self::ConstParamTy => 9,
        }
    }

    /// Its name, as an error or a report prints it.
    pub const fn name(self) -> &'static str {
        match self {
            Self::Copy => "Copy",
            Self::Clone => "Clone",
            Self::Default => "Default",
            Self::Debug => "Debug",
            Self::Hash => "Hash",
            Self::Ord => "Ord",
            Self::PartialOrd => "PartialOrd",
            Self::Eq => "Eq",
            Self::PartialEq => "PartialEq",
            Self::ConstParamTy => "ConstParamTy",
        }
    }
}

impl fmt::Display for BuiltinDerive {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

// SAFETY: a value is its one byte, the same on every host and in every snapshot; it
// names nothing interned.
unsafe impl Portable for BuiltinDerive {}

// SAFETY: `#[repr(u8)]` and fieldless: one byte, no padding, no reference. `check`
// accepts exactly the bytes of the declared variants, so every byte it accepts is a
// valid value; `PLAIN` and `SHALLOW_PLAIN` stay false, so no byte is read unchecked.
unsafe impl blaze_format::Record for BuiltinDerive {
    const SCHEMA: blaze_format::SchemaHash = blaze_format::schema_of(&[
        blaze_format::Part::Str("BuiltinDerive"),
        blaze_format::Part::U64(1),
        blaze_format::Part::Str("Copy"),
        blaze_format::Part::U64(0),
        blaze_format::Part::Str("Clone"),
        blaze_format::Part::U64(1),
        blaze_format::Part::Str("Default"),
        blaze_format::Part::U64(2),
        blaze_format::Part::Str("Debug"),
        blaze_format::Part::U64(3),
        blaze_format::Part::Str("Hash"),
        blaze_format::Part::U64(4),
        blaze_format::Part::Str("Ord"),
        blaze_format::Part::U64(5),
        blaze_format::Part::Str("PartialOrd"),
        blaze_format::Part::U64(6),
        blaze_format::Part::Str("Eq"),
        blaze_format::Part::U64(7),
        blaze_format::Part::Str("PartialEq"),
        blaze_format::Part::U64(8),
        blaze_format::Part::Str("ConstParamTy"),
        blaze_format::Part::U64(9),
    ]);

    fn check(bytes: &[u8], buffer: &[u8]) -> Result<(), FormatError> {
        check_byte_enum(bytes, buffer, Self::from_byte, "a byte that is no builtin derive")
    }
}

/// How a proc macro is called: `#[proc_macro]`, `#[proc_macro_attribute]` or
/// `#[proc_macro_derive]`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
#[repr(u8)]
pub enum ProcKind {
    FnLike = 0,
    Attr = 1,
    Derive = 2,
}

impl ProcKind {
    /// Every value, in byte order: an array, so `for x in T::ALL` yields values.
    pub const ALL: [Self; 3] = [Self::FnLike, Self::Attr, Self::Derive];

    /// The value whose byte is `byte`, if any.
    pub const fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            0 => Some(Self::FnLike),
            1 => Some(Self::Attr),
            2 => Some(Self::Derive),
            _ => None,
        }
    }

    /// Its byte, as a record holds it.
    pub const fn byte(self) -> u8 {
        match self {
            Self::FnLike => 0,
            Self::Attr => 1,
            Self::Derive => 2,
        }
    }

    /// Its name, as an error or a report prints it.
    pub const fn name(self) -> &'static str {
        match self {
            Self::FnLike => "function-like",
            Self::Attr => "attribute",
            Self::Derive => "derive",
        }
    }
}

impl fmt::Display for ProcKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

// SAFETY: a value is its one byte, the same on every host and in every snapshot; it
// names nothing interned.
unsafe impl Portable for ProcKind {}

// SAFETY: `#[repr(u8)]` and fieldless: one byte, no padding, no reference. `check`
// accepts exactly the bytes of the declared variants, so every byte it accepts is a
// valid value; `PLAIN` and `SHALLOW_PLAIN` stay false, so no byte is read unchecked.
unsafe impl blaze_format::Record for ProcKind {
    const SCHEMA: blaze_format::SchemaHash = blaze_format::schema_of(&[
        blaze_format::Part::Str("ProcKind"),
        blaze_format::Part::U64(1),
        blaze_format::Part::Str("FnLike"),
        blaze_format::Part::U64(0),
        blaze_format::Part::Str("Attr"),
        blaze_format::Part::U64(1),
        blaze_format::Part::Str("Derive"),
        blaze_format::Part::U64(2),
    ]);

    fn check(bytes: &[u8], buffer: &[u8]) -> Result<(), FormatError> {
        check_byte_enum(bytes, buffer, Self::from_byte, "a byte that is no proc macro kind")
    }
}

/// How an expansion's mark resolves names (rustc's `Transparency`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
#[repr(u8)]
pub enum Transparency {
    /// Resolved at the call site (`Span::call_site`, `macro` hygiene opt-outs).
    Transparent = 0,
    /// Locals, labels and `$crate` at the definition, everything else at the call site
    /// (`macro_rules!`, `Span::mixed_site`).
    SemiOpaque = 1,
    /// Resolved at the definition (`macro`, `Span::def_site`).
    Opaque = 2,
}

impl Transparency {
    /// Every value, in byte order: an array, so `for x in T::ALL` yields values.
    pub const ALL: [Self; 3] = [Self::Transparent, Self::SemiOpaque, Self::Opaque];

    /// The value whose byte is `byte`, if any.
    pub const fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            0 => Some(Self::Transparent),
            1 => Some(Self::SemiOpaque),
            2 => Some(Self::Opaque),
            _ => None,
        }
    }

    /// Its byte, as a record holds it.
    pub const fn byte(self) -> u8 {
        match self {
            Self::Transparent => 0,
            Self::SemiOpaque => 1,
            Self::Opaque => 2,
        }
    }

    /// Its name, as an error or a report prints it.
    pub const fn name(self) -> &'static str {
        match self {
            Self::Transparent => "transparent",
            Self::SemiOpaque => "semi-opaque",
            Self::Opaque => "opaque",
        }
    }
}

impl fmt::Display for Transparency {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

// SAFETY: a value is its one byte, the same on every host and in every snapshot; it
// names nothing interned.
unsafe impl Portable for Transparency {}

// SAFETY: `#[repr(u8)]` and fieldless: one byte, no padding, no reference. `check`
// accepts exactly the bytes of the declared variants, so every byte it accepts is a
// valid value; `PLAIN` and `SHALLOW_PLAIN` stay false, so no byte is read unchecked.
unsafe impl blaze_format::Record for Transparency {
    const SCHEMA: blaze_format::SchemaHash = blaze_format::schema_of(&[
        blaze_format::Part::Str("Transparency"),
        blaze_format::Part::U64(1),
        blaze_format::Part::Str("Transparent"),
        blaze_format::Part::U64(0),
        blaze_format::Part::Str("SemiOpaque"),
        blaze_format::Part::U64(1),
        blaze_format::Part::Str("Opaque"),
        blaze_format::Part::U64(2),
    ]);

    fn check(bytes: &[u8], buffer: &[u8]) -> Result<(), FormatError> {
        check_byte_enum(bytes, buffer, Self::from_byte, "a byte that is no transparency")
    }
}

/// What kind of macro a definition is. A proc macro's export name is the definition's name
/// ([`MacroDefHead::name`]).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum MacroKind {
    /// `macro_rules! m { rules }`: its body is the rules.
    Rules,
    /// `macro m { rules }`, or `macro m(params) { body }`.
    Macro2,
    BuiltinFn(BuiltinFn),
    BuiltinAttr(BuiltinAttr),
    BuiltinDerive(BuiltinDerive),
    /// A proc macro of the proc-macro crate `krate`.
    ProcMacro { krate: CrateItemKey, kind: ProcKind },
}

/// [`MacroKind`]'s byte in a record; the builtin's or proc macro's own byte is beside it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
#[repr(u8)]
pub(crate) enum MacroKindTag {
    Rules = 0,
    Macro2 = 1,
    BuiltinFn = 2,
    BuiltinAttr = 3,
    BuiltinDerive = 4,
    ProcMacro = 5,
}

impl MacroKindTag {
    /// Every value, in byte order: an array, so `for x in T::ALL` yields values.
    pub(crate) const ALL: [Self; 6] = [
        Self::Rules,
        Self::Macro2,
        Self::BuiltinFn,
        Self::BuiltinAttr,
        Self::BuiltinDerive,
        Self::ProcMacro,
    ];

    /// The value whose byte is `byte`, if any.
    pub(crate) const fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            0 => Some(Self::Rules),
            1 => Some(Self::Macro2),
            2 => Some(Self::BuiltinFn),
            3 => Some(Self::BuiltinAttr),
            4 => Some(Self::BuiltinDerive),
            5 => Some(Self::ProcMacro),
            _ => None,
        }
    }

    /// Its byte, as a record holds it.
    pub(crate) const fn byte(self) -> u8 {
        match self {
            Self::Rules => 0,
            Self::Macro2 => 1,
            Self::BuiltinFn => 2,
            Self::BuiltinAttr => 3,
            Self::BuiltinDerive => 4,
            Self::ProcMacro => 5,
        }
    }

    /// Its name, as an error or a report prints it.
    pub(crate) const fn name(self) -> &'static str {
        match self {
            Self::Rules => "macro_rules",
            Self::Macro2 => "macro",
            Self::BuiltinFn => "builtin function-like",
            Self::BuiltinAttr => "builtin attribute",
            Self::BuiltinDerive => "builtin derive",
            Self::ProcMacro => "proc macro",
        }
    }
}

impl fmt::Display for MacroKindTag {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

// SAFETY: a value is its one byte, the same on every host and in every snapshot; it
// names nothing interned.
unsafe impl Portable for MacroKindTag {}

// SAFETY: `#[repr(u8)]` and fieldless: one byte, no padding, no reference. `check`
// accepts exactly the bytes of the declared variants, so every byte it accepts is a
// valid value; `PLAIN` and `SHALLOW_PLAIN` stay false, so no byte is read unchecked.
unsafe impl blaze_format::Record for MacroKindTag {
    const SCHEMA: blaze_format::SchemaHash = blaze_format::schema_of(&[
        blaze_format::Part::Str("MacroKindTag"),
        blaze_format::Part::U64(1),
        blaze_format::Part::Str("Rules"),
        blaze_format::Part::U64(0),
        blaze_format::Part::Str("Macro2"),
        blaze_format::Part::U64(1),
        blaze_format::Part::Str("BuiltinFn"),
        blaze_format::Part::U64(2),
        blaze_format::Part::Str("BuiltinAttr"),
        blaze_format::Part::U64(3),
        blaze_format::Part::Str("BuiltinDerive"),
        blaze_format::Part::U64(4),
        blaze_format::Part::Str("ProcMacro"),
        blaze_format::Part::U64(5),
    ]);

    fn check(bytes: &[u8], buffer: &[u8]) -> Result<(), FormatError> {
        check_byte_enum(bytes, buffer, Self::from_byte, "a byte that is no macro kind")
    }
}

impl MacroKind {
    /// The kind of call the macro takes; `None` for a declarative macro, whose rules say.
    pub fn shape(self) -> Option<CallShape> {
        match self {
            MacroKind::Rules | MacroKind::Macro2 => None,
            MacroKind::BuiltinFn(_) => Some(CallShape::FnLike),
            MacroKind::BuiltinAttr(_) => Some(CallShape::Attr),
            MacroKind::BuiltinDerive(_) => Some(CallShape::Derive),
            MacroKind::ProcMacro { kind: ProcKind::FnLike, .. } => Some(CallShape::FnLike),
            MacroKind::ProcMacro { kind: ProcKind::Attr, .. } => Some(CallShape::Attr),
            MacroKind::ProcMacro { kind: ProcKind::Derive, .. } => Some(CallShape::Derive),
        }
    }

    /// The transparency the kind's expansions take unless `#[rustc_macro_transparency]` says
    /// otherwise.
    pub fn own_transparency(self) -> Transparency {
        match self {
            MacroKind::Rules | MacroKind::BuiltinFn(_) | MacroKind::BuiltinAttr(_) => {
                Transparency::SemiOpaque
            }
            MacroKind::Macro2 | MacroKind::BuiltinDerive(_) | MacroKind::ProcMacro { .. } => {
                Transparency::Opaque
            }
        }
    }

    /// Its bytes as a record holds them: the tag, the builtin's or proc kind's byte (0 for a
    /// declarative macro) and the proc macro's crate (zero bytes for the others), so two
    /// builders write equal bytes.
    pub(crate) fn to_record(self) -> (MacroKindTag, u8, ContentId) {
        let none = ContentId([0; 32]);
        match self {
            MacroKind::Rules => (MacroKindTag::Rules, 0, none),
            MacroKind::Macro2 => (MacroKindTag::Macro2, 0, none),
            MacroKind::BuiltinFn(which) => (MacroKindTag::BuiltinFn, which.byte(), none),
            MacroKind::BuiltinAttr(which) => (MacroKindTag::BuiltinAttr, which.byte(), none),
            MacroKind::BuiltinDerive(which) => (MacroKindTag::BuiltinDerive, which.byte(), none),
            MacroKind::ProcMacro { krate, kind } => (MacroKindTag::ProcMacro, kind.byte(), krate.0),
        }
    }

    /// What [`MacroKind::to_record`] wrote; `None` for bytes it does not write.
    pub(crate) fn from_record(tag: MacroKindTag, which: u8, krate: ContentId) -> Option<MacroKind> {
        let none = krate.0 == [0; 32];
        let kind = match tag {
            MacroKindTag::Rules => MacroKind::Rules,
            MacroKindTag::Macro2 => MacroKind::Macro2,
            MacroKindTag::BuiltinFn => MacroKind::BuiltinFn(BuiltinFn::from_byte(which)?),
            MacroKindTag::BuiltinAttr => MacroKind::BuiltinAttr(BuiltinAttr::from_byte(which)?),
            MacroKindTag::BuiltinDerive => {
                MacroKind::BuiltinDerive(BuiltinDerive::from_byte(which)?)
            }
            MacroKindTag::ProcMacro => {
                return Some(MacroKind::ProcMacro {
                    krate: CrateItemKey(krate),
                    kind: ProcKind::from_byte(which)?,
                });
            }
        };
        let declarative = matches!(tag, MacroKindTag::Rules | MacroKindTag::Macro2);
        (none && (!declarative || which == 0)).then_some(kind)
    }
}

// SAFETY: closed enums of names and a crate key.
unsafe impl Portable for MacroKind {}

/// Where a macro is defined: what `$crate` and a def-site path resolve against.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct DefSite {
    /// The crate of the definition, what `$crate` names.
    pub krate: CrateItemKey,
    /// The module of the definition, for a macro whose names resolve there (`macro`, and an
    /// opaque mark); `None` for `macro_rules!`, whose def-site names are its crate's.
    pub module: Option<ItemKey>,
}

// SAFETY: a crate key and a module's item key.
unsafe impl Portable for DefSite {}

blaze_format::record! {
    /// 3: `dollar_crate`, `has_dollar_crate`, and `pad` (`token-mark-3`: macro definitions
    /// generated by another crate's macro keep the crate their explicit `$crate` tokens name);
    /// a version-2 record is refused by `open`.
    #[derive(Clone, Copy, Debug)]
    pub(crate) struct MacroDefRoot: 3 {
        pub(crate) item: ContentId,
        pub(crate) content: ContentId,
        pub(crate) body: ContentId,
        pub(crate) params: ContentId,
        pub(crate) origin: ContentId,
        pub(crate) krate: ContentId,
        pub(crate) site_krate: ContentId,
        pub(crate) site_module: ContentId,
        pub(crate) dollar_crate: ContentId,
        pub(crate) name: Text,
        pub(crate) index: u32,
        pub(crate) helpers: blaze_format::Slice<Text>,
        pub(crate) strings: blaze_format::Slice<u8>,
        pub(crate) kind: MacroKindTag,
        pub(crate) which: u8,
        pub(crate) place: PlaceTag,
        pub(crate) edition: Edition,
        pub(crate) transparency: Transparency,
        pub(crate) written: Transparency,
        pub(crate) placed: bool,
        pub(crate) exported: bool,
        pub(crate) local_inner: bool,
        pub(crate) has_body: bool,
        pub(crate) has_params: bool,
        pub(crate) has_written: bool,
        pub(crate) has_dollar_crate: bool,
        pub(crate) pad: [u8; 3],
    }
}

type MacroDefRootOffsets = crate::RecordOffsets<
    MacroDefRoot, { blaze_format::declared::Reflected::<MacroDefRoot>::COUNT },
>;

/// What a macro definition is, besides its helper attributes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct MacroDefHead<'a> {
    /// The macro's item.
    pub item: ItemKey,
    /// Its name; a proc macro's export name.
    pub name: &'a str,
    /// The hash of what the definition is (blaze-expand's `MacroContent`): what an
    /// `Expansion` is keyed by, never the item key, so a moved macro keeps its expansions.
    pub content: ContentId,
    /// Where it is written; `None` for a builtin macro.
    pub place: Option<Place>,
    pub kind: MacroKind,
    pub site: DefSite,
    /// When a macro-generating-macro of another crate wrote this definition (`token-mark-3`),
    /// the crate explicit `$crate` tokens in its template name; `None` when they name `site.krate`.
    pub dollar_crate: Option<CrateItemKey>,
    pub edition: Edition,
    /// `#[macro_export]`.
    pub exported: bool,
    /// `#[macro_export(local_inner_macros)]`.
    pub local_inner: bool,
    /// `#[rustc_macro_transparency = ".."]`, as written.
    pub written_transparency: Option<Transparency>,
    /// The transparency its expansions take: the written one, else the kind's own.
    pub transparency: Transparency,
    /// The digest of the record of the body's tokens (the rules, or a `macro m(..)`'s body);
    /// `None` when the body has no tokens and no contexts, as a builtin's and a proc macro's.
    pub body: Option<ContentId>,
    /// The digest of the record of a `macro m(params) { .. }`'s parameters.
    pub params: Option<ContentId>,
}

/// The writer of one macro's [`MacroDef`] record: its head and, for a derive, its helper
/// attributes in the order `attributes(..)` lists them (the source's order, which fixes the
/// bytes).
pub struct MacroDef<'a, 'b> {
    head: MacroDefHead<'a>,
    helpers: ScratchVec<'b, Text>,
    staging: Strings<'b>,
    alloc: Alloc<'b>,
}

impl<'a, 'b> MacroDef<'a, 'b> {
    pub fn new_in(head: MacroDefHead<'a>, alloc: Alloc<'b>) -> MacroDef<'a, 'b> {
        MacroDef { head, helpers: ScratchVec::new_in(alloc), staging: Strings::new_in(alloc), alloc }
    }

    /// A derive's helper attribute.
    pub fn helper(&mut self, name: &str) -> Result<(), BuildError> {
        let name = self.staging.push(name, "MacroDef strings")?;
        with alloc = self.alloc {
            self.helpers.push(name);
        }
        Ok(())
    }

    pub fn finish(mut self) -> Result<RecordBytes<'b>, BuildError> {
        let mut strings = Strings::new_in(self.alloc);
        let name = strings.push(self.head.name, "MacroDef strings")?;
        for text in self.helpers.iter_mut() {
            *text = strings.moved(&self.staging, *text, "MacroDef strings")?;
        }
        let mut out =
            Writer::new(WriterOpts { schema: <MacroDefRoot as blaze_format::Record>::SCHEMA, alloc: self.alloc, capacity: None });
        let text = Column::push(&mut out, strings.bytes());
        let helpers = Column::push(&mut out, &self.helpers);
        let head = self.head;
        let none = ContentId([0; 32]);
        let (place, origin, index) = match head.place {
            Some(place) => place.to_record(),
            None => (PlaceTag::File, none, NONE),
        };
        let (kind, which, krate) = head.kind.to_record();
        finish_with(out, "MacroDef", |at| Ok(MacroDefRoot {
            item: head.item.0,
            content: head.content,
            body: head.body.unwrap_or(none),
            params: head.params.unwrap_or(none),
            origin,
            krate,
            site_krate: head.site.krate.0,
            site_module: key_word(head.site.module),
            dollar_crate: head.dollar_crate.map_or(none, |k| k.0),
            name,
            index,
            helpers: helpers.try_slice(at, const { MacroDefRootOffsets::field("helpers") })?,
            strings: text.try_slice(at, const { MacroDefRootOffsets::field("strings") })?,
            kind,
            which,
            place,
            edition: head.edition,
            transparency: head.transparency,
            written: head.written_transparency.unwrap_or(Transparency::Transparent),
            placed: head.place.is_some(),
            exported: head.exported,
            local_inner: head.local_inner,
            has_body: head.body.is_some(),
            has_params: head.params.is_some(),
            has_written: head.written_transparency.is_some(),
            has_dollar_crate: head.dollar_crate.is_some(),
            pad: [0; 3],
        }))
    }
}

/// A [`MacroDef`] record read in place.
#[derive(Clone, Copy, Debug)]
pub struct MacroDefView<'a> {
    head: MacroDefHead<'a>,
    helpers: &'a [Text],
    strings: &'a str,
}

impl<'a> MacroDefView<'a> {
    pub fn read(buffer: &'a [u8]) -> Result<MacroDefView<'a>, FormatError> {
        let root = blaze_format::open::<MacroDefRoot>(buffer)?;
        let strings = root.strings.as_str(buffer)?;
        check_text(strings, root.name, blaze_format::Verified::get(root), buffer)?;
        let helpers = root.helpers.follow(buffer)?;
        for text in helpers {
            check_text(strings, *text, text, buffer)?;
        }
        let at = at_of_record(blaze_format::Verified::get(root), buffer);
        if root.pad != [0; 3] {
            return Err(FormatError::Invalid {
                at: field_at(at, const { MacroDefRootOffsets::field("pad") }),
                what: "a macro definition's padding is not zero",
            });
        }
        if !root.has_dollar_crate && root.dollar_crate != ContentId([0; 32]) {
            return Err(FormatError::Invalid {
                at: field_at(at, const { MacroDefRootOffsets::field("dollar_crate") }),
                what: "an absent dollar_crate override is not zero",
            });
        }
        let kind = MacroKind::from_record(root.kind, root.which, root.krate).ok_or(
            FormatError::Invalid {
                at: field_at(at, const { MacroDefRootOffsets::field("which") }),
                what: "a macro kind's byte or crate that its kind does not write",
            },
        )?;
        let given = |has: bool, id: ContentId| has.then_some(id);
        Ok(MacroDefView {
            head: MacroDefHead {
                item: ItemKey(root.item),
                name: text_of(strings, root.name),
                content: root.content,
                place: root.placed.then(|| Place::from_record(root.place, root.origin, root.index)),
                kind,
                site: DefSite {
                    krate: CrateItemKey(root.site_krate),
                    module: key_of_word(root.site_module),
                },
                dollar_crate: root.has_dollar_crate.then_some(CrateItemKey(root.dollar_crate)),
                edition: root.edition,
                exported: root.exported,
                local_inner: root.local_inner,
                written_transparency: root.has_written.then_some(root.written),
                transparency: root.transparency,
                body: given(root.has_body, root.body),
                params: given(root.has_params, root.params),
            },
            helpers,
            strings,
        })
    }

    pub fn head(&self) -> MacroDefHead<'a> {
        self.head
    }

    /// A derive's helper attributes, in the order it lists them.
    pub fn helpers(&self) -> impl Iterator<Item = &'a str> + 'a {
        let strings = self.strings;
        self.helpers.iter().map(move |text| text_of(strings, *text))
    }
}
