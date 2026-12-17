//! The words of the schema, each defined once for every crate of the item layer (rule 30):
//! what an item is, a namespace, an edition, a visibility as written and as resolved, its
//! class, a binding's target, origin and state, rustc's ambiguity kinds, a macro's call shape,
//! where an item is written, an index among a file's items and a byte range.
//!
//! blaze-zir, blaze-scope, blaze-impls and blaze-expand import these; none defines its
//! own.

use core::fmt;

use blaze_format::FormatError;
use blaze_id::{ContentId, CrateItemKey, ItemKey, Portable};

use crate::column::at_of;
pub(crate) use crate::column::wide as usize_of;

/// Refuse a record field unless its only byte names a declared variant.
pub(crate) fn check_byte_enum<T>(
    bytes: &[u8],
    buffer: &[u8],
    from_byte: fn(u8) -> Option<T>,
    what: &'static str,
) -> Result<(), FormatError> {
    match bytes {
        [byte] if from_byte(*byte).is_some() => Ok(()),
        _ => Err(FormatError::Invalid { at: at_of(bytes, buffer), what }),
    }
}

/// What an entry of a file's items is: an item, a variant, a field, an item-position macro
/// call, or a stretch the parser could not read. The kind's own data (a `mod`'s
/// `#[path]`, a field's type, ...) is beside it in the entry (`crate::ItemDetail`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
#[repr(u8)]
pub enum ItemKind {
    Function = 0,
    Struct = 1,
    Enum = 2,
    Union = 3,
    Trait = 4,
    Impl = 5,
    Const = 6,
    Static = 7,
    TypeAlias = 8,
    Module = 9,
    /// `macro_rules! name { .. }`.
    MacroRules = 10,
    Use = 11,
    ExternCrate = 12,
    Variant = 13,
    Field = 14,
    /// `macro name(..) { .. }`, macros 2.0.
    Macro2 = 15,
    /// `trait A = B + C;`.
    TraitAlias = 16,
    /// `extern "abi" { .. }`: its foreign items are its children.
    ExternBlock = 17,
    /// A macro call in item position.
    MacroCall = 18,
    /// An item-level stretch the parser could not read as an item.
    Error = 19,
    /// An item-level node of a kind the outline does not take apart
    /// (`builtin # global_asm(..)`): listed, never dropped.
    Unhandled = 20,
}

impl ItemKind {
    /// Every value, in byte order: an array, so `for x in T::ALL` yields values.
    pub const ALL: [Self; 21] = [
        Self::Function,
        Self::Struct,
        Self::Enum,
        Self::Union,
        Self::Trait,
        Self::Impl,
        Self::Const,
        Self::Static,
        Self::TypeAlias,
        Self::Module,
        Self::MacroRules,
        Self::Use,
        Self::ExternCrate,
        Self::Variant,
        Self::Field,
        Self::Macro2,
        Self::TraitAlias,
        Self::ExternBlock,
        Self::MacroCall,
        Self::Error,
        Self::Unhandled,
    ];

    /// The value whose byte is `byte`, if any.
    pub const fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            0 => Some(Self::Function),
            1 => Some(Self::Struct),
            2 => Some(Self::Enum),
            3 => Some(Self::Union),
            4 => Some(Self::Trait),
            5 => Some(Self::Impl),
            6 => Some(Self::Const),
            7 => Some(Self::Static),
            8 => Some(Self::TypeAlias),
            9 => Some(Self::Module),
            10 => Some(Self::MacroRules),
            11 => Some(Self::Use),
            12 => Some(Self::ExternCrate),
            13 => Some(Self::Variant),
            14 => Some(Self::Field),
            15 => Some(Self::Macro2),
            16 => Some(Self::TraitAlias),
            17 => Some(Self::ExternBlock),
            18 => Some(Self::MacroCall),
            19 => Some(Self::Error),
            20 => Some(Self::Unhandled),
            _ => None,
        }
    }

    /// Its byte, as a record holds it.
    pub const fn byte(self) -> u8 {
        match self {
            Self::Function => 0,
            Self::Struct => 1,
            Self::Enum => 2,
            Self::Union => 3,
            Self::Trait => 4,
            Self::Impl => 5,
            Self::Const => 6,
            Self::Static => 7,
            Self::TypeAlias => 8,
            Self::Module => 9,
            Self::MacroRules => 10,
            Self::Use => 11,
            Self::ExternCrate => 12,
            Self::Variant => 13,
            Self::Field => 14,
            Self::Macro2 => 15,
            Self::TraitAlias => 16,
            Self::ExternBlock => 17,
            Self::MacroCall => 18,
            Self::Error => 19,
            Self::Unhandled => 20,
        }
    }

    /// Its name, as an error or a report prints it.
    pub const fn name(self) -> &'static str {
        match self {
            Self::Function => "function",
            Self::Struct => "struct",
            Self::Enum => "enum",
            Self::Union => "union",
            Self::Trait => "trait",
            Self::Impl => "impl",
            Self::Const => "const",
            Self::Static => "static",
            Self::TypeAlias => "type alias",
            Self::Module => "module",
            Self::MacroRules => "macro_rules",
            Self::Use => "use",
            Self::ExternCrate => "extern crate",
            Self::Variant => "variant",
            Self::Field => "field",
            Self::Macro2 => "macro",
            Self::TraitAlias => "trait alias",
            Self::ExternBlock => "extern block",
            Self::MacroCall => "macro call",
            Self::Error => "error",
            Self::Unhandled => "unhandled item",
        }
    }
}

impl fmt::Display for ItemKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

// SAFETY: a value is its one byte, the same on every host and in every snapshot; it
// names nothing interned.
unsafe impl Portable for ItemKind {}

// SAFETY: `#[repr(u8)]` and fieldless: one byte, no padding, no reference. `check`
// accepts exactly the bytes of the declared variants, so every byte it accepts is a
// valid value; `PLAIN` and `SHALLOW_PLAIN` stay false, so no byte is read unchecked.
unsafe impl blaze_format::Record for ItemKind {
    const SCHEMA: blaze_format::SchemaHash = blaze_format::schema_of(&[
        blaze_format::Part::Str("ItemKind"),
        blaze_format::Part::U64(1),
        blaze_format::Part::Str("Function"),
        blaze_format::Part::U64(0),
        blaze_format::Part::Str("Struct"),
        blaze_format::Part::U64(1),
        blaze_format::Part::Str("Enum"),
        blaze_format::Part::U64(2),
        blaze_format::Part::Str("Union"),
        blaze_format::Part::U64(3),
        blaze_format::Part::Str("Trait"),
        blaze_format::Part::U64(4),
        blaze_format::Part::Str("Impl"),
        blaze_format::Part::U64(5),
        blaze_format::Part::Str("Const"),
        blaze_format::Part::U64(6),
        blaze_format::Part::Str("Static"),
        blaze_format::Part::U64(7),
        blaze_format::Part::Str("TypeAlias"),
        blaze_format::Part::U64(8),
        blaze_format::Part::Str("Module"),
        blaze_format::Part::U64(9),
        blaze_format::Part::Str("MacroRules"),
        blaze_format::Part::U64(10),
        blaze_format::Part::Str("Use"),
        blaze_format::Part::U64(11),
        blaze_format::Part::Str("ExternCrate"),
        blaze_format::Part::U64(12),
        blaze_format::Part::Str("Variant"),
        blaze_format::Part::U64(13),
        blaze_format::Part::Str("Field"),
        blaze_format::Part::U64(14),
        blaze_format::Part::Str("Macro2"),
        blaze_format::Part::U64(15),
        blaze_format::Part::Str("TraitAlias"),
        blaze_format::Part::U64(16),
        blaze_format::Part::Str("ExternBlock"),
        blaze_format::Part::U64(17),
        blaze_format::Part::Str("MacroCall"),
        blaze_format::Part::U64(18),
        blaze_format::Part::Str("Error"),
        blaze_format::Part::U64(19),
        blaze_format::Part::Str("Unhandled"),
        blaze_format::Part::U64(20),
    ]);

    fn check(bytes: &[u8], buffer: &[u8]) -> Result<(), FormatError> {
        check_byte_enum(bytes, buffer, Self::from_byte, "a byte that is no item kind")
    }
}

/// Which of a module's three name tables a name is in. A unit or tuple struct is in two,
/// and is two entries of a scope. The order is the order a scope is sorted in.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
#[repr(u8)]
pub enum Namespace {
    Types = 0,
    Values = 1,
    Macros = 2,
}

impl Namespace {
    /// Every value, in byte order: an array, so `for x in T::ALL` yields values.
    pub const ALL: [Self; 3] = [Self::Types, Self::Values, Self::Macros];

    /// The value whose byte is `byte`, if any.
    pub const fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            0 => Some(Self::Types),
            1 => Some(Self::Values),
            2 => Some(Self::Macros),
            _ => None,
        }
    }

    /// Its byte, as a record holds it.
    pub const fn byte(self) -> u8 {
        match self {
            Self::Types => 0,
            Self::Values => 1,
            Self::Macros => 2,
        }
    }

    /// Its name, as an error or a report prints it.
    pub const fn name(self) -> &'static str {
        match self {
            Self::Types => "types",
            Self::Values => "values",
            Self::Macros => "macros",
        }
    }
}

impl fmt::Display for Namespace {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

// SAFETY: a value is its one byte, the same on every host and in every snapshot; it
// names nothing interned.
unsafe impl Portable for Namespace {}

// SAFETY: `#[repr(u8)]` and fieldless: one byte, no padding, no reference. `check`
// accepts exactly the bytes of the declared variants, so every byte it accepts is a
// valid value; `PLAIN` and `SHALLOW_PLAIN` stay false, so no byte is read unchecked.
unsafe impl blaze_format::Record for Namespace {
    const SCHEMA: blaze_format::SchemaHash = blaze_format::schema_of(&[
        blaze_format::Part::Str("Namespace"),
        blaze_format::Part::U64(1),
        blaze_format::Part::Str("Types"),
        blaze_format::Part::U64(0),
        blaze_format::Part::Str("Values"),
        blaze_format::Part::U64(1),
        blaze_format::Part::Str("Macros"),
        blaze_format::Part::U64(2),
    ]);

    fn check(bytes: &[u8], buffer: &[u8]) -> Result<(), FormatError> {
        check_byte_enum(bytes, buffer, Self::from_byte, "a byte that is no namespace")
    }
}

impl Namespace {
    /// Its place in [`Namespace::ALL`].
    pub const fn index(self) -> usize {
        match self {
            Namespace::Types => 0,
            Namespace::Values => 1,
            Namespace::Macros => 2,
        }
    }
}

/// A crate's edition: what its root record says, what a file is parsed as, and what a
/// hygiene root of an expansion is of.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
#[repr(u8)]
pub enum Edition {
    E2015 = 0,
    E2018 = 1,
    E2021 = 2,
    E2024 = 3,
}

impl Edition {
    /// Every value, in byte order: an array, so `for x in T::ALL` yields values.
    pub const ALL: [Self; 4] = [Self::E2015, Self::E2018, Self::E2021, Self::E2024];

    /// The value whose byte is `byte`, if any.
    pub const fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            0 => Some(Self::E2015),
            1 => Some(Self::E2018),
            2 => Some(Self::E2021),
            3 => Some(Self::E2024),
            _ => None,
        }
    }

    /// Its byte, as a record holds it.
    pub const fn byte(self) -> u8 {
        match self {
            Self::E2015 => 0,
            Self::E2018 => 1,
            Self::E2021 => 2,
            Self::E2024 => 3,
        }
    }

    /// Its name, as an error or a report prints it.
    pub const fn name(self) -> &'static str {
        match self {
            Self::E2015 => "2015",
            Self::E2018 => "2018",
            Self::E2021 => "2021",
            Self::E2024 => "2024",
        }
    }
}

impl fmt::Display for Edition {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

// SAFETY: a value is its one byte, the same on every host and in every snapshot; it
// names nothing interned.
unsafe impl Portable for Edition {}

// SAFETY: `#[repr(u8)]` and fieldless: one byte, no padding, no reference. `check`
// accepts exactly the bytes of the declared variants, so every byte it accepts is a
// valid value; `PLAIN` and `SHALLOW_PLAIN` stay false, so no byte is read unchecked.
unsafe impl blaze_format::Record for Edition {
    const SCHEMA: blaze_format::SchemaHash = blaze_format::schema_of(&[
        blaze_format::Part::Str("Edition"),
        blaze_format::Part::U64(1),
        blaze_format::Part::Str("E2015"),
        blaze_format::Part::U64(0),
        blaze_format::Part::Str("E2018"),
        blaze_format::Part::U64(1),
        blaze_format::Part::Str("E2021"),
        blaze_format::Part::U64(2),
        blaze_format::Part::Str("E2024"),
        blaze_format::Part::U64(3),
    ]);

    fn check(bytes: &[u8], buffer: &[u8]) -> Result<(), FormatError> {
        check_byte_enum(bytes, buffer, Self::from_byte, "a byte that is no edition")
    }
}

/// Which macro sub-namespace a macro is in, and so which calls it takes: a path written
/// `m!()` finds only function-like macros, `#[m]` only attribute macros, `#[derive(m)]`
/// only derives (rustc's `sub_namespace_match`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
#[repr(u8)]
pub enum CallShape {
    /// `m!(..)`, `m![..]`, `m! {..}`.
    FnLike = 0,
    /// `#[m]` on an item.
    Attr = 1,
    /// `#[derive(m)]`.
    Derive = 2,
}

impl CallShape {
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

impl fmt::Display for CallShape {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

// SAFETY: a value is its one byte, the same on every host and in every snapshot; it
// names nothing interned.
unsafe impl Portable for CallShape {}

// SAFETY: `#[repr(u8)]` and fieldless: one byte, no padding, no reference. `check`
// accepts exactly the bytes of the declared variants, so every byte it accepts is a
// valid value; `PLAIN` and `SHALLOW_PLAIN` stay false, so no byte is read unchecked.
unsafe impl blaze_format::Record for CallShape {
    const SCHEMA: blaze_format::SchemaHash = blaze_format::schema_of(&[
        blaze_format::Part::Str("CallShape"),
        blaze_format::Part::U64(1),
        blaze_format::Part::Str("FnLike"),
        blaze_format::Part::U64(0),
        blaze_format::Part::Str("Attr"),
        blaze_format::Part::U64(1),
        blaze_format::Part::Str("Derive"),
        blaze_format::Part::U64(2),
    ]);

    fn check(bytes: &[u8], buffer: &[u8]) -> Result<(), FormatError> {
        check_byte_enum(bytes, buffer, Self::from_byte, "a byte that is no macro call shape")
    }
}

/// What a macro call is to the item it is written on (attr-bang-kind-2). rustc takes an
/// item's derive first, then resolves each later one-segment attribute with the derive's
/// helpers innermost (`InvocationCollector::take_first_attr`): a helper is inert, an
/// attribute macro takes the item. The lowering cannot tell which, so it sends both kinds of
/// call below and the cells decide.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
#[repr(u8)]
pub enum CallRole {
    /// Any other call: answered by its path alone.
    Call = 0,
    /// A one-segment attribute written after a derive on the item itself: inert as a
    /// derive's helper; an attribute macro takes the item unless one written before it did.
    AfterDerive = 1,
    /// The item itself, kept after its `AfterDerive` calls: lowered when none took it.
    Keep = 2,
    /// An `AfterDerive` call with a `#[derive]` written after it on the same item: when it
    /// names an attribute macro the call is refused (`Unresolved::DeriveAfterAttrMacro`),
    /// since that derive would run on the item here and again on the macro's output.
    /// Lowering takes the item's attributes in written order (`AttrOrder::Written`), so only
    /// the planted old order (`AttrOrder::DerivesAtOnce`) reaches this refusal, kept as that control's oracle.
    AfterDeriveBeforeDerive = 3,
    /// A proc-macro crate's harness (blaze-scope task/lower.rs `Lower::proc_macro_harness`,
    /// D175): no macro and no item; its input is the `_DECLS` static the lowering wrote,
    /// lowered as its expansion, declaring no name (rustc's def-site `_DECLS`).
    ProcMacroHarness = 4,
}

impl CallRole {
    /// Every value, in byte order: an array, so `for x in T::ALL` yields values.
    pub const ALL: [Self; 5] = [
        Self::Call,
        Self::AfterDerive,
        Self::Keep,
        Self::AfterDeriveBeforeDerive,
        Self::ProcMacroHarness,
    ];

    /// The value whose byte is `byte`, if any.
    pub const fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            0 => Some(Self::Call),
            1 => Some(Self::AfterDerive),
            2 => Some(Self::Keep),
            3 => Some(Self::AfterDeriveBeforeDerive),
            4 => Some(Self::ProcMacroHarness),
            _ => None,
        }
    }

    /// Its byte, as a record holds it.
    pub const fn byte(self) -> u8 {
        match self {
            Self::Call => 0,
            Self::AfterDerive => 1,
            Self::Keep => 2,
            Self::AfterDeriveBeforeDerive => 3,
            Self::ProcMacroHarness => 4,
        }
    }

    /// Its name, as an error or a report prints it.
    pub const fn name(self) -> &'static str {
        match self {
            Self::Call => "call",
            Self::AfterDerive => "after derive",
            Self::Keep => "keep",
            Self::AfterDeriveBeforeDerive => "after derive, before a derive",
            Self::ProcMacroHarness => "proc-macro harness",
        }
    }
}

impl fmt::Display for CallRole {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

// SAFETY: a value is its one byte, the same on every host and in every snapshot; it
// names nothing interned.
unsafe impl Portable for CallRole {}

// SAFETY: `#[repr(u8)]` and fieldless: one byte, no padding, no reference. `check`
// accepts exactly the bytes of the declared variants, so every byte it accepts is a
// valid value; `PLAIN` and `SHALLOW_PLAIN` stay false, so no byte is read unchecked.
unsafe impl blaze_format::Record for CallRole {
    const SCHEMA: blaze_format::SchemaHash = blaze_format::schema_of(&[
        blaze_format::Part::Str("CallRole"),
        blaze_format::Part::U64(1),
        blaze_format::Part::Str("Call"),
        blaze_format::Part::U64(0),
        blaze_format::Part::Str("AfterDerive"),
        blaze_format::Part::U64(1),
        blaze_format::Part::Str("Keep"),
        blaze_format::Part::U64(2),
        blaze_format::Part::Str("AfterDeriveBeforeDerive"),
        blaze_format::Part::U64(3),
        blaze_format::Part::Str("ProcMacroHarness"),
        blaze_format::Part::U64(4),
    ]);

    fn check(bytes: &[u8], buffer: &[u8]) -> Result<(), FormatError> {
        check_byte_enum(bytes, buffer, Self::from_byte, "a byte that is no macro call role")
    }
}

/// The call shapes a macro takes: never empty. A `macro_rules!` takes each shape one of its
/// arms is written for (`attr(..)` arms: attribute, `derive(..)` arms: derive, plain arms:
/// function-like, as the pinned nightly reads them); a builtin or procedural macro takes one.
/// A lookup by shape asks [`MacroShapes::accepts`] (rustc's `sub_namespace_match` over a set).
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
#[repr(transparent)]
pub struct MacroShapes(u8);

impl MacroShapes {
    pub const FN_LIKE: MacroShapes = MacroShapes::of(CallShape::FnLike);
    pub const ATTR: MacroShapes = MacroShapes::of(CallShape::Attr);
    pub const DERIVE: MacroShapes = MacroShapes::of(CallShape::Derive);
    const SHAPES_MASK: u8 = 0b0111;
    /// Bit 3: Macros 2.0 (`pub macro`). Unlike `#[macro_export]` `macro_rules!` and procedural
    /// macros, Macros 2.0 definitions are scoped like normal items and never enter the
    /// `#[macro_use]` prelude (`#[macro_use] extern crate ...`).
    const MACRO2_BIT: u8 = 1 << 3;

    /// The set of `shape` alone.
    pub const fn of(shape: CallShape) -> MacroShapes {
        MacroShapes(1 << shape.byte())
    }

    /// This set and `shape`.
    pub const fn with(self, shape: CallShape) -> MacroShapes {
        MacroShapes(self.0 | MacroShapes::of(shape).0)
    }

    /// Marks this macro as a Macros 2.0 (`pub macro`) definition (excluded from the
    /// `#[macro_use]` prelude).
    pub const fn as_macro2(self) -> MacroShapes {
        MacroShapes(self.0 | Self::MACRO2_BIT)
    }

    /// Whether this macro is a Macros 2.0 (`pub macro`) definition.
    pub const fn is_macro2(self) -> bool {
        self.0 & Self::MACRO2_BIT != 0
    }

    /// Whether a public binding of this macro at a crate's root enters a dependent's
    /// `#[macro_use]` prelude (`#[macro_use] extern crate ...`).
    pub const fn in_macro_use_prelude(self) -> bool {
        !self.is_macro2()
    }

    /// Whether a call of `shape` may name this macro.
    pub const fn accepts(self, shape: CallShape) -> bool {
        self.0 & MacroShapes::of(shape).0 != 0
    }

    /// Its byte, as a record holds it: a bit per shape (`1 << CallShape::byte()`), plus bit 3
    /// for Macros 2.0 ([`MacroShapes::as_macro2`]).
    pub const fn byte(self) -> u8 {
        self.0
    }

    /// The set whose byte is `byte`: a non-empty set of the three call shapes in bits `0..3`,
    /// an optional Macros 2.0 flag in bit `3`, and zero in bits `4..8`.
    pub const fn from_byte(byte: u8) -> Option<MacroShapes> {
        if byte & !(Self::SHAPES_MASK | Self::MACRO2_BIT) == 0 && (byte & Self::SHAPES_MASK) != 0 {
            Some(MacroShapes(byte))
        } else {
            None
        }
    }

    /// Its shapes, in [`CallShape`] order.
    pub fn shapes(self) -> impl Iterator<Item = CallShape> {
        CallShape::ALL.into_iter().filter(move |&s| self.accepts(s))
    }
}

impl fmt::Display for MacroShapes {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (n, shape) in self.shapes().enumerate() {
            if n > 0 {
                f.write_str(", ")?;
            }
            f.write_str(shape.name())?;
        }
        Ok(())
    }
}

// SAFETY: one byte, the same on every host and in every snapshot; it names nothing interned.
unsafe impl Portable for MacroShapes {}

// SAFETY: `#[repr(transparent)]` over a `u8`: one byte, no padding, no reference. `check`
// accepts exactly the bytes `from_byte` takes, so every byte it accepts is a valid value;
// `PLAIN` and `SHALLOW_PLAIN` stay false, so no byte is read unchecked.
unsafe impl blaze_format::Record for MacroShapes {
    const SCHEMA: blaze_format::SchemaHash = blaze_format::schema_of(&[
        blaze_format::Part::Str("MacroShapes"),
        blaze_format::Part::U64(2),
        blaze_format::Part::Str("bit per CallShape + macro2 bit"),
    ]);

    fn check(bytes: &[u8], buffer: &[u8]) -> Result<(), FormatError> {
        match bytes {
            [byte] if MacroShapes::from_byte(*byte).is_some() => Ok(()),
            _ => Err(FormatError::Invalid { at: at_of(bytes, buffer), what: "a byte that is no set of macro call shapes" }),
        }
    }
}

/// What a binding's target is, as far as resolving a path through it needs: a module or an
/// enum can be descended into, a macro has the call shapes it takes, anything else ends a path.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum DefKind {
    Module,
    Enum,
    Trait,
    Macro(MacroShapes),
    Other,
}

/// [`DefKind`]'s byte in a record; a macro's [`MacroShapes`] is a field beside it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
#[repr(u8)]
pub(crate) enum DefKindTag {
    Module = 0,
    Enum = 1,
    Trait = 2,
    Macro = 3,
    Other = 4,
}

impl DefKindTag {
    /// Every value, in byte order: an array, so `for x in T::ALL` yields values.
    pub(crate) const ALL: [Self; 5] = [
        Self::Module,
        Self::Enum,
        Self::Trait,
        Self::Macro,
        Self::Other,
    ];

    /// The value whose byte is `byte`, if any.
    pub(crate) const fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            0 => Some(Self::Module),
            1 => Some(Self::Enum),
            2 => Some(Self::Trait),
            3 => Some(Self::Macro),
            4 => Some(Self::Other),
            _ => None,
        }
    }

    /// Its byte, as a record holds it.
    pub(crate) const fn byte(self) -> u8 {
        match self {
            Self::Module => 0,
            Self::Enum => 1,
            Self::Trait => 2,
            Self::Macro => 3,
            Self::Other => 4,
        }
    }

    /// Its name, as an error or a report prints it.
    pub(crate) const fn name(self) -> &'static str {
        match self {
            Self::Module => "module",
            Self::Enum => "enum",
            Self::Trait => "trait",
            Self::Macro => "macro",
            Self::Other => "other",
        }
    }
}

impl fmt::Display for DefKindTag {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

// SAFETY: a value is its one byte, the same on every host and in every snapshot; it
// names nothing interned.
unsafe impl Portable for DefKindTag {}

// SAFETY: `#[repr(u8)]` and fieldless: one byte, no padding, no reference. `check`
// accepts exactly the bytes of the declared variants, so every byte it accepts is a
// valid value; `PLAIN` and `SHALLOW_PLAIN` stay false, so no byte is read unchecked.
unsafe impl blaze_format::Record for DefKindTag {
    const SCHEMA: blaze_format::SchemaHash = blaze_format::schema_of(&[
        blaze_format::Part::Str("DefKindTag"),
        blaze_format::Part::U64(1),
        blaze_format::Part::Str("Module"),
        blaze_format::Part::U64(0),
        blaze_format::Part::Str("Enum"),
        blaze_format::Part::U64(1),
        blaze_format::Part::Str("Trait"),
        blaze_format::Part::U64(2),
        blaze_format::Part::Str("Macro"),
        blaze_format::Part::U64(3),
        blaze_format::Part::Str("Other"),
        blaze_format::Part::U64(4),
    ]);

    fn check(bytes: &[u8], buffer: &[u8]) -> Result<(), FormatError> {
        check_byte_enum(bytes, buffer, Self::from_byte, "a byte that is no definition kind")
    }
}

impl DefKind {
    /// Its bytes as a record holds them: the shapes are `FN_LIKE` unless a macro, so two
    /// builders write equal bytes (a zero byte for "no macro" would need every row's reader to
    /// check the pair; the set type keeps the field one checked byte).
    pub(crate) fn to_record(self) -> (DefKindTag, MacroShapes) {
        match self {
            DefKind::Module => (DefKindTag::Module, MacroShapes::FN_LIKE),
            DefKind::Enum => (DefKindTag::Enum, MacroShapes::FN_LIKE),
            DefKind::Trait => (DefKindTag::Trait, MacroShapes::FN_LIKE),
            DefKind::Macro(shapes) => (DefKindTag::Macro, shapes),
            DefKind::Other => (DefKindTag::Other, MacroShapes::FN_LIKE),
        }
    }

    /// What [`DefKind::to_record`] wrote.
    pub(crate) fn from_record(tag: DefKindTag, shapes: MacroShapes) -> DefKind {
        match tag {
            DefKindTag::Module => DefKind::Module,
            DefKindTag::Enum => DefKind::Enum,
            DefKindTag::Trait => DefKind::Trait,
            DefKindTag::Macro => DefKind::Macro(shapes),
            DefKindTag::Other => DefKind::Other,
        }
    }
}

// SAFETY: a fieldless choice and a call shape, both `Portable`.
unsafe impl Portable for DefKind {}

/// A binding's target: the item's key and its kind.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct Def {
    pub key: ItemKey,
    pub kind: DefKind,
}

impl Def {
    /// A module's def.
    pub fn module(key: ItemKey) -> Def {
        Def { key, kind: DefKind::Module }
    }

    /// Whether a path can go on through it (a module or an enum).
    pub fn has_scope(&self) -> bool {
        matches!(self.kind, DefKind::Module | DefKind::Enum)
    }
}

// SAFETY: an item key and a `Portable` kind.
unsafe impl Portable for Def {}

/// A resolved visibility: who may name a binding.
///
/// `pub(self)`, `pub(super)`, `pub(in path)` and no visibility at all are `Restricted` to the
/// module they name (a private item's own module); a restriction to the crate root is written
/// `Crate`, so one visibility has one form.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum Visibility {
    /// `pub`: anyone.
    Public,
    /// `pub(crate)`: the modules of this crate.
    Crate(CrateItemKey),
    /// The module with this key and the modules under it.
    Restricted(ItemKey),
}

/// [`Visibility`]'s byte in a record; the crate or module it names is a field beside it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
#[repr(u8)]
pub(crate) enum VisibilityTag {
    Public = 0,
    Crate = 1,
    Restricted = 2,
}

impl VisibilityTag {
    /// Every value, in byte order: an array, so `for x in T::ALL` yields values.
    pub(crate) const ALL: [Self; 3] = [Self::Public, Self::Crate, Self::Restricted];

    /// The value whose byte is `byte`, if any.
    pub(crate) const fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            0 => Some(Self::Public),
            1 => Some(Self::Crate),
            2 => Some(Self::Restricted),
            _ => None,
        }
    }

    /// Its byte, as a record holds it.
    pub(crate) const fn byte(self) -> u8 {
        match self {
            Self::Public => 0,
            Self::Crate => 1,
            Self::Restricted => 2,
        }
    }

    /// Its name, as an error or a report prints it.
    pub(crate) const fn name(self) -> &'static str {
        match self {
            Self::Public => "pub",
            Self::Crate => "pub(crate)",
            Self::Restricted => "pub(in ..)",
        }
    }
}

impl fmt::Display for VisibilityTag {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

// SAFETY: a value is its one byte, the same on every host and in every snapshot; it
// names nothing interned.
unsafe impl Portable for VisibilityTag {}

// SAFETY: `#[repr(u8)]` and fieldless: one byte, no padding, no reference. `check`
// accepts exactly the bytes of the declared variants, so every byte it accepts is a
// valid value; `PLAIN` and `SHALLOW_PLAIN` stay false, so no byte is read unchecked.
unsafe impl blaze_format::Record for VisibilityTag {
    const SCHEMA: blaze_format::SchemaHash = blaze_format::schema_of(&[
        blaze_format::Part::Str("VisibilityTag"),
        blaze_format::Part::U64(1),
        blaze_format::Part::Str("Public"),
        blaze_format::Part::U64(0),
        blaze_format::Part::Str("Crate"),
        blaze_format::Part::U64(1),
        blaze_format::Part::Str("Restricted"),
        blaze_format::Part::U64(2),
    ]);

    fn check(bytes: &[u8], buffer: &[u8]) -> Result<(), FormatError> {
        check_byte_enum(bytes, buffer, Self::from_byte, "a byte that is no visibility")
    }
}

impl Visibility {
    /// The class of this visibility, which a scope's `Exports` digests group its bindings by.
    pub fn class(self) -> VisibilityClass {
        match self {
            Visibility::Public => VisibilityClass::Public,
            Visibility::Crate(_) => VisibilityClass::Crate,
            Visibility::Restricted(module) => VisibilityClass::Restricted(module),
        }
    }

    /// Its byte and key as a record holds them: zeros for `pub`, so two builders write equal
    /// bytes.
    pub(crate) fn to_record(self) -> (VisibilityTag, ContentId) {
        match self {
            Visibility::Public => (VisibilityTag::Public, ContentId([0; 32])),
            Visibility::Crate(krate) => (VisibilityTag::Crate, krate.0),
            Visibility::Restricted(module) => (VisibilityTag::Restricted, module.0),
        }
    }

    /// What [`Visibility::to_record`] wrote.
    pub(crate) fn from_record(tag: VisibilityTag, key: ContentId) -> Visibility {
        match tag {
            VisibilityTag::Public => Visibility::Public,
            VisibilityTag::Crate => Visibility::Crate(CrateItemKey(key)),
            VisibilityTag::Restricted => Visibility::Restricted(ItemKey(key)),
        }
    }
}

// SAFETY: a tag and a crate or item key: `Portable` both.
unsafe impl Portable for Visibility {}

/// A class of visibility, the unit a glob reads a module's names in: a reader asks for the
/// classes it can see, so a name added in a class it cannot see moves none of its reads.
///
/// - `Public`: every reader.
/// - `Crate`: readers in the module's crate.
/// - `Restricted(r)`: readers under `r`, an ancestor of the module or the module itself (a
///   private item is `Restricted` to its own module). A reader outside `r` never asks for it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum VisibilityClass {
    Public,
    Crate,
    Restricted(ItemKey),
}

impl VisibilityClass {
    /// Its byte and module as a record holds them (zeros unless restricted).
    pub(crate) fn to_record(self) -> (VisibilityTag, ContentId) {
        match self {
            VisibilityClass::Public => (VisibilityTag::Public, ContentId([0; 32])),
            VisibilityClass::Crate => (VisibilityTag::Crate, ContentId([0; 32])),
            VisibilityClass::Restricted(module) => (VisibilityTag::Restricted, module.0),
        }
    }

    /// What [`VisibilityClass::to_record`] wrote.
    pub(crate) fn from_record(tag: VisibilityTag, key: ContentId) -> VisibilityClass {
        match tag {
            VisibilityTag::Public => VisibilityClass::Public,
            VisibilityTag::Crate => VisibilityClass::Crate,
            VisibilityTag::Restricted => VisibilityClass::Restricted(ItemKey(key)),
        }
    }
}

// SAFETY: a tag and, when restricted, an item key.
unsafe impl Portable for VisibilityClass {}

/// A visibility as written, before it is resolved: what a file's items hold (`P` a [`Range`]
/// of the path's text, item-relative) and what a module's declarations hold (`P` the path as
/// names). Resolving it against the module's chain gives a [`Visibility`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum WrittenVis<P> {
    /// None written.
    Private,
    /// `pub`.
    Pub,
    /// `pub(crate)` (and `crate` in 2015's `crate fn`).
    Crate,
    /// `pub(super)`.
    Super,
    /// `pub(self)`.
    SelfOnly,
    /// `pub(in path)`: the path.
    In(P),
    /// `pub(path)` with a path that is not `crate`, `super` or `self` and no `in`, which the
    /// parser takes and Rust refuses: the path, for the stage that refuses it to name.
    WithoutIn(P),
}

impl<P> WrittenVis<P> {
    /// The same visibility, its path mapped by `f`.
    pub fn map<Q>(self, f: impl FnOnce(P) -> Q) -> WrittenVis<Q> {
        match self {
            WrittenVis::Private => WrittenVis::Private,
            WrittenVis::Pub => WrittenVis::Pub,
            WrittenVis::Crate => WrittenVis::Crate,
            WrittenVis::Super => WrittenVis::Super,
            WrittenVis::SelfOnly => WrittenVis::SelfOnly,
            WrittenVis::In(path) => WrittenVis::In(f(path)),
            WrittenVis::WithoutIn(path) => WrittenVis::WithoutIn(f(path)),
        }
    }

    /// Its path, by reference.
    pub fn as_ref(&self) -> WrittenVis<&P> {
        match self {
            WrittenVis::Private => WrittenVis::Private,
            WrittenVis::Pub => WrittenVis::Pub,
            WrittenVis::Crate => WrittenVis::Crate,
            WrittenVis::Super => WrittenVis::Super,
            WrittenVis::SelfOnly => WrittenVis::SelfOnly,
            WrittenVis::In(path) => WrittenVis::In(path),
            WrittenVis::WithoutIn(path) => WrittenVis::WithoutIn(path),
        }
    }
}

/// [`WrittenVis`]'s byte in a record; the path is a field beside it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
#[repr(u8)]
pub(crate) enum WrittenVisTag {
    Private = 0,
    Pub = 1,
    Crate = 2,
    Super = 3,
    SelfOnly = 4,
    In = 5,
    WithoutIn = 6,
}

impl WrittenVisTag {
    /// Every value, in byte order: an array, so `for x in T::ALL` yields values.
    pub(crate) const ALL: [Self; 7] = [
        Self::Private,
        Self::Pub,
        Self::Crate,
        Self::Super,
        Self::SelfOnly,
        Self::In,
        Self::WithoutIn,
    ];

    /// The value whose byte is `byte`, if any.
    pub(crate) const fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            0 => Some(Self::Private),
            1 => Some(Self::Pub),
            2 => Some(Self::Crate),
            3 => Some(Self::Super),
            4 => Some(Self::SelfOnly),
            5 => Some(Self::In),
            6 => Some(Self::WithoutIn),
            _ => None,
        }
    }

    /// Its byte, as a record holds it.
    pub(crate) const fn byte(self) -> u8 {
        match self {
            Self::Private => 0,
            Self::Pub => 1,
            Self::Crate => 2,
            Self::Super => 3,
            Self::SelfOnly => 4,
            Self::In => 5,
            Self::WithoutIn => 6,
        }
    }

    /// Its name, as an error or a report prints it.
    pub(crate) const fn name(self) -> &'static str {
        match self {
            Self::Private => "private",
            Self::Pub => "pub",
            Self::Crate => "pub(crate)",
            Self::Super => "pub(super)",
            Self::SelfOnly => "pub(self)",
            Self::In => "pub(in ..)",
            Self::WithoutIn => "pub(..) without in",
        }
    }
}

impl fmt::Display for WrittenVisTag {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

// SAFETY: a value is its one byte, the same on every host and in every snapshot; it
// names nothing interned.
unsafe impl Portable for WrittenVisTag {}

// SAFETY: `#[repr(u8)]` and fieldless: one byte, no padding, no reference. `check`
// accepts exactly the bytes of the declared variants, so every byte it accepts is a
// valid value; `PLAIN` and `SHALLOW_PLAIN` stay false, so no byte is read unchecked.
unsafe impl blaze_format::Record for WrittenVisTag {
    const SCHEMA: blaze_format::SchemaHash = blaze_format::schema_of(&[
        blaze_format::Part::Str("WrittenVisTag"),
        blaze_format::Part::U64(1),
        blaze_format::Part::Str("Private"),
        blaze_format::Part::U64(0),
        blaze_format::Part::Str("Pub"),
        blaze_format::Part::U64(1),
        blaze_format::Part::Str("Crate"),
        blaze_format::Part::U64(2),
        blaze_format::Part::Str("Super"),
        blaze_format::Part::U64(3),
        blaze_format::Part::Str("SelfOnly"),
        blaze_format::Part::U64(4),
        blaze_format::Part::Str("In"),
        blaze_format::Part::U64(5),
        blaze_format::Part::Str("WithoutIn"),
        blaze_format::Part::U64(6),
    ]);

    fn check(bytes: &[u8], buffer: &[u8]) -> Result<(), FormatError> {
        check_byte_enum(bytes, buffer, Self::from_byte, "a byte that is no written visibility")
    }
}

impl<P> WrittenVis<P> {
    /// Its byte, and its path if any.
    pub(crate) fn split(self) -> (WrittenVisTag, Option<P>) {
        match self {
            WrittenVis::Private => (WrittenVisTag::Private, None),
            WrittenVis::Pub => (WrittenVisTag::Pub, None),
            WrittenVis::Crate => (WrittenVisTag::Crate, None),
            WrittenVis::Super => (WrittenVisTag::Super, None),
            WrittenVis::SelfOnly => (WrittenVisTag::SelfOnly, None),
            WrittenVis::In(path) => (WrittenVisTag::In, Some(path)),
            WrittenVis::WithoutIn(path) => (WrittenVisTag::WithoutIn, Some(path)),
        }
    }

    /// What [`WrittenVis::split`] gave; `path` is asked for only by the two forms with one.
    pub(crate) fn join(tag: WrittenVisTag, path: impl FnOnce() -> P) -> WrittenVis<P> {
        match tag {
            WrittenVisTag::Private => WrittenVis::Private,
            WrittenVisTag::Pub => WrittenVis::Pub,
            WrittenVisTag::Crate => WrittenVis::Crate,
            WrittenVisTag::Super => WrittenVis::Super,
            WrittenVisTag::SelfOnly => WrittenVis::SelfOnly,
            WrittenVisTag::In => WrittenVis::In(path()),
            WrittenVisTag::WithoutIn => WrittenVis::WithoutIn(path()),
        }
    }
}

/// Where a binding of a scope came from (rustc's binding kinds; docs/plan/design/
/// bottom.md, "A binding has states"). Whether a macro expansion wrote it is the binding's
/// expansion depth, not its origin.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
#[repr(u8)]
pub enum Origin {
    /// An item, `mod`, `struct`, `macro`, ... the module declares (itself, or through a
    /// macro expansion).
    Declared = 0,
    /// A named `use`.
    Import = 1,
    /// A `use ..::*`.
    Glob = 2,
    /// An `extern crate` item.
    ExternCrate = 3,
    /// A `#[macro_export]` `macro_rules!` of the crate, which lives in the crate root's
    /// scope.
    MacroExport = 4,
    /// A prelude (the extern prelude, the `#[macro_use]` prelude, the standard prelude):
    /// never a binding of a scope, only what a path's first segment was found through.
    Prelude = 5,
}

impl Origin {
    /// Every value, in byte order: an array, so `for x in T::ALL` yields values.
    pub const ALL: [Self; 6] = [
        Self::Declared,
        Self::Import,
        Self::Glob,
        Self::ExternCrate,
        Self::MacroExport,
        Self::Prelude,
    ];

    /// The value whose byte is `byte`, if any.
    pub const fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            0 => Some(Self::Declared),
            1 => Some(Self::Import),
            2 => Some(Self::Glob),
            3 => Some(Self::ExternCrate),
            4 => Some(Self::MacroExport),
            5 => Some(Self::Prelude),
            _ => None,
        }
    }

    /// Its byte, as a record holds it.
    pub const fn byte(self) -> u8 {
        match self {
            Self::Declared => 0,
            Self::Import => 1,
            Self::Glob => 2,
            Self::ExternCrate => 3,
            Self::MacroExport => 4,
            Self::Prelude => 5,
        }
    }

    /// Its name, as an error or a report prints it.
    pub const fn name(self) -> &'static str {
        match self {
            Self::Declared => "declared",
            Self::Import => "import",
            Self::Glob => "glob",
            Self::ExternCrate => "extern crate",
            Self::MacroExport => "macro export",
            Self::Prelude => "prelude",
        }
    }
}

impl fmt::Display for Origin {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

// SAFETY: a value is its one byte, the same on every host and in every snapshot; it
// names nothing interned.
unsafe impl Portable for Origin {}

// SAFETY: `#[repr(u8)]` and fieldless: one byte, no padding, no reference. `check`
// accepts exactly the bytes of the declared variants, so every byte it accepts is a
// valid value; `PLAIN` and `SHALLOW_PLAIN` stay false, so no byte is read unchecked.
unsafe impl blaze_format::Record for Origin {
    const SCHEMA: blaze_format::SchemaHash = blaze_format::schema_of(&[
        blaze_format::Part::Str("Origin"),
        blaze_format::Part::U64(1),
        blaze_format::Part::Str("Declared"),
        blaze_format::Part::U64(0),
        blaze_format::Part::Str("Import"),
        blaze_format::Part::U64(1),
        blaze_format::Part::Str("Glob"),
        blaze_format::Part::U64(2),
        blaze_format::Part::Str("ExternCrate"),
        blaze_format::Part::U64(3),
        blaze_format::Part::Str("MacroExport"),
        blaze_format::Part::U64(4),
        blaze_format::Part::Str("Prelude"),
        blaze_format::Part::U64(5),
    ]);

    fn check(bytes: &[u8], buffer: &[u8]) -> Result<(), FormatError> {
        check_byte_enum(bytes, buffer, Self::from_byte, "a byte that is no binding origin")
    }
}

/// rustc's ambiguity kinds that a scope can hold or an early resolution can be refused
/// with (rustc dev guide, "Name resolution"; `rustc_resolve::AmbiguityKind`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
#[repr(u8)]
pub enum AmbiguityKind {
    /// Two glob imports bring one name with different targets: an error only where the
    /// name is used.
    GlobVsGlob = 0,
    /// A macro-expanded name shadows a glob-imported one that an early resolution of this
    /// module used.
    GlobVsExpanded = 1,
    /// A glob-imported name and a name of an outer scope (a prelude) differ, and an early
    /// resolution went through one of them.
    GlobVsOuter = 2,
    /// A macro-expanded name and a name of an outer scope differ, and an early resolution
    /// went through one of them.
    MoreExpandedVsOuter = 3,
    /// A macro-expanded `macro_rules!` and a path-based macro of the same name.
    MacroRulesVsModularized = 4,
    /// An attribute macro of a nearer scope with the name of a built-in attribute.
    BuiltinAttr = 5,
}

impl AmbiguityKind {
    /// Every value, in byte order: an array, so `for x in T::ALL` yields values.
    pub const ALL: [Self; 6] = [
        Self::GlobVsGlob,
        Self::GlobVsExpanded,
        Self::GlobVsOuter,
        Self::MoreExpandedVsOuter,
        Self::MacroRulesVsModularized,
        Self::BuiltinAttr,
    ];

    /// The value whose byte is `byte`, if any.
    pub const fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            0 => Some(Self::GlobVsGlob),
            1 => Some(Self::GlobVsExpanded),
            2 => Some(Self::GlobVsOuter),
            3 => Some(Self::MoreExpandedVsOuter),
            4 => Some(Self::MacroRulesVsModularized),
            5 => Some(Self::BuiltinAttr),
            _ => None,
        }
    }

    /// Its byte, as a record holds it.
    pub const fn byte(self) -> u8 {
        match self {
            Self::GlobVsGlob => 0,
            Self::GlobVsExpanded => 1,
            Self::GlobVsOuter => 2,
            Self::MoreExpandedVsOuter => 3,
            Self::MacroRulesVsModularized => 4,
            Self::BuiltinAttr => 5,
        }
    }

    /// Its name, as an error or a report prints it.
    pub const fn name(self) -> &'static str {
        match self {
            Self::GlobVsGlob => "glob vs glob",
            Self::GlobVsExpanded => "glob vs expanded",
            Self::GlobVsOuter => "glob vs outer",
            Self::MoreExpandedVsOuter => "more expanded vs outer",
            Self::MacroRulesVsModularized => "macro_rules vs modularized",
            Self::BuiltinAttr => "builtin attribute",
        }
    }
}

impl fmt::Display for AmbiguityKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

// SAFETY: a value is its one byte, the same on every host and in every snapshot; it
// names nothing interned.
unsafe impl Portable for AmbiguityKind {}

// SAFETY: `#[repr(u8)]` and fieldless: one byte, no padding, no reference. `check`
// accepts exactly the bytes of the declared variants, so every byte it accepts is a
// valid value; `PLAIN` and `SHALLOW_PLAIN` stay false, so no byte is read unchecked.
unsafe impl blaze_format::Record for AmbiguityKind {
    const SCHEMA: blaze_format::SchemaHash = blaze_format::schema_of(&[
        blaze_format::Part::Str("AmbiguityKind"),
        blaze_format::Part::U64(1),
        blaze_format::Part::Str("GlobVsGlob"),
        blaze_format::Part::U64(0),
        blaze_format::Part::Str("GlobVsExpanded"),
        blaze_format::Part::U64(1),
        blaze_format::Part::Str("GlobVsOuter"),
        blaze_format::Part::U64(2),
        blaze_format::Part::Str("MoreExpandedVsOuter"),
        blaze_format::Part::U64(3),
        blaze_format::Part::Str("MacroRulesVsModularized"),
        blaze_format::Part::U64(4),
        blaze_format::Part::Str("BuiltinAttr"),
        blaze_format::Part::U64(5),
    ]);

    fn check(bytes: &[u8], buffer: &[u8]) -> Result<(), FormatError> {
        check_byte_enum(bytes, buffer, Self::from_byte, "a byte that is no ambiguity kind")
    }
}

/// What a settled binding is: final, or final and ambiguous. A binding not final yet is not
/// a value of this type: the solver carries "undetermined" in its own working state, and a
/// scope that would leave a name undetermined settles it to not found first, so no record
/// and no reader of one can hold it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum BindingState {
    /// Final.
    Determined,
    /// Final, and ambiguous: naming it is an error of this kind.
    Ambiguous(AmbiguityKind),
}

/// [`BindingState`]'s byte in a record; an ambiguity's kind is a field beside it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
#[repr(u8)]
pub(crate) enum StateTag {
    Determined = 0,
    Ambiguous = 2,
}

impl StateTag {
    /// Every value, in byte order: an array, so `for x in T::ALL` yields values.
    pub(crate) const ALL: [Self; 2] = [Self::Determined, Self::Ambiguous];

    /// The value whose byte is `byte`, if any.
    pub(crate) const fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            0 => Some(Self::Determined),
            2 => Some(Self::Ambiguous),
            _ => None,
        }
    }

    /// Its byte, as a record holds it.
    pub(crate) const fn byte(self) -> u8 {
        match self {
            Self::Determined => 0,
            Self::Ambiguous => 2,
        }
    }

    /// Its name, as an error or a report prints it.
    pub(crate) const fn name(self) -> &'static str {
        match self {
            Self::Determined => "determined",
            Self::Ambiguous => "ambiguous",
        }
    }
}

impl fmt::Display for StateTag {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

// SAFETY: a value is its one byte, the same on every host and in every snapshot; it
// names nothing interned.
unsafe impl Portable for StateTag {}

// SAFETY: `#[repr(u8)]` and fieldless: one byte, no padding, no reference. `check`
// accepts exactly the bytes of the declared variants, so every byte it accepts is a
// valid value; `PLAIN` and `SHALLOW_PLAIN` stay false, so no byte is read unchecked.
unsafe impl blaze_format::Record for StateTag {
    const SCHEMA: blaze_format::SchemaHash = blaze_format::schema_of(&[
        blaze_format::Part::Str("StateTag"),
        blaze_format::Part::U64(1),
        blaze_format::Part::Str("Determined"),
        blaze_format::Part::U64(0),
        blaze_format::Part::Str("Ambiguous"),
        blaze_format::Part::U64(2),
    ]);

    fn check(bytes: &[u8], buffer: &[u8]) -> Result<(), FormatError> {
        check_byte_enum(bytes, buffer, Self::from_byte, "a byte that is no binding state")
    }
}

impl BindingState {
    /// Its bytes as a record holds them: the kind is `GlobVsGlob` unless ambiguous, so two
    /// builders write equal bytes.
    pub(crate) fn to_record(self) -> (StateTag, AmbiguityKind) {
        match self {
            BindingState::Determined => (StateTag::Determined, AmbiguityKind::GlobVsGlob),
            BindingState::Ambiguous(kind) => (StateTag::Ambiguous, kind),
        }
    }

    /// What [`BindingState::to_record`] wrote.
    pub(crate) fn from_record(tag: StateTag, kind: AmbiguityKind) -> BindingState {
        match tag {
            StateTag::Determined => BindingState::Determined,
            StateTag::Ambiguous => BindingState::Ambiguous(kind),
        }
    }
}

// SAFETY: a fieldless choice and a fieldless kind.
unsafe impl Portable for BindingState {}

/// A name's binding in a scope: what it names, who may name it, where it came from, how deep
/// in macro expansions it was written, and whether it is final.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct Binding {
    pub def: Def,
    pub vis: Visibility,
    pub origin: Origin,
    /// How deep in macro expansions it was written: 0 in the module's own text, `n` in the
    /// expansion of a call made at depth `n - 1`. A binding at depth above 0 is
    /// "macro-expanded" in rustc's ambiguity rules.
    pub expansion: u16,
    pub state: BindingState,
}

// SAFETY: `Portable` fields only.
unsafe impl Portable for Binding {}

/// One entry of a scope: a binding by namespace and name. `N` is the name: `&str` read from a
/// record, an interned symbol or a test's `&'static str` in a working form.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ScopeEntry<N> {
    pub ns: Namespace,
    pub name: N,
    pub binding: Binding,
}

/// Where an item is written: a row of a file's [`crate::FileItems`], or a row of the items one
/// macro call made (an `Expansion` record, keyed by the call; not built yet).
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum Place {
    /// Row `index` of the `FileItems` of the file with this content.
    File { file: ContentId, index: ItemIndex },
    /// Row `index` of the items of the expansion with this key.
    Expansion { expansion: ContentId, index: ItemIndex },
}

/// [`Place`]'s byte in a record.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
#[repr(u8)]
pub(crate) enum PlaceTag {
    File = 0,
    Expansion = 1,
}

impl PlaceTag {
    /// Every value, in byte order: an array, so `for x in T::ALL` yields values.
    pub(crate) const ALL: [Self; 2] = [Self::File, Self::Expansion];

    /// The value whose byte is `byte`, if any.
    pub(crate) const fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            0 => Some(Self::File),
            1 => Some(Self::Expansion),
            _ => None,
        }
    }

    /// Its byte, as a record holds it.
    pub(crate) const fn byte(self) -> u8 {
        match self {
            Self::File => 0,
            Self::Expansion => 1,
        }
    }

    /// Its name, as an error or a report prints it.
    pub(crate) const fn name(self) -> &'static str {
        match self {
            Self::File => "file",
            Self::Expansion => "expansion",
        }
    }
}

impl fmt::Display for PlaceTag {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

// SAFETY: a value is its one byte, the same on every host and in every snapshot; it
// names nothing interned.
unsafe impl Portable for PlaceTag {}

// SAFETY: `#[repr(u8)]` and fieldless: one byte, no padding, no reference. `check`
// accepts exactly the bytes of the declared variants, so every byte it accepts is a
// valid value; `PLAIN` and `SHALLOW_PLAIN` stay false, so no byte is read unchecked.
unsafe impl blaze_format::Record for PlaceTag {
    const SCHEMA: blaze_format::SchemaHash = blaze_format::schema_of(&[
        blaze_format::Part::Str("PlaceTag"),
        blaze_format::Part::U64(1),
        blaze_format::Part::Str("File"),
        blaze_format::Part::U64(0),
        blaze_format::Part::Str("Expansion"),
        blaze_format::Part::U64(1),
    ]);

    fn check(bytes: &[u8], buffer: &[u8]) -> Result<(), FormatError> {
        check_byte_enum(bytes, buffer, Self::from_byte, "a byte that is no place")
    }
}

impl Place {
    pub(crate) fn to_record(self) -> (PlaceTag, ContentId, u32) {
        match self {
            Place::File { file, index } => (PlaceTag::File, file, index.0),
            Place::Expansion { expansion, index } => (PlaceTag::Expansion, expansion, index.0),
        }
    }

    pub(crate) fn from_record(tag: PlaceTag, origin: ContentId, index: u32) -> Place {
        match tag {
            PlaceTag::File => Place::File { file: origin, index: ItemIndex(index) },
            PlaceTag::Expansion => Place::Expansion { expansion: origin, index: ItemIndex(index) },
        }
    }
}

// SAFETY: a content hash and an index among the rows that content fixes.
unsafe impl Portable for Place {}

/// Which item of a file: its place among the file's items, in the file's order (a
/// [`crate::FileItems`] record's row). It names an item only together with the file's key.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct ItemIndex(pub u32);

impl ItemIndex {
    /// As an index of a slice.
    pub fn at(self) -> usize {
        usize_of(self.0)
    }
}

// SAFETY: a fixed-width integer whose meaning is the file's order, which the file's bytes (its
// key) fix; no run-time order.
unsafe impl Portable for ItemIndex {}

impl fmt::Display for ItemIndex {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "item {}", self.0)
    }
}

blaze_format::record! {
    /// A byte range, `start..end`: of a file, of an item (counted from the item's first byte,
    /// rule 71), of a call's tokens, ... as the field holding it says.
    #[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug, Default)]
    pub struct Range: 1 {
        pub start: u32,
        pub end: u32,
    }
}

impl Range {
    /// `start..end`.
    pub const fn new(start: u32, end: u32) -> Range {
        Range { start, end }
    }

    /// The number of bytes, zero for a reversed range.
    pub const fn len(self) -> u32 {
        self.end.saturating_sub(self.start)
    }

    /// Whether it holds no byte.
    pub const fn is_empty(self) -> bool {
        self.start >= self.end
    }

    /// Whether `at` is in it.
    pub const fn contains(self, at: u32) -> bool {
        self.start <= at && at < self.end
    }

    /// Move both endpoints forward, saturating at `u32::MAX`. Use
    /// [`Self::checked_shifted`] when overflow must be distinguished.
    pub const fn shifted(self, by: u32) -> Range {
        Range { start: self.start.saturating_add(by), end: self.end.saturating_add(by) }
    }

    /// The range moved `by` bytes on; `None` past `u32::MAX`.
    pub const fn checked_shifted(self, by: u32) -> Option<Range> {
        match (self.start.checked_add(by), self.end.checked_add(by)) {
            (Some(start), Some(end)) => Some(Range { start, end }),
            (None, None) | (None, Some(_)) | (Some(_), None) => None,
        }
    }

    /// As a range of `usize`, for slicing.
    pub fn to_usize(self) -> core::ops::Range<usize> {
        usize_of(self.start)..usize_of(self.end)
    }

    /// The covered text, empty if the range is reversed, out of bounds or splits
    /// a character. Use [`Self::get`] to distinguish invalid spans from empty ones.
    pub fn of(self, text: &str) -> &str {
        self.get(text).unwrap_or("")
    }

    /// The bytes of `text` it covers; `None` where that is out of `text` or cuts a character.
    pub fn get(self, text: &str) -> Option<&str> {
        text.get(self.to_usize())
    }
}

// SAFETY: two fixed-width integers; nothing of the run.
unsafe impl Portable for Range {}
