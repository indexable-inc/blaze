//! `gql.tada`-style GraphQL SDL parser, strict query validator, and comptime struct synthesizer
//! built directly on [`blaze_reflect::Type::struct_from`] and [`ComptimeTypeArena`]
//! (Rule 30: zero duplicate type system).
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]`, zero stored allocators,
//! zero external crates:
//!
//! 1. [`parse_schema`]: parses GraphQL SDL (`type`, `input`, `enum`, `scalar`, `schema`, field
//!    arguments, non-null `!`, lists `[T]`/`[T!]!`, defaults, descriptions, comments) into flat
//!    zero-stored-allocator [`GqlSchema`] tables and validates type/input/output consistency.
//! 2. [`parse_query`]: parses GraphQL operations (`query`, `mutation`, `subscription`, shorthand
//!    `{ ... }`, variables, field aliases, `@skip`/`@include` directives, nested selection sets,
//!    variable & literal arguments) into flat [`GqlQuery`] tables.
//! 3. [`validate_query`] & [`synthesize_query_types`]: validates every selected field, response
//!    key, directive, argument, required non-null argument, variable type compatibility
//!    (GraphQL §5.8.5), 32-bit `Int` range, singleton-list coercion (§3.11), and scalar-vs-object
//!    selection rule BEFORE mutating [`ComptimeTypeArena`], then synthesizes two real
//!    [`ComptimeType`] structs directly via [`Type::struct_from`]:
//!    - `GqlVars` (typed operation variables struct)
//!    - `GqlResult` (nested synthesized structs matching exact selections, aliases, `@skip`/`@include`
//!      optionality, lists, and nullability -> `Option<T>` for nullable/conditional fields,
//!      `Vec<T>` for lists, `i32`/`f64`/`String`/`bool` for scalars).

#![cfg_attr(not(test), no_std)]
#![warn(blaze::default_policy)]
#![cfg_attr(blaze, feature(blaze_comptime, blaze_const_exprs, blaze_verify, lang_items))]
#![feature(custom_inner_attributes, register_tool)]
#![register_tool(blaze)]

#![blaze::sans_io]
#![forbid(unsafe_code)]

use core::fmt;

use blaze_ids::Hasher;
use blaze_own::cap::Vec as CapVec;
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, TextHead};

use blaze_int::{self as int, Cast};
use blaze_reflect::{
    ComptimeType, ComptimeTypeArena, FieldVis, PrimType, StructDesc, StructFieldDesc, StructRepr,
    SynthesizedStructKey, Type, TypeExprKind, TypeKey, TypeSynthesisError, is_rust_keyword,
};
use blaze_safety::IntNarrowExt;

/// Maximum input source length in bytes accepted by [`parse_schema`] and [`parse_query`] (Rule 18).
pub const MAX_INPUT_BYTES: usize = 1 << 20;

/// Maximum structural nesting depth for list types, selection sets, and input literals (Rule 18).
pub const MAX_NESTING_DEPTH: usize = 32;

/// Maximum number of type definitions in one [`GqlSchema`] (Rule 18).
pub const MAX_TYPE_DEFS: usize = 4096;

/// Maximum number of fields on a single type definition (matches `MAX_SYNTHESIZED_FIELDS`).
pub const MAX_FIELDS_PER_TYPE: usize = 1024;

/// Maximum number of selections in one [`GqlQuery`] (Rule 18).
pub const MAX_SELECTIONS: usize = 4096;

const SCHEMA_KEY_DOMAIN: &str = "bstd.graphql.schema.v1";
const ENUM_KEY_DOMAIN: &str = "bstd.graphql.enum.v1";
const SCALAR_KEY_DOMAIN: &str = "bstd.graphql.scalar.v1";
const OBJECT_KEY_DOMAIN: &str = "bstd.graphql.object.v1";

/// Canonical comptime function key for synthesized GraphQL variable structs (`GqlVars`).
pub fn gql_vars_fn_key() -> TypeKey {
    TypeKey::of_named("bstd::graphql::GqlVars")
}

/// Canonical comptime function key for synthesized top-level GraphQL response structs (`GqlResult`).
pub fn gql_result_fn_key() -> TypeKey {
    TypeKey::of_named("bstd::graphql::GqlResult")
}

/// Canonical comptime function key for synthesized nested GraphQL selection-set structs.
pub fn gql_selection_fn_key() -> TypeKey {
    TypeKey::of_named("bstd::graphql::GqlSelection")
}

/// Canonical comptime function key for synthesized GraphQL `input` object structs.
pub fn gql_input_fn_key() -> TypeKey {
    TypeKey::of_named("bstd::graphql::GqlInput")
}

/// Canonical [`TypeKey`] for `bstd::text::String` inside [`ComptimeTypeArena`].
pub fn gql_string_type_key() -> TypeKey {
    TypeKey::of_named("bstd::text::String")
}

/// Contiguous `(start, len)` index range into a flat pool vector.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct SpanU32 {
    pub start: u32,
    pub len: u32,
}

impl SpanU32 {
    /// Empty range (`0..0`).
    pub const EMPTY: Self = Self { start: 0, len: 0 };

    /// Returns `true` when this range contains zero elements.
    #[inline]
    pub const fn is_empty(self) -> bool {
        self.len == 0
    }

    #[inline]
    fn slice<T>(self, pool: &[T]) -> &[T] {
        let lo = int::idx(self.start);
        let hi = lo.saturating_add(int::idx(self.len));
        pool.get(lo..hi).unwrap_or(&[])
    }
}

/// Handle to a type expression node stored inside a schema's or query's flat `type_refs` pool.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct GqlTypeRefId(pub u32);

/// Built-in GraphQL scalar types.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum GqlScalar {
    Int,
    Float,
    String,
    Boolean,
    Id,
}

impl GqlScalar {
    /// Parses a built-in GraphQL scalar name.
    #[inline]
    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "Int" => Some(Self::Int),
            "Float" => Some(Self::Float),
            "String" => Some(Self::String),
            "Boolean" => Some(Self::Boolean),
            "ID" => Some(Self::Id),
            _ => None,
        }
    }

    /// Canonical GraphQL spelling of this scalar.
    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Int => "Int",
            Self::Float => "Float",
            Self::String => "String",
            Self::Boolean => "Boolean",
            Self::Id => "ID",
        }
    }
}

/// Node in a GraphQL type reference (`Int`, `String!`, `[Post!]!`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum GqlTypeNode<'a> {
    Named(&'a str),
    NonNull(GqlTypeRefId),
    List(GqlTypeRefId),
}

/// Kind of a declared GraphQL named type in a [`GqlSchema`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum GqlTypeKind {
    Object,
    InputObject,
    Enum,
    Scalar,
}

/// One declared named type in a [`GqlSchema`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct GqlTypeDef<'a> {
    pub name: &'a str,
    pub kind: GqlTypeKind,
    pub fields: SpanU32,
    pub enum_values: SpanU32,
    pub line: u32,
}

/// One field definition on a GraphQL `type` or `input`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct GqlFieldDef<'a> {
    pub name: &'a str,
    pub args: SpanU32,
    pub ty: GqlTypeRefId,
    /// `true` iff this input field declared a non-null default value (`= <non-null>`).
    pub has_non_null_default: bool,
    /// Raw source slice of the default value expression (empty when none), hashed into `schema_key`.
    pub default_src: &'a str,
    pub line: u32,
}

/// One argument definition on a GraphQL object field.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct GqlArgDef<'a> {
    pub name: &'a str,
    pub ty: GqlTypeRefId,
    /// `true` iff this argument declared a non-null default value (`= <non-null>`).
    pub has_non_null_default: bool,
    /// Raw source slice of the default value expression (empty when none), hashed into `schema_key`.
    pub default_src: &'a str,
    pub line: u32,
}

/// GraphQL operation kind (`query`, `mutation`, `subscription`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum GqlOperationKind {
    Query,
    Mutation,
    Subscription,
}

impl GqlOperationKind {
    /// Default GraphQL root object type name for this operation kind.
    #[inline]
    pub const fn default_root_name(self) -> &'static str {
        match self {
            Self::Query => "Query",
            Self::Mutation => "Mutation",
            Self::Subscription => "Subscription",
        }
    }

    /// Lowercase GraphQL keyword spelling.
    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Query => "query",
            Self::Mutation => "mutation",
            Self::Subscription => "subscription",
        }
    }
}

/// One variable definition on a GraphQL operation (`$id: Int!`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct GqlVarDef<'a> {
    pub name: &'a str,
    pub ty: GqlTypeRefId,
    /// Optional default value index into `GqlQuery::values`.
    pub default_value_idx: Option<u32>,
    /// `true` iff a non-null default value was provided (GraphQL §5.8.5).
    pub has_non_null_default: bool,
    pub line: u32,
}

/// One literal or variable value passed to an argument or directive in a GraphQL query.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum GqlValue<'a> {
    Var(&'a str),
    Int(i64),
    Float(&'a str),
    String(&'a str),
    Bool(bool),
    Null,
    Enum(&'a str),
    List(SpanU32),
    Object(SpanU32),
}

/// One `(name: value)` field inside an input object literal.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct GqlObjectField<'a> {
    pub name: &'a str,
    pub value_idx: u32,
    pub line: u32,
}

/// One `(name: value)` argument passed to a selected field.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct GqlCallArg<'a> {
    pub name: &'a str,
    pub value_idx: u32,
    pub line: u32,
}

/// One `@skip(if: ...)` or `@include(if: ...)` conditional directive on a field selection.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct GqlSelectionDirective {
    pub is_skip: bool,
    pub if_value_idx: u32,
    pub line: u32,
}

/// One field selection inside a GraphQL selection set.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct GqlSelection<'a> {
    /// Optional alias (`authorName: name`).
    pub alias: Option<&'a str>,
    /// Underlying schema field name.
    pub field_name: &'a str,
    /// Arguments passed to this field (`SpanU32` into `GqlQuery::call_args`).
    pub args: SpanU32,
    /// `@skip`/`@include` directives attached to this selection (`SpanU32` into `GqlQuery::directives`).
    pub directives: SpanU32,
    /// `true` iff an explicit `{ ... }` selection set was written (even if empty).
    pub has_selection_set: bool,
    /// Nested selection set (`SpanU32` into `GqlQuery::selections`; empty for leaf selections).
    pub selections: SpanU32,
    pub line: u32,
}

impl<'a> GqlSelection<'a> {
    /// Response field key (`alias` if present, otherwise `field_name`).
    #[inline]
    pub const fn response_key(&self) -> &'a str {
        match self.alias {
            Some(alias) => alias,
            None => self.field_name,
        }
    }
}

/// Lossless, zero-allocation diagnostic for GraphQL SDL parsing, query parsing, schema
/// validation, and comptime type synthesis.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum GqlError {
    InputTooLarge { bytes: usize, max: usize },
    NestingTooDeep { max: usize, line: u32 },
    TooManyItems { kind: &'static str, max: usize, line: u32 },
    UnexpectedToken { expected: &'static str, found: TextHead<32>, line: u32 },
    UnexpectedEof { expected: &'static str, line: u32 },
    InvalidNumber { lexeme: TextHead<32>, line: u32 },
    UnterminatedString { line: u32 },
    InvalidEscape { ch: char, line: u32 },
    DoubleNonNull { line: u32 },
    NullDefaultOnNonNull { owner: TextHead<64>, name: TextHead<64>, line: u32 },
    UnknownDirective { name: TextHead<64>, line: u32 },
    DuplicateType { name: TextHead<64>, line: u32 },
    DuplicateField { type_name: TextHead<64>, field_name: TextHead<64>, line: u32 },
    DuplicateArgument { owner: TextHead<64>, arg_name: TextHead<64>, line: u32 },
    DuplicateEnumValue { enum_name: TextHead<64>, value: TextHead<64>, line: u32 },
    DuplicateVariable { var_name: TextHead<64>, line: u32 },
    UnknownType { type_name: TextHead<64>, context: TextHead<64>, line: u32 },
    InvalidInputType { type_name: TextHead<64>, context: TextHead<64>, line: u32 },
    InvalidOutputType { type_name: TextHead<64>, context: TextHead<64>, line: u32 },
    CyclicInputType { type_name: TextHead<64> },
    MissingRootType { operation: GqlOperationKind, expected_type: TextHead<64> },
    EmptySelectionSet { type_name: TextHead<64>, line: u32 },
    UnknownField { type_name: TextHead<64>, field_name: TextHead<64>, line: u32 },
    DuplicateResponseKey { type_name: TextHead<64>, key: TextHead<64>, line: u32 },
    UnknownArgument {
        type_name: TextHead<64>,
        field_name: TextHead<64>,
        arg_name: TextHead<64>,
        line: u32,
    },
    MissingRequiredArgument {
        type_name: TextHead<64>,
        field_name: TextHead<64>,
        arg_name: TextHead<64>,
        line: u32,
    },
    UnknownVariable { var_name: TextHead<64>, line: u32 },
    VariableTypeMismatch {
        var_name: TextHead<64>,
        arg_name: TextHead<64>,
        expected: TextHead<64>,
        found: TextHead<64>,
        line: u32,
    },
    ArgumentTypeMismatch {
        type_name: TextHead<64>,
        field_name: TextHead<64>,
        arg_name: TextHead<64>,
        expected: TextHead<64>,
        line: u32,
    },
    SelectionOnScalar {
        type_name: TextHead<64>,
        field_name: TextHead<64>,
        field_type: TextHead<64>,
        line: u32,
    },
    MissingSelectionSet {
        type_name: TextHead<64>,
        field_name: TextHead<64>,
        field_type: TextHead<64>,
        line: u32,
    },
    TypeSynthesis(TypeSynthesisError),
    CapacityOverflow { what: &'static str, len: usize, additional: usize },
    AllocationRefused { what: &'static str, bytes: usize, align: usize },
    PoolOverflow,
    InvalidValueIndex(u32),
    InvalidTypeIndex(GqlTypeRefId),
}

impl From<AllocFailure> for GqlError {
    #[inline]
    fn from(error: AllocFailure) -> Self {
        match error {
            AllocFailure::CapacityOverflow { what, len, additional } => Self::CapacityOverflow { what, len, additional },
            AllocFailure::Refused { what, layout } => Self::AllocationRefused {
                what,
                bytes: layout.size(),
                align: layout.align(),
            },
        }
    }
}

impl<T: Copy> From<blaze_own::Refused<T>> for GqlError {
    fn from(error: blaze_own::Refused<T>) -> Self {
        Self::from(error.why)
    }
}

impl From<TypeSynthesisError> for GqlError {
    #[inline]
    fn from(err: TypeSynthesisError) -> Self {
        Self::TypeSynthesis(err)
    }
}

impl fmt::Display for GqlError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::InputTooLarge { bytes, max } => {
                write!(f, "GraphQL input is {bytes} bytes (limit is {max})")
            }
            Self::NestingTooDeep { max, line } => {
                write!(f, "GraphQL nesting exceeded depth limit {max} at line {line}")
            }
            Self::TooManyItems { kind, max, line } => {
                write!(f, "too many GraphQL {kind} (limit is {max}) at line {line}")
            }
            Self::UnexpectedToken { expected, found, line } => {
                write!(f, "expected {expected}, found `{}` at line {line}", found.kept())
            }
            Self::UnexpectedEof { expected, line } => {
                write!(f, "expected {expected}, found end of input at line {line}")
            }
            Self::InvalidNumber { lexeme, line } => {
                write!(f, "invalid GraphQL number literal `{}` at line {line}", lexeme.kept())
            }
            Self::UnterminatedString { line } => {
                write!(f, "unterminated GraphQL string literal at line {line}")
            }
            Self::InvalidEscape { ch, line } => {
                write!(f, "invalid GraphQL string escape `\\{ch}` at line {line}")
            }
            Self::DoubleNonNull { line } => {
                write!(f, "redundant `!!` non-null modifier at line {line}")
            }
            Self::NullDefaultOnNonNull { owner, name, line } => write!(
                f,
                "non-null `{}.{}` cannot have default value `null` at line {line}",
                owner.kept(),
                name.kept()
            ),
            Self::UnknownDirective { name, line } => {
                write!(f, "unsupported GraphQL directive `@{}` at line {line}", name.kept())
            }
            Self::DuplicateType { name, line } => {
                write!(f, "duplicate GraphQL type `{}` at line {line}", name.kept())
            }
            Self::DuplicateField { type_name, field_name, line } => write!(
                f,
                "duplicate field `{}` on GraphQL type `{}` at line {line}",
                field_name.kept(),
                type_name.kept()
            ),
            Self::DuplicateArgument { owner, arg_name, line } => write!(
                f,
                "duplicate argument `{}` on `{}` at line {line}",
                arg_name.kept(),
                owner.kept()
            ),
            Self::DuplicateEnumValue { enum_name, value, line } => write!(
                f,
                "duplicate value `{}` on GraphQL enum `{}` at line {line}",
                value.kept(),
                enum_name.kept()
            ),
            Self::DuplicateVariable { var_name, line } => {
                write!(f, "duplicate GraphQL variable `${}` at line {line}", var_name.kept())
            }
            Self::UnknownType { type_name, context, line } => write!(
                f,
                "unknown GraphQL type `{}` referenced in `{}` at line {line}",
                type_name.kept(),
                context.kept()
            ),
            Self::InvalidInputType { type_name, context, line } => write!(
                f,
                "GraphQL type `{}` is not a valid input type in `{}` at line {line}",
                type_name.kept(),
                context.kept()
            ),
            Self::InvalidOutputType { type_name, context, line } => write!(
                f,
                "GraphQL type `{}` is not a valid output type in `{}` at line {line}",
                type_name.kept(),
                context.kept()
            ),
            Self::CyclicInputType { type_name } => {
                write!(f, "recursive GraphQL input type `{}`", type_name.kept())
            }
            Self::MissingRootType { operation, expected_type } => write!(
                f,
                "GraphQL schema defines no `{}` object type for `{}` operation",
                expected_type.kept(),
                operation.as_str()
            ),
            Self::EmptySelectionSet { type_name, line } => write!(
                f,
                "empty selection set on GraphQL type `{}` at line {line}",
                type_name.kept()
            ),
            Self::UnknownField { type_name, field_name, line } => write!(
                f,
                "unknown field `{}` on GraphQL type `{}` at line {line}",
                field_name.kept(),
                type_name.kept()
            ),
            Self::DuplicateResponseKey { type_name, key, line } => write!(
                f,
                "duplicate response key `{}` in selection on GraphQL type `{}` at line {line}",
                key.kept(),
                type_name.kept()
            ),
            Self::UnknownArgument { type_name, field_name, arg_name, line } => write!(
                f,
                "unknown argument `{}` on `{}.{}` at line {line}",
                arg_name.kept(),
                type_name.kept(),
                field_name.kept()
            ),
            Self::MissingRequiredArgument { type_name, field_name, arg_name, line } => write!(
                f,
                "missing required argument `{}` on `{}.{}` at line {line}",
                arg_name.kept(),
                type_name.kept(),
                field_name.kept()
            ),
            Self::UnknownVariable { var_name, line } => {
                write!(f, "undeclared GraphQL variable `${}` at line {line}", var_name.kept())
            }
            Self::VariableTypeMismatch { var_name, arg_name, expected, found, line } => write!(
                f,
                "variable `${}` passed to argument `{}` has type `{}`, expected `{}` at line {line}",
                var_name.kept(),
                arg_name.kept(),
                found.kept(),
                expected.kept()
            ),
            Self::ArgumentTypeMismatch { type_name, field_name, arg_name, expected, line } => write!(
                f,
                "argument `{}` on `{}.{}` does not match expected type `{}` at line {line}",
                arg_name.kept(),
                type_name.kept(),
                field_name.kept(),
                expected.kept()
            ),
            Self::SelectionOnScalar { type_name, field_name, field_type, line } => write!(
                f,
                "field `{}.{}` has scalar/enum type `{}` and cannot have a sub-selection at line {line}",
                type_name.kept(),
                field_name.kept(),
                field_type.kept()
            ),
            Self::MissingSelectionSet { type_name, field_name, field_type, line } => write!(
                f,
                "field `{}.{}` returns object type `{}` and requires a `{{ ... }}` selection set at line {line}",
                type_name.kept(),
                field_name.kept(),
                field_type.kept()
            ),
            Self::TypeSynthesis(err) => write!(f, "comptime type synthesis failed: {err}"),
            Self::CapacityOverflow { what, len, additional } => {
                write!(f, "GraphQL capacity overflow for {what} growing {len} by {additional}")
            }
            Self::AllocationRefused { what, bytes, align } => {
                write!(f, "GraphQL allocation refused for {what} ({bytes} bytes, alignment {align})")
            }
            Self::PoolOverflow => f.write_str("GraphQL pool exceeds the u32 index range"),
            Self::InvalidValueIndex(idx) => write!(f, "invalid GraphQL value index {idx}"),
            Self::InvalidTypeIndex(id) => write!(f, "invalid GraphQL type index {}", id.0),
        }
    }
}

/// Validated, flat, zero-stored-allocator GraphQL SDL schema parsed by [`parse_schema`].
pub struct GqlSchema<'a> {
    types: CapVec<GqlTypeDef<'a>>,
    fields: CapVec<GqlFieldDef<'a>>,
    args: CapVec<GqlArgDef<'a>>,
    enum_values: CapVec<&'a str>,
    type_refs: CapVec<GqlTypeNode<'a>>,
    query_root: &'a str,
    mutation_root: &'a str,
    subscription_root: &'a str,
    schema_key: TypeKey,
}

impl fmt::Debug for GqlSchema<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("GqlSchema")
            .field("types", &self.types.len())
            .field("fields", &self.fields.len())
            .field("query_root", &self.query_root)
            .field("schema_key", &self.schema_key)
            .finish()
    }
}

impl<'a> GqlSchema<'a> {
    fn empty() -> Self {
        Self {
            types: CapVec::new(),
            fields: CapVec::new(),
            args: CapVec::new(),
            enum_values: CapVec::new(),
            type_refs: CapVec::new(),
            query_root: "Query",
            mutation_root: "Mutation",
            subscription_root: "Subscription",
            schema_key: TypeKey([0u8; 32]),
        }
    }

    /// Deterministic content-addressed digest of this schema (independent of whitespace/comments).
    #[inline]
    pub const fn schema_key(&self) -> TypeKey {
        self.schema_key
    }

    /// All declared named types in declaration order.
    #[inline]
    pub fn types(&self) -> &[GqlTypeDef<'a>] {
        self.types.as_slice()
    }

    /// Looks up a declared named type by exact GraphQL name.
    #[inline]
    pub fn find_type(&self, name: &str) -> Option<&GqlTypeDef<'a>> {
        self.types.as_slice().iter().find(|t| t.name == name)
    }

    /// Returns the fields of an `Object` or `InputObject` type definition.
    #[inline]
    pub fn fields_of(&self, ty: &GqlTypeDef<'a>) -> &[GqlFieldDef<'a>] {
        ty.fields.slice(self.fields.as_slice())
    }

    /// Looks up a field by name on an `Object` or `InputObject` type definition.
    #[inline]
    pub fn find_field(&self, ty: &GqlTypeDef<'a>, field_name: &str) -> Option<&GqlFieldDef<'a>> {
        self.fields_of(ty).iter().find(|f| f.name == field_name)
    }

    /// Returns the argument definitions of a field.
    #[inline]
    pub fn args_of(&self, field: &GqlFieldDef<'a>) -> &[GqlArgDef<'a>] {
        field.args.slice(self.args.as_slice())
    }

    /// Returns the enum variant names of an `Enum` type definition.
    #[inline]
    pub fn enum_values_of(&self, ty: &GqlTypeDef<'a>) -> &[&'a str] {
        ty.enum_values.slice(self.enum_values.as_slice())
    }

    /// Returns a type reference node by handle.
    #[inline]
    pub fn type_node(&self, id: GqlTypeRefId) -> Option<GqlTypeNode<'a>> {
        self.type_refs.as_slice().get(int::idx(id.0)).copied()
    }

    /// Returns the root object type name configured for `op`.
    #[inline]
    pub const fn root_type_name(&self, op: GqlOperationKind) -> &'a str {
        match op {
            GqlOperationKind::Query => self.query_root,
            GqlOperationKind::Mutation => self.mutation_root,
            GqlOperationKind::Subscription => self.subscription_root,
        }
    }

    /// Returns `true` when `id` is wrapped in top-level `!` (`NonNull`).
    #[inline]
    pub fn is_non_null(&self, id: GqlTypeRefId) -> bool {
        matches!(self.type_node(id), Some(GqlTypeNode::NonNull(_)))
    }

    /// Unwraps all `NonNull` and `List` wrappers to return the underlying named type.
    pub fn base_type_name(&self, mut id: GqlTypeRefId) -> Option<&'a str> {
        for _ in 0..=MAX_NESTING_DEPTH {
            match self.type_node(id)? {
                GqlTypeNode::Named(name) => return Some(name),
                GqlTypeNode::NonNull(inner) | GqlTypeNode::List(inner) => id = inner,
            }
        }
        None
    }

    fn is_valid_input_named(&self, name: &str) -> Option<bool> {
        if GqlScalar::from_name(name).is_some() {
            return Some(true);
        }
        self.find_type(name).map(|t| {
            matches!(t.kind, GqlTypeKind::InputObject | GqlTypeKind::Enum | GqlTypeKind::Scalar)
        })
    }

    fn is_valid_output_named(&self, name: &str) -> Option<bool> {
        if GqlScalar::from_name(name).is_some() {
            return Some(true);
        }
        self.find_type(name)
            .map(|t| matches!(t.kind, GqlTypeKind::Object | GqlTypeKind::Enum | GqlTypeKind::Scalar))
    }

    fn compute_schema_key(&self) -> TypeKey {
        let mut h = Hasher::new(SCHEMA_KEY_DOMAIN);
        hash_str(&mut h, self.query_root);
        hash_str(&mut h, self.mutation_root);
        hash_str(&mut h, self.subscription_root);
        h.update(&Cast::<usize, u64>::widen(self.types.len()).to_le_bytes());
        for t in self.types.as_slice() {
            hash_str(&mut h, t.name);
            h.update(&[match t.kind {
                GqlTypeKind::Object => 0,
                GqlTypeKind::InputObject => 1,
                GqlTypeKind::Enum => 2,
                GqlTypeKind::Scalar => 3,
            }]);
            let fields = self.fields_of(t);
            h.update(&Cast::<usize, u64>::widen(fields.len()).to_le_bytes());
            for f in fields {
                hash_str(&mut h, f.name);
                h.update(&[u8::from(f.has_non_null_default)]);
                hash_str(&mut h, f.default_src);
                hash_type_ref(&mut h, self.type_refs.as_slice(), f.ty, 0);
                let args = self.args_of(f);
                h.update(&Cast::<usize, u64>::widen(args.len()).to_le_bytes());
                for a in args {
                    hash_str(&mut h, a.name);
                    h.update(&[u8::from(a.has_non_null_default)]);
                    hash_str(&mut h, a.default_src);
                    hash_type_ref(&mut h, self.type_refs.as_slice(), a.ty, 0);
                }
            }
            let vals = self.enum_values_of(t);
            h.update(&Cast::<usize, u64>::widen(vals.len()).to_le_bytes());
            for v in vals {
                hash_str(&mut h, v);
            }
        }
        TypeKey(h.finish().0)
    }
}

impl DropWith<Alloc<'_>> for GqlSchema<'_> {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.types.drop_with(alloc);
        self.fields.drop_with(alloc);
        self.args.drop_with(alloc);
        self.enum_values.drop_with(alloc);
        self.type_refs.drop_with(alloc);
    }
}

/// Flat, zero-stored-allocator GraphQL operation parsed by [`parse_query`].
pub struct GqlQuery<'a> {
    operation: GqlOperationKind,
    name: Option<&'a str>,
    variables: CapVec<GqlVarDef<'a>>,
    selections: CapVec<GqlSelection<'a>>,
    root_selections: SpanU32,
    call_args: CapVec<GqlCallArg<'a>>,
    directives: CapVec<GqlSelectionDirective>,
    values: CapVec<GqlValue<'a>>,
    object_fields: CapVec<GqlObjectField<'a>>,
    type_refs: CapVec<GqlTypeNode<'a>>,
    root_line: u32,
}

impl fmt::Debug for GqlQuery<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("GqlQuery")
            .field("operation", &self.operation)
            .field("name", &self.name)
            .field("variables", &self.variables.len())
            .field("selections", &self.selections.len())
            .finish()
    }
}

impl<'a> GqlQuery<'a> {
    fn empty() -> Self {
        Self {
            operation: GqlOperationKind::Query,
            name: None,
            variables: CapVec::new(),
            selections: CapVec::new(),
            root_selections: SpanU32::EMPTY,
            call_args: CapVec::new(),
            directives: CapVec::new(),
            values: CapVec::new(),
            object_fields: CapVec::new(),
            type_refs: CapVec::new(),
            root_line: 1,
        }
    }

    /// Operation kind (`query`, `mutation`, `subscription`).
    #[inline]
    pub const fn operation(&self) -> GqlOperationKind {
        self.operation
    }

    /// Optional operation name (`query GetUser ...`).
    #[inline]
    pub const fn name(&self) -> Option<&'a str> {
        self.name
    }

    /// Operation variable definitions (`($id: Int!, ...)`).
    #[inline]
    pub fn variables(&self) -> &[GqlVarDef<'a>] {
        self.variables.as_slice()
    }

    /// Top-level field selections.
    #[inline]
    pub fn root_selections(&self) -> &[GqlSelection<'a>] {
        self.root_selections.slice(self.selections.as_slice())
    }

    /// Child selections of a nested selection span.
    #[inline]
    pub fn selections_of(&self, span: SpanU32) -> &[GqlSelection<'a>] {
        span.slice(self.selections.as_slice())
    }

    /// Arguments passed to a selected field.
    #[inline]
    pub fn call_args_of(&self, sel: &GqlSelection<'a>) -> &[GqlCallArg<'a>] {
        sel.args.slice(self.call_args.as_slice())
    }

    /// `@skip`/`@include` directives attached to a selected field.
    #[inline]
    pub fn directives_of(&self, sel: &GqlSelection<'a>) -> &[GqlSelectionDirective] {
        sel.directives.slice(self.directives.as_slice())
    }

    /// Looks up a parsed value node by index.
    #[inline]
    pub fn value(&self, idx: u32) -> Option<GqlValue<'a>> {
        self.values.as_slice().get(int::idx(idx)).copied()
    }

    /// Returns elements of a `GqlValue::List` span.
    #[inline]
    pub fn list_values(&self, span: SpanU32) -> &[GqlValue<'a>] {
        span.slice(self.values.as_slice())
    }

    /// Returns fields of a `GqlValue::Object` span.
    #[inline]
    pub fn object_fields(&self, span: SpanU32) -> &[GqlObjectField<'a>] {
        span.slice(self.object_fields.as_slice())
    }

    /// Returns a variable type reference node by handle.
    #[inline]
    pub fn type_node(&self, id: GqlTypeRefId) -> Option<GqlTypeNode<'a>> {
        self.type_refs.as_slice().get(int::idx(id.0)).copied()
    }

    /// Looks up a declared operation variable by name (without leading `$`).
    #[inline]
    pub fn find_variable(&self, name: &str) -> Option<&GqlVarDef<'a>> {
        self.variables.as_slice().iter().find(|v| v.name == name)
    }
}

impl DropWith<Alloc<'_>> for GqlQuery<'_> {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.variables.drop_with(alloc);
        self.selections.drop_with(alloc);
        self.call_args.drop_with(alloc);
        self.directives.drop_with(alloc);
        self.values.drop_with(alloc);
        self.object_fields.drop_with(alloc);
        self.type_refs.drop_with(alloc);
    }
}

/// Validated, content-addressed `GqlVars` + `GqlResult` comptime structs synthesized into a
/// [`ComptimeTypeArena`] via [`Type::struct_from`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct SynthesizedQueryTypes {
    /// Synthesized `GqlVars` struct handle (empty struct when the query declares no variables).
    pub vars_ty: ComptimeType,
    /// Deterministic content-addressed key of `GqlVars`.
    pub vars_key: SynthesizedStructKey,
    /// Synthesized `GqlResult` struct handle mirroring the validated selection set.
    pub result_ty: ComptimeType,
    /// Deterministic content-addressed key of `GqlResult`.
    pub result_key: SynthesizedStructKey,
}

// ---------------------------------------------------------------------------
// Zero-copy GraphQL lexer
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum TokKind<'a> {
    Name(&'a str),
    Int(&'a str),
    Float(&'a str),
    Str(&'a str),
    LBrace,
    RBrace,
    LParen,
    RParen,
    LBracket,
    RBracket,
    Colon,
    Bang,
    Dollar,
    Equals,
    At,
    Pipe,
    Amp,
    Spread,
    Eof,
}

impl<'a> TokKind<'a> {
    fn label(self) -> &'a str {
        match self {
            Self::Name(s) | Self::Int(s) | Self::Float(s) | Self::Str(s) => s,
            Self::LBrace => "{",
            Self::RBrace => "}",
            Self::LParen => "(",
            Self::RParen => ")",
            Self::LBracket => "[",
            Self::RBracket => "]",
            Self::Colon => ":",
            Self::Bang => "!",
            Self::Dollar => "$",
            Self::Equals => "=",
            Self::At => "@",
            Self::Pipe => "|",
            Self::Amp => "&",
            Self::Spread => "...",
            Self::Eof => "<eof>",
        }
    }
}

#[derive(Clone, Copy, Debug)]
struct Token<'a> {
    kind: TokKind<'a>,
    start: usize,
    end: usize,
    line: u32,
}

struct Lexer<'a> {
    src: &'a str,
    bytes: &'a [u8],
    pos: usize,
    line: u32,
    peeked: Option<Token<'a>>,
}

impl<'a> Lexer<'a> {
    fn new(src: &'a str) -> Result<Self, GqlError> {
        if src.len() > MAX_INPUT_BYTES {
            return Err(GqlError::InputTooLarge { bytes: src.len(), max: MAX_INPUT_BYTES });
        }
        Ok(Self { src, bytes: src.as_bytes(), pos: 0, line: 1, peeked: None })
    }

    fn peek(&mut self) -> Result<Token<'a>, GqlError> {
        if let Some(tok) = self.peeked {
            return Ok(tok);
        }
        let tok = self.scan_next()?;
        self.peeked = Some(tok);
        Ok(tok)
    }

    fn next(&mut self) -> Result<Token<'a>, GqlError> {
        if let Some(tok) = self.peeked.take() {
            return Ok(tok);
        }
        self.scan_next()
    }

    fn skip_ignored(&mut self) {
        loop {
            let Some(&b) = self.bytes.get(self.pos) else {
                break;
            };
            match b {
                b' ' | b'\t' | b',' => {
                    self.pos += 1;
                }
                b'\n' => {
                    self.pos += 1;
                    self.line = self.line.saturating_add(1);
                }
                b'\r' => {
                    self.pos += 1;
                    if self.bytes.get(self.pos) == Some(&b'\n') {
                        self.pos += 1;
                    }
                    self.line = self.line.saturating_add(1);
                }
                0xEF if self.bytes.get(self.pos..self.pos + 3) == Some(&[0xEF, 0xBB, 0xBF]) => {
                    self.pos += 3;
                }
                b'#' => {
                    self.pos += 1;
                    while let Some(&c) = self.bytes.get(self.pos) {
                        if c == b'\n' || c == b'\r' {
                            break;
                        }
                        self.pos += 1;
                    }
                }
                _ => break,
            }
        }
    }

    fn scan_next(&mut self) -> Result<Token<'a>, GqlError> {
        self.skip_ignored();
        let start = self.pos;
        let line = self.line;
        let Some(&b) = self.bytes.get(self.pos) else {
            return Ok(Token { kind: TokKind::Eof, start, end: start, line });
        };

        let single = match b {
            b'{' => Some(TokKind::LBrace),
            b'}' => Some(TokKind::RBrace),
            b'(' => Some(TokKind::LParen),
            b')' => Some(TokKind::RParen),
            b'[' => Some(TokKind::LBracket),
            b']' => Some(TokKind::RBracket),
            b':' => Some(TokKind::Colon),
            b'!' => Some(TokKind::Bang),
            b'$' => Some(TokKind::Dollar),
            b'=' => Some(TokKind::Equals),
            b'@' => Some(TokKind::At),
            b'|' => Some(TokKind::Pipe),
            b'&' => Some(TokKind::Amp),
            _ => None,
        };
        if let Some(kind) = single {
            self.pos += 1;
            return Ok(Token { kind, start, end: self.pos, line });
        }

        if b == b'.' {
            if self.bytes.get(self.pos..self.pos + 3) == Some(b"...") {
                self.pos += 3;
                return Ok(Token { kind: TokKind::Spread, start, end: self.pos, line });
            }
            return Err(GqlError::UnexpectedToken {
                expected: "token",
                found: TextHead::of("."),
                line,
            });
        }

        if b == b'"' {
            return self.scan_string(start, line);
        }

        if is_name_start(b) {
            self.pos += 1;
            while let Some(&c) = self.bytes.get(self.pos) {
                if is_name_continue(c) {
                    self.pos += 1;
                } else {
                    break;
                }
            }
            let s = self.src.get(start..self.pos).unwrap_or("");
            return Ok(Token { kind: TokKind::Name(s), start, end: self.pos, line });
        }

        if b == b'-' || b.is_ascii_digit() {
            return self.scan_number(start, line);
        }

        let bad = self
            .src
            .get(self.pos..)
            .and_then(|rest| rest.chars().next())
            .map(|c| {
                let mut buf = [0u8; 4];
                TextHead::of(c.encode_utf8(&mut buf))
            })
            .unwrap_or_else(|| TextHead::of("?"));
        Err(GqlError::UnexpectedToken { expected: "valid GraphQL token", found: bad, line })
    }

    fn scan_string(&mut self, start: usize, start_line: u32) -> Result<Token<'a>, GqlError> {
        if self.bytes.get(self.pos..self.pos + 3) == Some(b"\"\"\"") {
            self.pos += 3;
            let content_start = self.pos;
            while let Some(&b) = self.bytes.get(self.pos) {
                if self.bytes.get(self.pos..self.pos + 4) == Some(b"\\\"\"\"") {
                    self.pos += 4;
                    continue;
                }
                if self.bytes.get(self.pos..self.pos + 3) == Some(b"\"\"\"") {
                    let s = self.src.get(content_start..self.pos).unwrap_or("");
                    self.pos += 3;
                    return Ok(Token { kind: TokKind::Str(s), start, end: self.pos, line: start_line });
                }
                if b == b'\n' {
                    self.line = self.line.saturating_add(1);
                } else if b == b'\r' {
                    self.line = self.line.saturating_add(1);
                    if self.bytes.get(self.pos + 1) == Some(&b'\n') {
                        self.pos += 1;
                    }
                }
                self.pos += 1;
            }
            return Err(GqlError::UnterminatedString { line: start_line });
        }

        self.pos += 1;
        let content_start = self.pos;
        while let Some(&b) = self.bytes.get(self.pos) {
            match b {
                b'"' => {
                    let s = self.src.get(content_start..self.pos).unwrap_or("");
                    self.pos += 1;
                    return Ok(Token { kind: TokKind::Str(s), start, end: self.pos, line: start_line });
                }
                b'\n' | b'\r' => return Err(GqlError::UnterminatedString { line: start_line }),
                b'\\' => {
                    self.pos += 1;
                    let Some(&esc) = self.bytes.get(self.pos) else {
                        return Err(GqlError::UnterminatedString { line: start_line });
                    };
                    match esc {
                        b'"' | b'\\' | b'/' | b'b' | b'f' | b'n' | b'r' | b't' => {
                            self.pos += 1;
                        }
                        b'u' => {
                            self.pos += 1;
                            for _ in 0..4 {
                                let Some(&hex) = self.bytes.get(self.pos) else {
                                    return Err(GqlError::UnterminatedString { line: start_line });
                                };
                                if !hex.is_ascii_hexdigit() {
                                    return Err(GqlError::InvalidEscape {
                                        ch: char::from(hex),
                                        line: start_line,
                                    });
                                }
                                self.pos += 1;
                            }
                        }
                        other => {
                            return Err(GqlError::InvalidEscape {
                                ch: char::from(other),
                                line: start_line,
                            });
                        }
                    }
                }
                _ => {
                    self.pos += 1;
                }
            }
        }
        Err(GqlError::UnterminatedString { line: start_line })
    }

    fn scan_number(&mut self, start: usize, line: u32) -> Result<Token<'a>, GqlError> {
        if self.bytes.get(self.pos) == Some(&b'-') {
            self.pos += 1;
        }
        let int_start = self.pos;
        match self.bytes.get(self.pos) {
            Some(&b'0') => {
                self.pos += 1;
                if matches!(self.bytes.get(self.pos), Some(c) if c.is_ascii_digit()) {
                    while matches!(self.bytes.get(self.pos), Some(c) if c.is_ascii_digit()) {
                        self.pos += 1;
                    }
                    let lex = self.src.get(start..self.pos).unwrap_or("");
                    return Err(GqlError::InvalidNumber { lexeme: TextHead::of(lex), line });
                }
            }
            Some(&c) if c.is_ascii_digit() => {
                while matches!(self.bytes.get(self.pos), Some(d) if d.is_ascii_digit()) {
                    self.pos += 1;
                }
            }
            Some(_) | None => {
                let lex = self.src.get(start..self.pos).unwrap_or("-");
                return Err(GqlError::InvalidNumber { lexeme: TextHead::of(lex), line });
            }
        }
        if self.pos == int_start {
            let lex = self.src.get(start..self.pos).unwrap_or("");
            return Err(GqlError::InvalidNumber { lexeme: TextHead::of(lex), line });
        }

        let mut is_float = false;
        if self.bytes.get(self.pos) == Some(&b'.') {
            is_float = true;
            self.pos += 1;
            let frac_start = self.pos;
            while matches!(self.bytes.get(self.pos), Some(d) if d.is_ascii_digit()) {
                self.pos += 1;
            }
            if self.pos == frac_start {
                let lex = self.src.get(start..self.pos).unwrap_or("");
                return Err(GqlError::InvalidNumber { lexeme: TextHead::of(lex), line });
            }
        }
        if matches!(self.bytes.get(self.pos), Some(b'e' | b'E')) {
            is_float = true;
            self.pos += 1;
            if matches!(self.bytes.get(self.pos), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            let exp_start = self.pos;
            while matches!(self.bytes.get(self.pos), Some(d) if d.is_ascii_digit()) {
                self.pos += 1;
            }
            if self.pos == exp_start {
                let lex = self.src.get(start..self.pos).unwrap_or("");
                return Err(GqlError::InvalidNumber { lexeme: TextHead::of(lex), line });
            }
        }

        if matches!(self.bytes.get(self.pos), Some(&c) if is_name_start(c) || c == b'.') {
            self.pos += 1;
            let lex = self.src.get(start..self.pos).unwrap_or("");
            return Err(GqlError::InvalidNumber { lexeme: TextHead::of(lex), line });
        }

        let lex = self.src.get(start..self.pos).unwrap_or("");
        let kind = if is_float { TokKind::Float(lex) } else { TokKind::Int(lex) };
        Ok(Token { kind, start, end: self.pos, line })
    }

    fn expect_name(&mut self, expected: &'static str) -> Result<(&'a str, u32), GqlError> {
        let tok = self.next()?;
        match tok.kind {
            TokKind::Name(name) => Ok((name, tok.line)),
            TokKind::Eof => Err(GqlError::UnexpectedEof { expected, line: tok.line }),
            other => Err(GqlError::UnexpectedToken {
                expected,
                found: TextHead::of(other.label()),
                line: tok.line,
            }),
        }
    }

    fn expect_punct(
        &mut self,
        expected_kind: TokKind<'_>,
        label: &'static str,
    ) -> Result<u32, GqlError> {
        let tok = self.next()?;
        if tok.kind == expected_kind {
            Ok(tok.line)
        } else if tok.kind == TokKind::Eof {
            Err(GqlError::UnexpectedEof { expected: label, line: tok.line })
        } else {
            Err(GqlError::UnexpectedToken {
                expected: label,
                found: TextHead::of(tok.kind.label()),
                line: tok.line,
            })
        }
    }

    fn skip_optional_description(&mut self) -> Result<(), GqlError> {
        if matches!(self.peek()?.kind, TokKind::Str(_)) {
            let _ = self.next()?;
        }
        Ok(())
    }

    fn skip_sdl_directives(&mut self) -> Result<(), GqlError> {
        while self.peek()?.kind == TokKind::At {
            let _ = self.next()?;
            let _ = self.expect_name("directive name")?;
            if self.peek()?.kind == TokKind::LParen {
                let _ = self.next()?;
                while self.peek()?.kind != TokKind::RParen {
                    let _ = self.expect_name("directive argument name")?;
                    self.expect_punct(TokKind::Colon, "`:`")?;
                    let _ = self.scan_const_value_span(0)?;
                }
                let _ = self.next()?;
            }
        }
        Ok(())
    }

    /// Parses an SDL constant value (no `$var`), returning `(is_null, raw_source_slice, line)`.
    fn scan_const_value_span(&mut self, depth: usize) -> Result<(bool, &'a str, u32), GqlError> {
        let tok = self.next()?;
        if depth >= MAX_NESTING_DEPTH {
            return Err(GqlError::NestingTooDeep { max: MAX_NESTING_DEPTH, line: tok.line });
        }
        let start = tok.start;
        let mut end = tok.end;
        let is_null = match tok.kind {
            TokKind::Name("null") => true,
            TokKind::Int(_) | TokKind::Float(_) | TokKind::Str(_) | TokKind::Name(_) => false,
            TokKind::LBracket => {
                while self.peek()?.kind != TokKind::RBracket {
                    let _ = self.scan_const_value_span(depth + 1)?;
                }
                end = self.next()?.end;
                false
            }
            TokKind::LBrace => {
                while self.peek()?.kind != TokKind::RBrace {
                    let _ = self.expect_name("input object field name")?;
                    self.expect_punct(TokKind::Colon, "`:`")?;
                    let _ = self.scan_const_value_span(depth + 1)?;
                }
                end = self.next()?.end;
                false
            }
            TokKind::Eof => {
                return Err(GqlError::UnexpectedEof { expected: "constant GraphQL value", line: tok.line });
            }
            other => {
                return Err(GqlError::UnexpectedToken {
                    expected: "constant GraphQL value",
                    found: TextHead::of(other.label()),
                    line: tok.line,
                });
            }
        };
        Ok((is_null, self.src.get(start..end).unwrap_or(""), tok.line))
    }
}

#[inline]
const fn is_name_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_'
}

#[inline]
const fn is_name_continue(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

// ---------------------------------------------------------------------------
// Shared GraphQL type-reference parser
// ---------------------------------------------------------------------------

fn parse_type_ref<'a>(
    lex: &mut Lexer<'a>,
    pool: &mut CapVec<GqlTypeNode<'a>>,
    depth: usize,
) -> Result<GqlTypeRefId, GqlError> using alloc: Alloc<'_> {
    let tok = lex.next()?;
    if depth >= MAX_NESTING_DEPTH {
        return Err(GqlError::NestingTooDeep { max: MAX_NESTING_DEPTH, line: tok.line });
    }
    let inner_id = match tok.kind {
        TokKind::Name(name) => push_type_node(pool, GqlTypeNode::Named(name))?,
        TokKind::LBracket => {
            let elem = parse_type_ref(lex, pool, depth + 1)?;
            lex.expect_punct(TokKind::RBracket, "`]`")?;
            push_type_node(pool, GqlTypeNode::List(elem))?
        }
        TokKind::Eof => {
            return Err(GqlError::UnexpectedEof { expected: "GraphQL type", line: tok.line });
        }
        other => {
            return Err(GqlError::UnexpectedToken {
                expected: "GraphQL type",
                found: TextHead::of(other.label()),
                line: tok.line,
            });
        }
    };

    if lex.peek()?.kind == TokKind::Bang {
        let bang = lex.next()?;
        if lex.peek()?.kind == TokKind::Bang {
            return Err(GqlError::DoubleNonNull { line: bang.line });
        }
        push_type_node(pool, GqlTypeNode::NonNull(inner_id))
    } else {
        Ok(inner_id)
    }
}

fn push_type_node<'a>(
    pool: &mut CapVec<GqlTypeNode<'a>>,
    node: GqlTypeNode<'a>,
) -> Result<GqlTypeRefId, GqlError> using alloc: Alloc<'_> {
    let id = pool.len().try_u32().ok_or(GqlError::PoolOverflow)?;
    pool.try_push(node)?;
    Ok(GqlTypeRefId(id))
}

// ---------------------------------------------------------------------------
// 1. GraphQL SDL Schema Parser
// ---------------------------------------------------------------------------

/// Parses and validates a GraphQL SDL schema (`type`, `input`, `enum`, `scalar`, `schema`).
pub fn parse_schema<'a>(sdl: &'a str) -> Result<GqlSchema<'a>, GqlError> using alloc: Alloc<'_> {
    let mut lex = Lexer::new(sdl)?;
    let mut schema = LinearGuard::new(GqlSchema::empty(), move |s: GqlSchema<'a>| {
        s.drop_with(alloc);
    });

    while lex.peek()?.kind != TokKind::Eof {
        lex.skip_optional_description()?;
        let tok = lex.next()?;
        let kw = match tok.kind {
            TokKind::Name(kw) => kw,
            TokKind::Eof => {
                return Err(GqlError::UnexpectedEof {
                    expected: "SDL definition (`type`, `input`, `enum`, `scalar`, `schema`)",
                    line: tok.line,
                });
            }
            other => {
                return Err(GqlError::UnexpectedToken {
                    expected: "SDL definition (`type`, `input`, `enum`, `scalar`, `schema`)",
                    found: TextHead::of(other.label()),
                    line: tok.line,
                });
            }
        };

        match kw {
            "schema" => {
                lex.skip_sdl_directives()?;
                lex.expect_punct(TokKind::LBrace, "`{`")?;
                while lex.peek()?.kind != TokKind::RBrace {
                    let (op_name, op_line) =
                        lex.expect_name("operation root (`query`, `mutation`, `subscription`)")?;
                    lex.expect_punct(TokKind::Colon, "`:`")?;
                    let (root_type, _) = lex.expect_name("root type name")?;
                    match op_name {
                        "query" => schema.query_root = root_type,
                        "mutation" => schema.mutation_root = root_type,
                        "subscription" => schema.subscription_root = root_type,
                        other => {
                            return Err(GqlError::UnexpectedToken {
                                expected: "`query`, `mutation`, or `subscription`",
                                found: TextHead::of(other),
                                line: op_line,
                            });
                        }
                    }
                }
                let _ = lex.next()?;
            }
            "type" => parse_object_type(&mut lex, &mut schema)?,
            "input" => parse_input_type(&mut lex, &mut schema)?,
            "enum" => parse_enum_type(&mut lex, &mut schema)?,
            "scalar" => {
                let (name, name_line) = lex.expect_name("scalar name")?;
                lex.skip_sdl_directives()?;
                ensure_unique_type(&schema, name, name_line)?;
                push_type_def(
                    &mut schema,
                    GqlTypeDef {
                        name,
                        kind: GqlTypeKind::Scalar,
                        fields: SpanU32::EMPTY,
                        enum_values: SpanU32::EMPTY,
                        line: name_line,
                    },
                )?;
            }
            other => {
                return Err(GqlError::UnexpectedToken {
                    expected: "SDL definition (`type`, `input`, `enum`, `scalar`, `schema`)",
                    found: TextHead::of(other),
                    line: tok.line,
                });
            }
        }
    }

    validate_schema(&schema)?;
    schema.schema_key = schema.compute_schema_key();
    Ok(LinearGuard::dismiss(schema))
}

fn ensure_unique_type(schema: &GqlSchema<'_>, name: &str, line: u32) -> Result<(), GqlError> {
    if schema.types.len() >= MAX_TYPE_DEFS {
        return Err(GqlError::TooManyItems { kind: "type definitions", max: MAX_TYPE_DEFS, line });
    }
    if GqlScalar::from_name(name).is_some() || schema.find_type(name).is_some() {
        return Err(GqlError::DuplicateType { name: TextHead::of(name), line });
    }
    Ok(())
}

fn push_type_def<'a>(
    schema: &mut GqlSchema<'a>,
    def: GqlTypeDef<'a>,
) -> Result<(), GqlError> using alloc: Alloc<'_> {
    schema.types.try_push(def)?;
    Ok(())
}

fn parse_object_type<'a>(
    lex: &mut Lexer<'a>,
    schema: &mut GqlSchema<'a>,
) -> Result<(), GqlError> using alloc: Alloc<'_> {
    let (name, name_line) = lex.expect_name("object type name")?;
    ensure_unique_type(schema, name, name_line)?;

    if matches!(lex.peek()?.kind, TokKind::Name("implements")) {
        let _ = lex.next()?;
        if lex.peek()?.kind == TokKind::Amp {
            let _ = lex.next()?;
        }
        let _ = lex.expect_name("interface name")?;
        while lex.peek()?.kind == TokKind::Amp {
            let _ = lex.next()?;
            let _ = lex.expect_name("interface name")?;
        }
    }
    lex.skip_sdl_directives()?;

    let fields_start = schema.fields.len().try_u32().ok_or(GqlError::PoolOverflow)?;
    let mut fields_len = 0u32;

    if lex.peek()?.kind == TokKind::LBrace {
        let _ = lex.next()?;
        while lex.peek()?.kind != TokKind::RBrace {
            lex.skip_optional_description()?;
            let (field_name, field_line) = lex.expect_name("field name")?;
            if int::idx(fields_len) >= MAX_FIELDS_PER_TYPE {
                return Err(GqlError::TooManyItems {
                    kind: "fields on type",
                    max: MAX_FIELDS_PER_TYPE,
                    line: field_line,
                });
            }
            let existing = SpanU32 { start: fields_start, len: fields_len }
                .slice(schema.fields.as_slice());
            if existing.iter().any(|f| f.name == field_name) {
                return Err(GqlError::DuplicateField {
                    type_name: TextHead::of(name),
                    field_name: TextHead::of(field_name),
                    line: field_line,
                });
            }

            let args = if lex.peek()?.kind == TokKind::LParen {
                parse_field_args(lex, schema, field_name)?
            } else {
                SpanU32::EMPTY
            };

            lex.expect_punct(TokKind::Colon, "`:`")?;
            let ty = parse_type_ref(lex, &mut schema.type_refs, 0)?;
            lex.skip_sdl_directives()?;

            schema
                .fields
                .try_push(GqlFieldDef {
                    name: field_name,
                    args,
                    ty,
                    has_non_null_default: false,
                    default_src: "",
                    line: field_line,
                })?;
            fields_len = fields_len.checked_add(1).ok_or(GqlError::PoolOverflow)?;
        }
        let _ = lex.next()?;
    }

    push_type_def(
        schema,
        GqlTypeDef {
            name,
            kind: GqlTypeKind::Object,
            fields: SpanU32 { start: fields_start, len: fields_len },
            enum_values: SpanU32::EMPTY,
            line: name_line,
        },
    )
}

fn parse_field_args<'a>(
    lex: &mut Lexer<'a>,
    schema: &mut GqlSchema<'a>,
    field_name: &'a str,
) -> Result<SpanU32, GqlError> using alloc: Alloc<'_> {
    lex.expect_punct(TokKind::LParen, "`(`")?;
    let start = schema.args.len().try_u32().ok_or(GqlError::PoolOverflow)?;
    let mut len = 0u32;

    while lex.peek()?.kind != TokKind::RParen {
        lex.skip_optional_description()?;
        let (arg_name, arg_line) = lex.expect_name("argument name")?;
        let existing = SpanU32 { start, len }.slice(schema.args.as_slice());
        if existing.iter().any(|a| a.name == arg_name) {
            return Err(GqlError::DuplicateArgument {
                owner: TextHead::of(field_name),
                arg_name: TextHead::of(arg_name),
                line: arg_line,
            });
        }
        lex.expect_punct(TokKind::Colon, "`:`")?;
        let ty = parse_type_ref(lex, &mut schema.type_refs, 0)?;
        let (has_non_null_default, default_src) = if lex.peek()?.kind == TokKind::Equals {
            let _ = lex.next()?;
            let (is_null, raw_src, def_line) = lex.scan_const_value_span(0)?;
            if is_null && schema.is_non_null(ty) {
                return Err(GqlError::NullDefaultOnNonNull {
                    owner: TextHead::of(field_name),
                    name: TextHead::of(arg_name),
                    line: def_line,
                });
            }
            (!is_null, raw_src)
        } else {
            (false, "")
        };
        lex.skip_sdl_directives()?;
        schema
            .args
            .try_push(GqlArgDef {
                name: arg_name,
                ty,
                has_non_null_default,
                default_src,
                line: arg_line,
            })?;
        len = len.checked_add(1).ok_or(GqlError::PoolOverflow)?;
    }
    let _ = lex.next()?;
    Ok(SpanU32 { start, len })
}

fn parse_input_type<'a>(
    lex: &mut Lexer<'a>,
    schema: &mut GqlSchema<'a>,
) -> Result<(), GqlError> using alloc: Alloc<'_> {
    let (name, name_line) = lex.expect_name("input type name")?;
    ensure_unique_type(schema, name, name_line)?;
    lex.skip_sdl_directives()?;

    let fields_start = schema.fields.len().try_u32().ok_or(GqlError::PoolOverflow)?;
    let mut fields_len = 0u32;

    if lex.peek()?.kind == TokKind::LBrace {
        let _ = lex.next()?;
        while lex.peek()?.kind != TokKind::RBrace {
            lex.skip_optional_description()?;
            let (field_name, field_line) = lex.expect_name("input field name")?;
            if int::idx(fields_len) >= MAX_FIELDS_PER_TYPE {
                return Err(GqlError::TooManyItems {
                    kind: "fields on input type",
                    max: MAX_FIELDS_PER_TYPE,
                    line: field_line,
                });
            }
            let existing = SpanU32 { start: fields_start, len: fields_len }
                .slice(schema.fields.as_slice());
            if existing.iter().any(|f| f.name == field_name) {
                return Err(GqlError::DuplicateField {
                    type_name: TextHead::of(name),
                    field_name: TextHead::of(field_name),
                    line: field_line,
                });
            }
            lex.expect_punct(TokKind::Colon, "`:`")?;
            let ty = parse_type_ref(lex, &mut schema.type_refs, 0)?;
            let (has_non_null_default, default_src) = if lex.peek()?.kind == TokKind::Equals {
                let _ = lex.next()?;
                let (is_null, raw_src, def_line) = lex.scan_const_value_span(0)?;
                if is_null && schema.is_non_null(ty) {
                    return Err(GqlError::NullDefaultOnNonNull {
                        owner: TextHead::of(name),
                        name: TextHead::of(field_name),
                        line: def_line,
                    });
                }
                (!is_null, raw_src)
            } else {
                (false, "")
            };
            lex.skip_sdl_directives()?;
            schema
                .fields
                .try_push(GqlFieldDef {
                    name: field_name,
                    args: SpanU32::EMPTY,
                    ty,
                    has_non_null_default,
                    default_src,
                    line: field_line,
                })?;
            fields_len = fields_len.checked_add(1).ok_or(GqlError::PoolOverflow)?;
        }
        let _ = lex.next()?;
    }

    push_type_def(
        schema,
        GqlTypeDef {
            name,
            kind: GqlTypeKind::InputObject,
            fields: SpanU32 { start: fields_start, len: fields_len },
            enum_values: SpanU32::EMPTY,
            line: name_line,
        },
    )
}

fn parse_enum_type<'a>(
    lex: &mut Lexer<'a>,
    schema: &mut GqlSchema<'a>,
) -> Result<(), GqlError> using alloc: Alloc<'_> {
    let (name, name_line) = lex.expect_name("enum type name")?;
    ensure_unique_type(schema, name, name_line)?;
    lex.skip_sdl_directives()?;

    let start = schema.enum_values.len().try_u32().ok_or(GqlError::PoolOverflow)?;
    let mut len = 0u32;

    if lex.peek()?.kind == TokKind::LBrace {
        let _ = lex.next()?;
        while lex.peek()?.kind != TokKind::RBrace {
            lex.skip_optional_description()?;
            let (val, val_line) = lex.expect_name("enum value")?;
            if matches!(val, "true" | "false" | "null") {
                return Err(GqlError::UnexpectedToken {
                    expected: "enum value (not `true`, `false`, or `null`)",
                    found: TextHead::of(val),
                    line: val_line,
                });
            }
            let existing = SpanU32 { start, len }.slice(schema.enum_values.as_slice());
            if existing.contains(&val) {
                return Err(GqlError::DuplicateEnumValue {
                    enum_name: TextHead::of(name),
                    value: TextHead::of(val),
                    line: val_line,
                });
            }
            lex.skip_sdl_directives()?;
            schema.enum_values.try_push(val)?;
            len = len.checked_add(1).ok_or(GqlError::PoolOverflow)?;
        }
        let _ = lex.next()?;
    }

    push_type_def(
        schema,
        GqlTypeDef {
            name,
            kind: GqlTypeKind::Enum,
            fields: SpanU32::EMPTY,
            enum_values: SpanU32 { start, len },
            line: name_line,
        },
    )
}

fn validate_schema(schema: &GqlSchema<'_>) -> Result<(), GqlError> {
    for ty in schema.types() {
        match ty.kind {
            GqlTypeKind::Object => {
                for field in schema.fields_of(ty) {
                    let base = schema.base_type_name(field.ty).unwrap_or("");
                    match schema.is_valid_output_named(base) {
                        Some(true) => {}
                        Some(false) => {
                            return Err(GqlError::InvalidOutputType {
                                type_name: TextHead::of(base),
                                context: TextHead::of(field.name),
                                line: field.line,
                            });
                        }
                        None => {
                            return Err(GqlError::UnknownType {
                                type_name: TextHead::of(base),
                                context: TextHead::of(field.name),
                                line: field.line,
                            });
                        }
                    }
                    for arg in schema.args_of(field) {
                        let arg_base = schema.base_type_name(arg.ty).unwrap_or("");
                        match schema.is_valid_input_named(arg_base) {
                            Some(true) => {}
                            Some(false) => {
                                return Err(GqlError::InvalidInputType {
                                    type_name: TextHead::of(arg_base),
                                    context: TextHead::of(arg.name),
                                    line: arg.line,
                                });
                            }
                            None => {
                                return Err(GqlError::UnknownType {
                                    type_name: TextHead::of(arg_base),
                                    context: TextHead::of(arg.name),
                                    line: arg.line,
                                });
                            }
                        }
                    }
                }
            }
            GqlTypeKind::InputObject => {
                for field in schema.fields_of(ty) {
                    let base = schema.base_type_name(field.ty).unwrap_or("");
                    match schema.is_valid_input_named(base) {
                        Some(true) => {}
                        Some(false) => {
                            return Err(GqlError::InvalidInputType {
                                type_name: TextHead::of(base),
                                context: TextHead::of(field.name),
                                line: field.line,
                            });
                        }
                        None => {
                            return Err(GqlError::UnknownType {
                                type_name: TextHead::of(base),
                                context: TextHead::of(field.name),
                                line: field.line,
                            });
                        }
                    }
                }
            }
            GqlTypeKind::Enum | GqlTypeKind::Scalar => {}
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// 2. GraphQL Operation / Selection-Set Parser
// ---------------------------------------------------------------------------

/// Parses a GraphQL operation (`query`, `mutation`, `subscription`, or shorthand `{ ... }`).
pub fn parse_query<'a>(src: &'a str) -> Result<GqlQuery<'a>, GqlError> using alloc: Alloc<'_> {
    let mut lex = Lexer::new(src)?;
    let mut query = LinearGuard::new(GqlQuery::empty(), move |q: GqlQuery<'a>| {
        q.drop_with(alloc);
    });
    let mut total_selections = 0usize;

    let first = lex.peek()?;
    match first.kind {
        TokKind::LBrace => {
            query.operation = GqlOperationKind::Query;
            query.root_line = first.line;
            query.root_selections =
                parse_selection_set(&mut lex, &mut query, &mut total_selections, 0)?;
        }
        TokKind::Name(kw) => {
            let _ = lex.next()?;
            query.operation = match kw {
                "query" => GqlOperationKind::Query,
                "mutation" => GqlOperationKind::Mutation,
                "subscription" => GqlOperationKind::Subscription,
                other => {
                    return Err(GqlError::UnexpectedToken {
                        expected: "`query`, `mutation`, `subscription`, or `{`",
                        found: TextHead::of(other),
                        line: first.line,
                    });
                }
            };
            query.root_line = first.line;
            if let TokKind::Name(op_name) = lex.peek()?.kind {
                let _ = lex.next()?;
                query.name = Some(op_name);
            }
            if lex.peek()?.kind == TokKind::LParen {
                parse_variable_defs(&mut lex, &mut query)?;
            }
            if lex.peek()?.kind == TokKind::At {
                let _ = lex.next()?;
                let (dname, dline) = lex.expect_name("directive name")?;
                return Err(GqlError::UnknownDirective { name: TextHead::of(dname), line: dline });
            }
            query.root_selections =
                parse_selection_set(&mut lex, &mut query, &mut total_selections, 0)?;
        }
        TokKind::Eof => {
            return Err(GqlError::UnexpectedEof {
                expected: "GraphQL operation (`query`, `mutation`, `subscription`, or `{`)",
                line: first.line,
            });
        }
        other => {
            return Err(GqlError::UnexpectedToken {
                expected: "`query`, `mutation`, `subscription`, or `{`",
                found: TextHead::of(other.label()),
                line: first.line,
            });
        }
    }

    let trailing = lex.peek()?;
    if trailing.kind != TokKind::Eof {
        return Err(GqlError::UnexpectedToken {
            expected: "end of query",
            found: TextHead::of(trailing.kind.label()),
            line: trailing.line,
        });
    }

    Ok(LinearGuard::dismiss(query))
}

fn parse_variable_defs<'a>(
    lex: &mut Lexer<'a>,
    query: &mut GqlQuery<'a>,
) -> Result<(), GqlError> using alloc: Alloc<'_> {
    lex.expect_punct(TokKind::LParen, "`(`")?;
    while lex.peek()?.kind != TokKind::RParen {
        lex.expect_punct(TokKind::Dollar, "`$`")?;
        let (var_name, var_line) = lex.expect_name("variable name")?;
        if query.find_variable(var_name).is_some() {
            return Err(GqlError::DuplicateVariable {
                var_name: TextHead::of(var_name),
                line: var_line,
            });
        }
        lex.expect_punct(TokKind::Colon, "`:`")?;
        let ty = parse_type_ref(lex, &mut query.type_refs, 0)?;
        let (default_value_idx, has_non_null_default) = if lex.peek()?.kind == TokKind::Equals {
            let _ = lex.next()?;
            let idx = parse_value(lex, query, 0, true)?;
            let is_null = matches!(query.value(idx), Some(GqlValue::Null));
            if is_null && matches!(query.type_node(ty), Some(GqlTypeNode::NonNull(_))) {
                return Err(GqlError::NullDefaultOnNonNull {
                    owner: TextHead::of("$variable"),
                    name: TextHead::of(var_name),
                    line: var_line,
                });
            }
            (Some(idx), !is_null)
        } else {
            (None, false)
        };
        if lex.peek()?.kind == TokKind::At {
            let _ = lex.next()?;
            let (dname, dline) = lex.expect_name("directive name")?;
            return Err(GqlError::UnknownDirective { name: TextHead::of(dname), line: dline });
        }
        query
            .variables
            .try_push(GqlVarDef {
                name: var_name,
                ty,
                default_value_idx,
                has_non_null_default,
                line: var_line,
            })?;
    }
    let _ = lex.next()?;
    Ok(())
}

fn parse_selection_set<'a>(
    lex: &mut Lexer<'a>,
    query: &mut GqlQuery<'a>,
    total_selections: &mut usize,
    depth: usize,
) -> Result<SpanU32, GqlError> using alloc: Alloc<'_> {
    let open_line = lex.expect_punct(TokKind::LBrace, "`{`")?;
    if depth >= MAX_NESTING_DEPTH {
        return Err(GqlError::NestingTooDeep { max: MAX_NESTING_DEPTH, line: open_line });
    }

    let mut local = LinearGuard::new(
        CapVec::<GqlSelection<'a>>::new(),
        move |v: CapVec<GqlSelection<'a>>| with alloc = alloc { v.free() },
    );

    while lex.peek()?.kind != TokKind::RBrace {
        if *total_selections >= MAX_SELECTIONS {
            return Err(GqlError::TooManyItems {
                kind: "field selections",
                max: MAX_SELECTIONS,
                line: lex.peek()?.line,
            });
        }
        *total_selections += 1;

        let (first_name, field_line) = lex.expect_name("field name")?;
        let (alias, field_name) = if lex.peek()?.kind == TokKind::Colon {
            let _ = lex.next()?;
            let (real_name, _) = lex.expect_name("aliased field name")?;
            (Some(first_name), real_name)
        } else {
            (None, first_name)
        };

        let args = if lex.peek()?.kind == TokKind::LParen {
            parse_call_args(lex, query, field_name)?
        } else {
            SpanU32::EMPTY
        };

        let directives = if lex.peek()?.kind == TokKind::At {
            parse_selection_directives(lex, query)?
        } else {
            SpanU32::EMPTY
        };

        let (has_selection_set, selections) = if lex.peek()?.kind == TokKind::LBrace {
            (true, parse_selection_set(lex, query, total_selections, depth + 1)?)
        } else {
            (false, SpanU32::EMPTY)
        };

        local
            .try_push(GqlSelection {
                alias,
                field_name,
                args,
                directives,
                has_selection_set,
                selections,
                line: field_line,
            })?;
    }
    let _ = lex.next()?;

    let start = query.selections.len().try_u32().ok_or(GqlError::PoolOverflow)?;
    let len = local.len().try_u32().ok_or(GqlError::PoolOverflow)?;
    query.selections.try_extend_from_slice(local.as_slice())?;
    Ok(SpanU32 { start, len })
}

fn parse_selection_directives<'a>(
    lex: &mut Lexer<'a>,
    query: &mut GqlQuery<'a>,
) -> Result<SpanU32, GqlError> using alloc: Alloc<'_> {
    let mut local = LinearGuard::new(
        CapVec::<GqlSelectionDirective>::new(),
        move |v: CapVec<GqlSelectionDirective>| with alloc = alloc { v.free() },
    );

    while lex.peek()?.kind == TokKind::At {
        let _ = lex.next()?;
        let (dname, dline) = lex.expect_name("directive name")?;
        let is_skip = match dname {
            "skip" => true,
            "include" => false,
            other => {
                return Err(GqlError::UnknownDirective {
                    name: TextHead::of(other),
                    line: dline,
                });
            }
        };
        lex.expect_punct(TokKind::LParen, "`(`")?;
        let mut if_value_idx: Option<u32> = None;
        while lex.peek()?.kind != TokKind::RParen {
            let (arg_name, arg_line) = lex.expect_name("directive argument name")?;
            if arg_name != "if" {
                return Err(GqlError::UnknownArgument {
                    type_name: TextHead::of("@directive"),
                    field_name: TextHead::of(dname),
                    arg_name: TextHead::of(arg_name),
                    line: arg_line,
                });
            }
            if if_value_idx.is_some() {
                return Err(GqlError::DuplicateArgument {
                    owner: TextHead::of(dname),
                    arg_name: TextHead::of("if"),
                    line: arg_line,
                });
            }
            lex.expect_punct(TokKind::Colon, "`:`")?;
            if_value_idx = Some(parse_value(lex, query, 0, false)?);
        }
        let _ = lex.next()?;
        let Some(idx) = if_value_idx else {
            return Err(GqlError::MissingRequiredArgument {
                type_name: TextHead::of("@directive"),
                field_name: TextHead::of(dname),
                arg_name: TextHead::of("if"),
                line: dline,
            });
        };
        local
            .try_push(GqlSelectionDirective { is_skip, if_value_idx: idx, line: dline })?;
    }

    let start = query.directives.len().try_u32().ok_or(GqlError::PoolOverflow)?;
    let len = local.len().try_u32().ok_or(GqlError::PoolOverflow)?;
    query.directives.try_extend_from_slice(local.as_slice())?;
    Ok(SpanU32 { start, len })
}

fn parse_call_args<'a>(
    lex: &mut Lexer<'a>,
    query: &mut GqlQuery<'a>,
    field_name: &'a str,
) -> Result<SpanU32, GqlError> using alloc: Alloc<'_> {
    lex.expect_punct(TokKind::LParen, "`(`")?;
    let mut local = LinearGuard::new(
        CapVec::<GqlCallArg<'a>>::new(),
        move |v: CapVec<GqlCallArg<'a>>| with alloc = alloc { v.free() },
    );

    while lex.peek()?.kind != TokKind::RParen {
        let (arg_name, arg_line) = lex.expect_name("argument name")?;
        if local.as_slice().iter().any(|a| a.name == arg_name) {
            return Err(GqlError::DuplicateArgument {
                owner: TextHead::of(field_name),
                arg_name: TextHead::of(arg_name),
                line: arg_line,
            });
        }
        lex.expect_punct(TokKind::Colon, "`:`")?;
        let value_idx = parse_value(lex, query, 0, false)?;
        local
            .try_push(GqlCallArg { name: arg_name, value_idx, line: arg_line })?;
    }
    let _ = lex.next()?;

    let start = query.call_args.len().try_u32().ok_or(GqlError::PoolOverflow)?;
    let len = local.len().try_u32().ok_or(GqlError::PoolOverflow)?;
    query.call_args.try_extend_from_slice(local.as_slice())?;
    Ok(SpanU32 { start, len })
}

fn parse_value<'a>(
    lex: &mut Lexer<'a>,
    query: &mut GqlQuery<'a>,
    depth: usize,
    const_only: bool,
) -> Result<u32, GqlError> using alloc: Alloc<'_> {
    let val = parse_value_inner(lex, query, depth, const_only)?;
    let idx = query.values.len().try_u32().ok_or(GqlError::PoolOverflow)?;
    query.values.try_push(val)?;
    Ok(idx)
}

fn parse_value_inner<'a>(
    lex: &mut Lexer<'a>,
    query: &mut GqlQuery<'a>,
    depth: usize,
    const_only: bool,
) -> Result<GqlValue<'a>, GqlError> using alloc: Alloc<'_> {
    let tok = lex.next()?;
    if depth >= MAX_NESTING_DEPTH {
        return Err(GqlError::NestingTooDeep { max: MAX_NESTING_DEPTH, line: tok.line });
    }
    match tok.kind {
        TokKind::Dollar => {
            if const_only {
                return Err(GqlError::UnexpectedToken {
                    expected: "constant GraphQL value",
                    found: TextHead::of("$"),
                    line: tok.line,
                });
            }
            let (var_name, _) = lex.expect_name("variable name")?;
            Ok(GqlValue::Var(var_name))
        }
        TokKind::Int(s) => {
            let n = s
                .parse::<i64>()
                .map_err(|_| GqlError::InvalidNumber { lexeme: TextHead::of(s), line: tok.line })?;
            Ok(GqlValue::Int(n))
        }
        TokKind::Float(s) => {
            let parsed = s
                .parse::<f64>()
                .map_err(|_| GqlError::InvalidNumber { lexeme: TextHead::of(s), line: tok.line })?;
            if !parsed.is_finite() {
                return Err(GqlError::InvalidNumber { lexeme: TextHead::of(s), line: tok.line });
            }
            Ok(GqlValue::Float(s))
        }
        TokKind::Str(s) => Ok(GqlValue::String(s)),
        TokKind::Name("true") => Ok(GqlValue::Bool(true)),
        TokKind::Name("false") => Ok(GqlValue::Bool(false)),
        TokKind::Name("null") => Ok(GqlValue::Null),
        TokKind::Name(enum_val) => Ok(GqlValue::Enum(enum_val)),
        TokKind::LBracket => {
            let mut elems = LinearGuard::new(
                CapVec::<GqlValue<'a>>::new(),
                move |v: CapVec<GqlValue<'a>>| with alloc = alloc { v.free() },
            );
            while lex.peek()?.kind != TokKind::RBracket {
                let elem = parse_value_inner(lex, query, depth + 1, const_only)?;
                elems.try_push(elem)?;
            }
            let _ = lex.next()?;
            let start = query.values.len().try_u32().ok_or(GqlError::PoolOverflow)?;
            let len = elems.len().try_u32().ok_or(GqlError::PoolOverflow)?;
            query.values.try_extend_from_slice(elems.as_slice())?;
            Ok(GqlValue::List(SpanU32 { start, len }))
        }
        TokKind::LBrace => {
            let mut fields = LinearGuard::new(
                CapVec::<GqlObjectField<'a>>::new(),
                move |v: CapVec<GqlObjectField<'a>>| with alloc = alloc { v.free() },
            );
            while lex.peek()?.kind != TokKind::RBrace {
                let (fname, fline) = lex.expect_name("input object field name")?;
                if fields.as_slice().iter().any(|f| f.name == fname) {
                    return Err(GqlError::DuplicateField {
                        type_name: TextHead::of("<input>"),
                        field_name: TextHead::of(fname),
                        line: fline,
                    });
                }
                lex.expect_punct(TokKind::Colon, "`:`")?;
                let value_idx = parse_value(lex, query, depth + 1, const_only)?;
                fields
                    .try_push(GqlObjectField { name: fname, value_idx, line: fline })?;
            }
            let _ = lex.next()?;
            let start = query.object_fields.len().try_u32().ok_or(GqlError::PoolOverflow)?;
            let len = fields.len().try_u32().ok_or(GqlError::PoolOverflow)?;
            query.object_fields.try_extend_from_slice(fields.as_slice())?;
            Ok(GqlValue::Object(SpanU32 { start, len }))
        }
        TokKind::Eof => Err(GqlError::UnexpectedEof { expected: "GraphQL value", line: tok.line }),
        other => Err(GqlError::UnexpectedToken {
            expected: "GraphQL value",
            found: TextHead::of(other.label()),
            line: tok.line,
        }),
    }
}

// ---------------------------------------------------------------------------
// 3. Strict Read-Only Validation + Comptime Struct Synthesis (`Type::struct_from`)
// ---------------------------------------------------------------------------

/// Pure read-only validation of `query` against `schema` without mutating any [`ComptimeTypeArena`].
pub fn validate_query<'s>(
    schema: &GqlSchema<'s>,
    query: &GqlQuery<'_>,
) -> Result<(), GqlError> using alloc: Alloc<'_> {
    let root_def = resolve_root_def(schema, query)?;

    // 1. Validate every variable's type, default value, and non-cyclic input structure.
    let mut active_inputs = LinearGuard::new(
        CapVec::<&'s str>::new(),
        move |v: CapVec<&'s str>| with alloc = alloc { v.free() },
    );
    for var in query.variables() {
        let base = base_type_in_pool(query.type_refs.as_slice(), var.ty).unwrap_or("");
        match schema.is_valid_input_named(base) {
            Some(true) => {}
            Some(false) => {
                return Err(GqlError::InvalidInputType {
                    type_name: TextHead::of(base),
                    context: TextHead::of(var.name),
                    line: var.line,
                });
            }
            None => {
                return Err(GqlError::UnknownType {
                    type_name: TextHead::of(base),
                    context: TextHead::of(var.name),
                    line: var.line,
                });
            }
        }
        check_input_type_acyclic(schema, base, &mut *active_inputs, 0)?;
        if let Some(def_idx) = var.default_value_idx {
            let def_val = query.value(def_idx).ok_or(GqlError::InvalidValueIndex(def_idx))?;
            validate_value_against_pool(
                schema,
                query,
                query.type_refs.as_slice(),
                "$variable",
                var.name,
                var.name,
                var.ty,
                false,
                def_val,
                var.line,
                0,
            )?;
        }
    }

    // 2. Validate entire selection tree before any arena mutation.
    validate_selection_set(schema, query, root_def, query.root_selections, query.root_line, 0)
}

/// Validates `query` against `schema` and synthesizes both `GqlVars` and `GqlResult` directly into
/// `arena` via [`Type::struct_from`]. On any validation error, `arena` is left completely untouched.
pub fn synthesize_query_types(
    arena: &mut ComptimeTypeArena,
    schema: &GqlSchema<'_>,
    query: &GqlQuery<'_>,
) -> Result<SynthesizedQueryTypes, GqlError> using alloc: Alloc<'_> {
    validate_query(schema, query)?;
    let root_def = resolve_root_def(schema, query)?;

    let vars_ty = synthesize_vars_struct(arena, schema, query)?;
    let vars_key = arena
        .get_synthesized_by_ty(vars_ty)
        .ok_or(TypeSynthesisError::NotAStruct { ty: vars_ty })?
        .key;

    let result_ty = synthesize_selection_struct(
        arena,
        schema,
        query,
        root_def,
        query.root_selections,
        query.root_line,
        gql_result_fn_key(),
        0,
    )?;
    let result_key = arena
        .get_synthesized_by_ty(result_ty)
        .ok_or(TypeSynthesisError::NotAStruct { ty: result_ty })?
        .key;

    Ok(SynthesizedQueryTypes { vars_ty, vars_key, result_ty, result_key })
}

fn resolve_root_def<'r, 's>(
    schema: &'r GqlSchema<'s>,
    query: &GqlQuery<'_>,
) -> Result<&'r GqlTypeDef<'s>, GqlError> {
    let root_name = schema.root_type_name(query.operation());
    match schema.find_type(root_name) {
        Some(def) if def.kind == GqlTypeKind::Object => Ok(def),
        Some(_) | None => Err(GqlError::MissingRootType {
            operation: query.operation(),
            expected_type: TextHead::of(root_name),
        }),
    }
}

fn check_input_type_acyclic<'s>(
    schema: &GqlSchema<'s>,
    name: &str,
    active: &mut CapVec<&'s str>,
    depth: usize,
) -> Result<(), GqlError> using alloc: Alloc<'_> {
    if depth >= MAX_NESTING_DEPTH {
        return Err(GqlError::NestingTooDeep { max: MAX_NESTING_DEPTH, line: 0 });
    }
    let Some(def) = schema.find_type(name) else {
        return Ok(());
    };
    if def.kind != GqlTypeKind::InputObject {
        return Ok(());
    }
    if active.as_slice().contains(&def.name) {
        return Err(GqlError::CyclicInputType { type_name: TextHead::of(def.name) });
    }
    active.try_push(def.name)?;
    for f in schema.fields_of(def) {
        if let Some(base) = schema.base_type_name(f.ty) {
            if let Err(err) = check_input_type_acyclic(schema, base, active, depth + 1) {
                let _ = active.pop();
                return Err(err);
            }
        }
    }
    let _ = active.pop();
    Ok(())
}

fn validate_selection_set<'s, 'q>(
    schema: &GqlSchema<'s>,
    query: &GqlQuery<'q>,
    parent_obj: &GqlTypeDef<'s>,
    selections_span: SpanU32,
    open_line: u32,
    depth: usize,
) -> Result<(), GqlError> using alloc: Alloc<'_> {
    if depth >= MAX_NESTING_DEPTH {
        return Err(GqlError::NestingTooDeep { max: MAX_NESTING_DEPTH, line: open_line });
    }
    let sels = query.selections_of(selections_span);
    if sels.is_empty() {
        return Err(GqlError::EmptySelectionSet {
            type_name: TextHead::of(parent_obj.name),
            line: open_line,
        });
    }

    let mut seen_keys = LinearGuard::new(
        CapVec::<&'q str>::new(),
        move |v: CapVec<&'q str>| with alloc = alloc { v.free() },
    );

    for sel in sels {
        let response_key = sel.response_key();
        if seen_keys.as_slice().contains(&response_key) {
            return Err(GqlError::DuplicateResponseKey {
                type_name: TextHead::of(parent_obj.name),
                key: TextHead::of(response_key),
                line: sel.line,
            });
        }
        seen_keys.try_push(response_key)?;

        validate_selection_directives(schema, query, sel)?;

        if sel.field_name == "__typename" {
            if let Some(bad_arg) = query.call_args_of(sel).first() {
                return Err(GqlError::UnknownArgument {
                    type_name: TextHead::of(parent_obj.name),
                    field_name: TextHead::of("__typename"),
                    arg_name: TextHead::of(bad_arg.name),
                    line: bad_arg.line,
                });
            }
            if sel.has_selection_set {
                return Err(GqlError::SelectionOnScalar {
                    type_name: TextHead::of(parent_obj.name),
                    field_name: TextHead::of("__typename"),
                    field_type: TextHead::of("String"),
                    line: sel.line,
                });
            }
            continue;
        }

        let Some(field_def) = schema.find_field(parent_obj, sel.field_name) else {
            return Err(GqlError::UnknownField {
                type_name: TextHead::of(parent_obj.name),
                field_name: TextHead::of(sel.field_name),
                line: sel.line,
            });
        };

        validate_field_call_args(schema, query, parent_obj.name, field_def, sel)?;

        let base_name = schema.base_type_name(field_def.ty).unwrap_or("");
        if let Some(scalar) = GqlScalar::from_name(base_name) {
            if sel.has_selection_set {
                return Err(GqlError::SelectionOnScalar {
                    type_name: TextHead::of(parent_obj.name),
                    field_name: TextHead::of(sel.field_name),
                    field_type: TextHead::of(scalar.as_str()),
                    line: sel.line,
                });
            }
        } else if let Some(target_def) = schema.find_type(base_name) {
            match target_def.kind {
                GqlTypeKind::Object => {
                    if !sel.has_selection_set {
                        return Err(GqlError::MissingSelectionSet {
                            type_name: TextHead::of(parent_obj.name),
                            field_name: TextHead::of(sel.field_name),
                            field_type: TextHead::of(target_def.name),
                            line: sel.line,
                        });
                    }
                    validate_selection_set(
                        schema,
                        query,
                        target_def,
                        sel.selections,
                        sel.line,
                        depth + 1,
                    )?;
                }
                GqlTypeKind::Enum | GqlTypeKind::Scalar => {
                    if sel.has_selection_set {
                        return Err(GqlError::SelectionOnScalar {
                            type_name: TextHead::of(parent_obj.name),
                            field_name: TextHead::of(sel.field_name),
                            field_type: TextHead::of(target_def.name),
                            line: sel.line,
                        });
                    }
                }
                GqlTypeKind::InputObject => {
                    return Err(GqlError::InvalidOutputType {
                        type_name: TextHead::of(target_def.name),
                        context: TextHead::of(sel.field_name),
                        line: sel.line,
                    });
                }
            }
        } else {
            return Err(GqlError::UnknownType {
                type_name: TextHead::of(base_name),
                context: TextHead::of(sel.field_name),
                line: sel.line,
            });
        }
    }
    Ok(())
}

fn validate_selection_directives<'s, 'q>(
    schema: &GqlSchema<'s>,
    query: &GqlQuery<'q>,
    sel: &GqlSelection<'q>,
) -> Result<(), GqlError> {
    const BOOL_NON_NULL_POOL: [GqlTypeNode<'static>; 2] =
        [GqlTypeNode::Named("Boolean"), GqlTypeNode::NonNull(GqlTypeRefId(0))];
    for dir in query.directives_of(sel) {
        let dname = if dir.is_skip { "@skip" } else { "@include" };
        let val = query.value(dir.if_value_idx).ok_or(GqlError::InvalidValueIndex(dir.if_value_idx))?;
        validate_value_against_pool(
            schema,
            query,
            &BOOL_NON_NULL_POOL,
            "@directive",
            dname,
            "if",
            GqlTypeRefId(1),
            false,
            val,
            dir.line,
            0,
        )?;
    }
    Ok(())
}

fn synthesize_vars_struct<'s, 'q>(
    arena: &mut ComptimeTypeArena,
    schema: &GqlSchema<'s>,
    query: &GqlQuery<'q>,
) -> Result<ComptimeType, GqlError> using alloc: Alloc<'_> {
    let vars = query.variables();
    let mut field_tys = LinearGuard::new(
        CapVec::<ComptimeType>::new(),
        move |v: CapVec<ComptimeType>| with alloc = alloc { v.free() },
    );
    let mut field_names = LinearGuard::new(
        CapVec::<&'q str>::new(),
        move |v: CapVec<&'q str>| with alloc = alloc { v.free() },
    );
    let mut active_inputs = LinearGuard::new(
        CapVec::<&'s str>::new(),
        move |v: CapVec<&'s str>| with alloc = alloc { v.free() },
    );

    for var in vars {
        let lowered = lower_input_type_ref(
            arena,
            schema,
            query.type_refs.as_slice(),
            var.ty,
            &mut *active_inputs,
            0,
        )?;
        field_tys.try_push(lowered)?;
        field_names.try_push(var.name)?;
    }

    build_struct_from_fields(
        arena,
        gql_vars_fn_key(),
        &[],
        field_names.as_slice(),
        field_tys.as_slice(),
    )
}

fn synthesize_selection_struct<'s, 'q>(
    arena: &mut ComptimeTypeArena,
    schema: &GqlSchema<'s>,
    query: &GqlQuery<'q>,
    parent_obj: &GqlTypeDef<'s>,
    selections_span: SpanU32,
    open_line: u32,
    fn_key: TypeKey,
    depth: usize,
) -> Result<ComptimeType, GqlError> using alloc: Alloc<'_> {
    if depth >= MAX_NESTING_DEPTH {
        return Err(GqlError::NestingTooDeep { max: MAX_NESTING_DEPTH, line: open_line });
    }
    let sels = query.selections_of(selections_span);
    let mut field_names = LinearGuard::new(
        CapVec::<&'q str>::new(),
        move |v: CapVec<&'q str>| with alloc = alloc { v.free() },
    );
    let mut field_tys = LinearGuard::new(
        CapVec::<ComptimeType>::new(),
        move |v: CapVec<ComptimeType>| with alloc = alloc { v.free() },
    );

    for sel in sels {
        let response_key = sel.response_key();
        let is_conditional = !sel.directives.is_empty();

        let field_ty = if sel.field_name == "__typename" {
            let str_ty = arena.named(gql_string_type_key(), "String")?;
            if is_conditional { Type::option_of(arena, str_ty)? } else { str_ty }
        } else {
            let field_def = schema.find_field(parent_obj, sel.field_name).ok_or(
                GqlError::UnknownField {
                    type_name: TextHead::of(parent_obj.name),
                    field_name: TextHead::of(sel.field_name),
                    line: sel.line,
                },
            )?;
            let base_name = schema.base_type_name(field_def.ty).unwrap_or("");
            let base_ty = if let Some(scalar) = GqlScalar::from_name(base_name) {
                lower_builtin_scalar(arena, scalar)?
            } else if let Some(target_def) = schema.find_type(base_name) {
                match target_def.kind {
                    GqlTypeKind::Object => synthesize_selection_struct(
                        arena,
                        schema,
                        query,
                        target_def,
                        sel.selections,
                        sel.line,
                        gql_selection_fn_key(),
                        depth + 1,
                    )?,
                    GqlTypeKind::Enum => {
                        arena.named(enum_type_key(schema, target_def), target_def.name)?
                    }
                    GqlTypeKind::Scalar => {
                        arena.named(custom_scalar_type_key(target_def.name), target_def.name)?
                    }
                    GqlTypeKind::InputObject => {
                        return Err(GqlError::InvalidOutputType {
                            type_name: TextHead::of(target_def.name),
                            context: TextHead::of(sel.field_name),
                            line: sel.line,
                        });
                    }
                }
            } else {
                return Err(GqlError::UnknownType {
                    type_name: TextHead::of(base_name),
                    context: TextHead::of(sel.field_name),
                    line: sel.line,
                });
            };

            let wrapped = wrap_output_type(
                arena,
                schema.type_refs.as_slice(),
                field_def.ty,
                base_ty,
                0,
            )?;
            if is_conditional && !matches!(arena.kind_of(wrapped), Some(TypeExprKind::OptionOf(_)))
            {
                Type::option_of(arena, wrapped)?
            } else {
                wrapped
            }
        };

        field_names.try_push(response_key)?;
        field_tys.try_push(field_ty)?;
    }

    let parent_arg_ty = arena.named(object_type_key(parent_obj.name), parent_obj.name)?;
    build_struct_from_fields(
        arena,
        fn_key,
        &[parent_arg_ty],
        field_names.as_slice(),
        field_tys.as_slice(),
    )
}

fn validate_field_call_args<'s, 'q>(
    schema: &GqlSchema<'s>,
    query: &GqlQuery<'q>,
    parent_type: &'s str,
    field_def: &GqlFieldDef<'s>,
    sel: &GqlSelection<'q>,
) -> Result<(), GqlError> {
    let decl_args = schema.args_of(field_def);
    let call_args = query.call_args_of(sel);

    for provided in call_args {
        let Some(decl) = decl_args.iter().find(|a| a.name == provided.name) else {
            return Err(GqlError::UnknownArgument {
                type_name: TextHead::of(parent_type),
                field_name: TextHead::of(field_def.name),
                arg_name: TextHead::of(provided.name),
                line: provided.line,
            });
        };
        let val = query.value(provided.value_idx).ok_or(GqlError::InvalidValueIndex(provided.value_idx))?;
        validate_value_against_pool(
            schema,
            query,
            schema.type_refs.as_slice(),
            parent_type,
            field_def.name,
            decl.name,
            decl.ty,
            decl.has_non_null_default,
            val,
            provided.line,
            0,
        )?;
    }

    for decl in decl_args {
        if schema.is_non_null(decl.ty) && !decl.has_non_null_default {
            let supplied = call_args.iter().any(|a| a.name == decl.name);
            if !supplied {
                return Err(GqlError::MissingRequiredArgument {
                    type_name: TextHead::of(parent_type),
                    field_name: TextHead::of(field_def.name),
                    arg_name: TextHead::of(decl.name),
                    line: sel.line,
                });
            }
        }
    }
    Ok(())
}

fn validate_value_against_pool<'s, 'q>(
    schema: &GqlSchema<'s>,
    query: &GqlQuery<'q>,
    expected_pool: &[GqlTypeNode<'_>],
    parent_type: &str,
    field_name: &str,
    arg_name: &str,
    expected_ty: GqlTypeRefId,
    location_has_non_null_default: bool,
    val: GqlValue<'q>,
    line: u32,
    depth: usize,
) -> Result<(), GqlError> {
    if depth >= MAX_NESTING_DEPTH {
        return Err(GqlError::NestingTooDeep { max: MAX_NESTING_DEPTH, line });
    }

    if let GqlValue::Var(var_name) = val {
        let Some(var_def) = query.find_variable(var_name) else {
            return Err(GqlError::UnknownVariable { var_name: TextHead::of(var_name), line });
        };
        let compatible = is_variable_usage_compatible(
            query.type_refs.as_slice(),
            var_def.ty,
            var_def.has_non_null_default,
            expected_pool,
            expected_ty,
            location_has_non_null_default,
        );
        if !compatible {
            return Err(GqlError::VariableTypeMismatch {
                var_name: TextHead::of(var_name),
                arg_name: TextHead::of(arg_name),
                expected: format_type_ref_head(expected_pool, expected_ty),
                found: format_type_ref_head(query.type_refs.as_slice(), var_def.ty),
                line,
            });
        }
        return Ok(());
    }

    let node = expected_pool.get(int::idx(expected_ty.0)).copied().ok_or(GqlError::InvalidTypeIndex(expected_ty))?;
    let inner_node = match node {
        GqlTypeNode::NonNull(inner) => {
            if matches!(val, GqlValue::Null) {
                return Err(GqlError::ArgumentTypeMismatch {
                    type_name: TextHead::of(parent_type),
                    field_name: TextHead::of(field_name),
                    arg_name: TextHead::of(arg_name),
                    expected: format_type_ref_head(expected_pool, expected_ty),
                    line,
                });
            }
            expected_pool.get(int::idx(inner.0)).copied().ok_or(GqlError::InvalidTypeIndex(inner))?
        }
        other => {
            if matches!(val, GqlValue::Null) {
                return Ok(());
            }
            other
        }
    };

    match inner_node {
        GqlTypeNode::List(elem_ty) => match val {
            GqlValue::List(span) => {
                for &elem in query.list_values(span) {
                    validate_value_against_pool(
                        schema,
                        query,
                        expected_pool,
                        parent_type,
                        field_name,
                        arg_name,
                        elem_ty,
                        false,
                        elem,
                        line,
                        depth + 1,
                    )?;
                }
                Ok(())
            }
            // GraphQL §3.11 singleton-list coercion: a non-null single value coerces to `[T]`.
            single => validate_value_against_pool(
                schema,
                query,
                expected_pool,
                parent_type,
                field_name,
                arg_name,
                elem_ty,
                false,
                single,
                line,
                depth + 1,
            ),
        },
        GqlTypeNode::Named(type_name) => {
            if let Some(scalar) = GqlScalar::from_name(type_name) {
                let ok = match scalar {
                    GqlScalar::Int => matches!(val, GqlValue::Int(n) if i32::try_from(n).is_ok()),
                    GqlScalar::Float => matches!(val, GqlValue::Float(_) | GqlValue::Int(_)),
                    GqlScalar::String => matches!(val, GqlValue::String(_)),
                    GqlScalar::Boolean => matches!(val, GqlValue::Bool(_)),
                    GqlScalar::Id => matches!(val, GqlValue::String(_) | GqlValue::Int(_)),
                };
                if ok {
                    return Ok(());
                }
                return Err(GqlError::ArgumentTypeMismatch {
                    type_name: TextHead::of(parent_type),
                    field_name: TextHead::of(field_name),
                    arg_name: TextHead::of(arg_name),
                    expected: format_type_ref_head(expected_pool, expected_ty),
                    line,
                });
            }
            let Some(def) = schema.find_type(type_name) else {
                return Err(GqlError::UnknownType {
                    type_name: TextHead::of(type_name),
                    context: TextHead::of(arg_name),
                    line,
                });
            };
            match def.kind {
                GqlTypeKind::Enum => match val {
                    GqlValue::Enum(ev) if schema.enum_values_of(def).contains(&ev) => Ok(()),
                    GqlValue::Enum(_)
                    | GqlValue::Var(_)
                    | GqlValue::Int(_)
                    | GqlValue::Float(_)
                    | GqlValue::String(_)
                    | GqlValue::Bool(_)
                    | GqlValue::Null
                    | GqlValue::List(_)
                    | GqlValue::Object(_) => Err(GqlError::ArgumentTypeMismatch {
                        type_name: TextHead::of(parent_type),
                        field_name: TextHead::of(field_name),
                        arg_name: TextHead::of(arg_name),
                        expected: format_type_ref_head(expected_pool, expected_ty),
                        line,
                    }),
                },
                GqlTypeKind::Scalar => Ok(()),
                GqlTypeKind::InputObject => {
                    let GqlValue::Object(obj_span) = val else {
                        return Err(GqlError::ArgumentTypeMismatch {
                            type_name: TextHead::of(parent_type),
                            field_name: TextHead::of(field_name),
                            arg_name: TextHead::of(arg_name),
                            expected: format_type_ref_head(expected_pool, expected_ty),
                            line,
                        });
                    };
                    let provided_fields = query.object_fields(obj_span);
                    let decl_fields = schema.fields_of(def);
                    for pf in provided_fields {
                        let Some(df) = decl_fields.iter().find(|f| f.name == pf.name) else {
                            return Err(GqlError::UnknownField {
                                type_name: TextHead::of(def.name),
                                field_name: TextHead::of(pf.name),
                                line: pf.line,
                            });
                        };
                        let fv = query.value(pf.value_idx).ok_or(GqlError::InvalidValueIndex(pf.value_idx))?;
                        validate_value_against_pool(
                            schema,
                            query,
                            schema.type_refs.as_slice(),
                            def.name,
                            df.name,
                            df.name,
                            df.ty,
                            df.has_non_null_default,
                            fv,
                            pf.line,
                            depth + 1,
                        )?;
                    }
                    for df in decl_fields {
                        if schema.is_non_null(df.ty)
                            && !df.has_non_null_default
                            && !provided_fields.iter().any(|pf| pf.name == df.name)
                        {
                            return Err(GqlError::MissingRequiredArgument {
                                type_name: TextHead::of(def.name),
                                field_name: TextHead::of(field_name),
                                arg_name: TextHead::of(df.name),
                                line,
                            });
                        }
                    }
                    Ok(())
                }
                GqlTypeKind::Object => Err(GqlError::InvalidInputType {
                    type_name: TextHead::of(def.name),
                    context: TextHead::of(arg_name),
                    line,
                }),
            }
        }
        GqlTypeNode::NonNull(_) => Err(GqlError::DoubleNonNull { line }),
    }
}

/// GraphQL specification §5.8.5 (`IsVariableUsageAllowed` + `AreTypesCompatible`).
fn is_variable_usage_compatible(
    var_pool: &[GqlTypeNode<'_>],
    var_ty: GqlTypeRefId,
    var_has_non_null_default: bool,
    loc_pool: &[GqlTypeNode<'_>],
    loc_ty: GqlTypeRefId,
    loc_has_non_null_default: bool,
) -> bool {
    let Some(loc_node) = loc_pool.get(int::idx(loc_ty.0)).copied() else {
        return false;
    };
    let Some(var_node) = var_pool.get(int::idx(var_ty.0)).copied() else {
        return false;
    };
    if let GqlTypeNode::NonNull(loc_inner) = loc_node {
        if !matches!(var_node, GqlTypeNode::NonNull(_)) {
            if !var_has_non_null_default && !loc_has_non_null_default {
                return false;
            }
            return are_types_compatible(var_pool, var_ty, loc_pool, loc_inner, 0);
        }
    }
    are_types_compatible(var_pool, var_ty, loc_pool, loc_ty, 0)
}

fn are_types_compatible(
    var_pool: &[GqlTypeNode<'_>],
    var_ty: GqlTypeRefId,
    loc_pool: &[GqlTypeNode<'_>],
    loc_ty: GqlTypeRefId,
    depth: usize,
) -> bool {
    if depth >= MAX_NESTING_DEPTH {
        return false;
    }
    let Some(var_node) = var_pool.get(int::idx(var_ty.0)).copied() else {
        return false;
    };
    let Some(loc_node) = loc_pool.get(int::idx(loc_ty.0)).copied() else {
        return false;
    };
    match loc_node {
        GqlTypeNode::NonNull(loc_inner) => match var_node {
            GqlTypeNode::NonNull(var_inner) => {
                are_types_compatible(var_pool, var_inner, loc_pool, loc_inner, depth + 1)
            }
            GqlTypeNode::Named(_) | GqlTypeNode::List(_) => false,
        },
        GqlTypeNode::List(loc_elem) => match var_node {
            GqlTypeNode::NonNull(var_inner) => {
                are_types_compatible(var_pool, var_inner, loc_pool, loc_ty, depth + 1)
            }
            GqlTypeNode::List(var_elem) => {
                are_types_compatible(var_pool, var_elem, loc_pool, loc_elem, depth + 1)
            }
            GqlTypeNode::Named(_) => false,
        },
        GqlTypeNode::Named(loc_name) => match var_node {
            GqlTypeNode::NonNull(var_inner) => {
                are_types_compatible(var_pool, var_inner, loc_pool, loc_ty, depth + 1)
            }
            GqlTypeNode::Named(var_name) => var_name == loc_name,
            GqlTypeNode::List(_) => false,
        },
    }
}

// ---------------------------------------------------------------------------
// Type lowering into `ComptimeTypeArena` via `Type::*`
// ---------------------------------------------------------------------------

fn lower_builtin_scalar(
    arena: &mut ComptimeTypeArena,
    scalar: GqlScalar,
) -> Result<ComptimeType, GqlError> using alloc: Alloc<'_> {
    let ty = match scalar {
        GqlScalar::Int => arena.prim(PrimType::I32)?,
        GqlScalar::Float => arena.prim(PrimType::F64)?,
        GqlScalar::String | GqlScalar::Id => arena.named(gql_string_type_key(), "String")?,
        GqlScalar::Boolean => arena.prim(PrimType::Bool)?,
    };
    Ok(ty)
}

fn wrap_output_type(
    arena: &mut ComptimeTypeArena,
    pool: &[GqlTypeNode<'_>],
    id: GqlTypeRefId,
    base: ComptimeType,
    depth: usize,
) -> Result<ComptimeType, GqlError> using alloc: Alloc<'_> {
    if depth >= MAX_NESTING_DEPTH {
        return Err(GqlError::NestingTooDeep { max: MAX_NESTING_DEPTH, line: 0 });
    }
    let node = pool.get(int::idx(id.0)).copied().ok_or(GqlError::InvalidTypeIndex(id))?;
    match node {
        GqlTypeNode::NonNull(inner) => wrap_output_non_null(arena, pool, inner, base, depth + 1),
        GqlTypeNode::List(_) | GqlTypeNode::Named(_) => {
            let inner_ty = wrap_output_non_null(arena, pool, id, base, depth + 1)?;
            Ok(Type::option_of(arena, inner_ty)?)
        }
    }
}

fn wrap_output_non_null(
    arena: &mut ComptimeTypeArena,
    pool: &[GqlTypeNode<'_>],
    id: GqlTypeRefId,
    base: ComptimeType,
    depth: usize,
) -> Result<ComptimeType, GqlError> using alloc: Alloc<'_> {
    if depth >= MAX_NESTING_DEPTH {
        return Err(GqlError::NestingTooDeep { max: MAX_NESTING_DEPTH, line: 0 });
    }
    let node = pool.get(int::idx(id.0)).copied().ok_or(GqlError::InvalidTypeIndex(id))?;
    match node {
        GqlTypeNode::Named(_) => Ok(base),
        GqlTypeNode::List(elem) => {
            let elem_ty = wrap_output_type(arena, pool, elem, base, depth + 1)?;
            Ok(Type::vec_of(arena, elem_ty)?)
        }
        GqlTypeNode::NonNull(inner) => wrap_output_non_null(arena, pool, inner, base, depth + 1),
    }
}

fn lower_input_type_ref<'s, 'p>(
    arena: &mut ComptimeTypeArena,
    schema: &GqlSchema<'s>,
    pool: &[GqlTypeNode<'p>],
    id: GqlTypeRefId,
    active_inputs: &mut CapVec<&'s str>,
    depth: usize,
) -> Result<ComptimeType, GqlError> using alloc: Alloc<'_> {
    if depth >= MAX_NESTING_DEPTH {
        return Err(GqlError::NestingTooDeep { max: MAX_NESTING_DEPTH, line: 0 });
    }
    let node = pool.get(int::idx(id.0)).copied().ok_or(GqlError::InvalidTypeIndex(id))?;
    match node {
        GqlTypeNode::NonNull(inner) => {
            lower_input_non_null(arena, schema, pool, inner, active_inputs, depth + 1)
        }
        GqlTypeNode::List(_) | GqlTypeNode::Named(_) => {
            let inner = lower_input_non_null(arena, schema, pool, id, active_inputs, depth + 1)?;
            Ok(Type::option_of(arena, inner)?)
        }
    }
}

fn lower_input_non_null<'s, 'p>(
    arena: &mut ComptimeTypeArena,
    schema: &GqlSchema<'s>,
    pool: &[GqlTypeNode<'p>],
    id: GqlTypeRefId,
    active_inputs: &mut CapVec<&'s str>,
    depth: usize,
) -> Result<ComptimeType, GqlError> using alloc: Alloc<'_> {
    if depth >= MAX_NESTING_DEPTH {
        return Err(GqlError::NestingTooDeep { max: MAX_NESTING_DEPTH, line: 0 });
    }
    let node = pool.get(int::idx(id.0)).copied().ok_or(GqlError::InvalidTypeIndex(id))?;
    match node {
        GqlTypeNode::List(elem) => {
            let elem_ty =
                lower_input_type_ref(arena, schema, pool, elem, active_inputs, depth + 1)?;
            Ok(Type::vec_of(arena, elem_ty)?)
        }
        GqlTypeNode::NonNull(inner) => {
            lower_input_non_null(arena, schema, pool, inner, active_inputs, depth + 1)
        }
        GqlTypeNode::Named(name) => {
            if let Some(scalar) = GqlScalar::from_name(name) {
                return lower_builtin_scalar(arena, scalar);
            }
            let Some(def) = schema.find_type(name) else {
                return Err(GqlError::UnknownType {
                    type_name: TextHead::of(name),
                    context: TextHead::of("<input>"),
                    line: 0,
                });
            };
            match def.kind {
                GqlTypeKind::Enum => Ok(arena.named(enum_type_key(schema, def), def.name)?),
                GqlTypeKind::Scalar => Ok(arena.named(custom_scalar_type_key(def.name), def.name)?),
                GqlTypeKind::InputObject => {
                    if active_inputs.as_slice().contains(&def.name) {
                        return Err(GqlError::CyclicInputType { type_name: TextHead::of(def.name) });
                    }
                    active_inputs.try_push(def.name)?;
                    let res = synthesize_input_object(arena, schema, def, active_inputs, depth + 1);
                    let _ = active_inputs.pop();
                    res
                }
                GqlTypeKind::Object => Err(GqlError::InvalidInputType {
                    type_name: TextHead::of(def.name),
                    context: TextHead::of("<input>"),
                    line: def.line,
                }),
            }
        }
    }
}

fn synthesize_input_object<'s>(
    arena: &mut ComptimeTypeArena,
    schema: &GqlSchema<'s>,
    def: &GqlTypeDef<'s>,
    active_inputs: &mut CapVec<&'s str>,
    depth: usize,
) -> Result<ComptimeType, GqlError> using alloc: Alloc<'_> {
    let fields = schema.fields_of(def);
    let mut field_names = LinearGuard::new(
        CapVec::<&'s str>::new(),
        move |v: CapVec<&'s str>| with alloc = alloc { v.free() },
    );
    let mut field_tys = LinearGuard::new(
        CapVec::<ComptimeType>::new(),
        move |v: CapVec<ComptimeType>| with alloc = alloc { v.free() },
    );

    for f in fields {
        let fty = lower_input_type_ref(
            arena,
            schema,
            schema.type_refs.as_slice(),
            f.ty,
            active_inputs,
            depth + 1,
        )?;
        field_names.try_push(f.name)?;
        field_tys.try_push(fty)?;
    }

    let input_arg_ty = arena.named(object_type_key(def.name), def.name)?;
    build_struct_from_fields(
        arena,
        gql_input_fn_key(),
        &[input_arg_ty],
        field_names.as_slice(),
        field_tys.as_slice(),
    )
}

fn build_struct_from_fields(
    arena: &mut ComptimeTypeArena,
    fn_key: TypeKey,
    arg_types: &[ComptimeType],
    names: &[&str],
    tys: &[ComptimeType],
) -> Result<ComptimeType, GqlError> using alloc: Alloc<'_> {
    let mut escaped_buf = LinearGuard::new(
        CapVec::<u8>::new(),
        move |v: CapVec<u8>| with alloc = alloc { v.free() },
    );
    let mut escaped_ranges = LinearGuard::new(
        CapVec::<Option<(usize, usize)>>::new(),
        move |v: CapVec<Option<(usize, usize)>>| with alloc = alloc { v.free() },
    );

    for &name in names {
        if needs_raw_escape(name) {
            let lo = escaped_buf.len();
            escaped_buf.try_extend_from_slice(b"r#")?;
            escaped_buf.try_extend_from_slice(name.as_bytes())?;
            let hi = escaped_buf.len();
            escaped_ranges.try_push(Some((lo, hi)))?;
        } else {
            escaped_ranges.try_push(None)?;
        }
    }

    let mut descs = LinearGuard::new(
        CapVec::<StructFieldDesc<'_>>::new(),
        move |v: CapVec<StructFieldDesc<'_>>| with alloc = alloc { v.free() },
    );

    for (i, (&orig_name, &ty)) in names.iter().zip(tys.iter()).enumerate() {
        let final_name = match escaped_ranges.as_slice().get(i).copied().flatten() {
            Some((lo, hi)) => escaped_buf
                .as_slice()
                .get(lo..hi)
                .and_then(|bytes| core::str::from_utf8(bytes).ok())
                .unwrap_or(orig_name),
            None => orig_name,
        };
        descs
            .try_push(StructFieldDesc::new(final_name, ty, FieldVis::Pub))?;
    }

    Ok(Type::struct_from(
        arena,
        fn_key,
        arg_types,
        StructDesc::with_repr(descs.as_slice(), StructRepr::Rust),
    )?)
}

#[inline]
fn needs_raw_escape(name: &str) -> bool {
    is_rust_keyword(name) && !matches!(name, "crate" | "self" | "Self" | "super" | "_")
}

// ---------------------------------------------------------------------------
// Structural formatter & content-key helpers
// ---------------------------------------------------------------------------

/// Formats a synthesized [`ComptimeType`] into `out`, expanding nested synthesized structs inline
/// (e.g. `{ user: Option<{ name: String, email: Option<String>, posts: Vec<{ title: String }> }> }`).
pub fn format_synthesized_type(
    arena: &ComptimeTypeArena,
    ty: ComptimeType,
    out: &mut CapVec<u8>,
) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
    format_synthesized_bounded(arena, ty, out, 0)
}

fn format_synthesized_bounded(
    arena: &ComptimeTypeArena,
    ty: ComptimeType,
    out: &mut CapVec<u8>,
    depth: usize,
) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
    if depth >= MAX_NESTING_DEPTH {
        return out.try_extend_from_slice(b"...");
    }
    let Some(kind) = arena.kind_of(ty) else {
        return out.try_extend_from_slice(b"<unknown>");
    };
    match kind {
        TypeExprKind::Primitive(p) => out.try_extend_from_slice(p.as_str().as_bytes()),
        TypeExprKind::Named { name, .. } => {
            out.try_extend_from_slice(arena.str_at(name).as_bytes())
        }
        TypeExprKind::OptionOf(inner) => {
            out.try_extend_from_slice(b"Option<")?;
            format_synthesized_bounded(arena, inner, out, depth + 1)?;
            out.try_extend_from_slice(b">")
        }
        TypeExprKind::VecOf(inner) => {
            out.try_extend_from_slice(b"Vec<")?;
            format_synthesized_bounded(arena, inner, out, depth + 1)?;
            out.try_extend_from_slice(b">")
        }
        TypeExprKind::SliceOf(inner) => {
            out.try_extend_from_slice(b"[")?;
            format_synthesized_bounded(arena, inner, out, depth + 1)?;
            out.try_extend_from_slice(b"]")
        }
        TypeExprKind::RefOf { mutable, inner } => {
            out.try_extend_from_slice(if mutable { b"&mut " } else { b"&" })?;
            format_synthesized_bounded(arena, inner, out, depth + 1)
        }
        TypeExprKind::ArrayOf { .. } | TypeExprKind::GenericApp { .. } => {
            arena.format_type_name(ty, out)
        }
        TypeExprKind::Synthesized(key) => {
            let Some(entry) = arena.get_synthesized(key) else {
                return out.try_extend_from_slice(b"<missing-synth>");
            };
            let fields = arena.synthesized_fields(entry);
            if fields.is_empty() {
                return out.try_extend_from_slice(b"{}");
            }
            out.try_extend_from_slice(b"{ ")?;
            for (i, field) in fields.iter().enumerate() {
                if i > 0 {
                    out.try_extend_from_slice(b", ")?;
                }
                out.try_extend_from_slice(arena.str_at(field.name).as_bytes())?;
                out.try_extend_from_slice(b": ")?;
                format_synthesized_bounded(arena, field.ty, out, depth + 1)?;
            }
            out.try_extend_from_slice(b" }")
        }
        TypeExprKind::PendingSelf(_) => out.try_extend_from_slice(b"<pending>"),
    }
}

fn base_type_in_pool<'a>(pool: &[GqlTypeNode<'a>], mut id: GqlTypeRefId) -> Option<&'a str> {
    for _ in 0..=MAX_NESTING_DEPTH {
        match pool.get(int::idx(id.0)).copied()? {
            GqlTypeNode::Named(name) => return Some(name),
            GqlTypeNode::NonNull(inner) | GqlTypeNode::List(inner) => id = inner,
        }
    }
    None
}

fn format_type_ref_head(pool: &[GqlTypeNode<'_>], id: GqlTypeRefId) -> TextHead<64> {
    let mut buf = [0u8; 64];
    let mut len = 0usize;
    write_type_ref_buf(pool, id, &mut buf, &mut len, 0);
    let s = core::str::from_utf8(buf.get(..len).unwrap_or(&[])).unwrap_or("?");
    TextHead::of(s)
}

fn write_type_ref_buf(
    pool: &[GqlTypeNode<'_>],
    id: GqlTypeRefId,
    buf: &mut [u8; 64],
    len: &mut usize,
    depth: usize,
) {
    if depth >= MAX_NESTING_DEPTH {
        return;
    }
    let Some(node) = pool.get(int::idx(id.0)).copied() else {
        return;
    };
    match node {
        GqlTypeNode::Named(name) => push_stack_bytes(buf, len, name.as_bytes()),
        GqlTypeNode::List(inner) => {
            push_stack_bytes(buf, len, b"[");
            write_type_ref_buf(pool, inner, buf, len, depth + 1);
            push_stack_bytes(buf, len, b"]");
        }
        GqlTypeNode::NonNull(inner) => {
            write_type_ref_buf(pool, inner, buf, len, depth + 1);
            push_stack_bytes(buf, len, b"!");
        }
    }
}

fn push_stack_bytes(buf: &mut [u8; 64], len: &mut usize, bytes: &[u8]) {
    let avail = buf.len().saturating_sub(*len);
    let take = bytes.len().min(avail);
    if take > 0 {
        if let (Some(dst), Some(src)) = (buf.get_mut(*len..*len + take), bytes.get(..take)) {
            dst.copy_from_slice(src);
            *len += take;
        }
    }
}

fn hash_str(h: &mut Hasher, s: &str) {
    h.update(&Cast::<usize, u64>::widen(s.len()).to_le_bytes()).update(s.as_bytes());
}

fn hash_type_ref(h: &mut Hasher, pool: &[GqlTypeNode<'_>], id: GqlTypeRefId, depth: usize) {
    if depth >= MAX_NESTING_DEPTH {
        h.update(&[0xFF]);
        return;
    }
    let Some(node) = pool.get(int::idx(id.0)).copied() else {
        h.update(&[0xFE]);
        return;
    };
    match node {
        GqlTypeNode::Named(name) => {
            h.update(&[0]);
            hash_str(h, name);
        }
        GqlTypeNode::NonNull(inner) => {
            h.update(&[1]);
            hash_type_ref(h, pool, inner, depth + 1);
        }
        GqlTypeNode::List(inner) => {
            h.update(&[2]);
            hash_type_ref(h, pool, inner, depth + 1);
        }
    }
}

fn enum_type_key<'a>(schema: &GqlSchema<'a>, def: &GqlTypeDef<'a>) -> TypeKey {
    let mut h = Hasher::new(ENUM_KEY_DOMAIN);
    hash_str(&mut h, def.name);
    let vals = schema.enum_values_of(def);
    h.update(&Cast::<usize, u64>::widen(vals.len()).to_le_bytes());
    for v in vals {
        hash_str(&mut h, v);
    }
    TypeKey(h.finish().0)
}

fn custom_scalar_type_key(name: &str) -> TypeKey {
    let mut h = Hasher::new(SCALAR_KEY_DOMAIN);
    hash_str(&mut h, name);
    TypeKey(h.finish().0)
}

fn object_type_key(name: &str) -> TypeKey {
    let mut h = Hasher::new(OBJECT_KEY_DOMAIN);
    hash_str(&mut h, name);
    TypeKey(h.finish().0)
}

// ---------------------------------------------------------------------------
// Unit tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    const DEMO_SCHEMA: &str = r#"
        # gql.tada-style demo schema
        enum Role {
            ADMIN
            USER
        }

        input UserFilter {
            role: Role
            min_posts: Int = 0
            tags: [String!]
        }

        type Post {
            id: Int!
            title: String!
            published: Boolean!
            rating: Float
        }

        type User {
            id: Int!
            name: String!
            email: String
            role: Role!
            posts: [Post!]!
            type: String!
        }

        type Query {
            user(id: Int!, include_drafts: Boolean = false): User
            users(filter: UserFilter!): [User!]!
        }

        type Mutation {
            renameUser(id: Int!, name: String!): User!
        }
    "#;

    fn test_alloc() -> Alloc<'static> {
        blaze_own::testing::heap().alloc()
    }

    fn format_to_str<'a>(
        arena: &ComptimeTypeArena,
        ty: ComptimeType,
        buf: &'a mut CapVec<u8>,
    ) -> &'a str using alloc: Alloc<'_> {
        buf.clear();
        format_synthesized_type(arena, ty, buf).expect("format_synthesized_type");
        core::str::from_utf8(buf.as_slice()).expect("utf8")
    }

    #[test]
    fn gql_tada_nested_query_synthesizes_vars_and_result_and_hits_cache() {
        let alloc = test_alloc();
        with alloc = alloc {
            let schema = parse_schema(DEMO_SCHEMA).expect("parse_schema");
            let q1_src = r#"
                query GetUser($id: Int!) {
                    user(id: $id) {
                        name
                        email
                        posts {
                            title
                        }
                    }
                }
            "#;
            let q1 = parse_query(q1_src).expect("parse_query q1");

            let mut arena = ComptimeTypeArena::new();
            let synth1 = synthesize_query_types(&mut arena, &schema, &q1).expect("synth q1");

            // 4 newly synthesized structs: GqlVars, Post selection, User selection, GqlResult.
            assert_eq!(arena.cache_misses(), 4);
            assert_eq!(arena.cache_hits(), 0);

            // Verify GqlVars == `{ id: i32 }`.
            let vars_entry = arena.get_synthesized(synth1.vars_key).expect("vars entry");
            let vars_fields = arena.synthesized_fields(vars_entry);
            assert_eq!(vars_fields.len(), 1);
            assert_eq!(arena.str_at(vars_fields[0].name), "id");
            assert_eq!(vars_fields[0].vis, FieldVis::Pub);
            assert_eq!(arena.kind_of(vars_fields[0].ty), Some(TypeExprKind::Primitive(PrimType::I32)));

            // Verify GqlResult == `{ user: Option<{ name: String, email: Option<String>, posts: Vec<{ title: String }> }> }`.
            let res_entry = arena.get_synthesized(synth1.result_key).expect("result entry");
            let res_fields = arena.synthesized_fields(res_entry);
            assert_eq!(res_fields.len(), 1);
            assert_eq!(arena.str_at(res_fields[0].name), "user");

            let Some(TypeExprKind::OptionOf(user_ty)) = arena.kind_of(res_fields[0].ty) else {
                panic!("expected Option<UserSelection>");
            };
            let user_entry = arena.get_synthesized_by_ty(user_ty).expect("user selection struct");
            let user_fields = arena.synthesized_fields(user_entry);
            assert_eq!(user_fields.len(), 3);
            assert_eq!(arena.str_at(user_fields[0].name), "name");
            assert_eq!(arena.str_at(user_fields[1].name), "email");
            assert_eq!(arena.str_at(user_fields[2].name), "posts");

            let Some(TypeExprKind::VecOf(post_ty)) = arena.kind_of(user_fields[2].ty) else {
                panic!("expected Vec<PostSelection>");
            };
            let post_entry = arena.get_synthesized_by_ty(post_ty).expect("post selection struct");
            let post_fields = arena.synthesized_fields(post_entry);
            assert_eq!(post_fields.len(), 1);
            assert_eq!(arena.str_at(post_fields[0].name), "title");

            let mut buf = CapVec::<u8>::new();
            assert_eq!(format_to_str(&arena, synth1.vars_ty, &mut buf), "{ id: i32 }");
            assert_eq!(
                format_to_str(&arena, synth1.result_ty, &mut buf),
                "{ user: Option<{ name: String, email: Option<String>, posts: Vec<{ title: String }> }> }"
            );

            // Round-trip determinism: identical query (with different whitespace/comments) hits
            // the SynthesizedStructKey cache on ALL 4 structs (Rule 23).
            let q1_reformatted =
                "query ($id: Int!) { # comment\n user(id: $id) { name, email, posts { title } } }";
            let q1_dup = parse_query(q1_reformatted).expect("parse_query dup");
            let synth2 = synthesize_query_types(&mut arena, &schema, &q1_dup).expect("synth dup");

            assert_eq!(synth2.vars_key, synth1.vars_key);
            assert_eq!(synth2.result_key, synth1.result_key);
            assert_eq!(synth2.vars_ty, synth1.vars_ty);
            assert_eq!(synth2.result_ty, synth1.result_ty);
            assert_eq!(arena.cache_misses(), 4);
            assert_eq!(arena.cache_hits(), 4);

            // Adding one field (`id`) changes `GqlResult`'s SynthesizedStructKey while reusing
            // cached `GqlVars` and unchanged `Post { title }` sub-selection!
            let q3 = parse_query(
                "query ($id: Int!) { user(id: $id) { id name email posts { title } } }",
            )
            .expect("parse_query q3");
            let synth3 = synthesize_query_types(&mut arena, &schema, &q3).expect("synth q3");
            assert_eq!(synth3.vars_key, synth1.vars_key);
            assert_ne!(synth3.result_key, synth1.result_key);
            assert_eq!(arena.cache_misses(), 6);
            assert_eq!(arena.cache_hits(), 6);
            assert_eq!(
                format_to_str(&arena, synth3.result_ty, &mut buf),
                "{ user: Option<{ id: i32, name: String, email: Option<String>, posts: Vec<{ title: String }> }> }"
            );

            buf.drop_with(alloc);
            q3.drop_with(alloc);
            q1_dup.drop_with(alloc);
            q1.drop_with(alloc);
            schema.drop_with(alloc);
            arena.drop_with(alloc);
        }
    }

    #[test]
    fn field_alias_directives_keyword_escape_input_object_and_mutation_synthesis() {
        let alloc = test_alloc();
        with alloc = alloc {
            let schema = parse_schema(DEMO_SCHEMA).expect("parse_schema");
            let mut arena = ComptimeTypeArena::new();
            let mut buf = CapVec::<u8>::new();

            // Field alias (`authorName: name`), `__typename`, `@skip(if: $hide)`, and keyword `type` -> `r#type`.
            let q_alias = parse_query(
                "query ($hide: Boolean!) { user(id: 7, include_drafts: true) { __typename authorName: name @skip(if: $hide) role type } }",
            )
            .expect("parse alias query");
            let s_alias = synthesize_query_types(&mut arena, &schema, &q_alias).expect("synth alias");
            assert_eq!(format_to_str(&arena, s_alias.vars_ty, &mut buf), "{ hide: bool }");
            assert_eq!(
                format_to_str(&arena, s_alias.result_ty, &mut buf),
                "{ user: Option<{ __typename: String, authorName: Option<String>, role: Role, r#type: String }> }"
            );

            // Input object variable (`$filter: UserFilter!`) + singleton list coercion (`tags: "rust"`).
            let q_input = parse_query(
                "query ($filter: UserFilter!) { users(filter: $filter) { name } }",
            )
            .expect("parse input query");
            let s_input = synthesize_query_types(&mut arena, &schema, &q_input).expect("synth input");
            assert_eq!(
                format_to_str(&arena, s_input.vars_ty, &mut buf),
                "{ filter: { role: Option<Role>, min_posts: Option<i32>, tags: Option<Vec<String>> } }"
            );
            assert_eq!(
                format_to_str(&arena, s_input.result_ty, &mut buf),
                "{ users: Vec<{ name: String }> }"
            );

            let q_singleton =
                parse_query(r#"query { users(filter: { tags: "rust" }) { name } }"#).unwrap();
            assert!(validate_query(&schema, &q_singleton).is_ok());

            // Non-null default on nullable variable (`$id: Int = 5`) satisfies `id: Int!`.
            let q_var_def =
                parse_query("query ($id: Int = 5) { user(id: $id) { name } }").unwrap();
            assert!(validate_query(&schema, &q_var_def).is_ok());

            // Mutation with inline literal + variable.
            let q_mut = parse_query(
                "mutation Rename($name: String!) { renamed: renameUser(id: 42, name: $name) { id name } }",
            )
            .expect("parse mutation");
            let s_mut = synthesize_query_types(&mut arena, &schema, &q_mut).expect("synth mutation");
            assert_eq!(format_to_str(&arena, s_mut.vars_ty, &mut buf), "{ name: String }");
            assert_eq!(
                format_to_str(&arena, s_mut.result_ty, &mut buf),
                "{ renamed: { id: i32, name: String } }"
            );

            buf.drop_with(alloc);
            q_mut.drop_with(alloc);
            q_var_def.drop_with(alloc);
            q_singleton.drop_with(alloc);
            q_input.drop_with(alloc);
            q_alias.drop_with(alloc);
            schema.drop_with(alloc);
            arena.drop_with(alloc);
        }
    }

    #[test]
    fn list_nullability_matrix_synthesizes_exact_option_and_vec_nesting() {
        let alloc = test_alloc();
        with alloc = alloc {
            let sdl = r#"
                type Query {
                    a: [Int!]!
                    b: [Int]!
                    c: [Int!]
                    d: [Int]
                }
            "#;
            let schema = parse_schema(sdl).expect("parse_schema");
            let query = parse_query("{ a b c d }").expect("parse_query");
            let mut arena = ComptimeTypeArena::new();
            let synth = synthesize_query_types(&mut arena, &schema, &query).expect("synth");
            let mut buf = CapVec::<u8>::new();
            assert_eq!(
                format_to_str(&arena, synth.result_ty, &mut buf),
                "{ a: Vec<i32>, b: Vec<Option<i32>>, c: Option<Vec<i32>>, d: Option<Vec<Option<i32>>> }"
            );
            buf.drop_with(alloc);
            query.drop_with(alloc);
            schema.drop_with(alloc);
            arena.drop_with(alloc);
        }
    }

    #[test]
    fn rejects_invalid_queries_without_mutating_arena() {
        let alloc = test_alloc();
        with alloc = alloc {
            let schema = parse_schema(DEMO_SCHEMA).expect("parse_schema");
            let mut arena = ComptimeTypeArena::new();

            // 1. Unknown field (`age` on `User`).
            let q_unknown = parse_query("query ($id: Int!) { user(id: $id) { age } }").unwrap();
            let err = synthesize_query_types(&mut arena, &schema, &q_unknown).unwrap_err();
            assert!(
                matches!(
                    err,
                    GqlError::UnknownField { type_name, field_name, .. }
                        if type_name.kept() == "User" && field_name.kept() == "age"
                ),
                "unexpected error: {err:?}"
            );
            // Arena stayed completely untouched on validation failure!
            assert_eq!(arena.synthesized_count(), 0);
            assert_eq!(arena.cache_misses(), 0);
            q_unknown.drop_with(alloc);

            // 2. Missing required non-null argument (`id` on `Query.user`).
            let q_missing_arg = parse_query("query { user { name } }").unwrap();
            let err = synthesize_query_types(&mut arena, &schema, &q_missing_arg).unwrap_err();
            assert!(
                matches!(
                    err,
                    GqlError::MissingRequiredArgument { type_name, field_name, arg_name, .. }
                        if type_name.kept() == "Query"
                            && field_name.kept() == "user"
                            && arg_name.kept() == "id"
                ),
                "unexpected error: {err:?}"
            );
            q_missing_arg.drop_with(alloc);

            // 3. Wrong variable type (`$id: String!` passed to `id: Int!`).
            let q_bad_var = parse_query("query ($id: String!) { user(id: $id) { name } }").unwrap();
            let err = synthesize_query_types(&mut arena, &schema, &q_bad_var).unwrap_err();
            assert!(
                matches!(
                    err,
                    GqlError::VariableTypeMismatch { var_name, arg_name, expected, found, .. }
                        if var_name.kept() == "id"
                            && arg_name.kept() == "id"
                            && expected.kept() == "Int!"
                            && found.kept() == "String!"
                ),
                "unexpected error: {err:?}"
            );
            q_bad_var.drop_with(alloc);

            // 4. Nullable variable `$id: Int` (and `$id: Int = null`) rejected for `id: Int!`.
            let q_nullable_var = parse_query("query ($id: Int) { user(id: $id) { name } }").unwrap();
            assert!(matches!(
                synthesize_query_types(&mut arena, &schema, &q_nullable_var),
                Err(GqlError::VariableTypeMismatch { expected, found, .. })
                    if expected.kept() == "Int!" && found.kept() == "Int"
            ));
            q_nullable_var.drop_with(alloc);

            let q_null_def =
                parse_query("query ($id: Int = null) { user(id: $id) { name } }").unwrap();
            assert!(matches!(
                synthesize_query_types(&mut arena, &schema, &q_null_def),
                Err(GqlError::VariableTypeMismatch { expected, found, .. })
                    if expected.kept() == "Int!" && found.kept() == "Int"
            ));
            q_null_def.drop_with(alloc);

            // 5. Selection set on scalar (`name { sub }` and empty `name {}`).
            let q_scalar_sel =
                parse_query("query ($id: Int!) { user(id: $id) { name { sub } } }").unwrap();
            assert!(matches!(
                synthesize_query_types(&mut arena, &schema, &q_scalar_sel),
                Err(GqlError::SelectionOnScalar { type_name, field_name, field_type, .. })
                    if type_name.kept() == "User"
                        && field_name.kept() == "name"
                        && field_type.kept() == "String"
            ));
            q_scalar_sel.drop_with(alloc);

            let q_scalar_empty =
                parse_query("query ($id: Int!) { user(id: $id) { name {} } }").unwrap();
            assert!(matches!(
                synthesize_query_types(&mut arena, &schema, &q_scalar_empty),
                Err(GqlError::SelectionOnScalar { field_name, .. }) if field_name.kept() == "name"
            ));
            q_scalar_empty.drop_with(alloc);

            // 6. Missing selection set on object (`posts`) and empty selection set (`posts {}`).
            let q_missing_sel =
                parse_query("query ($id: Int!) { user(id: $id) { name posts } }").unwrap();
            assert!(matches!(
                synthesize_query_types(&mut arena, &schema, &q_missing_sel),
                Err(GqlError::MissingSelectionSet { type_name, field_name, field_type, .. })
                    if type_name.kept() == "User"
                        && field_name.kept() == "posts"
                        && field_type.kept() == "Post"
            ));
            q_missing_sel.drop_with(alloc);

            let q_empty_sel =
                parse_query("query ($id: Int!) { user(id: $id) { posts {} } }").unwrap();
            assert!(matches!(
                synthesize_query_types(&mut arena, &schema, &q_empty_sel),
                Err(GqlError::EmptySelectionSet { type_name, .. }) if type_name.kept() == "Post"
            ));
            q_empty_sel.drop_with(alloc);

            // 7. Unknown argument, undeclared variable (including in `@skip`), duplicate response key.
            let q_unknown_arg = parse_query("query { user(id: 1, bogus: 2) { name } }").unwrap();
            assert!(matches!(
                synthesize_query_types(&mut arena, &schema, &q_unknown_arg),
                Err(GqlError::UnknownArgument { arg_name, .. }) if arg_name.kept() == "bogus"
            ));
            q_unknown_arg.drop_with(alloc);

            let q_undeclared_var = parse_query("query { user(id: $missing) { name } }").unwrap();
            assert!(matches!(
                synthesize_query_types(&mut arena, &schema, &q_undeclared_var),
                Err(GqlError::UnknownVariable { var_name, .. }) if var_name.kept() == "missing"
            ));
            q_undeclared_var.drop_with(alloc);

            let q_dir_undeclared =
                parse_query("query { user(id: 1) { name @skip(if: $ghost) } }").unwrap();
            assert!(matches!(
                synthesize_query_types(&mut arena, &schema, &q_dir_undeclared),
                Err(GqlError::UnknownVariable { var_name, .. }) if var_name.kept() == "ghost"
            ));
            q_dir_undeclared.drop_with(alloc);

            let q_dup_key = parse_query("query { user(id: 1) { x: name x: email } }").unwrap();
            assert!(matches!(
                synthesize_query_types(&mut arena, &schema, &q_dup_key),
                Err(GqlError::DuplicateResponseKey { key, .. }) if key.kept() == "x"
            ));
            q_dup_key.drop_with(alloc);

            // 8. Literal mismatches: wrong scalar, >32-bit Int overflow, invalid enum value.
            let q_bad_lit = parse_query(r#"query { user(id: "abc") { name } }"#).unwrap();
            assert!(matches!(
                synthesize_query_types(&mut arena, &schema, &q_bad_lit),
                Err(GqlError::ArgumentTypeMismatch { arg_name, .. }) if arg_name.kept() == "id"
            ));
            q_bad_lit.drop_with(alloc);

            let q_int_overflow = parse_query("query { user(id: 2147483648) { name } }").unwrap();
            assert!(matches!(
                synthesize_query_types(&mut arena, &schema, &q_int_overflow),
                Err(GqlError::ArgumentTypeMismatch { arg_name, .. }) if arg_name.kept() == "id"
            ));
            q_int_overflow.drop_with(alloc);

            let q_bad_enum =
                parse_query("query { users(filter: { role: SUPERADMIN }) { name } }").unwrap();
            assert!(matches!(
                synthesize_query_types(&mut arena, &schema, &q_bad_enum),
                Err(GqlError::ArgumentTypeMismatch { arg_name, .. }) if arg_name.kept() == "role"
            ));
            q_bad_enum.drop_with(alloc);

            assert_eq!(arena.synthesized_count(), 0);
            schema.drop_with(alloc);
            arena.drop_with(alloc);
        }
    }

    #[test]
    fn rejects_invalid_schema_and_hashes_default_values() {
        let alloc = test_alloc();
        with alloc = alloc {
            let err = parse_schema("type Query { user: Ghost }").unwrap_err();
            assert!(matches!(err, GqlError::UnknownType { type_name, .. } if type_name.kept() == "Ghost"));

            let err =
                parse_schema("type User { id: Int! } type Query { find(u: User): User }").unwrap_err();
            assert!(matches!(err, GqlError::InvalidInputType { type_name, .. } if type_name.kept() == "User"));

            let err =
                parse_schema("input Filter { x: Int } type Query { f: Filter }").unwrap_err();
            assert!(matches!(err, GqlError::InvalidOutputType { type_name, .. } if type_name.kept() == "Filter"));

            // SDL `Int! = null` is refused at parse time.
            let err = parse_schema("type Query { user(id: Int! = null): String }").unwrap_err();
            assert!(matches!(err, GqlError::NullDefaultOnNonNull { name, .. } if name.kept() == "id"));

            // Distinct SDL default values (`1` vs `2`) produce distinct schema keys.
            let s1 = parse_schema("type Query { f(x: Int = 1): Int }").unwrap();
            let s2 = parse_schema("type Query { f(x: Int = 2): Int }").unwrap();
            assert_ne!(s1.schema_key(), s2.schema_key());
            s2.drop_with(alloc);
            s1.drop_with(alloc);

            // Recursive by-value input object refused during validation without polluting arena.
            let cyc_schema =
                parse_schema("input Node { next: Node } type Query { ok(n: Node): Boolean! }")
                    .expect("parse cyclic schema");
            let cyc_query =
                parse_query("query ($n: Node) { ok(n: $n) }").expect("parse cyclic query");
            let mut arena = ComptimeTypeArena::new();
            let err = synthesize_query_types(&mut arena, &cyc_schema, &cyc_query).unwrap_err();
            assert!(matches!(err, GqlError::CyclicInputType { type_name } if type_name.kept() == "Node"));
            assert_eq!(arena.synthesized_count(), 0);

            cyc_query.drop_with(alloc);
            cyc_schema.drop_with(alloc);
            arena.drop_with(alloc);
        }
    }
}
