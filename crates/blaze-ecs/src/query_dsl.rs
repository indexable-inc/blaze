//! Flecs-4.2-inspired Compile-Time Query Language DSL (`parse_ecs_query`,
//! `synthesize_ecs_query_row`, `plan_ecs_query`, `compile_ecs_query`, and `World::exec_dsl_query`).
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]`, zero proc macros, zero
//! external crates, zero stored allocators (`using alloc: Alloc<'_>` + `DropWith<Alloc<'_>>`),
//! and zero runtime string re-parsing on iteration:
//!
//! 1. **Flecs 4.2 Query DSL Parser** ([`parse_ecs_query`]):
//!    - Access modifiers: `[in]`, `[out]`, `[inout]`, `[none]` (default `[in]`), plus `mut T`,
//!      `&mut T`, and `&T` shorthands.
//!    - Operators: `!Disabled` (`Not`), `?Health` (`Optional`), `A || B` (`Or`).
//!    - Relational pairs: `(ChildOf, $parent)`, `(Likes, Bob)`, `(Eats, *)`, `(IsA, _)`,
//!      `($rel, $target)`.
//!    - Traversal & subject modifiers: `Position(up(ChildOf))`, `Transform(cascade(ChildOf))`,
//!      `Color(self|up(IsA))`, `$parent.Position`, `Position($parent)`.
//! 2. **Schema-Validated Comptime Row Synthesis via `Type::struct_from`**
//!    ([`validate_ecs_query`], [`synthesize_ecs_query_row`]):
//!    - Validates every component, tag, relation, entity, `$var` binding, `cascade`/`up`
//!      traversability, and compile-time aliasing soundness (`MutAliasConflict`) BEFORE mutating
//!      [`ComptimeTypeArena`].
//!    - Synthesizes the exact typed iteration row struct directly into [`ComptimeTypeArena`] via
//!      [`ComptimeTypeArena::struct_from`] (`[in] Position` -> `&Position`, `[inout] Velocity` /
//!      `[out] Transform` -> `&mut Velocity` / `&mut Transform`, `?Health` -> `Option<&Health>`,
//!      `!Disabled` / `[none] Tag` -> omitted with zero dead fields, `$parent` -> `Entity`) with
//!      deterministic [`SynthesizedStructKey`] memoization.
//! 3. **Cost-Ordered Archetype & Pair Query Planner + Live Execution**
//!    ([`plan_ecs_query`], [`compile_ecs_query`], [`World::exec_compiled_query`],
//!    [`World::exec_dsl_query`]):
//!    - Reorders query terms by selectivity (`!Not` exclusions -> exact pairs -> required tags ->
//!      bound `$var` pair joins -> narrowest archetypes first -> `Or` groups -> open wildcards ->
//!      `up`/`self|up` traversals -> `$var`-subject terms -> `?Optional` fetches) and orders
//!      `cascade(Rel)` queries top-down by hierarchy depth.
//!    - Resolves every component, tag, relation, and target entity once at compile time so live
//!      iteration executes purely over `ComponentId` / `Entity` / archetype tables with zero
//!      string parsing.

use core::fmt;

use blaze_comptime::types::{
    ComptimeType, ComptimeTypeArena, FieldDesc as ComptimeFieldDesc, FieldVis, StructDesc,
    StructRepr, SynthesizedStructKey, TextSpan, TypeExprKind, TypeKey, TypeSynthesisError,
    is_rust_keyword, validate_ident,
};
use blaze_own::cap::Vec as CapVec;
use blaze_own::{
    Alloc, AllocFailure, Arena, Bump, DropWith, LinearGuard, TextHead, swap_linear,
};

use super::error::EcsError;
use super::id::{ComponentId, Entity, Id, Parent, TableId, u32_to_usize};
use super::world::World;

/// Maximum query DSL input length in bytes (Rule 18).
pub const MAX_DSL_BYTES: usize = 64 * 1024;

/// Maximum number of terms permitted in one parsed ECS query (Rule 18).
pub const MAX_DSL_TERMS: usize = 256;

/// Maximum number of distinct `$var` bindings permitted in one ECS query (Rule 18).
pub const MAX_DSL_VARS: usize = 64;

/// Maximum number of schema items permitted in one [`EcsSchema`] (Rule 18).
pub const MAX_SCHEMA_ITEMS: usize = 4096;

/// Maximum traversal steps for `up(...)`, `self|up(...)`, and `cascade(...)` hierarchy walks (Rule 18).
pub const MAX_TRAVERSAL_DEPTH: usize = 1024;

/// Maximum candidate join frames expanded per entity during pair join execution (Rule 18).
pub const MAX_DSL_MATCH_FRAMES: usize = 4096;

/// Canonical comptime function key for synthesized ECS query row structs.
pub fn ecs_query_row_fn_key() -> TypeKey {
    TypeKey::of_named("blaze_ecs::query_dsl::EcsQueryRow")
}

/// Canonical [`TypeKey`] for [`Entity`] inside [`ComptimeTypeArena`].
pub fn ecs_entity_type_key() -> TypeKey {
    TypeKey::of_named("blaze_ecs::id::Entity")
}

// ---------------------------------------------------------------------------
// Source Spans & Lossless Diagnostics
// ---------------------------------------------------------------------------

/// Byte-offset span `(start, len)` into an ECS query DSL string.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct DslSpan {
    pub start: u32,
    pub len: u32,
}

impl DslSpan {
    /// Empty span at byte offset 0.
    pub const EMPTY: Self = Self { start: 0, len: 0 };

    /// Construct a span from byte offsets `start..end`.
    #[inline]
    pub const fn new(start: u32, end: u32) -> Self {
        Self { start, len: end.saturating_sub(start) }
    }

    /// Borrow the source slice covered by this span.
    #[inline]
    pub fn slice(self, src: &str) -> &str {
        let lo = u32_to_usize(self.start);
        let hi = lo.saturating_add(u32_to_usize(self.len));
        src.get(lo..hi).unwrap_or("")
    }
}

/// Lossless, zero-allocation diagnostic for ECS query DSL parsing, schema validation,
/// comptime row synthesis, planning, and live execution.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum EcsQueryError {
    /// Query string contained no terms.
    EmptyQuery,
    /// Query string exceeded [`MAX_DSL_BYTES`].
    InputTooLarge { bytes: usize, max: usize },
    /// Query exceeded [`MAX_DSL_TERMS`].
    TooManyTerms { max: usize, span: DslSpan },
    /// Query exceeded [`MAX_DSL_VARS`].
    TooManyVars { max: usize, span: DslSpan },
    /// Schema exceeded [`MAX_SCHEMA_ITEMS`].
    TooManySchemaItems { max: usize },
    /// Unexpected token encountered while parsing DSL.
    UnexpectedToken { expected: &'static str, found: TextHead<32>, span: DslSpan },
    /// Unexpected end of query string while parsing DSL.
    UnexpectedEof { expected: &'static str, span: DslSpan },
    /// Invalid access, operator, or traversal modifier.
    InvalidModifier { modifier: TextHead<48>, reason: &'static str, span: DslSpan },
    /// Component, tag, relation, or target entity is not registered in the schema or world.
    UnknownComponent { name: TextHead<64>, span: DslSpan },
    /// Query variable `$var` is referenced without being bound by a positive required pair.
    UnboundVar { var: TextHead<64>, span: DslSpan },
    /// Conflicting mutable borrow (`[inout]`/`[out]`) of the same component on the same subject
    /// or on a shared ancestor/joined entity.
    MutAliasConflict {
        component: TextHead<64>,
        subject: TextHead<64>,
        first_span: DslSpan,
        conflict_span: DslSpan,
    },
    /// Invalid `cascade(...)` / `up(...)` / `self|up(...)` relation or conflicting cascades.
    InvalidCascade { relation: TextHead<64>, reason: &'static str, span: DslSpan },
    /// Two row items mapped to the same Rust struct field name.
    DuplicateRowField { field: TextHead<64>, span: DslSpan },
    /// Attempted to register a duplicate symbol name in an [`EcsSchema`].
    DuplicateSchemaItem { name: TextHead<64> },
    /// Underlying comptime `Type::struct_from` synthesis failure.
    TypeSynthesis(TypeSynthesisError),
    /// Underlying live [`World`] execution error.
    Ecs(EcsError),
    /// Caller allocator refused growth.
    AllocFailed,
}

impl From<AllocFailure> for EcsQueryError {
    #[inline]
    fn from(_: AllocFailure) -> Self {
        Self::AllocFailed
    }
}

impl From<TypeSynthesisError> for EcsQueryError {
    #[inline]
    fn from(err: TypeSynthesisError) -> Self {
        Self::TypeSynthesis(err)
    }
}

impl From<EcsError> for EcsQueryError {
    #[inline]
    fn from(err: EcsError) -> Self {
        Self::Ecs(err)
    }
}

impl fmt::Display for EcsQueryError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::EmptyQuery => f.write_str("ECS query DSL is empty"),
            Self::InputTooLarge { bytes, max } => {
                write!(f, "ECS query DSL is {bytes} bytes (limit is {max})")
            }
            Self::TooManyTerms { max, span } => {
                write!(f, "ECS query exceeded term limit {max} at byte {}", span.start)
            }
            Self::TooManyVars { max, span } => {
                write!(f, "ECS query exceeded variable limit {max} at byte {}", span.start)
            }
            Self::TooManySchemaItems { max } => {
                write!(f, "ECS schema exceeded item limit {max}")
            }
            Self::UnexpectedToken { expected, found, span } => write!(
                f,
                "expected {expected}, found `{}` at byte {}",
                found.kept(),
                span.start
            ),
            Self::UnexpectedEof { expected, span } => {
                write!(f, "expected {expected}, found end of query at byte {}", span.start)
            }
            Self::InvalidModifier { modifier, reason, span } => write!(
                f,
                "invalid query modifier `{}` at byte {}: {reason}",
                modifier.kept(),
                span.start
            ),
            Self::UnknownComponent { name, span } => {
                write!(f, "unknown ECS component/entity `{}` at byte {}", name.kept(), span.start)
            }
            Self::UnboundVar { var, span } => {
                write!(f, "unbound query variable `${}` at byte {}", var.kept(), span.start)
            }
            Self::MutAliasConflict { component, subject, first_span, conflict_span } => write!(
                f,
                "mutable aliasing conflict on `{}.{}` (first at byte {}, conflicting at byte {})",
                subject.kept(),
                component.kept(),
                first_span.start,
                conflict_span.start
            ),
            Self::InvalidCascade { relation, reason, span } => write!(
                f,
                "invalid traversal/cascade relation `{}` at byte {}: {reason}",
                relation.kept(),
                span.start
            ),
            Self::DuplicateRowField { field, span } => write!(
                f,
                "duplicate synthesized query row field `{}` at byte {}",
                field.kept(),
                span.start
            ),
            Self::DuplicateSchemaItem { name } => {
                write!(f, "duplicate ECS schema item `{}`", name.kept())
            }
            Self::TypeSynthesis(err) => write!(f, "comptime row synthesis failed: {err}"),
            Self::Ecs(err) => write!(f, "ECS execution failed: {err}"),
            Self::AllocFailed => f.write_str("allocator refused growth during ECS query DSL"),
        }
    }
}

impl core::error::Error for EcsQueryError {}

// ---------------------------------------------------------------------------
// 1. Flecs 4.2 Query DSL AST & Parser (`parse_ecs_query`)
// ---------------------------------------------------------------------------

/// Flecs 4.2 component access qualifier (`[in]`, `[out]`, `[inout]`, `[none]`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum TermAccess {
    /// Read-only access (`[in]`, `&T`, or default on positive component terms).
    In,
    /// Write-only access (`[out]`).
    Out,
    /// Read-write access (`[inout]`, `mut T`, `&mut T`).
    InOut,
    /// Match filter only; excluded from the synthesized row struct (`[none]`, `!Not`, tags).
    None,
}

impl TermAccess {
    /// Returns `true` for `[out]` and `[inout]`.
    #[inline]
    pub const fn is_mutable(self) -> bool {
        match self {
            Self::Out | Self::InOut => true,
            Self::In | Self::None => false,
        }
    }

    /// Returns `true` for `[in]` and `[inout]`.
    #[inline]
    pub const fn is_read(self) -> bool {
        match self {
            Self::In | Self::InOut => true,
            Self::Out | Self::None => false,
        }
    }

    /// Returns `true` when this term contributes data access (`In`, `Out`, or `InOut`).
    #[inline]
    pub const fn is_fetched(self) -> bool {
        match self {
            Self::In | Self::Out | Self::InOut => true,
            Self::None => false,
        }
    }
}

/// Flecs 4.2 logical operator on a query term.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum TermOper {
    /// Required match (default).
    And,
    /// Negated exclusion (`!Term`).
    Not,
    /// Optional fetch (`?Term`).
    Optional,
    /// Disjunction member (`A || B`).
    Or,
}

/// Subject entity a query term is evaluated against (`$this`, `$var`, or named entity).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum TermSubject<'a> {
    /// Primary iterated entity (`$this`).
    This,
    /// Joined variable entity (`$parent.Position` or `Position($parent)`), name without `$`.
    Var(&'a str),
    /// Explicit named source entity (`Position(GameConfig)`).
    Entity(&'a str),
}

impl<'a> TermSubject<'a> {
    #[inline]
    fn label(self) -> &'a str {
        match self {
            Self::This => "$this",
            Self::Var(v) => v,
            Self::Entity(e) => e,
        }
    }
}

/// Flecs 4.2 hierarchy/inheritance traversal modifier on a component term.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum TermTraversal<'a> {
    /// Match directly on the subject entity only.
    SelfOnly,
    /// Traverse upwards along `rel` (excluding self): `Position(up(ChildOf))`.
    Up { rel: &'a str },
    /// Match on self, falling back to nearest ancestor along `rel`: `Color(self|up(IsA))`.
    SelfUp { rel: &'a str },
    /// Order matched entities top-down by depth along `rel`: `Transform(cascade(ChildOf))`.
    Cascade { rel: &'a str },
}

/// One element (relation or target) of a Flecs 4.2 relational pair `(Rel, Target)`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum PairElem<'a> {
    /// Concrete named relation or target entity (`ChildOf`, `Bob`).
    Named(&'a str),
    /// Query variable (`$parent`, `$rel`), stored without the leading `$`.
    Var(&'a str),
    /// Flecs `*` wildcard (matches every target, producing one match per pair).
    Wildcard,
    /// Flecs `_` any-wildcard (matches if any target exists, producing at most one match).
    Any,
}

/// Predicate of a Flecs 4.2 query term: a single component/tag or a relational `(Rel, Target)` pair.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum TermPred<'a> {
    /// Component or tag identifier (`Position`, `Disabled`).
    Component(&'a str),
    /// Relational pair (`(ChildOf, $parent)`, `(Likes, Bob)`, `(Eats, *)`, `(IsA, _)`).
    Pair { rel: PairElem<'a>, target: PairElem<'a> },
}

/// One parsed term in an [`EcsQueryAst`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct EcsQueryTerm<'a> {
    pub access: TermAccess,
    pub explicit_access: bool,
    pub oper: TermOper,
    pub subject: TermSubject<'a>,
    pub traversal: TermTraversal<'a>,
    pub pred: TermPred<'a>,
    /// Flecs 4.2 change-detection filter (`changed(Comp)`): match only rows changed since the
    /// query's `changed_since` tick (or previous [`CachedDslQuery`] execution).
    pub changed_only: bool,
    pub span: DslSpan,
}

/// Top-level comma-separated clause inside an [`EcsQueryAst`]: either a single term or an
/// exhaustive `A || B || ...` disjunction group.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum EcsQueryClause {
    /// Single term at `ast.terms()[idx]`.
    Single(u32),
    /// Disjunction of `len >= 2` consecutive `TermOper::Or` terms at `start..start + len`.
    OrGroup { start: u32, len: u32 },
}

/// Flat, zero-stored-allocator AST parsed from a Flecs 4.2 query DSL string.
pub struct EcsQueryAst<'a> {
    terms: CapVec<EcsQueryTerm<'a>>,
    clauses: CapVec<EcsQueryClause>,
    group_by_rel: Option<&'a str>,
    order_by_comp: Option<&'a str>,
}

impl fmt::Debug for EcsQueryAst<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("EcsQueryAst")
            .field("terms", &self.terms.len())
            .field("clauses", &self.clauses.len())
            .field("group_by_rel", &self.group_by_rel)
            .field("order_by_comp", &self.order_by_comp)
            .finish()
    }
}

impl<'a> EcsQueryAst<'a> {
    #[inline]
    fn empty() -> Self {
        Self {
            terms: CapVec::new(),
            clauses: CapVec::new(),
            group_by_rel: None,
            order_by_comp: None,
        }
    }

    /// Optional `group_by(Rel)` relation (or `Parent`) specified in the DSL.
    #[inline]
    pub const fn group_by_relation(&self) -> Option<&'a str> {
        self.group_by_rel
    }

    /// Optional `order_by(Comp)` component specified in the DSL.
    #[inline]
    pub const fn order_by_component(&self) -> Option<&'a str> {
        self.order_by_comp
    }

    /// All parsed query terms in source order.
    #[inline]
    pub fn terms(&self) -> &[EcsQueryTerm<'a>] {
        self.terms.as_slice()
    }

    /// Top-level comma-separated clauses in source order.
    #[inline]
    pub fn clauses(&self) -> &[EcsQueryClause] {
        self.clauses.as_slice()
    }

    /// Borrow the term slice belonging to `clause`.
    #[inline]
    pub fn clause_terms(&self, clause: EcsQueryClause) -> &[EcsQueryTerm<'a>] {
        match clause {
            EcsQueryClause::Single(idx) => {
                let i = u32_to_usize(idx);
                self.terms.as_slice().get(i..i.saturating_add(1)).unwrap_or(&[])
            }
            EcsQueryClause::OrGroup { start, len } => {
                let lo = u32_to_usize(start);
                let hi = lo.saturating_add(u32_to_usize(len));
                self.terms.as_slice().get(lo..hi).unwrap_or(&[])
            }
        }
    }

    /// Free all backing buffers via `using alloc: Alloc<'_>` (must be the same allocator that
    /// allocated this AST).
    #[inline]
    pub fn free(self) using alloc: Alloc<'_> {
        self.terms.free();
        self.clauses.free();
    }
}

impl DropWith<Alloc<'_>> for EcsQueryAst<'_> {
    #[inline]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.terms.drop_with(alloc);
        self.clauses.drop_with(alloc);
    }
}

// ---------------------------------------------------------------------------
// Lexer & Recursive-Descent Parser for Flecs 4.2 Query DSL
// ---------------------------------------------------------------------------

struct DslCursor<'a> {
    src: &'a str,
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> DslCursor<'a> {
    #[inline]
    fn new(src: &'a str) -> Result<Self, EcsQueryError> {
        if src.len() > MAX_DSL_BYTES {
            return Err(EcsQueryError::InputTooLarge { bytes: src.len(), max: MAX_DSL_BYTES });
        }
        Ok(Self { src, bytes: src.as_bytes(), pos: 0 })
    }

    #[inline]
    fn pos_u32(&self) -> u32 {
        u32::try_from(self.pos).unwrap_or(u32::MAX)
    }

    #[inline]
    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    #[inline]
    fn peek2(&self) -> Option<u8> {
        self.bytes.get(self.pos.saturating_add(1)).copied()
    }

    fn skip_ws_and_comments(&mut self) {
        loop {
            while let Some(b) = self.peek() {
                if matches!(b, b' ' | b'\t' | b'\r' | b'\n') {
                    self.pos += 1;
                } else {
                    break;
                }
            }
            if self.peek() == Some(b'#')
                || (self.peek() == Some(b'/') && self.peek2() == Some(b'/'))
            {
                while let Some(b) = self.peek() {
                    self.pos += 1;
                    if b == b'\n' {
                        break;
                    }
                }
                continue;
            }
            break;
        }
    }

    #[inline]
    fn is_eof(&mut self) -> bool {
        self.skip_ws_and_comments();
        self.pos >= self.bytes.len()
    }

    #[inline]
    fn eat_byte(&mut self, expected: u8) -> bool {
        self.skip_ws_and_comments();
        if self.peek() == Some(expected) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    #[inline]
    fn eat_two(&mut self, a: u8, b: u8) -> bool {
        self.skip_ws_and_comments();
        if self.peek() == Some(a) && self.peek2() == Some(b) {
            self.pos += 2;
            true
        } else {
            false
        }
    }

    fn expect_byte(&mut self, expected: u8, label: &'static str) -> Result<(), EcsQueryError> {
        self.skip_ws_and_comments();
        let start = self.pos_u32();
        match self.peek() {
            Some(b) if b == expected => {
                self.pos += 1;
                Ok(())
            }
            Some(_) => {
                let found = self.peek_token_preview();
                let found_len = u32::try_from(found.len()).unwrap_or(1).max(1);
                Err(EcsQueryError::UnexpectedToken {
                    expected: label,
                    found: TextHead::of(found),
                    span: DslSpan::new(start, start.saturating_add(found_len)),
                })
            }
            None => Err(EcsQueryError::UnexpectedEof {
                expected: label,
                span: DslSpan::new(start, start),
            }),
        }
    }

    fn peek_token_preview(&self) -> &'a str {
        let rest = self.src.get(self.pos..).unwrap_or("");
        let mut end = 0usize;
        for (idx, ch) in rest.char_indices() {
            if idx == 0 {
                end = ch.len_utf8();
                if !is_ident_start_byte(u32::from(ch)) {
                    break;
                }
            } else if is_ident_continue_byte(u32::from(ch)) {
                end = idx + ch.len_utf8();
            } else {
                break;
            }
        }
        rest.get(..end).unwrap_or("")
    }

    fn parse_ident(&mut self, expected: &'static str) -> Result<(&'a str, DslSpan), EcsQueryError> {
        self.skip_ws_and_comments();
        let start = self.pos;
        let Some(first) = self.peek() else {
            let p = self.pos_u32();
            return Err(EcsQueryError::UnexpectedEof { expected, span: DslSpan::new(p, p) });
        };
        if !is_ident_start_byte(u32::from(first)) {
            let found = self.peek_token_preview();
            let found_len = u32::try_from(found.len()).unwrap_or(1).max(1);
            let s = self.pos_u32();
            return Err(EcsQueryError::UnexpectedToken {
                expected,
                found: TextHead::of(found),
                span: DslSpan::new(s, s.saturating_add(found_len)),
            });
        }
        self.pos += 1;
        while let Some(b) = self.peek() {
            if is_ident_continue_byte(u32::from(b)) {
                self.pos += 1;
            } else {
                break;
            }
        }
        let s = u32::try_from(start).unwrap_or(u32::MAX);
        let e = self.pos_u32();
        let text = self.src.get(start..self.pos).unwrap_or("");
        Ok((text, DslSpan::new(s, e)))
    }

    /// Parses an identifier or scoped path (`Position`, `physics::Position`) with no whitespace
    /// permitted around `::`.
    fn parse_scoped_ident(
        &mut self,
        expected: &'static str,
    ) -> Result<(&'a str, DslSpan), EcsQueryError> {
        self.skip_ws_and_comments();
        let start = self.pos;
        let (_, first_span) = self.parse_ident(expected)?;
        while self.peek() == Some(b':') && self.peek2() == Some(b':') {
            self.pos += 2;
            let seg_pos = self.pos_u32();
            let Some(next) = self.peek() else {
                return Err(EcsQueryError::UnexpectedEof {
                    expected: "path segment after `::`",
                    span: DslSpan::new(seg_pos, seg_pos),
                });
            };
            if !is_ident_start_byte(u32::from(next)) {
                let found = self.peek_token_preview();
                let found_len = u32::try_from(found.len()).unwrap_or(1).max(1);
                return Err(EcsQueryError::UnexpectedToken {
                    expected: "path segment immediately after `::`",
                    found: TextHead::of(found),
                    span: DslSpan::new(seg_pos, seg_pos.saturating_add(found_len)),
                });
            }
            let _ = self.parse_ident("path segment after `::`")?;
        }
        let end = self.pos;
        let text = self.src.get(start..end).unwrap_or("");
        Ok((text, DslSpan::new(first_span.start, self.pos_u32())))
    }

    fn parse_var_name(&mut self) -> Result<(&'a str, DslSpan), EcsQueryError> {
        self.skip_ws_and_comments();
        let dollar_start = self.pos_u32();
        self.expect_byte(b'$', "`$` variable prefix")?;
        // No whitespace allowed between `$` and variable identifier.
        let Some(next) = self.peek() else {
            return Err(EcsQueryError::UnexpectedEof {
                expected: "variable identifier after `$`",
                span: DslSpan::new(dollar_start, self.pos_u32()),
            });
        };
        if !is_ident_start_byte(u32::from(next)) {
            let found = self.peek_token_preview();
            let found_len = u32::try_from(found.len()).unwrap_or(1).max(1);
            return Err(EcsQueryError::UnexpectedToken {
                expected: "variable identifier after `$`",
                found: TextHead::of(found),
                span: DslSpan::new(dollar_start, self.pos_u32().saturating_add(found_len)),
            });
        }
        let (name, span) = self.parse_ident("variable identifier")?;
        Ok((name, DslSpan::new(dollar_start, span.start.saturating_add(span.len))))
    }
}

#[inline]
const fn is_ident_start_byte(b: u32) -> bool {
    matches!(b, 0x41..=0x5A | 0x61..=0x7A | 0x5F)
}

#[inline]
const fn is_ident_continue_byte(b: u32) -> bool {
    is_ident_start_byte(b) || matches!(b, 0x30..=0x39)
}

/// Parses a Flecs 4.2 query DSL string into a flat, zero-stored-allocator [`EcsQueryAst`].
pub fn parse_ecs_query<'a>(dsl: &'a str) -> Result<EcsQueryAst<'a>, EcsQueryError>
using alloc: Alloc<'_> {
    let mut cur = DslCursor::new(dsl)?;
    if cur.is_eof() {
        return Err(EcsQueryError::EmptyQuery);
    }

    let mut ast = LinearGuard::new(EcsQueryAst::empty(), move |a: EcsQueryAst<'a>| {
        a.drop_with(alloc);
    });

    while !cur.is_eof() {
        cur.skip_ws_and_comments();
        let clause_start_pos = cur.pos_u32();
        if cur.peek() == Some(b',') {
            return Err(EcsQueryError::UnexpectedToken {
                expected: "query term",
                found: TextHead::of(","),
                span: DslSpan::new(clause_start_pos, clause_start_pos.saturating_add(1)),
            });
        }

        // Optional Flecs 4.2 query-level directives: `group_by(Rel)` and `order_by(Comp)`.
        if let Some(rel) = try_parse_directive_arg(&mut cur, "group_by")? {
            if ast.group_by_rel.is_some() {
                return Err(EcsQueryError::InvalidModifier {
                    modifier: TextHead::of("group_by"),
                    reason: "duplicate `group_by(...)` directive on the same query",
                    span: DslSpan::new(clause_start_pos, cur.pos_u32()),
                });
            }
            ast.group_by_rel = Some(rel);
            if cur.eat_byte(b',') {
                continue;
            }
            if !cur.is_eof() {
                let p = cur.pos_u32();
                let found = cur.peek_token_preview();
                let found_len = u32::try_from(found.len()).unwrap_or(1).max(1);
                return Err(EcsQueryError::UnexpectedToken {
                    expected: "`,` or end of query",
                    found: TextHead::of(found),
                    span: DslSpan::new(p, p.saturating_add(found_len)),
                });
            }
            continue;
        }
        if let Some(comp) = try_parse_directive_arg(&mut cur, "order_by")? {
            if ast.order_by_comp.is_some() {
                return Err(EcsQueryError::InvalidModifier {
                    modifier: TextHead::of("order_by"),
                    reason: "duplicate `order_by(...)` directive on the same query",
                    span: DslSpan::new(clause_start_pos, cur.pos_u32()),
                });
            }
            ast.order_by_comp = Some(comp);
            if cur.eat_byte(b',') {
                continue;
            }
            if !cur.is_eof() {
                let p = cur.pos_u32();
                let found = cur.peek_token_preview();
                let found_len = u32::try_from(found.len()).unwrap_or(1).max(1);
                return Err(EcsQueryError::UnexpectedToken {
                    expected: "`,` or end of query",
                    found: TextHead::of(found),
                    span: DslSpan::new(p, p.saturating_add(found_len)),
                });
            }
            continue;
        }

        let first_idx = u32::try_from(ast.terms.len()).map_err(|_| EcsQueryError::AllocFailed)?;
        let first_term = parse_single_term(&mut cur)?;
        if ast.terms.len() >= MAX_DSL_TERMS {
            return Err(EcsQueryError::TooManyTerms { max: MAX_DSL_TERMS, span: first_term.span });
        }
        ast.terms.try_push(first_term).map_err(|_| EcsQueryError::AllocFailed)?;

        if cur.eat_two(b'|', b'|') {
            validate_or_branch(first_term)?;
            if let Some(slot) = ast.terms.as_mut_slice().get_mut(u32_to_usize(first_idx)) {
                slot.oper = TermOper::Or;
            }
            let mut count = 1u32;
            loop {
                if cur.is_eof() {
                    let p = cur.pos_u32();
                    return Err(EcsQueryError::UnexpectedEof {
                        expected: "query term after `||`",
                        span: DslSpan::new(p, p),
                    });
                }
                let mut branch = parse_single_term(&mut cur)?;
                validate_or_branch(branch)?;
                branch.oper = TermOper::Or;
                if ast.terms.len() >= MAX_DSL_TERMS {
                    return Err(EcsQueryError::TooManyTerms {
                        max: MAX_DSL_TERMS,
                        span: branch.span,
                    });
                }
                ast.terms.try_push(branch).map_err(|_| EcsQueryError::AllocFailed)?;
                count = count.saturating_add(1);
                if !cur.eat_two(b'|', b'|') {
                    break;
                }
            }
            ast.clauses
                .try_push(EcsQueryClause::OrGroup { start: first_idx, len: count })
                .map_err(|_| EcsQueryError::AllocFailed)?;
        } else {
            ast.clauses
                .try_push(EcsQueryClause::Single(first_idx))
                .map_err(|_| EcsQueryError::AllocFailed)?;
        }

        if cur.eat_byte(b',') {
            // Trailing comma is allowed before EOF.
            continue;
        }
        if !cur.is_eof() {
            let p = cur.pos_u32();
            let found = cur.peek_token_preview();
            let found_len = u32::try_from(found.len()).unwrap_or(1).max(1);
            return Err(EcsQueryError::UnexpectedToken {
                expected: "`,` or `||` or end of query",
                found: TextHead::of(found),
                span: DslSpan::new(p, p.saturating_add(found_len)),
            });
        }
    }

    if ast.terms.is_empty() {
        return Err(EcsQueryError::EmptyQuery);
    }

    Ok(LinearGuard::dismiss(ast))
}

fn validate_or_branch(term: EcsQueryTerm<'_>) -> Result<(), EcsQueryError> {
    if term.oper != TermOper::And {
        return Err(EcsQueryError::InvalidModifier {
            modifier: TextHead::of(match term.oper {
                TermOper::Not => "!",
                TermOper::Optional => "?",
                TermOper::Or => "||",
                TermOper::And => "",
            }),
            reason: "`!` and `?` operators cannot be combined inside an `||` disjunction",
            span: term.span,
        });
    }
    if term.access.is_mutable() {
        return Err(EcsQueryError::InvalidModifier {
            modifier: TextHead::of(match term.access {
                TermAccess::Out => "[out]",
                TermAccess::InOut => "[inout]",
                TermAccess::In => "[in]",
                TermAccess::None => "[none]",
            }),
            reason: "mutable access (`[inout]`/`[out]`) is not permitted inside `||` disjunctions",
            span: term.span,
        });
    }
    if matches!(term.traversal, TermTraversal::Cascade { .. }) {
        return Err(EcsQueryError::InvalidCascade {
            relation: TextHead::of(match term.traversal {
                TermTraversal::Cascade { rel } => rel,
                TermTraversal::SelfOnly | TermTraversal::Up { .. } | TermTraversal::SelfUp { .. } => {
                    ""
                }
            }),
            reason: "`cascade(...)` cannot appear inside an `||` disjunction",
            span: term.span,
        });
    }
    Ok(())
}

fn parse_single_term<'a>(cur: &mut DslCursor<'a>) -> Result<EcsQueryTerm<'a>, EcsQueryError> {
    cur.skip_ws_and_comments();
    let term_start = cur.pos_u32();

    let mut access: Option<TermAccess> = None;
    let mut oper: Option<TermOper> = None;

    // Parse prefix modifiers in either order: `[in] ?Health` or `?[in] Health`,
    // plus `&Position`, `&mut Velocity`, `mut Velocity`, `!Disabled`, `?mut Health`.
    loop {
        cur.skip_ws_and_comments();
        let mod_start = cur.pos_u32();
        match cur.peek() {
            Some(b'[') => {
                let parsed = parse_bracket_access(cur)?;
                if access.is_some() {
                    return Err(EcsQueryError::InvalidModifier {
                        modifier: TextHead::of(access_label(parsed)),
                        reason: "duplicate access modifier on the same query term",
                        span: DslSpan::new(mod_start, cur.pos_u32()),
                    });
                }
                access = Some(parsed);
            }
            Some(b'!') => {
                cur.pos += 1;
                if oper.is_some() {
                    return Err(EcsQueryError::InvalidModifier {
                        modifier: TextHead::of("!"),
                        reason: "duplicate or conflicting term operator",
                        span: DslSpan::new(mod_start, cur.pos_u32()),
                    });
                }
                oper = Some(TermOper::Not);
            }
            Some(b'?') => {
                cur.pos += 1;
                if oper.is_some() {
                    return Err(EcsQueryError::InvalidModifier {
                        modifier: TextHead::of("?"),
                        reason: "duplicate or conflicting term operator",
                        span: DslSpan::new(mod_start, cur.pos_u32()),
                    });
                }
                oper = Some(TermOper::Optional);
            }
            Some(b'&') => {
                cur.pos += 1;
                cur.skip_ws_and_comments();
                let parsed = if try_eat_keyword(cur, "mut") {
                    TermAccess::InOut
                } else {
                    TermAccess::In
                };
                if access.is_some() {
                    return Err(EcsQueryError::InvalidModifier {
                        modifier: TextHead::of(if parsed.is_mutable() { "&mut" } else { "&" }),
                        reason: "duplicate access modifier on the same query term",
                        span: DslSpan::new(mod_start, cur.pos_u32()),
                    });
                }
                access = Some(parsed);
            }
            Some(b'm') if try_eat_keyword(cur, "mut") => {
                if access.is_some() {
                    return Err(EcsQueryError::InvalidModifier {
                        modifier: TextHead::of("mut"),
                        reason: "duplicate access modifier on the same query term",
                        span: DslSpan::new(mod_start, cur.pos_u32()),
                    });
                }
                access = Some(TermAccess::InOut);
            }
            _ => break,
        }
    }

    let final_oper = oper.unwrap_or(TermOper::And);
    let explicit_access = access.is_some();
    let final_access = match access {
        Some(a) => a,
        None => match final_oper {
            TermOper::Not => TermAccess::None,
            TermOper::And | TermOper::Optional | TermOper::Or => TermAccess::In,
        },
    };

    if final_oper == TermOper::Not && final_access.is_mutable() {
        return Err(EcsQueryError::InvalidModifier {
            modifier: TextHead::of(access_label(final_access)),
            reason: "negated `!` terms cannot request mutable `[inout]`/`[out]` access",
            span: DslSpan::new(term_start, cur.pos_u32()),
        });
    }

    cur.skip_ws_and_comments();
    let mut subject = TermSubject::This;
    let mut has_prefix_subject = false;

    // Optional `$var.Pred` subject prefix.
    if cur.peek() == Some(b'$') {
        let (var_name, var_span) = cur.parse_var_name()?;
        cur.expect_byte(b'.', "`.` after subject variable `$var`")?;
        subject = if var_name == "this" { TermSubject::This } else { TermSubject::Var(var_name) };
        has_prefix_subject = true;
        let _ = var_span;
    }

    cur.skip_ws_and_comments();
    let mut traversal = TermTraversal::SelfOnly;
    let mut changed_only = false;

    let pred = if cur.peek() == Some(b'(') {
        parse_pair_pred(cur)?
    } else {
        let (name, _) = cur.parse_scoped_ident("component, tag, or `(Rel, Target)` pair")?;
        cur.skip_ws_and_comments();
        if name == "changed" && cur.peek() == Some(b'(') {
            cur.expect_byte(b'(', "`(` after `changed`")?;
            let (inner_name, _) = cur.parse_scoped_ident("component name inside `changed(...)`")?;
            cur.skip_ws_and_comments();
            if cur.peek() == Some(b'(') {
                parse_term_modifiers(cur, &mut subject, has_prefix_subject, &mut traversal)?;
            }
            cur.expect_byte(b')', "`)` closing `changed(...)`")?;
            changed_only = true;
            TermPred::Component(inner_name)
        } else {
            // Optional parenthesized traversal/source modifier list:
            // `Position(up(ChildOf))`, `Transform(cascade(ChildOf))`, `Color(self|up(IsA))`,
            // `Position($parent)`, `Position($parent, up(ChildOf))`.
            if cur.peek() == Some(b'(') {
                parse_term_modifiers(cur, &mut subject, has_prefix_subject, &mut traversal)?;
            }
            TermPred::Component(name)
        }
    };

    let span = DslSpan::new(term_start, cur.pos_u32());

    if final_oper == TermOper::Not
        && let TermTraversal::Cascade { rel } = traversal
    {
        return Err(EcsQueryError::InvalidCascade {
            relation: TextHead::of(rel),
            reason: "`cascade(...)` cannot be negated with `!`",
            span,
        });
    }

    if matches!(pred, TermPred::Pair { .. }) && final_access.is_mutable() {
        return Err(EcsQueryError::InvalidModifier {
            modifier: TextHead::of(access_label(final_access)),
            reason: "relational pair terms are tags/joins and do not support `[inout]`/`[out]`",
            span,
        });
    }

    Ok(EcsQueryTerm {
        access: final_access,
        explicit_access,
        oper: final_oper,
        subject,
        traversal,
        pred,
        changed_only,
        span,
    })
}

fn try_parse_directive_arg<'a>(
    cur: &mut DslCursor<'a>,
    directive: &'static str,
) -> Result<Option<&'a str>, EcsQueryError> {
    let saved = cur.pos;
    if !try_eat_keyword(cur, directive) {
        return Ok(None);
    }
    cur.skip_ws_and_comments();
    if cur.peek() != Some(b'(') {
        cur.pos = saved;
        return Ok(None);
    }
    cur.expect_byte(b'(', "`(`")?;
    let (arg, _) = cur.parse_scoped_ident("relation or component name")?;
    cur.expect_byte(b')', "`)`")?;
    Ok(Some(arg))
}

fn access_label(access: TermAccess) -> &'static str {
    match access {
        TermAccess::In => "[in]",
        TermAccess::Out => "[out]",
        TermAccess::InOut => "[inout]",
        TermAccess::None => "[none]",
    }
}

fn try_eat_keyword(cur: &mut DslCursor<'_>, kw: &str) -> bool {
    cur.skip_ws_and_comments();
    let rest = cur.src.get(cur.pos..).unwrap_or("");
    if !rest.starts_with(kw) {
        return false;
    }
    let after_pos = cur.pos.saturating_add(kw.len());
    let after = cur.bytes.get(after_pos).copied();
    if after.is_some_and(|b| is_ident_continue_byte(u32::from(b))) {
        return false;
    }
    // Do not consume `mut` when it is the leading segment of a scoped path (`mut::Position`).
    if after == Some(b':') && cur.bytes.get(after_pos.saturating_add(1)) == Some(&b':') {
        return false;
    }
    cur.pos = after_pos;
    true
}

fn parse_bracket_access(cur: &mut DslCursor<'_>) -> Result<TermAccess, EcsQueryError> {
    let start = cur.pos_u32();
    cur.expect_byte(b'[', "`[`")?;
    let (word, word_span) = cur.parse_ident("access modifier (`in`, `out`, `inout`, `none`)")?;
    cur.expect_byte(b']', "`]`")?;
    match word {
        "in" => Ok(TermAccess::In),
        "out" => Ok(TermAccess::Out),
        "inout" => Ok(TermAccess::InOut),
        "none" => Ok(TermAccess::None),
        other => Err(EcsQueryError::InvalidModifier {
            modifier: TextHead::of(other),
            reason: "expected `[in]`, `[out]`, `[inout]`, or `[none]`",
            span: DslSpan::new(start, word_span.start.saturating_add(word_span.len).saturating_add(1)),
        }),
    }
}

fn parse_pair_pred<'a>(cur: &mut DslCursor<'a>) -> Result<TermPred<'a>, EcsQueryError> {
    cur.expect_byte(b'(', "`(`")?;
    let rel = parse_pair_elem(cur, "pair relation (identifier, `$var`, `*`, or `_`)")?;
    cur.expect_byte(b',', "`,` inside `(Rel, Target)` pair")?;
    let target = parse_pair_elem(cur, "pair target (identifier, `$var`, `*`, or `_`)")?;
    cur.expect_byte(b')', "`)` closing `(Rel, Target)` pair")?;
    Ok(TermPred::Pair { rel, target })
}

fn parse_pair_elem<'a>(
    cur: &mut DslCursor<'a>,
    expected: &'static str,
) -> Result<PairElem<'a>, EcsQueryError> {
    cur.skip_ws_and_comments();
    match cur.peek() {
        Some(b'*') => {
            cur.pos += 1;
            Ok(PairElem::Wildcard)
        }
        Some(b'$') => {
            let (name, span) = cur.parse_var_name()?;
            if name == "this" {
                return Err(EcsQueryError::InvalidModifier {
                    modifier: TextHead::of("$this"),
                    reason: "`$this` cannot be bound inside a pair slot",
                    span,
                });
            }
            Ok(PairElem::Var(name))
        }
        Some(_) => {
            let (name, _) = cur.parse_scoped_ident(expected)?;
            if name == "_" { Ok(PairElem::Any) } else { Ok(PairElem::Named(name)) }
        }
        None => {
            let p = cur.pos_u32();
            Err(EcsQueryError::UnexpectedEof { expected, span: DslSpan::new(p, p) })
        }
    }
}

fn parse_term_modifiers<'a>(
    cur: &mut DslCursor<'a>,
    subject: &mut TermSubject<'a>,
    has_prefix_subject: bool,
    traversal: &mut TermTraversal<'a>,
) -> Result<(), EcsQueryError> {
    let open = cur.pos_u32();
    cur.expect_byte(b'(', "`(`")?;
    cur.skip_ws_and_comments();
    if cur.peek() == Some(b')') {
        return Err(EcsQueryError::InvalidModifier {
            modifier: TextHead::of("()"),
            reason: "empty source/traversal modifier list",
            span: DslSpan::new(open, cur.pos_u32().saturating_add(1)),
        });
    }

    let mut saw_subject_arg = has_prefix_subject;
    let mut saw_traversal = false;

    loop {
        cur.skip_ws_and_comments();
        let arg_start = cur.pos_u32();

        if cur.peek() == Some(b'$') {
            let (var_name, var_span) = cur.parse_var_name()?;
            if saw_subject_arg {
                return Err(EcsQueryError::InvalidModifier {
                    modifier: TextHead::of(var_name),
                    reason: "duplicate subject specifier on query term",
                    span: var_span,
                });
            }
            *subject =
                if var_name == "this" { TermSubject::This } else { TermSubject::Var(var_name) };
            saw_subject_arg = true;
        } else {
            let (word, word_span) = cur.parse_scoped_ident("source or traversal modifier")?;
            cur.skip_ws_and_comments();

            match word {
                "self" => {
                    if cur.eat_byte(b'|') {
                        let (rhs, rhs_span) = cur.parse_ident("`up` after `self|`")?;
                        if rhs != "up" {
                            return Err(EcsQueryError::InvalidModifier {
                                modifier: TextHead::of(rhs),
                                reason: "expected `up` after `self|` (e.g. `self|up(IsA)`)",
                                span: rhs_span,
                            });
                        }
                        let rel = parse_optional_rel_arg(cur, "IsA")?;
                        if saw_traversal {
                            return Err(EcsQueryError::InvalidModifier {
                                modifier: TextHead::of("self|up"),
                                reason: "duplicate traversal modifier on query term",
                                span: DslSpan::new(arg_start, cur.pos_u32()),
                            });
                        }
                        *traversal = TermTraversal::SelfUp { rel };
                        saw_traversal = true;
                    } else {
                        if saw_traversal {
                            return Err(EcsQueryError::InvalidModifier {
                                modifier: TextHead::of("self"),
                                reason: "duplicate traversal modifier on query term",
                                span: word_span,
                            });
                        }
                        *traversal = TermTraversal::SelfOnly;
                        saw_traversal = true;
                    }
                }
                "up" => {
                    let rel = parse_optional_rel_arg(cur, "ChildOf")?;
                    if saw_traversal {
                        return Err(EcsQueryError::InvalidModifier {
                            modifier: TextHead::of("up"),
                            reason: "duplicate traversal modifier on query term",
                            span: DslSpan::new(arg_start, cur.pos_u32()),
                        });
                    }
                    *traversal = TermTraversal::Up { rel };
                    saw_traversal = true;
                }
                "cascade" => {
                    let rel = parse_optional_rel_arg(cur, "ChildOf")?;
                    if saw_traversal {
                        return Err(EcsQueryError::InvalidModifier {
                            modifier: TextHead::of("cascade"),
                            reason: "duplicate traversal modifier on query term",
                            span: DslSpan::new(arg_start, cur.pos_u32()),
                        });
                    }
                    *traversal = TermTraversal::Cascade { rel };
                    saw_traversal = true;
                }
                other => {
                    // Reject unknown call-like modifiers such as `foo(ChildOf)`.
                    if cur.peek() == Some(b'(') {
                        return Err(EcsQueryError::InvalidModifier {
                            modifier: TextHead::of(other),
                            reason: "unknown traversal modifier; expected `up`, `cascade`, or `self|up`",
                            span: word_span,
                        });
                    }
                    if saw_subject_arg {
                        return Err(EcsQueryError::InvalidModifier {
                            modifier: TextHead::of(other),
                            reason: "duplicate source entity on query term",
                            span: word_span,
                        });
                    }
                    *subject = TermSubject::Entity(other);
                    saw_subject_arg = true;
                }
            }
        }

        if cur.eat_byte(b',') {
            continue;
        }
        cur.expect_byte(b')', "`)` closing term modifier list")?;
        break;
    }

    Ok(())
}

fn parse_optional_rel_arg<'a>(
    cur: &mut DslCursor<'a>,
    default_rel: &'a str,
) -> Result<&'a str, EcsQueryError> {
    cur.skip_ws_and_comments();
    if !cur.eat_byte(b'(') {
        return Ok(default_rel);
    }
    let (rel, _) = cur.parse_scoped_ident("traversal relation name")?;
    cur.expect_byte(b')', "`)` closing traversal relation")?;
    Ok(rel)
}

// ---------------------------------------------------------------------------
// 2. Schema (`EcsSchema`) & Comptime Row Synthesis (`Type::struct_from`)
// ---------------------------------------------------------------------------

/// Kind of symbol registered in an [`EcsSchema`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum EcsItemKind {
    /// Data-bearing component with a deterministic [`TypeKey`] and Rust type spelling.
    Component { type_key: TypeKey, rust_type: TextSpan },
    /// Zero-sized tag (never emitted into synthesized row structs).
    Tag,
    /// Relationship entity with Flecs 4.2 traits.
    Relation { traversable: bool, exclusive: bool, symmetric: bool, transitive: bool },
    /// Named target entity (e.g. `Bob` in `(Likes, Bob)`).
    Entity,
}

/// Zero-stored-allocator schema describing registered ECS components, tags, relations, and
/// named entities for compile-time validation and `Type::struct_from` row synthesis.
pub struct EcsSchema {
    names: CapVec<TextSpan>,
    kinds: CapVec<EcsItemKind>,
    text: CapVec<u8>,
}

impl fmt::Debug for EcsSchema {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("EcsSchema").field("items", &self.names.len()).finish()
    }
}

impl Default for EcsSchema {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl EcsSchema {
    /// Create an empty schema with zero allocations.
    #[inline]
    pub const fn new() -> Self {
        Self { names: CapVec::new(), kinds: CapVec::new(), text: CapVec::new() }
    }

    /// Create a schema pre-populated with Flecs 4.2 built-in relations and traits
    /// (`ChildOf`, `IsA`, `Prefab`, `Exclusive`, `Transitive`, `Symmetric`, `OnDeleteCascade`,
    /// `DontFragment`, `OrderedChildren`, `Traversable`, `Acyclic`).
    pub fn with_builtins() -> Result<Self, EcsQueryError> using alloc: Alloc<'_> {
        let mut schema = LinearGuard::new(Self::new(), move |s: Self| {
            s.drop_with(alloc);
        });
        schema.register_relation_full("ChildOf", true, true, false, false)?;
        schema.register_relation_full("IsA", true, false, false, false)?;
        for tag in [
            "Prefab",
            "Any",
            "Exclusive",
            "Symmetric",
            "Transitive",
            "OnDeleteCascade",
            "DontFragment",
            "OrderedChildren",
            "Traversable",
            "Acyclic",
            "SlotOf",
            "Sparse",
            "CanToggle",
            "OneOf",
            "Union",
            "With",
            "OnDeleteTarget",
            "OnInstantiate",
        ] {
            schema.register_tag(tag)?;
        }
        Ok(LinearGuard::dismiss(schema))
    }

    /// Construct an [`EcsSchema`] directly from all components, built-ins, and named entities
    /// currently registered in a live [`World`].
    pub fn from_world(world: &World<'_>) -> Result<Self, EcsQueryError> using alloc: Alloc<'_> {
        let mut schema = LinearGuard::new(Self::new(), move |s: Self| {
            s.drop_with(alloc);
        });

        for meta in world.components() {
            let name = meta.name();
            if schema.lookup(name).is_none() {
                schema.register_component(name, TypeKey::of_named(name), name)?;
            }
        }

        let b = world.builtins();
        for table in world.tables() {
            for &entity in table.entities() {
                let Some(name) = world.entity_name(entity) else {
                    continue;
                };
                if schema.lookup(name).is_some() {
                    continue;
                }
                let traversable = world.has_tag(entity, b.traversable).unwrap_or(false);
                let exclusive = world.has_tag(entity, b.exclusive).unwrap_or(false);
                let symmetric = world.has_tag(entity, b.symmetric).unwrap_or(false);
                let transitive = world.has_tag(entity, b.transitive).unwrap_or(false);
                if entity == b.child_of
                    || entity == b.is_a
                    || traversable
                    || exclusive
                    || symmetric
                    || transitive
                {
                    schema.register_relation_full(
                        name,
                        traversable,
                        exclusive,
                        symmetric,
                        transitive,
                    )?;
                } else {
                    schema.register_tag(name)?;
                }
            }
        }

        Ok(LinearGuard::dismiss(schema))
    }

    #[inline]
    fn str_at(&self, span: TextSpan) -> &str {
        let lo = u32_to_usize(span.start);
        let hi = lo.saturating_add(u32_to_usize(span.len));
        self.text
            .as_slice()
            .get(lo..hi)
            .and_then(|bytes| core::str::from_utf8(bytes).ok())
            .unwrap_or("")
    }

    fn intern(&mut self, s: &str) -> Result<TextSpan, EcsQueryError> using alloc: Alloc<'_> {
        let start = u32::try_from(self.text.len()).map_err(|_| EcsQueryError::AllocFailed)?;
        let len = u32::try_from(s.len()).map_err(|_| EcsQueryError::AllocFailed)?;
        self.text.try_extend_from_slice(s.as_bytes()).map_err(|_| EcsQueryError::AllocFailed)?;
        Ok(TextSpan { start, len })
    }

    fn push_item(&mut self, name: &str, kind: EcsItemKind) -> Result<(), EcsQueryError>
    using alloc: Alloc<'_> {
        if self.names.len() >= MAX_SCHEMA_ITEMS {
            return Err(EcsQueryError::TooManySchemaItems { max: MAX_SCHEMA_ITEMS });
        }
        if self.lookup(name).is_some() {
            return Err(EcsQueryError::DuplicateSchemaItem { name: TextHead::of(name) });
        }
        let saved_text = self.text.len();
        let name_span = self.intern(name)?;
        if self.names.try_push(name_span).is_err() {
            self.text.truncate(saved_text);
            return Err(EcsQueryError::AllocFailed);
        }
        if self.kinds.try_push(kind).is_err() {
            let _ = self.names.pop();
            self.text.truncate(saved_text);
            return Err(EcsQueryError::AllocFailed);
        }
        Ok(())
    }

    /// Register a data-bearing component with an explicit [`TypeKey`] and Rust type name.
    pub fn register_component(
        &mut self,
        name: &str,
        type_key: TypeKey,
        rust_type: &str,
    ) -> Result<(), EcsQueryError>
    using alloc: Alloc<'_> {
        if self.lookup(name).is_some() {
            return Err(EcsQueryError::DuplicateSchemaItem { name: TextHead::of(name) });
        }
        let saved_text = self.text.len();
        let rust_type_span = self.intern(rust_type)?;
        if let Err(err) = self.push_item(
            name,
            EcsItemKind::Component { type_key, rust_type: rust_type_span },
        ) {
            self.text.truncate(saved_text);
            return Err(err);
        }
        Ok(())
    }

    /// Register a data-bearing component backed by Rust type `T`, deriving its [`TypeKey`]
    /// deterministically from `core::any::type_name::<T>()`.
    pub fn register_component_typed<T: 'static>(&mut self, name: &str) -> Result<(), EcsQueryError>
    using alloc: Alloc<'_> {
        let type_key = TypeKey::of_named(core::any::type_name::<T>());
        self.register_component(name, type_key, name)
    }

    /// Register a zero-sized tag.
    pub fn register_tag(&mut self, name: &str) -> Result<(), EcsQueryError>
    using alloc: Alloc<'_> {
        self.push_item(name, EcsItemKind::Tag)
    }

    /// Register a relationship entity with `traversable` and `exclusive` flags.
    pub fn register_relation(
        &mut self,
        name: &str,
        traversable: bool,
        exclusive: bool,
    ) -> Result<(), EcsQueryError>
    using alloc: Alloc<'_> {
        self.register_relation_full(name, traversable, exclusive, false, false)
    }

    /// Register a relationship entity with full Flecs 4.2 trait flags.
    pub fn register_relation_full(
        &mut self,
        name: &str,
        traversable: bool,
        exclusive: bool,
        symmetric: bool,
        transitive: bool,
    ) -> Result<(), EcsQueryError>
    using alloc: Alloc<'_> {
        self.push_item(
            name,
            EcsItemKind::Relation { traversable, exclusive, symmetric, transitive },
        )
    }

    /// Register a named target entity (e.g. `Bob` in `(Likes, Bob)`).
    pub fn register_entity(&mut self, name: &str) -> Result<(), EcsQueryError>
    using alloc: Alloc<'_> {
        self.push_item(name, EcsItemKind::Entity)
    }

    /// Look up a registered symbol by exact name.
    pub fn lookup(&self, name: &str) -> Option<EcsItemKind> {
        for (&span, &kind) in self.names.as_slice().iter().zip(self.kinds.as_slice().iter()) {
            if self.str_at(span) == name {
                return Some(kind);
            }
        }
        None
    }

    /// Resolve the Rust type spelling of a registered component's `rust_type` span.
    #[inline]
    pub fn rust_type_str(&self, span: TextSpan) -> &str {
        self.str_at(span)
    }

    /// Deterministic BLAKE3 content-addressed key of this schema.
    pub fn schema_key(&self) -> TypeKey {
        let iter = self.names.as_slice().iter().zip(self.kinds.as_slice().iter()).map(
            |(&name_span, &kind)| {
                let kind_key = match kind {
                    EcsItemKind::Component { type_key, .. } => TypeKey::of_generic(
                        TypeKey::of_named("blaze_ecs::schema::Component"),
                        &[type_key],
                    ),
                    EcsItemKind::Tag => TypeKey::of_named("blaze_ecs::schema::Tag"),
                    EcsItemKind::Relation { traversable, exclusive, symmetric, transitive } => {
                        let bits = u64::from(traversable)
                            | (u64::from(exclusive) << 1)
                            | (u64::from(symmetric) << 2)
                            | (u64::from(transitive) << 3);
                        TypeKey::of_array(TypeKey::of_named("blaze_ecs::schema::Relation"), bits)
                    }
                    EcsItemKind::Entity => TypeKey::of_named("blaze_ecs::schema::Entity"),
                };
                (self.str_at(name_span), FieldVis::Pub, kind_key)
            },
        );
        SynthesizedStructKey::derive(
            TypeKey::of_named("blaze_ecs::query_dsl::EcsSchema"),
            &[],
            StructRepr::Rust,
            iter,
        )
        .as_type_key()
    }

    /// Number of items registered in this schema.
    #[inline]
    pub fn len(&self) -> usize {
        self.names.len()
    }

    /// Free all backing buffers via `using alloc: Alloc<'_>` (must be the same allocator that
    /// populated this schema).
    #[inline]
    pub fn free(self) using alloc: Alloc<'_> {
        self.names.free();
        self.kinds.free();
        self.text.free();
    }
}

impl DropWith<Alloc<'_>> for EcsSchema {
    #[inline]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.names.drop_with(alloc);
        self.kinds.drop_with(alloc);
        self.text.drop_with(alloc);
    }
}

/// Result of synthesizing a typed query iteration row struct into [`ComptimeTypeArena`] via
/// [`ComptimeTypeArena::struct_from`] (`Type::struct_from`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct SynthesizedEcsQueryRow {
    /// First-class [`ComptimeType`] handle of the synthesized iteration row struct.
    pub row_ty: ComptimeType,
    /// Deterministic content-addressed [`SynthesizedStructKey`] of the synthesized row struct.
    pub row_key: SynthesizedStructKey,
    /// Number of fields in the synthesized row struct (excluding omitted `!Not`/`[none]`/tags).
    pub field_count: u32,
    /// Number of bound `$var: Entity` fields in the synthesized row struct.
    pub var_count: u32,
}

#[derive(Clone, Copy)]
struct AccessRecord<'a> {
    subject: TermSubject<'a>,
    component: &'a str,
    mutable: bool,
    span: DslSpan,
}

#[derive(Clone, Copy)]
struct BoundVar<'a> {
    name: &'a str,
    depth: u8,
}

fn find_bound_var(vars: &[BoundVar<'_>], name: &str) -> Option<u8> {
    vars.iter().find(|v| v.name == name).map(|v| v.depth)
}

fn subject_binding_depth(subject: TermSubject<'_>, vars: &[BoundVar<'_>]) -> Option<u8> {
    match subject {
        TermSubject::This | TermSubject::Entity(_) => Some(0),
        TermSubject::Var(v) => find_bound_var(vars, v),
    }
}

fn collect_bound_vars<'a>(
    ast: &EcsQueryAst<'a>,
) -> Result<CapVec<BoundVar<'a>>, EcsQueryError>
using alloc: Alloc<'_> {
    let mut vars = LinearGuard::new(CapVec::<BoundVar<'a>>::new(), move |v: CapVec<BoundVar<'a>>| {
        with alloc = alloc {
            v.free();
        }
    });

    // Fixed-point binding over positive required (`And`) pairs: `$this` is depth 0; any pair
    // anchored at depth `d` binds its `$var` slots at depth `d + 1`.
    for _ in 0..=MAX_DSL_VARS {
        let mut progress = false;
        for &clause in ast.clauses() {
            let EcsQueryClause::Single(idx) = clause else {
                continue;
            };
            let Some(&term) = ast.terms().get(u32_to_usize(idx)) else {
                continue;
            };
            if term.oper != TermOper::And {
                continue;
            }
            let TermPred::Pair { rel, target } = term.pred else {
                continue;
            };
            let Some(subj_depth) = subject_binding_depth(term.subject, vars.as_slice()) else {
                continue;
            };
            let next_depth = subj_depth.saturating_add(1);
            for elem in [rel, target] {
                if let PairElem::Var(v) = elem {
                    if find_bound_var(vars.as_slice(), v).is_none() {
                        if vars.len() >= MAX_DSL_VARS {
                            return Err(EcsQueryError::TooManyVars {
                                max: MAX_DSL_VARS,
                                span: term.span,
                            });
                        }
                        vars.try_push(BoundVar { name: v, depth: next_depth })
                            .map_err(|_| EcsQueryError::AllocFailed)?;
                        progress = true;
                    }
                }
            }
        }
        if !progress {
            break;
        }
    }

    Ok(LinearGuard::dismiss(vars))
}

/// Pure read-only validation of `ast` against `schema` without mutating any [`ComptimeTypeArena`].
///
/// Verifies:
/// 1. Every referenced component, tag, relation, and entity exists in `schema`.
/// 2. Every `up(Rel)` / `self|up(Rel)` / `cascade(Rel)` relation is marked `traversable`, and
///    at most one distinct `cascade` relation is requested.
/// 3. Every `$var` reference is bound by a positive required pair reachable from `$this`.
/// 4. Zero mutable aliasing conflicts (`[inout]`/`[out]` + `[in]` or double `[inout]` on the same
///    subject & component, or mutable access to shared `up`/`self|up`/`$var` entities).
pub fn validate_ecs_query(schema: &EcsSchema, ast: &EcsQueryAst<'_>) -> Result<(), EcsQueryError>
using alloc: Alloc<'_> {
    if ast.terms().is_empty() {
        return Err(EcsQueryError::EmptyQuery);
    }

    let bound_vars = LinearGuard::new(collect_bound_vars(ast)?, move |v: CapVec<BoundVar<'_>>| {
        with alloc = alloc {
            v.free();
        }
    });

    let mut accesses = LinearGuard::new(
        CapVec::<AccessRecord<'_>>::new(),
        move |v: CapVec<AccessRecord<'_>>| {
            with alloc = alloc {
                v.free();
            }
        },
    );

    let mut cascade_rel: Option<&str> = None;

    for &term in ast.terms() {
        // 1. Validate subject.
        match term.subject {
            TermSubject::This => {}
            TermSubject::Var(v) => {
                if find_bound_var(bound_vars.as_slice(), v).is_none() {
                    return Err(EcsQueryError::UnboundVar {
                        var: TextHead::of(v),
                        span: term.span,
                    });
                }
            }
            TermSubject::Entity(e) => {
                if schema.lookup(e).is_none() {
                    return Err(EcsQueryError::UnknownComponent {
                        name: TextHead::of(e),
                        span: term.span,
                    });
                }
            }
        }

        // 2. Validate traversal modifier & cascade uniqueness.
        match term.traversal {
            TermTraversal::SelfOnly => {}
            TermTraversal::Up { rel } | TermTraversal::SelfUp { rel } => {
                validate_traversable_rel(schema, rel, term.span)?;
            }
            TermTraversal::Cascade { rel } => {
                validate_traversable_rel(schema, rel, term.span)?;
                if term.subject != TermSubject::This {
                    return Err(EcsQueryError::InvalidCascade {
                        relation: TextHead::of(rel),
                        reason: "`cascade(...)` only applies to `$this` terms",
                        span: term.span,
                    });
                }
                if let Some(prev) = cascade_rel {
                    if prev != rel {
                        return Err(EcsQueryError::InvalidCascade {
                            relation: TextHead::of(rel),
                            reason: "query cannot specify two distinct `cascade(...)` relations",
                            span: term.span,
                        });
                    }
                } else {
                    cascade_rel = Some(rel);
                }
            }
        }

        // 3. Validate predicate & check aliasing.
        match term.pred {
            TermPred::Component(name) => {
                let Some(kind) = schema.lookup(name) else {
                    return Err(EcsQueryError::UnknownComponent {
                        name: TextHead::of(name),
                        span: term.span,
                    });
                };

                let is_component = matches!(kind, EcsItemKind::Component { .. });
                if !is_component && term.access.is_mutable() {
                    return Err(EcsQueryError::InvalidModifier {
                        modifier: TextHead::of(access_label(term.access)),
                        reason: "only data components support mutable `[inout]`/`[out]` access",
                        span: term.span,
                    });
                }

                if is_component && term.oper != TermOper::Not && term.access.is_fetched() {
                    let is_mut = term.access.is_mutable();

                    // Check same-(subject, component) aliasing first so `[inout] X, [in] X`
                    // reports both spans clearly.
                    for prev in accesses.as_slice() {
                        if prev.subject == term.subject
                            && prev.component == name
                            && (prev.mutable || is_mut)
                        {
                            return Err(EcsQueryError::MutAliasConflict {
                                component: TextHead::of(name),
                                subject: TextHead::of(term.subject.label()),
                                first_span: prev.span,
                                conflict_span: term.span,
                            });
                        }
                    }

                    // Mutable borrows across shared ancestors (`up`/`self|up`) or joined `$var`
                    // entities alias across multiple matched rows — refuse at compile time!
                    if is_mut {
                        match term.traversal {
                            TermTraversal::Up { .. } | TermTraversal::SelfUp { .. } => {
                                return Err(EcsQueryError::MutAliasConflict {
                                    component: TextHead::of(name),
                                    subject: TextHead::of(term.subject.label()),
                                    first_span: term.span,
                                    conflict_span: term.span,
                                });
                            }
                            TermTraversal::SelfOnly | TermTraversal::Cascade { .. } => {}
                        }
                        match term.subject {
                            TermSubject::Var(_) | TermSubject::Entity(_) => {
                                return Err(EcsQueryError::MutAliasConflict {
                                    component: TextHead::of(name),
                                    subject: TextHead::of(term.subject.label()),
                                    first_span: term.span,
                                    conflict_span: term.span,
                                });
                            }
                            TermSubject::This => {}
                        }
                    }

                    accesses
                        .try_push(AccessRecord {
                            subject: term.subject,
                            component: name,
                            mutable: is_mut,
                            span: term.span,
                        })
                        .map_err(|_| EcsQueryError::AllocFailed)?;
                }
            }
            TermPred::Pair { rel, target } => {
                for elem in [rel, target] {
                    match elem {
                        PairElem::Named(name) => {
                            if schema.lookup(name).is_none() {
                                return Err(EcsQueryError::UnknownComponent {
                                    name: TextHead::of(name),
                                    span: term.span,
                                });
                            }
                        }
                        PairElem::Var(v) => {
                            if find_bound_var(bound_vars.as_slice(), v).is_none() {
                                return Err(EcsQueryError::UnboundVar {
                                    var: TextHead::of(v),
                                    span: term.span,
                                });
                            }
                        }
                        PairElem::Wildcard | PairElem::Any => {}
                    }
                }
            }
        }
    }

    if let Some(rel) = ast.group_by_rel {
        if rel != "Parent" && schema.lookup(rel).is_none() {
            return Err(EcsQueryError::UnknownComponent {
                name: TextHead::of(rel),
                span: DslSpan::EMPTY,
            });
        }
    }
    if let Some(comp) = ast.order_by_comp {
        if schema.lookup(comp).is_none() {
            return Err(EcsQueryError::UnknownComponent {
                name: TextHead::of(comp),
                span: DslSpan::EMPTY,
            });
        }
    }

    Ok(())
}

fn validate_traversable_rel(
    schema: &EcsSchema,
    rel: &str,
    span: DslSpan,
) -> Result<(), EcsQueryError> {
    match schema.lookup(rel) {
        Some(EcsItemKind::Relation { traversable: true, .. }) => Ok(()),
        Some(EcsItemKind::Relation { traversable: false, .. }) => {
            Err(EcsQueryError::InvalidCascade {
                relation: TextHead::of(rel),
                reason: "relation is not marked `Traversable` in schema",
                span,
            })
        }
        Some(EcsItemKind::Component { .. } | EcsItemKind::Tag | EcsItemKind::Entity) => {
            Err(EcsQueryError::InvalidCascade {
                relation: TextHead::of(rel),
                reason: "expected a `Traversable` relation",
                span,
            })
        }
        None => Err(EcsQueryError::UnknownComponent { name: TextHead::of(rel), span }),
    }
}

#[derive(Clone, Copy)]
struct PlannedRowField {
    name_lo: usize,
    name_hi: usize,
    span: DslSpan,
    kind: PlannedRowFieldKind,
}

#[derive(Clone, Copy)]
enum PlannedRowFieldKind {
    Component { type_key: TypeKey, rust_type: TextSpan, mutable: bool, optional: bool },
    VarEntity,
}

/// Validates `ast` against `schema` and synthesizes the exact typed iteration row struct into
/// `arena` via [`ComptimeTypeArena::struct_from`] (`Type::struct_from`).
///
/// Field mapping:
/// - `[in] Position` -> `position: &Position`
/// - `[inout] Velocity` / `[out] Transform` -> `velocity: &mut Velocity` / `transform: &mut Transform`
/// - `?Health` -> `health: Option<&Health>` (`?mut Health` -> `Option<&mut Health>`)
/// - `A || B` data component branches -> `Option<&A>`, `Option<&B>`
/// - `$parent.Position` -> `parent_position: &Position`
/// - `!Disabled` / `[none] Tag` / zero-sized tags / var-less pairs -> omitted (zero dead fields)
/// - Bound `$parent` -> `parent: Entity`
///
/// On any validation, identifier, or field-collision error, `arena` is left completely untouched.
pub fn synthesize_ecs_query_row(
    arena: &mut ComptimeTypeArena,
    schema: &EcsSchema,
    ast: &EcsQueryAst<'_>,
) -> Result<SynthesizedEcsQueryRow, EcsQueryError>
using alloc: Alloc<'_> {
    // Strict read-only validation BEFORE mutating `arena`!
    validate_ecs_query(schema, ast)?;

    let bound_vars = LinearGuard::new(collect_bound_vars(ast)?, move |v: CapVec<BoundVar<'_>>| {
        with alloc = alloc {
            v.free();
        }
    });

    let mut name_buf = LinearGuard::new(CapVec::<u8>::new(), move |v: CapVec<u8>| {
        with alloc = alloc {
            v.free();
        }
    });
    let mut planned = LinearGuard::new(
        CapVec::<PlannedRowField>::new(),
        move |v: CapVec<PlannedRowField>| {
            with alloc = alloc {
                v.free();
            }
        },
    );
    let mut seen_comp_fields = LinearGuard::new(
        CapVec::<(TermSubject<'_>, &str)>::new(),
        move |v: CapVec<(TermSubject<'_>, &str)>| {
            with alloc = alloc {
                v.free();
            }
        },
    );

    // Phase 1 (read-only wrt `arena`): collect all field names and kinds, validate identifiers
    // and pairwise field-name uniqueness BEFORE touching `arena`.
    for &term in ast.terms() {
        if term.oper == TermOper::Not || !term.access.is_fetched() {
            continue;
        }
        let TermPred::Component(comp_name) = term.pred else {
            continue;
        };
        let Some(EcsItemKind::Component { type_key, rust_type }) = schema.lookup(comp_name) else {
            // Tags, relations, and named entities carry zero payload -> omitted from row.
            continue;
        };

        // Deduplicate repeated identical read-only `(subject, component)` fetches.
        if seen_comp_fields
            .as_slice()
            .iter()
            .any(|&(s, c)| s == term.subject && c == comp_name)
        {
            continue;
        }
        seen_comp_fields
            .try_push((term.subject, comp_name))
            .map_err(|_| EcsQueryError::AllocFailed)?;

        let lo = name_buf.len();
        push_component_field_name(&mut name_buf, term.subject, comp_name)?;
        let hi = name_buf.len();

        let optional = matches!(term.oper, TermOper::Optional | TermOper::Or);
        planned
            .try_push(PlannedRowField {
                name_lo: lo,
                name_hi: hi,
                span: term.span,
                kind: PlannedRowFieldKind::Component {
                    type_key,
                    rust_type,
                    mutable: term.access.is_mutable(),
                    optional,
                },
            })
            .map_err(|_| EcsQueryError::AllocFailed)?;
    }

    for var in bound_vars.as_slice() {
        let lo = name_buf.len();
        push_escaped_ident(&mut name_buf, var.name, "_var")?;
        let hi = name_buf.len();
        planned
            .try_push(PlannedRowField {
                name_lo: lo,
                name_hi: hi,
                span: DslSpan::EMPTY,
                kind: PlannedRowFieldKind::VarEntity,
            })
            .map_err(|_| EcsQueryError::AllocFailed)?;
    }

    let buf_slice = name_buf.as_slice();
    for (i, field) in planned.as_slice().iter().enumerate() {
        let fname = buf_slice
            .get(field.name_lo..field.name_hi)
            .and_then(|bytes| core::str::from_utf8(bytes).ok())
            .unwrap_or("");
        if let Err(reason) = validate_ident(fname) {
            return Err(EcsQueryError::TypeSynthesis(TypeSynthesisError::InvalidFieldName {
                field_index: i,
                name: TextHead::of(fname),
                reason,
            }));
        }
        for prev in planned.as_slice().get(..i).unwrap_or(&[]) {
            let prev_name = buf_slice
                .get(prev.name_lo..prev.name_hi)
                .and_then(|bytes| core::str::from_utf8(bytes).ok())
                .unwrap_or("");
            if prev_name == fname {
                return Err(EcsQueryError::DuplicateRowField {
                    field: TextHead::of(fname),
                    span: field.span,
                });
            }
        }
    }

    // Phase 2: all validation passed — materialize field types into `arena` and synthesize via
    // `ComptimeTypeArena::struct_from` (`Type::struct_from`).
    let mut descs = LinearGuard::new(
        CapVec::<ComptimeFieldDesc<'_>>::new(),
        move |v: CapVec<ComptimeFieldDesc<'_>>| {
            with alloc = alloc {
                v.free();
            }
        },
    );

    let mut entity_ty: Option<ComptimeType> = None;
    for field in planned.as_slice() {
        let fname = buf_slice
            .get(field.name_lo..field.name_hi)
            .and_then(|bytes| core::str::from_utf8(bytes).ok())
            .unwrap_or("");
        let field_ty = match field.kind {
            PlannedRowFieldKind::Component { type_key, rust_type, mutable, optional } => {
                let rust_type_str = schema.rust_type_str(rust_type);
                let base_ty = arena.named(type_key, rust_type_str)?;
                let ref_ty = arena.ref_of(mutable, base_ty)?;
                if optional { arena.option_of(ref_ty)? } else { ref_ty }
            }
            PlannedRowFieldKind::VarEntity => match entity_ty {
                Some(ty) => ty,
                None => {
                    let ty = arena.named(ecs_entity_type_key(), "Entity")?;
                    entity_ty = Some(ty);
                    ty
                }
            },
        };
        descs
            .try_push(ComptimeFieldDesc::new(fname, field_ty, FieldVis::Pub))
            .map_err(|_| EcsQueryError::AllocFailed)?;
    }

    let schema_arg_ty = arena.named(schema.schema_key(), "EcsSchema")?;
    let row_ty = arena.struct_from(
        ecs_query_row_fn_key(),
        &[schema_arg_ty],
        StructDesc::with_repr(descs.as_slice(), StructRepr::Rust),
    )?;
    let row_key = arena
        .get_synthesized_by_ty(row_ty)
        .map(|entry| entry.key)
        .unwrap_or(SynthesizedStructKey([0u8; 32]));

    let field_count = u32::try_from(descs.len()).map_err(|_| EcsQueryError::AllocFailed)?;
    let var_count = u32::try_from(bound_vars.len()).map_err(|_| EcsQueryError::AllocFailed)?;

    Ok(SynthesizedEcsQueryRow { row_ty, row_key, field_count, var_count })
}

fn push_component_field_name(
    out: &mut CapVec<u8>,
    subject: TermSubject<'_>,
    comp_name: &str,
) -> Result<(), EcsQueryError>
using alloc: Alloc<'_> {
    let start = out.len();
    match subject {
        TermSubject::This => {}
        TermSubject::Var(v) => {
            push_snake_bytes(out, v)?;
            out.try_push(b'_').map_err(|_| EcsQueryError::AllocFailed)?;
        }
        TermSubject::Entity(e) => {
            let short_e = e.rsplit("::").next().unwrap_or(e);
            push_snake_bytes(out, short_e)?;
            out.try_push(b'_').map_err(|_| EcsQueryError::AllocFailed)?;
        }
    }
    // Use the trailing segment if `comp_name` is a `::`-scoped path.
    let short = comp_name.rsplit("::").next().unwrap_or(comp_name);
    push_snake_bytes(out, short)?;

    // Escape Rust keywords (`type` -> `r#type`) or disambiguate un-escapable keywords (`self`).
    let written = out
        .as_slice()
        .get(start..)
        .and_then(|bytes| core::str::from_utf8(bytes).ok())
        .unwrap_or("");
    if matches!(written, "crate" | "self" | "Self" | "super" | "_") {
        out.try_extend_from_slice(b"_comp").map_err(|_| EcsQueryError::AllocFailed)?;
    } else if is_rust_keyword(written) {
        let mut tmp = LinearGuard::new(CapVec::<u8>::new(), move |v: CapVec<u8>| {
            with alloc = alloc {
                v.free();
            }
        });
        tmp.try_extend_from_slice(b"r#").map_err(|_| EcsQueryError::AllocFailed)?;
        tmp.try_extend_from_slice(written.as_bytes()).map_err(|_| EcsQueryError::AllocFailed)?;
        out.truncate(start);
        out.try_extend_from_slice(tmp.as_slice()).map_err(|_| EcsQueryError::AllocFailed)?;
    }
    Ok(())
}

fn push_escaped_ident(
    out: &mut CapVec<u8>,
    ident: &str,
    unescapable_suffix: &str,
) -> Result<(), EcsQueryError>
using alloc: Alloc<'_> {
    if matches!(ident, "crate" | "self" | "Self" | "super" | "_") {
        out.try_extend_from_slice(ident.as_bytes()).map_err(|_| EcsQueryError::AllocFailed)?;
        out.try_extend_from_slice(unescapable_suffix.as_bytes())
            .map_err(|_| EcsQueryError::AllocFailed)?;
    } else if is_rust_keyword(ident) {
        out.try_extend_from_slice(b"r#").map_err(|_| EcsQueryError::AllocFailed)?;
        out.try_extend_from_slice(ident.as_bytes()).map_err(|_| EcsQueryError::AllocFailed)?;
    } else {
        out.try_extend_from_slice(ident.as_bytes()).map_err(|_| EcsQueryError::AllocFailed)?;
    }
    Ok(())
}

fn push_snake_bytes(out: &mut CapVec<u8>, s: &str) -> Result<(), EcsQueryError>
using alloc: Alloc<'_> {
    let bytes = s.as_bytes();
    let mut prev: Option<u8> = None;
    for (i, &b) in bytes.iter().enumerate() {
        if b.is_ascii_uppercase() {
            if let Some(p) = prev {
                let next = bytes.get(i.saturating_add(1)).copied().unwrap_or(0);
                let boundary = p != b'_'
                    && (p.is_ascii_lowercase()
                        || p.is_ascii_digit()
                        || (p.is_ascii_uppercase() && next.is_ascii_lowercase()));
                if boundary {
                    out.try_push(b'_').map_err(|_| EcsQueryError::AllocFailed)?;
                }
            }
            out.try_push(b.to_ascii_lowercase()).map_err(|_| EcsQueryError::AllocFailed)?;
        } else {
            out.try_push(b).map_err(|_| EcsQueryError::AllocFailed)?;
        }
        prev = Some(b);
    }
    Ok(())
}

/// Formats a synthesized [`ComptimeType`] row struct into `out`
/// (e.g. `{ position: &Position, velocity: &mut Velocity, health: Option<&Health>, parent: Entity }`).
pub fn format_ecs_row_type(
    arena: &ComptimeTypeArena,
    ty: ComptimeType,
    out: &mut CapVec<u8>,
) -> Result<(), AllocFailure>
using alloc: Alloc<'_> {
    format_row_type_bounded(arena, ty, out, 0)
}

fn format_row_type_bounded(
    arena: &ComptimeTypeArena,
    ty: ComptimeType,
    out: &mut CapVec<u8>,
    depth: usize,
) -> Result<(), AllocFailure>
using alloc: Alloc<'_> {
    if depth >= 32 {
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
            format_row_type_bounded(arena, inner, out, depth + 1)?;
            out.try_extend_from_slice(b">")
        }
        TypeExprKind::VecOf(inner) => {
            out.try_extend_from_slice(b"Vec<")?;
            format_row_type_bounded(arena, inner, out, depth + 1)?;
            out.try_extend_from_slice(b">")
        }
        TypeExprKind::SliceOf(inner) => {
            out.try_extend_from_slice(b"[")?;
            format_row_type_bounded(arena, inner, out, depth + 1)?;
            out.try_extend_from_slice(b"]")
        }
        TypeExprKind::RefOf { mutable, inner } => {
            out.try_extend_from_slice(if mutable { b"&mut " } else { b"&" })?;
            format_row_type_bounded(arena, inner, out, depth + 1)
        }
        TypeExprKind::ArrayOf { elem, len } => {
            out.try_extend_from_slice(b"[")?;
            format_row_type_bounded(arena, elem, out, depth + 1)?;
            out.try_extend_from_slice(b"; ")?;
            push_u64_decimal(out, len)?;
            out.try_extend_from_slice(b"]")
        }
        TypeExprKind::GenericApp { ctor_name, args_start, args_len, .. } => {
            out.try_extend_from_slice(arena.str_at(ctor_name).as_bytes())?;
            out.try_extend_from_slice(b"<")?;
            for (i, &arg) in arena.generic_args_of(args_start, args_len).iter().enumerate() {
                if i > 0 {
                    out.try_extend_from_slice(b", ")?;
                }
                format_row_type_bounded(arena, arg, out, depth + 1)?;
            }
            out.try_extend_from_slice(b">")
        }
        TypeExprKind::Synthesized(key) => {
            let Some(entry) = arena.get_synthesized(key) else {
                return out.try_extend_from_slice(b"{}");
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
                format_row_type_bounded(arena, field.ty, out, depth + 1)?;
            }
            out.try_extend_from_slice(b" }")
        }
        TypeExprKind::PendingSelf(_) => out.try_extend_from_slice(b"<pending>"),
    }
}

fn push_u64_decimal(out: &mut CapVec<u8>, mut v: u64) -> Result<(), AllocFailure>
using alloc: Alloc<'_> {
    let mut digits = [0u8; 20];
    let mut len = 0usize;
    if v == 0 {
        return out.try_extend_from_slice(b"0");
    }
    while v > 0 {
        let d = u8::try_from(v % 10).unwrap_or(0);
        if let Some(slot) = digits.get_mut(len) {
            *slot = b'0' + d;
            len += 1;
        }
        v /= 10;
    }
    while len > 0 {
        len -= 1;
        if let Some(&ch) = digits.get(len) {
            out.try_extend_from_slice(&[ch])?;
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// 3. Cost-Ordered Archetype & Pair Query Planner (`plan_ecs_query`)
// ---------------------------------------------------------------------------

/// Selectivity cost tier used by the query planner (lower executes first).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum CostTier {
    /// Negated archetype exclusion (`!Disabled`, `!(Rel, Target)`): O(log K) table rejection.
    NotFilter = 0,
    /// Concrete `(Rel, Target)` pair filter (narrowest relational partition).
    ExactPairFilter = 1,
    /// Required zero-sized tag filter (`Active`, `[none] Tag`).
    RequiredTag = 2,
    /// Positive pair binding a `$var` with at least one concrete endpoint (`(ChildOf, $parent)`).
    BoundVarPairJoin = 3,
    /// Required data-bearing component (`[in] Position`, `[inout] Velocity`), sorted by narrowest
    /// archetype cardinality first.
    RequiredComponent = 4,
    /// Disjunction clause (`A || B`), evaluated after mandatory `And`/`Not` filters prune tables.
    OrFilter = 5,
    /// Open wildcard or unbound two-variable pair (`(Eats, *)`, `(IsA, _)`, `(*, *)`, `($r, $t)`).
    OpenWildcardPair = 6,
    /// Ancestor graph traversal (`Position(up(ChildOf))`, `Color(self|up(IsA))`).
    UpTraversal = 7,
    /// Predicate anchored on a joined `$var` entity (`$parent.Position`, `!$parent.Disabled`).
    VarSubjectTerm = 8,
    /// Optional fetch (`?Health`): never filters rows, evaluated last on surviving matches.
    OptionalFetch = 9,
}

/// One cost-ordered execution step in an [`EcsQueryPlan`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct PlanStep {
    /// Original index into `ast.clauses()`.
    pub clause_index: u32,
    /// Primary index into `ast.terms()`.
    pub term_index: u32,
    /// Assigned selectivity tier (ascending execution order).
    pub tier: CostTier,
    /// Join dependency depth (`0` = `$this`-anchored, `1+` = depends on bound `$var`s).
    pub join_depth: u8,
    /// Estimated (or exact live-world) matching archetype table count.
    pub estimated_tables: u32,
    /// Estimated (or exact live-world) matching entity row count.
    pub estimated_rows: u64,
}

/// Cost-ordered, zero-stored-allocator query plan produced by [`plan_ecs_query`].
pub struct EcsQueryPlan {
    steps: CapVec<PlanStep>,
    cascade_rel: Option<TextSpan>,
    var_names: CapVec<TextSpan>,
    text: CapVec<u8>,
}

impl fmt::Debug for EcsQueryPlan {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("EcsQueryPlan")
            .field("steps", &self.steps.len())
            .field("cascade", &self.cascade_relation())
            .field("vars", &self.var_names.len())
            .finish()
    }
}

impl EcsQueryPlan {
    #[inline]
    fn empty() -> Self {
        Self {
            steps: CapVec::new(),
            cascade_rel: None,
            var_names: CapVec::new(),
            text: CapVec::new(),
        }
    }

    #[inline]
    fn str_at(&self, span: TextSpan) -> &str {
        let lo = u32_to_usize(span.start);
        let hi = lo.saturating_add(u32_to_usize(span.len));
        self.text
            .as_slice()
            .get(lo..hi)
            .and_then(|bytes| core::str::from_utf8(bytes).ok())
            .unwrap_or("")
    }

    fn intern(&mut self, s: &str) -> Result<TextSpan, EcsQueryError> using alloc: Alloc<'_> {
        let start = u32::try_from(self.text.len()).map_err(|_| EcsQueryError::AllocFailed)?;
        let len = u32::try_from(s.len()).map_err(|_| EcsQueryError::AllocFailed)?;
        self.text.try_extend_from_slice(s.as_bytes()).map_err(|_| EcsQueryError::AllocFailed)?;
        Ok(TextSpan { start, len })
    }

    /// Planned execution steps sorted from most selective / lowest cost to broadest.
    #[inline]
    pub fn steps(&self) -> &[PlanStep] {
        self.steps.as_slice()
    }

    /// Top-down `cascade(Rel)` relation name, if any term requested hierarchical cascade ordering.
    #[inline]
    pub fn cascade_relation(&self) -> Option<&str> {
        self.cascade_rel.map(|span| self.str_at(span))
    }

    /// Number of bound `$var` variables in this plan.
    #[inline]
    pub fn var_count(&self) -> usize {
        self.var_names.len()
    }

    /// Name of bound variable slot `idx` (without `$`).
    #[inline]
    pub fn var_name(&self, idx: usize) -> Option<&str> {
        self.var_names.as_slice().get(idx).copied().map(|s| self.str_at(s))
    }

    /// Free all backing buffers via `using alloc: Alloc<'_>` (must be the same allocator that
    /// populated this schema).
    #[inline]
    pub fn free(self) using alloc: Alloc<'_> {
        self.steps.free();
        self.var_names.free();
        self.text.free();
    }
}

impl DropWith<Alloc<'_>> for EcsQueryPlan {
    #[inline]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.steps.drop_with(alloc);
        self.var_names.drop_with(alloc);
        self.text.drop_with(alloc);
    }
}

fn term_uses_var(term: EcsQueryTerm<'_>) -> bool {
    if matches!(term.subject, TermSubject::Var(_)) {
        return true;
    }
    match term.pred {
        TermPred::Component(_) => false,
        TermPred::Pair { rel, target } => {
            matches!(rel, PairElem::Var(_)) || matches!(target, PairElem::Var(_))
        }
    }
}

fn classify_term_tier(schema: &EcsSchema, term: EcsQueryTerm<'_>) -> CostTier {
    match term.oper {
        TermOper::Optional => return CostTier::OptionalFetch,
        TermOper::Or => return CostTier::OrFilter,
        TermOper::Not => {
            return if term_uses_var(term) {
                CostTier::VarSubjectTerm
            } else {
                CostTier::NotFilter
            };
        }
        TermOper::And => {}
    }

    // Positive pair joins binding a `$var` must run in join-dependency order BEFORE
    // `VarSubjectTerm` predicates that read components from those bound variables.
    if let TermPred::Pair { rel, target } = term.pred {
        let has_var = matches!(rel, PairElem::Var(_)) || matches!(target, PairElem::Var(_));
        let has_concrete =
            matches!(rel, PairElem::Named(_)) || matches!(target, PairElem::Named(_));
        let has_wild = matches!(rel, PairElem::Wildcard | PairElem::Any)
            || matches!(target, PairElem::Wildcard | PairElem::Any);

        return if has_var {
            if has_concrete {
                CostTier::BoundVarPairJoin
            } else {
                CostTier::OpenWildcardPair
            }
        } else if has_wild {
            CostTier::OpenWildcardPair
        } else {
            match term.subject {
                TermSubject::Var(_) => CostTier::VarSubjectTerm,
                TermSubject::This | TermSubject::Entity(_) => CostTier::ExactPairFilter,
            }
        };
    }

    if matches!(term.subject, TermSubject::Var(_)) {
        return CostTier::VarSubjectTerm;
    }

    match term.traversal {
        TermTraversal::Up { .. } | TermTraversal::SelfUp { .. } => return CostTier::UpTraversal,
        TermTraversal::SelfOnly | TermTraversal::Cascade { .. } => {}
    }

    match term.pred {
        TermPred::Component(name) => match schema.lookup(name) {
            Some(EcsItemKind::Component { .. }) => CostTier::RequiredComponent,
            Some(EcsItemKind::Tag | EcsItemKind::Relation { .. } | EcsItemKind::Entity) | None => {
                CostTier::RequiredTag
            }
        },
        TermPred::Pair { .. } => CostTier::ExactPairFilter,
    }
}

fn static_estimate_for_tier(tier: CostTier) -> (u32, u64) {
    match tier {
        CostTier::NotFilter => (1, 0),
        CostTier::ExactPairFilter => (2, 16),
        CostTier::RequiredTag => (4, 64),
        CostTier::BoundVarPairJoin => (8, 128),
        CostTier::RequiredComponent => (16, 256),
        CostTier::OrFilter => (32, 512),
        CostTier::OpenWildcardPair => (64, 1024),
        CostTier::UpTraversal => (96, 2048),
        CostTier::VarSubjectTerm => (128, 4096),
        CostTier::OptionalFetch => (u32::MAX, u64::MAX),
    }
}

/// Validates `ast` against `schema` and constructs a deterministic cost-ordered [`EcsQueryPlan`].
pub fn plan_ecs_query(
    schema: &EcsSchema,
    ast: &EcsQueryAst<'_>,
) -> Result<EcsQueryPlan, EcsQueryError>
using alloc: Alloc<'_> {
    plan_ecs_query_with_estimator(schema, ast, |_, tier| static_estimate_for_tier(tier))
}

fn term_required_depth(term: EcsQueryTerm<'_>, vars: &[BoundVar<'_>]) -> u8 {
    let mut depth = subject_binding_depth(term.subject, vars).unwrap_or(0);
    // For positive `And` pairs, pair `$var`s may be BOUND by this term (so they depend only on
    // `term.subject`'s depth). For negated, optional, or `||` pairs, any `$var` in a pair slot
    // MUST already be bound before this term runs.
    if term.oper != TermOper::And
        && let TermPred::Pair { rel, target } = term.pred
    {
        for elem in [rel, target] {
            if let PairElem::Var(v) = elem {
                let d = find_bound_var(vars, v).unwrap_or(0);
                if d > depth {
                    depth = d;
                }
            }
        }
    }
    depth
}

fn plan_ecs_query_with_estimator<F>(
    schema: &EcsSchema,
    ast: &EcsQueryAst<'_>,
    mut estimate: F,
) -> Result<EcsQueryPlan, EcsQueryError>
using alloc: Alloc<'_>
where
    F: FnMut(EcsQueryClause, CostTier) -> (u32, u64),
{
    validate_ecs_query(schema, ast)?;

    let bound_vars = LinearGuard::new(collect_bound_vars(ast)?, move |v: CapVec<BoundVar<'_>>| {
        with alloc = alloc {
            v.free();
        }
    });

    let mut plan = LinearGuard::new(EcsQueryPlan::empty(), move |p: EcsQueryPlan| {
        p.drop_with(alloc);
    });

    for var in bound_vars.as_slice() {
        let span = plan.intern(var.name)?;
        plan.var_names.try_push(span).map_err(|_| EcsQueryError::AllocFailed)?;
    }

    for (clause_i, &clause) in ast.clauses().iter().enumerate() {
        let clause_index = u32::try_from(clause_i).map_err(|_| EcsQueryError::AllocFailed)?;
        let (term_index, tier, join_depth) = match clause {
            EcsQueryClause::Single(t_idx) => {
                let Some(&term) = ast.terms().get(u32_to_usize(t_idx)) else {
                    continue;
                };
                if let TermTraversal::Cascade { rel } = term.traversal
                    && plan.cascade_rel.is_none()
                {
                    plan.cascade_rel = Some(plan.intern(rel)?);
                }
                let tier = classify_term_tier(schema, term);
                let depth = term_required_depth(term, bound_vars.as_slice());
                (t_idx, tier, depth)
            }
            EcsQueryClause::OrGroup { start, .. } => {
                let mut max_depth = 0u8;
                let mut uses_var = false;
                for &term in ast.clause_terms(clause) {
                    if term_uses_var(term) {
                        uses_var = true;
                    }
                    let d = term_required_depth(term, bound_vars.as_slice());
                    if d > max_depth {
                        max_depth = d;
                    }
                }
                let tier = if uses_var || max_depth > 0 {
                    CostTier::VarSubjectTerm
                } else {
                    CostTier::OrFilter
                };
                (start, tier, max_depth)
            }
        };

        let (estimated_tables, estimated_rows) = estimate(clause, tier);
        plan.steps
            .try_push(PlanStep {
                clause_index,
                term_index,
                tier,
                join_depth,
                estimated_tables,
                estimated_rows,
            })
            .map_err(|_| EcsQueryError::AllocFailed)?;
    }

    // Deterministic dependency-safe cost sort:
    // 1. Non-optional filters/joins first (`is_optional = 0`), optional fetches last (`1`).
    // 2. `join_depth` ascending so every depth-`d` binder runs before any depth-`(d+1)` consumer,
    //    even across mixed tiers (e.g. depth-0 `($rel, $parent)` before depth-1 `$parent.(ChildOf, $gp)`).
    // 3. `tier` ascending within each join depth (`NotFilter < ExactPairFilter < RequiredTag <
    //    BoundVarPairJoin < RequiredComponent < OrFilter < OpenWildcardPair < UpTraversal < VarSubjectTerm`).
    // 4. `estimated_tables`, `estimated_rows`, and `clause_index` ascending (narrowest archetypes first).
    plan.steps.as_mut_slice().sort_unstable_by_key(|s| {
        (
            u8::from(s.tier == CostTier::OptionalFetch),
            s.join_depth,
            s.tier,
            s.estimated_tables,
            s.estimated_rows,
            s.clause_index,
        )
    });

    Ok(LinearGuard::dismiss(plan))
}

// ---------------------------------------------------------------------------
// 4. Compiled Live Query (`CompiledEcsQuery`) & `World::exec_dsl_query`
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum CompiledSubject {
    This,
    Var(u16),
    Entity(Entity),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum CompiledPairElem {
    Concrete(Entity),
    Var(u16),
    Wildcard,
    Any,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum CompiledBranch {
    Id {
        subject: CompiledSubject,
        id: Id,
        is_sparse_tag: Option<Entity>,
        is_sparse_pair: Option<(Entity, Option<Entity>)>,
    },
    Pair {
        subject: CompiledSubject,
        rel: CompiledPairElem,
        target: CompiledPairElem,
        rel_is_sparse: bool,
    },
    Traverse {
        subject: CompiledSubject,
        cid: ComponentId,
        rel: Entity,
        include_self: bool,
    },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum TraverseMode {
    Required,
    Optional,
    Negated,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum CompiledOp {
    NotId {
        subject: CompiledSubject,
        id: Id,
        is_sparse_tag: Option<Entity>,
        is_sparse_pair: Option<(Entity, Option<Entity>)>,
        is_transitive: bool,
    },
    NotPair {
        subject: CompiledSubject,
        rel: CompiledPairElem,
        target: CompiledPairElem,
        rel_is_sparse: bool,
    },
    RequireId {
        subject: CompiledSubject,
        id: Id,
        is_sparse_tag: Option<Entity>,
        is_sparse_pair: Option<(Entity, Option<Entity>)>,
        is_sparse_comp: bool,
        changed_only: bool,
        is_transitive: bool,
    },
    BindPair {
        subject: CompiledSubject,
        rel: CompiledPairElem,
        target: CompiledPairElem,
        any_only: bool,
        rel_is_sparse: bool,
    },
    OrGroup {
        start: u32,
        len: u32,
        all_this_archetype: bool,
    },
    TraverseComponent {
        subject: CompiledSubject,
        cid: ComponentId,
        rel: Entity,
        include_self: bool,
        mode: TraverseMode,
        traversed_slot: u16,
    },
    OptionalCheck,
}

/// One pre-compiled, selectivity-ordered step inside a [`CompiledEcsQuery`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CompiledStep {
    pub tier: CostTier,
    pub join_depth: u8,
    pub estimated_tables: u32,
    pub estimated_rows: u64,
    op: CompiledOp,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct CompiledAccess {
    subject: CompiledSubject,
    cid: ComponentId,
    can_read: bool,
    can_write: bool,
    optional: bool,
    traversed_slot: Option<u16>,
}

/// Pre-compiled, zero-string-parsing live query plan bound to a [`World`]'s resolved
/// [`ComponentId`]s and [`Entity`] handles.
///
/// Built once by [`compile_ecs_query`] (or [`compile_ecs_query_with_row`]) and executed repeatedly
/// via [`World::exec_compiled_query`] with zero runtime DSL parsing.
#[blaze::linear]
pub struct CompiledEcsQuery {
    steps: CapVec<CompiledStep>,
    or_branches: CapVec<CompiledBranch>,
    accesses: CapVec<CompiledAccess>,
    var_names: CapVec<TextSpan>,
    var_text: CapVec<u8>,
    traversed_slot_count: u16,
    cascade_rel: Option<Entity>,
    group_by_rel: Option<Entity>,
    group_by_parent: bool,
    order_by_cid: Option<ComponentId>,
    changed_since: u64,
    include_prefabs: bool,
}

impl fmt::Debug for CompiledEcsQuery {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CompiledEcsQuery")
            .field("steps", &self.steps.len())
            .field("accesses", &self.accesses.len())
            .field("vars", &self.var_names.len())
            .field("cascade_rel", &self.cascade_rel)
            .field("group_by_rel", &self.group_by_rel)
            .field("group_by_parent", &self.group_by_parent)
            .field("order_by_cid", &self.order_by_cid)
            .finish()
    }
}

impl CompiledEcsQuery {
    #[inline]
    fn empty() -> Self {
        Self {
            steps: CapVec::new(),
            or_branches: CapVec::new(),
            accesses: CapVec::new(),
            var_names: CapVec::new(),
            var_text: CapVec::new(),
            traversed_slot_count: 0,
            cascade_rel: None,
            group_by_rel: None,
            group_by_parent: false,
            order_by_cid: None,
            changed_since: 0,
            include_prefabs: false,
        }
    }

    #[inline]
    fn str_at(&self, span: TextSpan) -> &str {
        let lo = u32_to_usize(span.start);
        let hi = lo.saturating_add(u32_to_usize(span.len));
        self.var_text
            .as_slice()
            .get(lo..hi)
            .and_then(|bytes| core::str::from_utf8(bytes).ok())
            .unwrap_or("")
    }

    fn intern_var(&mut self, name: &str) -> Result<TextSpan, EcsQueryError>
    using alloc: Alloc<'_> {
        let start = u32::try_from(self.var_text.len()).map_err(|_| EcsQueryError::AllocFailed)?;
        let len = u32::try_from(name.len()).map_err(|_| EcsQueryError::AllocFailed)?;
        self.var_text
            .try_extend_from_slice(name.as_bytes())
            .map_err(|_| EcsQueryError::AllocFailed)?;
        Ok(TextSpan { start, len })
    }

    /// Cost-ordered compiled execution steps.
    #[inline]
    pub fn steps(&self) -> &[CompiledStep] {
        self.steps.as_slice()
    }

    /// Resolved top-down `cascade` relation entity, if any.
    #[inline]
    pub const fn cascade_relation(&self) -> Option<Entity> {
        self.cascade_rel
    }

    /// Number of bound `$var` variables in this query.
    #[inline]
    pub fn var_count(&self) -> usize {
        self.var_names.len()
    }

    /// Look up the zero-based variable slot index of `$name` (without `$`).
    pub fn var_index(&self, name: &str) -> Option<usize> {
        for (i, &span) in self.var_names.as_slice().iter().enumerate() {
            if self.str_at(span) == name {
                return Some(i);
            }
        }
        None
    }

    /// Name of variable slot `idx` (without `$`).
    #[inline]
    pub fn var_name(&self, idx: usize) -> Option<&str> {
        self.var_names.as_slice().get(idx).copied().map(|s| self.str_at(s))
    }

    /// Control whether `Prefab`-tagged entities are matched (defaults to `false`, matching Flecs 4.2).
    #[inline]
    pub fn set_include_prefabs(&mut self, include: bool) {
        self.include_prefabs = include;
    }

    /// Set the change-detection baseline tick used by `changed(Comp)` terms.
    #[inline]
    pub fn set_changed_since(&mut self, tick: u64) {
        self.changed_since = tick;
    }

    /// Baseline tick used by `changed(Comp)` terms.
    #[inline]
    pub const fn changed_since(&self) -> u64 {
        self.changed_since
    }

    /// Resolved `group_by(Rel)` relation entity, if any.
    #[inline]
    pub const fn group_by_relation(&self) -> Option<Entity> {
        self.group_by_rel
    }

    /// Whether `group_by(Parent)` non-fragmenting hierarchy grouping is enabled.
    #[inline]
    pub const fn is_group_by_parent(&self) -> bool {
        self.group_by_parent
    }

    /// Resolved `order_by(Comp)` component id, if any.
    #[inline]
    pub const fn order_by_component(&self) -> Option<ComponentId> {
        self.order_by_cid
    }

    /// Free all backing buffers via `using alloc: Alloc<'_>` (must be the same allocator that
    /// populated this schema).
    #[inline]
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.steps.free();
        self.or_branches.free();
        self.accesses.free();
        self.var_names.free();
        self.var_text.free();
    }
}

impl DropWith<Alloc<'_>> for CompiledEcsQuery {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.steps.drop_with(alloc);
        self.or_branches.drop_with(alloc);
        self.accesses.drop_with(alloc);
        self.var_names.drop_with(alloc);
        self.var_text.drop_with(alloc);
    }
}

impl DropWith<Bump<'_>> for CompiledEcsQuery {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, bump: Bump<'_>) {
        self.steps.drop_with(bump);
        self.or_branches.drop_with(bump);
        self.accesses.drop_with(bump);
        self.var_names.drop_with(bump);
        self.var_text.drop_with(bump);
    }
}

impl DropWith<Arena<'_>> for CompiledEcsQuery {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, arena: Arena<'_>) {
        self.steps.drop_with(arena);
        self.or_branches.drop_with(arena);
        self.accesses.drop_with(arena);
        self.var_names.drop_with(arena);
        self.var_text.drop_with(arena);
    }
}

/// Incrementally cached Flecs 4.2 DSL query handle (`compile_cached_dsl_query` /
/// `exec_cached_dsl_query`).
///
/// Caches statically matching [`TableId`]s across frames, syncing only newly created tables in
/// `O(delta_tables)`, and automatically tracks `last_exec_tick` for `changed(Comp)` terms!
#[blaze::linear]
pub struct CachedDslQuery {
    compiled: CompiledEcsQuery,
    matched_tables: CapVec<TableId>,
    last_table_count: usize,
    last_exec_tick: u64,
    table_sync_hits: u64,
}

impl CachedDslQuery {
    /// Underlying compiled DSL query.
    #[inline]
    pub fn compiled(&self) -> &CompiledEcsQuery {
        &self.compiled
    }

    /// Number of currently cached matching archetype tables.
    #[inline]
    pub fn matched_table_count(&self) -> usize {
        self.matched_tables.len()
    }

    /// World tick observed at the end of the previous [`World::exec_cached_dsl_query`] run.
    #[inline]
    pub const fn last_exec_tick(&self) -> u64 {
        self.last_exec_tick
    }

    /// Causal counter: number of executions that reused the cached table list without full rescan.
    #[inline]
    pub const fn table_sync_hits(&self) -> u64 {
        self.table_sync_hits
    }

    /// Override the baseline tick used by `changed(Comp)` terms on the next execution.
    #[inline]
    pub fn set_changed_since(&mut self, tick: u64) {
        self.last_exec_tick = tick;
        self.compiled.changed_since = tick;
    }

    /// Incrementally sync newly created tables since the last sync.
    pub fn sync(&mut self, world: &World<'_>) -> Result<(), EcsQueryError> using alloc: Alloc<'_> {
        let tables = world.tables();
        if self.last_table_count > tables.len() {
            self.matched_tables.clear();
            self.last_table_count = 0;
        }
        if self.last_table_count == tables.len() {
            self.table_sync_hits = self.table_sync_hits.saturating_add(1);
            return Ok(());
        }
        let wildcard = world.wildcard();
        let prefab_tag = world.prefab();
        let start = self.last_table_count;
        for table in tables.get(start..).unwrap_or(&[]) {
            if !self.compiled.include_prefabs && table.has_id(Id::Tag(prefab_tag)) {
                continue;
            }
            if table_passes_static_steps(table, &self.compiled, wildcard) {
                self.matched_tables
                    .try_push(table.id())
                    .map_err(|_| EcsQueryError::AllocFailed)?;
            }
        }
        self.last_table_count = tables.len();
        Ok(())
    }

    /// Free all backing buffers via `using alloc: Alloc<'_>`.
    #[inline]
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.compiled.free();
        self.matched_tables.free();
    }
}

impl DropWith<Alloc<'_>> for CachedDslQuery {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.compiled.drop_with(alloc);
        self.matched_tables.drop_with(alloc);
    }
}

impl DropWith<Bump<'_>> for CachedDslQuery {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, bump: Bump<'_>) {
        self.compiled.drop_with(bump);
        self.matched_tables.drop_with(bump);
    }
}

impl DropWith<Arena<'_>> for CachedDslQuery {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, arena: Arena<'_>) {
        self.compiled.drop_with(arena);
        self.matched_tables.drop_with(arena);
    }
}

fn resolve_world_id(
    world: &World<'_>,
    name: &str,
    span: DslSpan,
) -> Result<(Id, Option<Entity>), EcsQueryError> {
    if let Some(cid) = world.component_id_by_name(name) {
        return Ok((Id::Component(cid), None));
    }
    if let Some(ent) = world.entity_by_name(name) {
        let is_sparse = world.has_tag(ent, world.dont_fragment()).unwrap_or(false);
        return Ok((Id::Tag(ent), if is_sparse { Some(ent) } else { None }));
    }
    Err(EcsQueryError::UnknownComponent { name: TextHead::of(name), span })
}

fn resolve_world_entity(
    world: &World<'_>,
    name: &str,
    span: DslSpan,
) -> Result<Entity, EcsQueryError> {
    world
        .entity_by_name(name)
        .ok_or_else(|| EcsQueryError::UnknownComponent { name: TextHead::of(name), span })
}

fn live_cardinality_for_term(world: &World<'_>, term: EcsQueryTerm<'_>) -> (u32, u64) {
    let wildcard = world.wildcard();
    let prefab = world.prefab();
    let pattern = match term.pred {
        TermPred::Component(name) => match world.component_id_by_name(name) {
            Some(cid) => Some(Id::Component(cid)),
            None => world.entity_by_name(name).map(Id::Tag),
        },
        TermPred::Pair { rel, target } => {
            let r = match rel {
                PairElem::Named(n) => world.entity_by_name(n),
                PairElem::Var(_) | PairElem::Wildcard | PairElem::Any => Some(wildcard),
            };
            let t = match target {
                PairElem::Named(n) => world.entity_by_name(n),
                PairElem::Var(_) | PairElem::Wildcard | PairElem::Any => Some(wildcard),
            };
            match (r, t) {
                (Some(re), Some(te)) => Some(Id::Pair(re, te)),
                _ => None,
            }
        }
    };

    let Some(pat) = pattern else {
        return (u32::MAX, u64::MAX);
    };

    let mut tables = 0u32;
    let mut rows = 0u64;
    for table in world.tables() {
        if table.is_empty() || table.has_id(Id::Tag(prefab)) {
            continue;
        }
        let matches = table.matches_id_pattern(pat, wildcard);
        let include = match term.oper {
            TermOper::Not => !matches,
            TermOper::And | TermOper::Optional | TermOper::Or => matches,
        };
        if include {
            tables = tables.saturating_add(1);
            rows = rows.saturating_add(u64::try_from(table.len()).unwrap_or(u64::MAX));
        }
    }
    (tables, rows)
}

/// Parses, validates, cost-plans against live `world` archetype cardinalities, and compiles
/// `dsl` into a zero-string-parsing [`CompiledEcsQuery`].
pub fn compile_ecs_query(
    world: &World<'_>,
    dsl: &str,
) -> Result<CompiledEcsQuery, EcsQueryError>
using alloc: Alloc<'_> {
    let schema = LinearGuard::new(EcsSchema::from_world(world)?, move |s: EcsSchema| {
        s.drop_with(alloc);
    });
    let ast = LinearGuard::new(parse_ecs_query(dsl)?, move |a: EcsQueryAst<'_>| {
        a.drop_with(alloc);
    });
    compile_parsed_ecs_query(world, &schema, &ast)
}

/// Parses, validates, synthesizes the typed iteration row struct into `arena` via
/// `Type::struct_from`, AND compiles `dsl` into a live [`CompiledEcsQuery`] in one unified call.
pub fn compile_ecs_query_with_row(
    world: &World<'_>,
    arena: &mut ComptimeTypeArena,
    dsl: &str,
) -> Result<(CompiledEcsQuery, SynthesizedEcsQueryRow), EcsQueryError>
using alloc: Alloc<'_> {
    let schema = LinearGuard::new(EcsSchema::from_world(world)?, move |s: EcsSchema| {
        s.drop_with(alloc);
    });
    let ast = LinearGuard::new(parse_ecs_query(dsl)?, move |a: EcsQueryAst<'_>| {
        a.drop_with(alloc);
    });
    let row = synthesize_ecs_query_row(arena, &schema, &ast)?;
    let compiled = compile_parsed_ecs_query(world, &schema, &ast)?;
    Ok((compiled, row))
}

fn compile_parsed_ecs_query(
    world: &World<'_>,
    schema: &EcsSchema,
    ast: &EcsQueryAst<'_>,
) -> Result<CompiledEcsQuery, EcsQueryError>
using alloc: Alloc<'_> {
    let plan = LinearGuard::new(
        plan_ecs_query_with_estimator(schema, ast, |clause, tier| match clause {
            EcsQueryClause::Single(idx) => match ast.terms().get(u32_to_usize(idx)) {
                Some(&term)
                    if term.subject == TermSubject::This
                        && tier != CostTier::OptionalFetch
                        && matches!(
                            term.traversal,
                            TermTraversal::SelfOnly | TermTraversal::Cascade { .. }
                        ) =>
                {
                    live_cardinality_for_term(world, term)
                }
                _ => static_estimate_for_tier(tier),
            },
            EcsQueryClause::OrGroup { .. } => static_estimate_for_tier(tier),
        })?,
        move |p: EcsQueryPlan| p.drop_with(alloc),
    );

    let mut compiled = LinearGuard::new(CompiledEcsQuery::empty(), move |c: CompiledEcsQuery| {
        c.drop_with(alloc);
    });

    for i in 0..plan.var_count() {
        if let Some(name) = plan.var_name(i) {
            let span = compiled.intern_var(name)?;
            compiled.var_names.try_push(span).map_err(|_| EcsQueryError::AllocFailed)?;
        }
    }

    if let Some(rel_name) = plan.cascade_relation() {
        compiled.cascade_rel = Some(resolve_world_entity(world, rel_name, DslSpan::EMPTY)?);
    }
    if let Some(gb_rel) = ast.group_by_rel {
        if gb_rel == "Parent" {
            compiled.group_by_parent = true;
        } else {
            compiled.group_by_rel = Some(resolve_world_entity(world, gb_rel, DslSpan::EMPTY)?);
        }
    }
    if let Some(ob_comp) = ast.order_by_comp {
        let cid = world.component_id_by_name(ob_comp).ok_or_else(|| {
            EcsQueryError::UnknownComponent { name: TextHead::of(ob_comp), span: DslSpan::EMPTY }
        })?;
        compiled.order_by_cid = Some(cid);
    }

    let wildcard = world.wildcard();
    let dont_fragment = world.dont_fragment();
    let transitive_tag = world.transitive();
    let prefab_tag = world.prefab();

    for &step in plan.steps() {
        let Some(&clause) = ast.clauses().get(u32_to_usize(step.clause_index)) else {
            continue;
        };

        match clause {
            EcsQueryClause::Single(t_idx) => {
                let Some(&term) = ast.terms().get(u32_to_usize(t_idx)) else {
                    continue;
                };
                let subject = resolve_compiled_subject(world, &compiled, term.subject, term.span)?;

                match term.pred {
                    TermPred::Component(name) => {
                        let (id, sparse_tag) = resolve_world_id(world, name, term.span)?;
                        if id == Id::Tag(prefab_tag) && term.oper != TermOper::Not {
                            compiled.include_prefabs = true;
                        }
                        match term.traversal {
                            TermTraversal::Up { rel } | TermTraversal::SelfUp { rel } => {
                                let Id::Component(cid) = id else {
                                    return Err(EcsQueryError::InvalidModifier {
                                        modifier: TextHead::of(name),
                                        reason: "`up`/`self|up` traversal currently requires a data component",
                                        span: term.span,
                                    });
                                };
                                let rel_ent = resolve_world_entity(world, rel, term.span)?;
                                let include_self = matches!(term.traversal, TermTraversal::SelfUp { .. });
                                let slot = compiled.traversed_slot_count;
                                compiled.traversed_slot_count = compiled
                                    .traversed_slot_count
                                    .checked_add(1)
                                    .ok_or(EcsQueryError::TooManyTerms {
                                        max: MAX_DSL_TERMS,
                                        span: term.span,
                                    })?;

                                if term.oper != TermOper::Not && term.access.is_fetched() {
                                    compiled
                                        .accesses
                                        .try_push(CompiledAccess {
                                            subject,
                                            cid,
                                            can_read: term.access.is_read(),
                                            can_write: false,
                                            optional: term.oper == TermOper::Optional,
                                            traversed_slot: Some(slot),
                                        })
                                        .map_err(|_| EcsQueryError::AllocFailed)?;
                                }

                                let mode = match term.oper {
                                    TermOper::Not => TraverseMode::Negated,
                                    TermOper::Optional => TraverseMode::Optional,
                                    TermOper::And | TermOper::Or => TraverseMode::Required,
                                };
                                let op = CompiledOp::TraverseComponent {
                                    subject,
                                    cid,
                                    rel: rel_ent,
                                    include_self,
                                    mode,
                                    traversed_slot: slot,
                                };
                                compiled
                                    .steps
                                    .try_push(CompiledStep {
                                        tier: step.tier,
                                        join_depth: step.join_depth,
                                        estimated_tables: step.estimated_tables,
                                        estimated_rows: step.estimated_rows,
                                        op,
                                    })
                                    .map_err(|_| EcsQueryError::AllocFailed)?;
                            }
                            TermTraversal::SelfOnly | TermTraversal::Cascade { .. } => {
                                if let Id::Component(cid) = id
                                    && term.oper != TermOper::Not
                                    && term.access.is_fetched()
                                {
                                    compiled
                                        .accesses
                                        .try_push(CompiledAccess {
                                            subject,
                                            cid,
                                            can_read: term.access.is_read(),
                                            can_write: term.access.is_mutable(),
                                            optional: term.oper == TermOper::Optional,
                                            traversed_slot: None,
                                        })
                                        .map_err(|_| EcsQueryError::AllocFailed)?;
                                }

                                let is_sparse_comp = match id {
                                    Id::Component(cid) => world.is_sparse_comp(cid),
                                    Id::Tag(_) | Id::Pair(_, _) => false,
                                };
                                let op = match term.oper {
                                    TermOper::Not => CompiledOp::NotId {
                                        subject,
                                        id,
                                        is_sparse_tag: sparse_tag,
                                        is_sparse_pair: None,
                                        is_transitive: false,
                                    },
                                    TermOper::And | TermOper::Or => CompiledOp::RequireId {
                                        subject,
                                        id,
                                        is_sparse_tag: sparse_tag,
                                        is_sparse_pair: None,
                                        is_sparse_comp,
                                        changed_only: term.changed_only,
                                        is_transitive: false,
                                    },
                                    TermOper::Optional => CompiledOp::OptionalCheck,
                                };
                                compiled
                                    .steps
                                    .try_push(CompiledStep {
                                        tier: step.tier,
                                        join_depth: step.join_depth,
                                        estimated_tables: step.estimated_tables,
                                        estimated_rows: step.estimated_rows,
                                        op,
                                    })
                                    .map_err(|_| EcsQueryError::AllocFailed)?;
                            }
                        }
                    }
                    TermPred::Pair { rel, target } => {
                        let c_rel = resolve_compiled_pair_elem(world, &compiled, rel, term.span)?;
                        let c_tgt = resolve_compiled_pair_elem(world, &compiled, target, term.span)?;
                        let (rel_is_sparse, rel_is_transitive) = match c_rel {
                            CompiledPairElem::Concrete(r) => (
                                world.has_tag(r, dont_fragment).unwrap_or(false),
                                world.has_tag(r, transitive_tag).unwrap_or(false),
                            ),
                            CompiledPairElem::Var(_)
                            | CompiledPairElem::Wildcard
                            | CompiledPairElem::Any => (false, false),
                        };
                        let has_var = matches!(c_rel, CompiledPairElem::Var(_))
                            || matches!(c_tgt, CompiledPairElem::Var(_));
                        let has_star = matches!(c_rel, CompiledPairElem::Wildcard)
                            || matches!(c_tgt, CompiledPairElem::Wildcard);
                        // Suppress multiplicity ONLY when `_` is used without `*` or `$var`s.
                        let any_only = (matches!(rel, PairElem::Any)
                            || matches!(target, PairElem::Any))
                            && !has_var
                            && !has_star;

                        let op = match term.oper {
                            TermOper::Not => {
                                if has_var {
                                    CompiledOp::NotPair {
                                        subject,
                                        rel: c_rel,
                                        target: c_tgt,
                                        rel_is_sparse,
                                    }
                                } else {
                                    let (r_id, t_id, sp) =
                                        pair_filter_id(c_rel, c_tgt, wildcard, rel_is_sparse);
                                    CompiledOp::NotId {
                                        subject,
                                        id: Id::Pair(r_id, t_id),
                                        is_sparse_tag: None,
                                        is_sparse_pair: sp,
                                        is_transitive: rel_is_transitive
                                            && r_id != wildcard
                                            && t_id != wildcard,
                                    }
                                }
                            }
                            TermOper::Optional => CompiledOp::OptionalCheck,
                            TermOper::And | TermOper::Or => {
                                let has_wild = has_star
                                    || matches!(c_rel, CompiledPairElem::Any)
                                    || matches!(c_tgt, CompiledPairElem::Any);
                                if !has_var && !has_wild {
                                    let (r_id, t_id, sp) =
                                        pair_filter_id(c_rel, c_tgt, wildcard, rel_is_sparse);
                                    CompiledOp::RequireId {
                                        subject,
                                        id: Id::Pair(r_id, t_id),
                                        is_sparse_tag: None,
                                        is_sparse_pair: sp,
                                        is_sparse_comp: false,
                                        changed_only: false,
                                        is_transitive: rel_is_transitive
                                            && r_id != wildcard
                                            && t_id != wildcard,
                                    }
                                } else {
                                    CompiledOp::BindPair {
                                        subject,
                                        rel: c_rel,
                                        target: c_tgt,
                                        any_only,
                                        rel_is_sparse,
                                    }
                                }
                            }
                        };

                        compiled
                            .steps
                            .try_push(CompiledStep {
                                tier: step.tier,
                                join_depth: step.join_depth,
                                estimated_tables: step.estimated_tables,
                                estimated_rows: step.estimated_rows,
                                op,
                            })
                            .map_err(|_| EcsQueryError::AllocFailed)?;
                    }
                }
            }
            EcsQueryClause::OrGroup { .. } => {
                let start = u32::try_from(compiled.or_branches.len())
                    .map_err(|_| EcsQueryError::AllocFailed)?;
                let mut len = 0u32;
                let mut all_this_archetype = true;

                for &term in ast.clause_terms(clause) {
                    let subject =
                        resolve_compiled_subject(world, &compiled, term.subject, term.span)?;
                    if subject != CompiledSubject::This {
                        all_this_archetype = false;
                    }
                    match term.pred {
                        TermPred::Component(name) => {
                            let (id, sparse_tag) = resolve_world_id(world, name, term.span)?;
                            if sparse_tag.is_some() {
                                all_this_archetype = false;
                            }
                            if let Id::Component(cid) = id {
                                if term.access.is_fetched() {
                                    compiled
                                        .accesses
                                        .try_push(CompiledAccess {
                                            subject,
                                            cid,
                                            can_read: true,
                                            can_write: false,
                                            optional: true,
                                            traversed_slot: None,
                                        })
                                        .map_err(|_| EcsQueryError::AllocFailed)?;
                                }
                            }
                            let branch = match term.traversal {
                                TermTraversal::Up { rel } | TermTraversal::SelfUp { rel } => {
                                    all_this_archetype = false;
                                    let Id::Component(cid) = id else {
                                        return Err(EcsQueryError::InvalidModifier {
                                            modifier: TextHead::of(name),
                                            reason: "`up`/`self|up` requires a data component",
                                            span: term.span,
                                        });
                                    };
                                    let rel_ent = resolve_world_entity(world, rel, term.span)?;
                                    CompiledBranch::Traverse {
                                        subject,
                                        cid,
                                        rel: rel_ent,
                                        include_self: matches!(
                                            term.traversal,
                                            TermTraversal::SelfUp { .. }
                                        ),
                                    }
                                }
                                TermTraversal::SelfOnly | TermTraversal::Cascade { .. } => {
                                    CompiledBranch::Id {
                                        subject,
                                        id,
                                        is_sparse_tag: sparse_tag,
                                        is_sparse_pair: None,
                                    }
                                }
                            };
                            compiled
                                .or_branches
                                .try_push(branch)
                                .map_err(|_| EcsQueryError::AllocFailed)?;
                            len = len.saturating_add(1);
                        }
                        TermPred::Pair { rel, target } => {
                            let c_rel =
                                resolve_compiled_pair_elem(world, &compiled, rel, term.span)?;
                            let c_tgt =
                                resolve_compiled_pair_elem(world, &compiled, target, term.span)?;
                            let rel_is_sparse = match c_rel {
                                CompiledPairElem::Concrete(r) => {
                                    world.has_tag(r, dont_fragment).unwrap_or(false)
                                }
                                CompiledPairElem::Var(_)
                                | CompiledPairElem::Wildcard
                                | CompiledPairElem::Any => false,
                            };
                            let has_var_elem = matches!(c_rel, CompiledPairElem::Var(_))
                                || matches!(c_tgt, CompiledPairElem::Var(_));
                            if rel_is_sparse || has_var_elem {
                                all_this_archetype = false;
                            }
                            let branch = if has_var_elem {
                                CompiledBranch::Pair {
                                    subject,
                                    rel: c_rel,
                                    target: c_tgt,
                                    rel_is_sparse,
                                }
                            } else {
                                let (r_id, t_id, sp) =
                                    pair_filter_id(c_rel, c_tgt, wildcard, rel_is_sparse);
                                CompiledBranch::Id {
                                    subject,
                                    id: Id::Pair(r_id, t_id),
                                    is_sparse_tag: None,
                                    is_sparse_pair: sp,
                                }
                            };
                            compiled
                                .or_branches
                                .try_push(branch)
                                .map_err(|_| EcsQueryError::AllocFailed)?;
                            len = len.saturating_add(1);
                        }
                    }
                }

                compiled
                    .steps
                    .try_push(CompiledStep {
                        tier: step.tier,
                        join_depth: step.join_depth,
                        estimated_tables: step.estimated_tables,
                        estimated_rows: step.estimated_rows,
                        op: CompiledOp::OrGroup { start, len, all_this_archetype },
                    })
                    .map_err(|_| EcsQueryError::AllocFailed)?;
            }
        }
    }

    Ok(LinearGuard::dismiss(compiled))
}

fn pair_filter_id(
    rel: CompiledPairElem,
    target: CompiledPairElem,
    wildcard: Entity,
    rel_is_sparse: bool,
) -> (Entity, Entity, Option<(Entity, Option<Entity>)>) {
    let r_id = match rel {
        CompiledPairElem::Concrete(e) => e,
        CompiledPairElem::Var(_) | CompiledPairElem::Wildcard | CompiledPairElem::Any => wildcard,
    };
    let t_id = match target {
        CompiledPairElem::Concrete(e) => e,
        CompiledPairElem::Var(_) | CompiledPairElem::Wildcard | CompiledPairElem::Any => wildcard,
    };
    let sparse = if rel_is_sparse {
        match rel {
            CompiledPairElem::Concrete(r) => {
                let tgt = match target {
                    CompiledPairElem::Concrete(t) => Some(t),
                    CompiledPairElem::Var(_)
                    | CompiledPairElem::Wildcard
                    | CompiledPairElem::Any => None,
                };
                Some((r, tgt))
            }
            CompiledPairElem::Var(_) | CompiledPairElem::Wildcard | CompiledPairElem::Any => None,
        }
    } else {
        None
    };
    (r_id, t_id, sparse)
}

fn resolve_compiled_subject(
    world: &World<'_>,
    compiled: &CompiledEcsQuery,
    subject: TermSubject<'_>,
    span: DslSpan,
) -> Result<CompiledSubject, EcsQueryError> {
    match subject {
        TermSubject::This => Ok(CompiledSubject::This),
        TermSubject::Var(name) => {
            let idx = compiled
                .var_index(name)
                .ok_or_else(|| EcsQueryError::UnboundVar { var: TextHead::of(name), span })?;
            let slot = u16::try_from(idx)
                .map_err(|_| EcsQueryError::TooManyVars { max: MAX_DSL_VARS, span })?;
            Ok(CompiledSubject::Var(slot))
        }
        TermSubject::Entity(name) => {
            Ok(CompiledSubject::Entity(resolve_world_entity(world, name, span)?))
        }
    }
}

fn resolve_compiled_pair_elem(
    world: &World<'_>,
    compiled: &CompiledEcsQuery,
    elem: PairElem<'_>,
    span: DslSpan,
) -> Result<CompiledPairElem, EcsQueryError> {
    match elem {
        PairElem::Named(name) => {
            Ok(CompiledPairElem::Concrete(resolve_world_entity(world, name, span)?))
        }
        PairElem::Var(name) => {
            let idx = compiled
                .var_index(name)
                .ok_or_else(|| EcsQueryError::UnboundVar { var: TextHead::of(name), span })?;
            let slot = u16::try_from(idx)
                .map_err(|_| EcsQueryError::TooManyVars { max: MAX_DSL_VARS, span })?;
            Ok(CompiledPairElem::Var(slot))
        }
        PairElem::Wildcard => Ok(CompiledPairElem::Wildcard),
        PairElem::Any => Ok(CompiledPairElem::Any),
    }
}

// ---------------------------------------------------------------------------
// Live Execution Row Handle (`DslRow`) & `World::exec_dsl_query`
// ---------------------------------------------------------------------------

/// Safe, access-checked row handle yielded to callbacks of [`World::exec_dsl_query`],
/// [`World::exec_compiled_query`], and [`World::exec_cached_dsl_query`].
///
/// Enforces the query's declared `[in]`/`[out]`/`[inout]`/`[none]` permissions on every component
/// borrow with zero `unsafe`.
pub struct DslRow<'w, 'a> {
    world: &'w mut World<'a>,
    compiled: &'w CompiledEcsQuery,
    entity: Entity,
    group_id: Option<Entity>,
    vars: &'w [Entity],
    traversed: &'w [Entity],
}

impl<'a> DslRow<'_, 'a> {
    /// Primary matched `$this` entity for this row.
    #[inline]
    pub const fn entity(&self) -> Entity {
        self.entity
    }

    /// Active `group_by(...)` target entity for this row, if the query specifies `group_by`.
    #[inline]
    pub const fn group_id(&self) -> Option<Entity> {
        self.group_id
    }

    /// Look up a bound `$var` entity by variable name (without the leading `$`).
    #[inline]
    pub fn var(&self, name: &str) -> Option<Entity> {
        let idx = self.compiled.var_index(name)?;
        self.var_by_index(idx)
    }

    /// Zero-string O(1) lookup of a bound `$var` entity by its compiled variable slot index.
    #[inline]
    pub fn var_by_index(&self, idx: usize) -> Option<Entity> {
        let ent = self.vars.get(idx).copied()?;
        if ent.is_null() { None } else { Some(ent) }
    }

    /// Slice of all bound `$var` entities in compiled variable slot order.
    #[inline]
    pub fn vars(&self) -> &[Entity] {
        self.vars
    }

    fn find_access(&self, subject: CompiledSubject, cid: ComponentId) -> Option<CompiledAccess> {
        self.compiled
            .accesses
            .as_slice()
            .iter()
            .copied()
            .find(|a| a.subject == subject && a.cid == cid)
    }

    /// Borrow a required readable component `T` on `$this` (or its resolved `up`/`self|up`
    /// ancestor when declared with a traversal modifier).
    pub fn get<T: 'static>(&self) -> Result<&T, EcsError> {
        let cid = self
            .world
            .component_id::<T>()
            .ok_or(EcsError::MissingComponent(ComponentId(u32::MAX)))?;
        let access = self
            .find_access(CompiledSubject::This, cid)
            .filter(|a| a.can_read)
            .ok_or(EcsError::ConflictingAccess { id: Id::Component(cid) })?;
        let target = match access.traversed_slot {
            Some(slot) => self.traversed.get(usize::from(slot)).copied().unwrap_or(Entity::NULL),
            None => self.entity,
        };
        if target.is_null() {
            return Err(EcsError::MissingComponent(cid));
        }
        self.world.get::<T>(target)?.ok_or(EcsError::MissingComponent(cid))
    }

    /// Borrow an optional (or `||`-branch) readable component `T` on `$this` (or its resolved
    /// traversal ancestor), returning `Ok(None)` if absent.
    pub fn get_opt<T: 'static>(&self) -> Result<Option<&T>, EcsError> {
        let cid = self
            .world
            .component_id::<T>()
            .ok_or(EcsError::MissingComponent(ComponentId(u32::MAX)))?;
        let access = self
            .find_access(CompiledSubject::This, cid)
            .filter(|a| a.can_read)
            .ok_or(EcsError::ConflictingAccess { id: Id::Component(cid) })?;
        let target = match access.traversed_slot {
            Some(slot) => self.traversed.get(usize::from(slot)).copied().unwrap_or(Entity::NULL),
            None => self.entity,
        };
        if target.is_null() {
            return Ok(None);
        }
        self.world.get::<T>(target)
    }

    /// Mutably borrow a writable (`[inout]` or `[out]`) component `T` on `$this` and stamp its
    /// change tick. Refuses `[in]`-only or undeclared components with
    /// [`EcsError::ConflictingAccess`].
    pub fn get_mut<T: 'static>(&mut self) -> Result<&mut T, EcsError> {
        let cid = self
            .world
            .component_id::<T>()
            .ok_or(EcsError::MissingComponent(ComponentId(u32::MAX)))?;
        let _ = self
            .find_access(CompiledSubject::This, cid)
            .filter(|a| a.can_write && a.traversed_slot.is_none())
            .ok_or(EcsError::ConflictingAccess { id: Id::Component(cid) })?;
        self.world.get_mut::<T>(self.entity)?.ok_or(EcsError::MissingComponent(cid))
    }

    /// Mutably borrow an optional writable (`[inout] ?T` / `?mut T`) component `T` on `$this`.
    pub fn get_opt_mut<T: 'static>(&mut self) -> Result<Option<&mut T>, EcsError> {
        let cid = self
            .world
            .component_id::<T>()
            .ok_or(EcsError::MissingComponent(ComponentId(u32::MAX)))?;
        let _ = self
            .find_access(CompiledSubject::This, cid)
            .filter(|a| a.can_write && a.traversed_slot.is_none())
            .ok_or(EcsError::ConflictingAccess { id: Id::Component(cid) })?;
        self.world.get_mut::<T>(self.entity)
    }

    /// Simultaneously borrow one writable (`&mut W`) and one readable (`&R`) component on `$this`
    /// with zero `unsafe` (using `Table::columns_1_mut_1_ref`).
    pub fn get_1_mut_1_ref<W: 'static, R: 'static>(&mut self) -> Result<(&mut W, &R), EcsError> {
        let cw = self
            .world
            .component_id::<W>()
            .ok_or(EcsError::MissingComponent(ComponentId(u32::MAX)))?;
        let cr = self
            .world
            .component_id::<R>()
            .ok_or(EcsError::MissingComponent(ComponentId(u32::MAX)))?;
        if cw == cr {
            return Err(EcsError::AliasedComponentAccess(cw));
        }
        let _ = self
            .find_access(CompiledSubject::This, cw)
            .filter(|a| a.can_write && a.traversed_slot.is_none())
            .ok_or(EcsError::ConflictingAccess { id: Id::Component(cw) })?;
        let _ = self
            .find_access(CompiledSubject::This, cr)
            .filter(|a| a.can_read && a.traversed_slot.is_none())
            .ok_or(EcsError::ConflictingAccess { id: Id::Component(cr) })?;
        let (tid, row) = self.world.entity_table(self.entity)?;
        let tick = self.world.tick();
        let table = self.world.table_mut(tid)?;
        if !table.has_id(Id::Component(cw)) {
            return Err(EcsError::MissingComponent(cw));
        }
        if !table.has_id(Id::Component(cr)) {
            return Err(EcsError::MissingComponent(cr));
        }
        table.mark_row_changed(cw, row, tick);
        let (ws, rs) = table.columns_1_mut_1_ref::<W, R>(cw, cr)?;
        let w_len = ws.len();
        let r_len = rs.len();
        let w = ws.get_mut(row).ok_or(EcsError::RowOutOfBounds { table: tid, row, len: w_len })?;
        let r = rs.get(row).ok_or(EcsError::RowOutOfBounds { table: tid, row, len: r_len })?;
        Ok((w, r))
    }

    /// Simultaneously borrow two distinct writable (`&mut T1`, `&mut T2`) components on `$this`
    /// with zero `unsafe` (using `Table::columns_2_mut`).
    pub fn get_2_mut<T1: 'static, T2: 'static>(&mut self) -> Result<(&mut T1, &mut T2), EcsError> {
        let c1 = self
            .world
            .component_id::<T1>()
            .ok_or(EcsError::MissingComponent(ComponentId(u32::MAX)))?;
        let c2 = self
            .world
            .component_id::<T2>()
            .ok_or(EcsError::MissingComponent(ComponentId(u32::MAX)))?;
        if c1 == c2 {
            return Err(EcsError::AliasedComponentAccess(c1));
        }
        let _ = self
            .find_access(CompiledSubject::This, c1)
            .filter(|a| a.can_write && a.traversed_slot.is_none())
            .ok_or(EcsError::ConflictingAccess { id: Id::Component(c1) })?;
        let _ = self
            .find_access(CompiledSubject::This, c2)
            .filter(|a| a.can_write && a.traversed_slot.is_none())
            .ok_or(EcsError::ConflictingAccess { id: Id::Component(c2) })?;
        let (tid, row) = self.world.entity_table(self.entity)?;
        let tick = self.world.tick();
        let table = self.world.table_mut(tid)?;
        if !table.has_id(Id::Component(c1)) {
            return Err(EcsError::MissingComponent(c1));
        }
        if !table.has_id(Id::Component(c2)) {
            return Err(EcsError::MissingComponent(c2));
        }
        table.mark_row_changed(c1, row, tick);
        table.mark_row_changed(c2, row, tick);
        let (s1, s2) = table.columns_2_mut::<T1, T2>(c1, c2)?;
        let len1 = s1.len();
        let len2 = s2.len();
        let v1 = s1.get_mut(row).ok_or(EcsError::RowOutOfBounds { table: tid, row, len: len1 })?;
        let v2 = s2.get_mut(row).ok_or(EcsError::RowOutOfBounds { table: tid, row, len: len2 })?;
        Ok((v1, v2))
    }

    /// Borrow a required readable component `T` on a bound `$var` entity (e.g. `$parent.Position`).
    pub fn get_on_var<T: 'static>(&self, var_name: &str) -> Result<&T, EcsError> {
        let cid = self
            .world
            .component_id::<T>()
            .ok_or(EcsError::MissingComponent(ComponentId(u32::MAX)))?;
        let idx = self
            .compiled
            .var_index(var_name)
            .ok_or(EcsError::ConflictingAccess { id: Id::Component(cid) })?;
        let slot = u16::try_from(idx)
            .map_err(|_| EcsError::ConflictingAccess { id: Id::Component(cid) })?;
        let _ = self
            .find_access(CompiledSubject::Var(slot), cid)
            .filter(|a| a.can_read)
            .ok_or(EcsError::ConflictingAccess { id: Id::Component(cid) })?;
        let ent = self.var_by_index(idx).ok_or(EcsError::MissingComponent(cid))?;
        self.world.get::<T>(ent)?.ok_or(EcsError::MissingComponent(cid))
    }

    /// Borrow an optional readable component `T` on a bound `$var` entity (e.g. `?$parent.Health`).
    pub fn get_opt_on_var<T: 'static>(&self, var_name: &str) -> Result<Option<&T>, EcsError> {
        let cid = self
            .world
            .component_id::<T>()
            .ok_or(EcsError::MissingComponent(ComponentId(u32::MAX)))?;
        let idx = self
            .compiled
            .var_index(var_name)
            .ok_or(EcsError::ConflictingAccess { id: Id::Component(cid) })?;
        let slot = u16::try_from(idx)
            .map_err(|_| EcsError::ConflictingAccess { id: Id::Component(cid) })?;
        let _ = self
            .find_access(CompiledSubject::Var(slot), cid)
            .filter(|a| a.can_read)
            .ok_or(EcsError::ConflictingAccess { id: Id::Component(cid) })?;
        let Some(ent) = self.var_by_index(idx) else {
            return Ok(None);
        };
        self.world.get::<T>(ent)
    }
}

#[derive(Clone, Copy)]
struct MatchedRow {
    entity: Entity,
    group_id: Option<Entity>,
    vars_start: u32,
    traversed_start: u32,
    cascade_depth: usize,
    order_tick: u64,
}

impl<'a> World<'a> {
    /// Compile a Flecs 4.2 query DSL string once against this world's live archetype tables.
    #[inline]
    pub fn compile_dsl_query(&self, dsl: &str) -> Result<CompiledEcsQuery, EcsQueryError>
    using alloc: Alloc<'_> {
        compile_ecs_query(self, dsl)
    }

    /// Compile and incrementally cache a Flecs 4.2 query DSL string against this world.
    pub fn compile_cached_dsl_query(&self, dsl: &str) -> Result<CachedDslQuery, EcsQueryError>
    using alloc: Alloc<'_> {
        let compiled = compile_ecs_query(self, dsl)?;
        let mut cached = LinearGuard::new(
            CachedDslQuery {
                compiled,
                matched_tables: CapVec::new(),
                last_table_count: 0,
                last_exec_tick: 0,
                table_sync_hits: 0,
            },
            move |c: CachedDslQuery| c.drop_with(alloc),
        );
        cached.sync(self)?;
        Ok(LinearGuard::dismiss(cached))
    }

    /// Execute a Flecs 4.2 query DSL string against this world, compiling once and invoking `f`
    /// for each matched row in selectivity-planned (and optional `cascade`/`group_by`/`order_by`)
    /// order.
    ///
    /// Returns the number of matched rows visited.
    pub fn exec_dsl_query<F>(&mut self, dsl: &str, f: F) -> Result<usize, EcsQueryError>
    using alloc: Alloc<'_>
    where
        F: FnMut(&mut DslRow<'_, 'a>) -> Result<(), EcsError>,
    {
        let compiled = LinearGuard::new(compile_ecs_query(self, dsl)?, move |c: CompiledEcsQuery| {
            c.drop_with(alloc);
        });
        self.exec_compiled_query(&compiled, f)
    }

    /// Execute a cached [`CachedDslQuery`] incrementally against this world, syncing only newly
    /// created archetype tables and advancing `last_exec_tick` for `changed(Comp)` terms.
    pub fn exec_cached_dsl_query<F>(
        &mut self,
        cached: &mut CachedDslQuery,
        f: F,
    ) -> Result<usize, EcsQueryError>
    using alloc: Alloc<'_>
    where
        F: FnMut(&mut DslRow<'_, 'a>) -> Result<(), EcsError>,
    {
        cached.sync(self)?;
        let since = cached.last_exec_tick;
        let tables_count = cached.matched_tables.len();
        let mut table_ids = LinearGuard::new(
            CapVec::<TableId>::try_with_capacity(tables_count).map_err(|_| EcsQueryError::AllocFailed)?,
            move |v: CapVec<TableId>| with alloc = alloc { v.free() },
        );
        table_ids
            .try_extend_from_slice(cached.matched_tables.as_slice())
            .map_err(|_| EcsQueryError::AllocFailed)?;
        let res = self.exec_compiled_query_on_tables(
            &cached.compiled,
            Some(table_ids.as_slice()),
            since,
            f,
        );
        if res.is_ok() {
            cached.last_exec_tick = self.tick();
        }
        res
    }

    /// Execute a pre-compiled [`CompiledEcsQuery`] against this world with zero runtime string
    /// parsing, invoking `f` for every matched row.
    ///
    /// Returns the number of matched rows visited.
    pub fn exec_compiled_query<F>(
        &mut self,
        compiled: &CompiledEcsQuery,
        f: F,
    ) -> Result<usize, EcsQueryError>
    using alloc: Alloc<'_>
    where
        F: FnMut(&mut DslRow<'_, 'a>) -> Result<(), EcsError>,
    {
        self.exec_compiled_query_on_tables(compiled, None, compiled.changed_since, f)
    }

    fn exec_compiled_query_on_tables<F>(
        &mut self,
        compiled: &CompiledEcsQuery,
        cached_tables: Option<&[TableId]>,
        changed_since: u64,
        mut f: F,
    ) -> Result<usize, EcsQueryError>
    using alloc: Alloc<'_>
    where
        F: FnMut(&mut DslRow<'_, 'a>) -> Result<(), EcsError>,
    {
        let var_count = compiled.var_count();
        let trav_count = usize::from(compiled.traversed_slot_count);

        let mut matched_rows = LinearGuard::new(
            CapVec::<MatchedRow>::new(),
            move |v: CapVec<MatchedRow>| with alloc = alloc { v.free() },
        );
        let mut matched_vars = LinearGuard::new(
            CapVec::<Entity>::new(),
            move |v: CapVec<Entity>| with alloc = alloc { v.free() },
        );
        let mut matched_traversed = LinearGuard::new(
            CapVec::<Entity>::new(),
            move |v: CapVec<Entity>| with alloc = alloc { v.free() },
        );

        // Reusable flat scratch buffers for candidate variable/traversal frames per entity.
        let mut cur_vars = LinearGuard::new(
            CapVec::<Entity>::new(),
            move |v: CapVec<Entity>| with alloc = alloc { v.free() },
        );
        let mut next_vars = LinearGuard::new(
            CapVec::<Entity>::new(),
            move |v: CapVec<Entity>| with alloc = alloc { v.free() },
        );
        let mut cur_trav = LinearGuard::new(
            CapVec::<Entity>::new(),
            move |v: CapVec<Entity>| with alloc = alloc { v.free() },
        );
        let mut next_trav = LinearGuard::new(
            CapVec::<Entity>::new(),
            move |v: CapVec<Entity>| with alloc = alloc { v.free() },
        );

        let wildcard = self.wildcard();
        let prefab_tag = self.prefab();

        let table_count = match cached_tables {
            Some(ids) => ids.len(),
            None => self.tables().len(),
        };

        // Phase 1: Archetype-level pruning + cost-ordered entity/pair/traversal evaluation.
        for t_iter in 0..table_count {
            let table = match cached_tables {
                Some(ids) => {
                    let Some(&tid) = ids.get(t_iter) else { continue };
                    match self.table(tid) {
                        Ok(t) => t,
                        Err(_) => continue,
                    }
                }
                None => match self.tables().get(t_iter) {
                    Some(t) => t,
                    None => continue,
                },
            };
            if table.is_empty() {
                continue;
            }
            if cached_tables.is_none() {
                if !compiled.include_prefabs && table.has_id(Id::Tag(prefab_tag)) {
                    continue;
                }
                if !table_passes_static_steps(table, compiled, wildcard) {
                    continue;
                }
            }
            if !table_passes_changed_steps(table, compiled, changed_since) {
                continue;
            }

            for (row_idx, &entity) in table.entities().iter().enumerate() {
                // Skip rows whose required `CanToggle` component is currently disabled.
                if !row_passes_toggle_and_changed(self, table, row_idx, entity, compiled, changed_since) {
                    continue;
                }

                cur_vars.clear();
                cur_trav.clear();
                for _ in 0..var_count {
                    cur_vars.try_push(Entity::NULL).map_err(|_| EcsQueryError::AllocFailed)?;
                }
                for _ in 0..trav_count {
                    cur_trav.try_push(Entity::NULL).map_err(|_| EcsQueryError::AllocFailed)?;
                }
                let mut frame_count = 1usize;

                for step in compiled.steps() {
                    if frame_count == 0 {
                        break;
                    }
                    next_vars.clear();
                    next_trav.clear();
                    let mut next_frame_count = 0usize;

                    for frame_idx in 0..frame_count {
                        let v_lo = frame_idx.saturating_mul(var_count);
                        let v_hi = v_lo.saturating_add(var_count);
                        let t_lo = frame_idx.saturating_mul(trav_count);
                        let t_hi = t_lo.saturating_add(trav_count);
                        let frame_v = cur_vars.as_slice().get(v_lo..v_hi).unwrap_or(&[]);
                        let frame_t = cur_trav.as_slice().get(t_lo..t_hi).unwrap_or(&[]);

                        match step.op {
                            CompiledOp::OptionalCheck => {
                                next_vars
                                    .try_extend_from_slice(frame_v)
                                    .map_err(|_| EcsQueryError::AllocFailed)?;
                                next_trav
                                    .try_extend_from_slice(frame_t)
                                    .map_err(|_| EcsQueryError::AllocFailed)?;
                                next_frame_count += 1;
                            }
                            CompiledOp::NotId {
                                subject,
                                id,
                                is_sparse_tag,
                                is_sparse_pair,
                                is_transitive,
                            } => {
                                let Some(subj_ent) = resolve_live_subject(entity, subject, frame_v)
                                else {
                                    continue;
                                };
                                if !entity_matches_id_full(
                                    self,
                                    subj_ent,
                                    id,
                                    is_sparse_tag,
                                    is_sparse_pair,
                                    is_transitive,
                                    wildcard,
                                )? {
                                    next_vars
                                        .try_extend_from_slice(frame_v)
                                        .map_err(|_| EcsQueryError::AllocFailed)?;
                                    next_trav
                                        .try_extend_from_slice(frame_t)
                                        .map_err(|_| EcsQueryError::AllocFailed)?;
                                    next_frame_count += 1;
                                }
                            }
                            CompiledOp::NotPair {
                                subject,
                                rel,
                                target,
                                rel_is_sparse,
                            } => {
                                let Some(subj_ent) = resolve_live_subject(entity, subject, frame_v)
                                else {
                                    continue;
                                };
                                let Some(r_id) = resolve_pair_filter_elem(rel, frame_v, wildcard)
                                else {
                                    continue;
                                };
                                let Some(t_id) =
                                    resolve_pair_filter_elem(target, frame_v, wildcard)
                                else {
                                    continue;
                                };
                                let sparse_pair = if rel_is_sparse && r_id != wildcard {
                                    Some((r_id, if t_id != wildcard { Some(t_id) } else { None }))
                                } else {
                                    None
                                };
                                if !entity_matches_id_full(
                                    self,
                                    subj_ent,
                                    Id::Pair(r_id, t_id),
                                    None,
                                    sparse_pair,
                                    false,
                                    wildcard,
                                )? {
                                    next_vars
                                        .try_extend_from_slice(frame_v)
                                        .map_err(|_| EcsQueryError::AllocFailed)?;
                                    next_trav
                                        .try_extend_from_slice(frame_t)
                                        .map_err(|_| EcsQueryError::AllocFailed)?;
                                    next_frame_count += 1;
                                }
                            }
                            CompiledOp::RequireId {
                                subject,
                                id,
                                is_sparse_tag,
                                is_sparse_pair,
                                is_sparse_comp,
                                changed_only,
                                is_transitive,
                            } => {
                                let Some(subj_ent) = resolve_live_subject(entity, subject, frame_v)
                                else {
                                    continue;
                                };
                                let matched_id = if is_sparse_comp {
                                    match id {
                                        Id::Component(cid) => {
                                            self.has_sparse_comp(subj_ent, cid)
                                                && (!changed_only
                                                    || self.sparse_comp_changed_tick(subj_ent, cid)
                                                        > changed_since)
                                        }
                                        Id::Tag(_) | Id::Pair(_, _) => false,
                                    }
                                } else {
                                    let ok = entity_matches_id_full(
                                        self,
                                        subj_ent,
                                        id,
                                        is_sparse_tag,
                                        is_sparse_pair,
                                        is_transitive,
                                        wildcard,
                                    )?;
                                    if ok && changed_only {
                                        match id {
                                            Id::Component(cid) => {
                                                if let Ok((st, sr)) = self.entity_table(subj_ent) {
                                                    self.table(st).is_ok_and(|tbl| {
                                                        tbl.row_changed_tick(cid, sr) > changed_since
                                                    })
                                                } else {
                                                    false
                                                }
                                            }
                                            Id::Tag(_) | Id::Pair(_, _) => true,
                                        }
                                    } else {
                                        ok
                                    }
                                };
                                if matched_id {
                                    next_vars
                                        .try_extend_from_slice(frame_v)
                                        .map_err(|_| EcsQueryError::AllocFailed)?;
                                    next_trav
                                        .try_extend_from_slice(frame_t)
                                        .map_err(|_| EcsQueryError::AllocFailed)?;
                                    next_frame_count += 1;
                                }
                            }
                            CompiledOp::BindPair {
                                subject,
                                rel,
                                target,
                                any_only,
                                rel_is_sparse,
                            } => {
                                let Some(subj_ent) = resolve_live_subject(entity, subject, frame_v)
                                else {
                                    continue;
                                };
                                let remaining = MAX_DSL_MATCH_FRAMES.saturating_sub(next_frame_count);
                                let produced = eval_bind_pair_step(
                                    self,
                                    subj_ent,
                                    rel,
                                    target,
                                    any_only,
                                    rel_is_sparse,
                                    remaining,
                                    frame_v,
                                    frame_t,
                                    &mut next_vars,
                                    &mut next_trav,
                                )?;
                                next_frame_count = next_frame_count.saturating_add(produced);
                            }
                            CompiledOp::OrGroup { start, len, .. } => {
                                let lo = u32_to_usize(start);
                                let hi = lo.saturating_add(u32_to_usize(len));
                                let branches = compiled
                                    .or_branches
                                    .as_slice()
                                    .get(lo..hi)
                                    .unwrap_or(&[]);
                                let mut any_ok = false;
                                for &branch in branches {
                                    if eval_or_branch(self, entity, branch, frame_v, wildcard)? {
                                        any_ok = true;
                                        break;
                                    }
                                }
                                if any_ok {
                                    next_vars
                                        .try_extend_from_slice(frame_v)
                                        .map_err(|_| EcsQueryError::AllocFailed)?;
                                    next_trav
                                        .try_extend_from_slice(frame_t)
                                        .map_err(|_| EcsQueryError::AllocFailed)?;
                                    next_frame_count += 1;
                                }
                            }
                            CompiledOp::TraverseComponent {
                                subject,
                                cid,
                                rel,
                                include_self,
                                mode,
                                traversed_slot,
                            } => {
                                let Some(subj_ent) = resolve_live_subject(entity, subject, frame_v)
                                else {
                                    continue;
                                };
                                let found = find_component_up(
                                    self,
                                    subj_ent,
                                    cid,
                                    rel,
                                    include_self,
                                )?;
                                let keep = match mode {
                                    TraverseMode::Required => found.is_some(),
                                    TraverseMode::Optional => true,
                                    TraverseMode::Negated => found.is_none(),
                                };
                                if !keep {
                                    continue;
                                }
                                next_vars
                                    .try_extend_from_slice(frame_v)
                                    .map_err(|_| EcsQueryError::AllocFailed)?;
                                let out_t_start = next_trav.len();
                                next_trav
                                    .try_extend_from_slice(frame_t)
                                    .map_err(|_| EcsQueryError::AllocFailed)?;
                                if let Some(slot) = next_trav
                                    .as_mut_slice()
                                    .get_mut(out_t_start.saturating_add(usize::from(traversed_slot)))
                                {
                                    *slot = found.unwrap_or(Entity::NULL);
                                }
                                next_frame_count += 1;
                            }
                        }
                    }

                    swap_linear(&mut *cur_vars, &mut *next_vars);
                    swap_linear(&mut *cur_trav, &mut *next_trav);
                    frame_count = next_frame_count;
                }

                for frame_idx in 0..frame_count {
                    let v_lo = frame_idx.saturating_mul(var_count);
                    let v_hi = v_lo.saturating_add(var_count);
                    let t_lo = frame_idx.saturating_mul(trav_count);
                    let t_hi = t_lo.saturating_add(trav_count);

                    let vars_start = u32::try_from(matched_vars.len())
                        .map_err(|_| EcsQueryError::AllocFailed)?;
                    let traversed_start = u32::try_from(matched_traversed.len())
                        .map_err(|_| EcsQueryError::AllocFailed)?;

                    matched_vars
                        .try_extend_from_slice(cur_vars.as_slice().get(v_lo..v_hi).unwrap_or(&[]))
                        .map_err(|_| EcsQueryError::AllocFailed)?;
                    matched_traversed
                        .try_extend_from_slice(cur_trav.as_slice().get(t_lo..t_hi).unwrap_or(&[]))
                        .map_err(|_| EcsQueryError::AllocFailed)?;

                    let cascade_depth = match compiled.cascade_rel {
                        Some(rel) => compute_hierarchy_depth(self, entity, rel)?,
                        None => 0,
                    };

                    let group_id = if compiled.group_by_parent {
                        self.get::<Parent>(entity)?.map(|p| p.0)
                    } else if let Some(rel) = compiled.group_by_rel {
                        let ts = LinearGuard::new(
                            self.targets_of(entity, rel)?,
                            move |v: CapVec<Entity>| with alloc = alloc { v.free() },
                        );
                        ts.as_slice().first().copied()
                    } else {
                        None
                    };

                    let order_tick = match compiled.order_by_cid {
                        Some(cid) => {
                            if self.is_sparse_comp(cid) {
                                self.sparse_comp_changed_tick(entity, cid)
                            } else {
                                table.row_changed_tick(cid, row_idx)
                            }
                        }
                        None => 0,
                    };

                    matched_rows
                        .try_push(MatchedRow {
                            entity,
                            group_id,
                            vars_start,
                            traversed_start,
                            cascade_depth,
                            order_tick,
                        })
                        .map_err(|_| EcsQueryError::AllocFailed)?;
                }
            }
        }

        if compiled.group_by_parent
            || compiled.group_by_rel.is_some()
            || compiled.cascade_rel.is_some()
            || compiled.order_by_cid.is_some()
        {
            matched_rows.as_mut_slice().sort_unstable_by_key(|r| {
                (
                    r.group_id.map_or(u64::MAX, Entity::raw),
                    r.cascade_depth,
                    r.order_tick,
                    r.entity.raw(),
                    r.vars_start,
                )
            });
        }

        // Phase 2: Invoke callback on each matched row with safe access-checked borrows.
        let count = matched_rows.len();
        for row_meta in matched_rows.as_slice() {
            let v_lo = u32_to_usize(row_meta.vars_start);
            let v_hi = v_lo.saturating_add(var_count);
            let t_lo = u32_to_usize(row_meta.traversed_start);
            let t_hi = t_lo.saturating_add(trav_count);
            let vars = matched_vars.as_slice().get(v_lo..v_hi).unwrap_or(&[]);
            let traversed = matched_traversed.as_slice().get(t_lo..t_hi).unwrap_or(&[]);
            let mut row = DslRow {
                world: self,
                compiled,
                entity: row_meta.entity,
                group_id: row_meta.group_id,
                vars,
                traversed,
            };
            f(&mut row)?;
        }

        Ok(count)
    }
}

fn table_passes_static_steps(
    table: &super::table::Table<'_>,
    compiled: &CompiledEcsQuery,
    wildcard: Entity,
) -> bool {
    for step in compiled.steps() {
        match step.op {
            CompiledOp::NotId {
                subject: CompiledSubject::This,
                id,
                is_sparse_tag: None,
                is_sparse_pair: None,
                is_transitive: false,
            } => {
                if table.matches_id_pattern(id, wildcard) {
                    return false;
                }
            }
            CompiledOp::RequireId {
                subject: CompiledSubject::This,
                id,
                is_sparse_tag: None,
                is_sparse_pair: None,
                is_sparse_comp: false,
                is_transitive: false,
                ..
            } => {
                if !table.matches_id_pattern(id, wildcard) {
                    return false;
                }
            }
            CompiledOp::BindPair {
                subject: CompiledSubject::This,
                rel: CompiledPairElem::Concrete(rel_ent),
                target,
                rel_is_sparse: false,
                ..
            } => {
                let tgt_pat = match target {
                    CompiledPairElem::Concrete(t) => t,
                    CompiledPairElem::Var(_)
                    | CompiledPairElem::Wildcard
                    | CompiledPairElem::Any => wildcard,
                };
                if !table.matches_id_pattern(Id::Pair(rel_ent, tgt_pat), wildcard) {
                    return false;
                }
            }
            CompiledOp::OrGroup { start, len, all_this_archetype: true } => {
                let lo = u32_to_usize(start);
                let hi = lo.saturating_add(u32_to_usize(len));
                let branches = compiled.or_branches.as_slice().get(lo..hi).unwrap_or(&[]);
                let mut any_match = false;
                for &branch in branches {
                    if let CompiledBranch::Id { id, .. } = branch
                        && table.matches_id_pattern(id, wildcard)
                    {
                        any_match = true;
                        break;
                    }
                }
                if !any_match {
                    return false;
                }
            }
            CompiledOp::NotId { .. }
            | CompiledOp::NotPair { .. }
            | CompiledOp::RequireId { .. }
            | CompiledOp::BindPair { .. }
            | CompiledOp::OrGroup { .. }
            | CompiledOp::TraverseComponent { .. }
            | CompiledOp::OptionalCheck => {}
        }
    }
    true
}

fn table_passes_changed_steps(
    table: &super::table::Table<'_>,
    compiled: &CompiledEcsQuery,
    changed_since: u64,
) -> bool {
    for step in compiled.steps() {
        if let CompiledOp::RequireId {
            subject: CompiledSubject::This,
            id: Id::Component(cid),
            is_sparse_comp: false,
            changed_only: true,
            ..
        } = step.op
        {
            if table.column_max_tick(cid) <= changed_since {
                return false;
            }
        }
    }
    true
}

fn row_passes_toggle_and_changed(
    world: &World<'_>,
    table: &super::table::Table<'_>,
    row: usize,
    entity: Entity,
    compiled: &CompiledEcsQuery,
    changed_since: u64,
) -> bool {
    for step in compiled.steps() {
        if let CompiledOp::RequireId {
            subject: CompiledSubject::This,
            id: Id::Component(cid),
            is_sparse_comp,
            changed_only,
            ..
        } = step.op
        {
            if is_sparse_comp {
                if !world.has_sparse_comp(entity, cid) {
                    return false;
                }
                if changed_only && world.sparse_comp_changed_tick(entity, cid) <= changed_since {
                    return false;
                }
            } else {
                if !table.row_is_enabled(cid, row) {
                    return false;
                }
                if changed_only && table.row_changed_tick(cid, row) <= changed_since {
                    return false;
                }
            }
        }
    }
    true
}

#[inline]
fn resolve_live_subject(
    this_entity: Entity,
    subject: CompiledSubject,
    frame_v: &[Entity],
) -> Option<Entity> {
    match subject {
        CompiledSubject::This => Some(this_entity),
        CompiledSubject::Var(slot) => {
            let e = frame_v.get(usize::from(slot)).copied()?;
            if e.is_null() { None } else { Some(e) }
        }
        CompiledSubject::Entity(e) => Some(e),
    }
}

#[inline]
fn resolve_pair_filter_elem(
    elem: CompiledPairElem,
    frame_v: &[Entity],
    wildcard: Entity,
) -> Option<Entity> {
    match elem {
        CompiledPairElem::Concrete(e) => Some(e),
        CompiledPairElem::Var(slot) => {
            let e = frame_v.get(usize::from(slot)).copied()?;
            if e.is_null() { None } else { Some(e) }
        }
        CompiledPairElem::Wildcard | CompiledPairElem::Any => Some(wildcard),
    }
}

fn entity_matches_id_full(
    world: &World<'_>,
    entity: Entity,
    id: Id,
    is_sparse_tag: Option<Entity>,
    is_sparse_pair: Option<(Entity, Option<Entity>)>,
    is_transitive: bool,
    wildcard: Entity,
) -> Result<bool, EcsQueryError>
using alloc: Alloc<'_> {
    if let Id::Component(cid) = id
        && world.is_sparse_comp(cid)
    {
        return Ok(world.has_sparse_comp(entity, cid));
    }
    let Ok((tid, row)) = world.entity_table(entity) else {
        return Ok(false);
    };
    let table = world.table(tid)?;
    if table.matches_id_pattern(id, wildcard) {
        if let Id::Component(cid) = id {
            return Ok(table.row_is_enabled(cid, row));
        }
        return Ok(true);
    }
    if is_transitive
        && let Id::Pair(rel, tgt) = id
        && rel != wildcard
        && tgt != wildcard
    {
        return Ok(world.has_transitive(entity, rel, tgt)?);
    }
    if let Some(tag) = is_sparse_tag {
        return Ok(world.has_tag(entity, tag)?);
    }
    if let Some((rel, opt_tgt)) = is_sparse_pair {
        return match opt_tgt {
            Some(tgt) => Ok(world.has_pair(entity, rel, tgt)?),
            None => {
                let ts = world.targets_of(entity, rel)?;
                let non_empty = !ts.is_empty();
                ts.free();
                Ok(non_empty)
            }
        };
    }
    Ok(false)
}

fn eval_or_branch(
    world: &World<'_>,
    this_entity: Entity,
    branch: CompiledBranch,
    frame_v: &[Entity],
    wildcard: Entity,
) -> Result<bool, EcsQueryError>
using alloc: Alloc<'_> {
    match branch {
        CompiledBranch::Id { subject, id, is_sparse_tag, is_sparse_pair } => {
            let Some(subj) = resolve_live_subject(this_entity, subject, frame_v) else {
                return Ok(false);
            };
            entity_matches_id_full(world, subj, id, is_sparse_tag, is_sparse_pair, false, wildcard)
        }
        CompiledBranch::Pair { subject, rel, target, rel_is_sparse } => {
            let Some(subj) = resolve_live_subject(this_entity, subject, frame_v) else {
                return Ok(false);
            };
            let Some(r_id) = resolve_pair_filter_elem(rel, frame_v, wildcard) else {
                return Ok(false);
            };
            let Some(t_id) = resolve_pair_filter_elem(target, frame_v, wildcard) else {
                return Ok(false);
            };
            let sparse_pair = if rel_is_sparse && r_id != wildcard {
                Some((r_id, if t_id != wildcard { Some(t_id) } else { None }))
            } else {
                None
            };
            entity_matches_id_full(
                world,
                subj,
                Id::Pair(r_id, t_id),
                None,
                sparse_pair,
                false,
                wildcard,
            )
        }
        CompiledBranch::Traverse { subject, cid, rel, include_self } => {
            let Some(subj) = resolve_live_subject(this_entity, subject, frame_v) else {
                return Ok(false);
            };
            Ok(find_component_up(world, subj, cid, rel, include_self)?.is_some())
        }
    }
}

#[expect(clippy::too_many_arguments, reason = "flat scratch buffers avoid intermediate heap structs")]
fn eval_bind_pair_step(
    world: &World<'_>,
    subject: Entity,
    rel_elem: CompiledPairElem,
    target_elem: CompiledPairElem,
    any_only: bool,
    rel_is_sparse: bool,
    max_emit: usize,
    frame_v: &[Entity],
    frame_t: &[Entity],
    next_vars: &mut CapVec<Entity>,
    next_trav: &mut CapVec<Entity>,
) -> Result<usize, EcsQueryError>
using alloc: Alloc<'_> {
    if max_emit == 0 {
        return Ok(0);
    }
    let Ok((tid, _)) = world.entity_table(subject) else {
        return Ok(0);
    };
    let table = world.table(tid)?;
    let mut emitted = 0usize;

    let mut try_emit_pair = |r: Entity, t: Entity| -> Result<bool, EcsQueryError> {
        let mut rel_bind: Option<(usize, Entity)> = None;
        match rel_elem {
            CompiledPairElem::Concrete(expected) => {
                if r != expected {
                    return Ok(false);
                }
            }
            CompiledPairElem::Var(slot) => {
                let idx = usize::from(slot);
                let existing = frame_v.get(idx).copied().unwrap_or(Entity::NULL);
                if existing.is_null() {
                    rel_bind = Some((idx, r));
                } else if existing != r {
                    return Ok(false);
                }
            }
            CompiledPairElem::Wildcard | CompiledPairElem::Any => {}
        }

        let mut tgt_bind: Option<(usize, Entity)> = None;
        match target_elem {
            CompiledPairElem::Concrete(expected) => {
                if t != expected {
                    return Ok(false);
                }
            }
            CompiledPairElem::Var(slot) => {
                let idx = usize::from(slot);
                // Check consistency if the SAME `$var` appears in both slots `($x, $x)`.
                if let Some((r_idx, r_val)) = rel_bind
                    && r_idx == idx
                    && r_val != t
                {
                    return Ok(false);
                }
                let existing = frame_v.get(idx).copied().unwrap_or(Entity::NULL);
                if existing.is_null() {
                    tgt_bind = Some((idx, t));
                } else if existing != t {
                    return Ok(false);
                }
            }
            CompiledPairElem::Wildcard | CompiledPairElem::Any => {}
        }

        let out_v_start = next_vars.len();
        with alloc = alloc {
            next_vars.try_extend_from_slice(frame_v).map_err(|_| EcsQueryError::AllocFailed)?;
            next_trav.try_extend_from_slice(frame_t).map_err(|_| EcsQueryError::AllocFailed)?;
        }
        if let Some((idx, val)) = rel_bind
            && let Some(slot) = next_vars.as_mut_slice().get_mut(out_v_start.saturating_add(idx))
        {
            *slot = val;
        }
        if let Some((idx, val)) = tgt_bind
            && let Some(slot) = next_vars.as_mut_slice().get_mut(out_v_start.saturating_add(idx))
        {
            *slot = val;
        }
        Ok(true)
    };

    if rel_is_sparse
        && let CompiledPairElem::Concrete(rel_ent) = rel_elem
    {
        let targets = LinearGuard::new(
            world.targets_of(subject, rel_ent)?,
            move |v: CapVec<Entity>| with alloc = alloc { v.free() },
        );
        for &t in targets.as_slice() {
            if emitted >= max_emit {
                break;
            }
            if try_emit_pair(rel_ent, t)? {
                emitted += 1;
                if any_only {
                    return Ok(emitted);
                }
            }
        }
        return Ok(emitted);
    }

    for &id in table.archetype() {
        if emitted >= max_emit {
            break;
        }
        if let Id::Pair(r, t) = id
            && try_emit_pair(r, t)?
        {
            emitted += 1;
            if any_only {
                return Ok(emitted);
            }
        }
    }

    Ok(emitted)
}

fn find_component_up(
    world: &World<'_>,
    start: Entity,
    cid: ComponentId,
    rel: Entity,
    include_self: bool,
) -> Result<Option<Entity>, EcsQueryError>
using alloc: Alloc<'_> {
    let mut queue = LinearGuard::new(CapVec::<Entity>::new(), move |v: CapVec<Entity>| {
        with alloc = alloc {
            v.free();
        }
    });
    let mut visited = LinearGuard::new(CapVec::<Entity>::new(), move |v: CapVec<Entity>| {
        with alloc = alloc {
            v.free();
        }
    });

    if include_self {
        queue.try_push(start).map_err(|_| EcsQueryError::AllocFailed)?;
        visited.try_push(start).map_err(|_| EcsQueryError::AllocFailed)?;
    } else {
        visited.try_push(start).map_err(|_| EcsQueryError::AllocFailed)?;
        let targets = LinearGuard::new(
            world.targets_of(start, rel)?,
            move |v: CapVec<Entity>| with alloc = alloc { v.free() },
        );
        for &t in targets.as_slice() {
            if !visited.as_slice().contains(&t) {
                visited.try_push(t).map_err(|_| EcsQueryError::AllocFailed)?;
                queue.try_push(t).map_err(|_| EcsQueryError::AllocFailed)?;
            }
        }
    }

    let step_cap = world.live_count().saturating_add(1).min(MAX_TRAVERSAL_DEPTH);
    let mut head = 0usize;
    let mut steps = 0usize;

    while let Some(&cur) = queue.as_slice().get(head) {
        head += 1;
        steps += 1;
        if steps > step_cap {
            return Err(EcsQueryError::Ecs(EcsError::TraversalBoundExceeded { limit: step_cap }));
        }
        let Ok((tid, row)) = world.entity_table(cur) else {
            continue;
        };
        let table = world.table(tid)?;
        if world.is_sparse_comp(cid) {
            if world.has_sparse_comp(cur, cid) {
                return Ok(Some(cur));
            }
        } else if table.has_id(Id::Component(cid)) && table.row_is_enabled(cid, row) {
            return Ok(Some(cur));
        }
        let targets = LinearGuard::new(
            world.targets_of(cur, rel)?,
            move |v: CapVec<Entity>| with alloc = alloc { v.free() },
        );
        for &next in targets.as_slice() {
            if !visited.as_slice().contains(&next) {
                visited.try_push(next).map_err(|_| EcsQueryError::AllocFailed)?;
                queue.try_push(next).map_err(|_| EcsQueryError::AllocFailed)?;
            }
        }
    }

    Ok(None)
}

fn compute_hierarchy_depth(
    world: &World<'_>,
    entity: Entity,
    rel: Entity,
) -> Result<usize, EcsQueryError> {
    let step_cap = world.live_count().saturating_add(1).min(MAX_TRAVERSAL_DEPTH);
    let mut cur = entity;
    let mut depth = 0usize;
    while depth < step_cap {
        let Ok((tid, _)) = world.entity_table(cur) else {
            break;
        };
        let table = world.table(tid)?;
        let mut next_parent = None;
        for &id in table.archetype() {
            if let Id::Pair(r, parent) = id
                && r == rel
            {
                next_parent = Some(parent);
                break;
            }
        }
        match next_parent {
            Some(p) if p != cur => {
                cur = p;
                depth += 1;
            }
            _ => break,
        }
    }
    if depth >= step_cap {
        return Err(EcsQueryError::Ecs(EcsError::TraversalBoundExceeded { limit: step_cap }));
    }
    Ok(depth)
}

// ---------------------------------------------------------------------------
// Unit & End-to-End Live World Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use blaze_comptime::types::{ComptimeTypeArena, FieldVis, TypeExprKind};
    use blaze_own::cap::Vec as CapVec;
    use blaze_own::{Alloc, DropWith, testing::heap};

    use super::{
        CostTier, EcsQueryError, EcsSchema, PairElem, TermAccess, TermOper, TermPred, TermSubject,
        TermTraversal, compile_ecs_query, compile_ecs_query_with_row, format_ecs_row_type,
        parse_ecs_query, plan_ecs_query, synthesize_ecs_query_row, validate_ecs_query,
    };
    use crate::{EcsError, Entity, Id, World};

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    struct Position {
        x: i32,
        y: i32,
    }

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    struct Velocity {
        dx: i32,
        dy: i32,
    }

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    struct Health(i32);

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    struct Transform {
        world_x: i32,
    }

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    struct Color(u32);

    struct Disabled;

    fn test_alloc() -> Alloc<'static> {
        heap().alloc()
    }

    fn demo_schema() -> EcsSchema using alloc: Alloc<'_> {
        let mut s = EcsSchema::with_builtins().expect("builtins");
        s.register_component_typed::<Position>("Position").expect("Position");
        s.register_component_typed::<Velocity>("Velocity").expect("Velocity");
        s.register_component_typed::<Health>("Health").expect("Health");
        s.register_component_typed::<Transform>("Transform").expect("Transform");
        s.register_component_typed::<Color>("Color").expect("Color");
        s.register_tag("Disabled").expect("Disabled");
        s.register_tag("Active").expect("Active");
        s.register_relation("Likes", false, false).expect("Likes");
        s.register_relation("Eats", false, false).expect("Eats");
        s.register_entity("Bob").expect("Bob");
        s
    }

    fn format_row<'a>(
        arena: &ComptimeTypeArena,
        ty: blaze_comptime::types::ComptimeType,
        buf: &'a mut CapVec<u8>,
    ) -> &'a str
    using alloc: Alloc<'_> {
        buf.clear();
        format_ecs_row_type(arena, ty, buf).expect("format_ecs_row_type");
        core::str::from_utf8(buf.as_slice()).expect("utf8")
    }

    #[test]
    fn parse_flecs_42_full_query_grammar() {
        let alloc = test_alloc();
        with alloc = alloc {
            let dsl = "[in] Position, [inout] Velocity, [out] Transform, [none] Active, \
                       !Disabled, ?Health, Position(up(ChildOf)), Transform(cascade(ChildOf)), \
                       Color(self|up(IsA)), (ChildOf, $parent), (Likes, Bob), (Eats, *), (IsA, _), \
                       $parent.Position, Active || Disabled";
            let ast = parse_ecs_query(dsl).expect("parse full grammar");

            assert_eq!(ast.clauses().len(), 15);
            assert_eq!(ast.terms().len(), 16);

            let t = ast.terms();
            assert_eq!(t[0].access, TermAccess::In);
            assert_eq!(t[0].pred, TermPred::Component("Position"));
            assert_eq!(t[1].access, TermAccess::InOut);
            assert_eq!(t[2].access, TermAccess::Out);
            assert_eq!(t[3].access, TermAccess::None);
            assert_eq!(t[4].oper, TermOper::Not);
            assert_eq!(t[5].oper, TermOper::Optional);
            assert_eq!(t[6].traversal, TermTraversal::Up { rel: "ChildOf" });
            assert_eq!(t[7].traversal, TermTraversal::Cascade { rel: "ChildOf" });
            assert_eq!(t[8].traversal, TermTraversal::SelfUp { rel: "IsA" });
            assert_eq!(
                t[9].pred,
                TermPred::Pair { rel: PairElem::Named("ChildOf"), target: PairElem::Var("parent") }
            );
            assert_eq!(
                t[10].pred,
                TermPred::Pair { rel: PairElem::Named("Likes"), target: PairElem::Named("Bob") }
            );
            assert_eq!(
                t[11].pred,
                TermPred::Pair { rel: PairElem::Named("Eats"), target: PairElem::Wildcard }
            );
            assert_eq!(
                t[12].pred,
                TermPred::Pair { rel: PairElem::Named("IsA"), target: PairElem::Any }
            );
            assert_eq!(t[13].subject, TermSubject::Var("parent"));
            assert_eq!(t[13].pred, TermPred::Component("Position"));
            assert_eq!(t[14].oper, TermOper::Or);
            assert_eq!(t[15].oper, TermOper::Or);

            ast.drop_with(alloc);
        }
    }

    #[test]
    fn synthesize_row_struct_and_deterministic_cache_hit() {
        let alloc = test_alloc();
        with alloc = alloc {
            let schema = demo_schema();
            let mut arena = ComptimeTypeArena::new();

            let q1 = parse_ecs_query(
                "[in] Position, [inout] Velocity, !Disabled, [none] Active, ?Health, (ChildOf, $parent)",
            )
            .expect("parse q1");
            let row1 = synthesize_ecs_query_row(&mut arena, &schema, &q1).expect("synth q1");

            assert_eq!(row1.field_count, 4);
            assert_eq!(row1.var_count, 1);
            assert_eq!(arena.cache_misses(), 1);
            assert_eq!(arena.cache_hits(), 0);

            let entry = arena.get_synthesized(row1.row_key).expect("row entry");
            let fields = arena.synthesized_fields(entry);
            assert_eq!(fields.len(), 4);

            // 0: `position: &Position`
            assert_eq!(arena.str_at(fields[0].name), "position");
            assert_eq!(fields[0].vis, FieldVis::Pub);
            assert!(matches!(
                arena.kind_of(fields[0].ty),
                Some(TypeExprKind::RefOf { mutable: false, .. })
            ));

            // 1: `velocity: &mut Velocity`
            assert_eq!(arena.str_at(fields[1].name), "velocity");
            assert!(matches!(
                arena.kind_of(fields[1].ty),
                Some(TypeExprKind::RefOf { mutable: true, .. })
            ));

            // 2: `health: Option<&Health>`
            assert_eq!(arena.str_at(fields[2].name), "health");
            let Some(TypeExprKind::OptionOf(inner_health)) = arena.kind_of(fields[2].ty) else {
                panic!("expected Option<&Health>");
            };
            assert!(matches!(
                arena.kind_of(inner_health),
                Some(TypeExprKind::RefOf { mutable: false, .. })
            ));

            // 3: `parent: Entity` (`!Disabled` and `[none] Active` omitted — zero dead fields!)
            assert_eq!(arena.str_at(fields[3].name), "parent");
            assert!(matches!(arena.kind_of(fields[3].ty), Some(TypeExprKind::Named { .. })));

            let mut buf = CapVec::<u8>::new();
            assert_eq!(
                format_row(&arena, row1.row_ty, &mut buf),
                "{ position: &Position, velocity: &mut Velocity, health: Option<&Health>, parent: Entity }"
            );

            // Reformatted equivalent query (using `&Position`, `mut Velocity`, comments & newlines)
            // MUST hit the exact SynthesizedStructKey cache (Rule 23: cache_hits increments!).
            let q2 = parse_ecs_query(
                "# physics step\n&Position,\n mut Velocity,\n !Disabled,\n ?Health,\n (ChildOf, $parent),",
            )
            .expect("parse q2");
            let row2 = synthesize_ecs_query_row(&mut arena, &schema, &q2).expect("synth q2");
            assert_eq!(row2.row_key, row1.row_key);
            assert_eq!(row2.row_ty, row1.row_ty);
            assert_eq!(arena.cache_misses(), 1);
            assert_eq!(arena.cache_hits(), 1);

            buf.drop_with(alloc);
            q1.drop_with(alloc);
            q2.drop_with(alloc);
            arena.drop_with(alloc);
            schema.drop_with(alloc);
        }
    }

    #[test]
    fn compile_time_aliasing_unknown_unbound_and_invalid_cascade_refused() {
        let alloc = test_alloc();
        with alloc = alloc {
            let schema = demo_schema();
            let mut arena = ComptimeTypeArena::new();

            // 1. Empty query refused.
            assert_eq!(parse_ecs_query("   \n # only comment").unwrap_err(), EcsQueryError::EmptyQuery);

            // 2. Compile-time aliasing refusal: `[inout] Position, [in] Position` -> MutAliasConflict!
            let q_alias = parse_ecs_query("[inout] Position, [in] Position").expect("parse alias");
            assert!(matches!(
                synthesize_ecs_query_row(&mut arena, &schema, &q_alias),
                Err(EcsQueryError::MutAliasConflict { .. })
            ));
            // Arena MUST remain untouched on validation failure!
            assert_eq!(arena.synthesized_count(), 0);
            assert_eq!(arena.cache_misses(), 0);

            // 3. Double mutable borrow & mutable borrow of shared ancestor refused.
            let q_double_mut = parse_ecs_query("mut Velocity, [out] Velocity").expect("parse");
            assert!(matches!(
                validate_ecs_query(&schema, &q_double_mut),
                Err(EcsQueryError::MutAliasConflict { .. })
            ));
            let q_mut_up = parse_ecs_query("[inout] Position(up(ChildOf))").expect("parse");
            assert!(matches!(
                validate_ecs_query(&schema, &q_mut_up),
                Err(EcsQueryError::MutAliasConflict { .. })
            ));

            // 4. Unknown component refused.
            let q_unknown = parse_ecs_query("[in] Position, ?NonExistent").expect("parse");
            assert!(matches!(
                validate_ecs_query(&schema, &q_unknown),
                Err(EcsQueryError::UnknownComponent { .. })
            ));

            // 5. Unbound `$var` refused.
            let q_unbound = parse_ecs_query("[in] Position, $parent.Position").expect("parse");
            assert!(matches!(
                validate_ecs_query(&schema, &q_unbound),
                Err(EcsQueryError::UnboundVar { .. })
            ));

            // 6. Invalid `cascade` on non-traversable relation (`Likes`) and conflicting cascades refused.
            let q_bad_cascade = parse_ecs_query("Transform(cascade(Likes))").expect("parse");
            assert!(matches!(
                validate_ecs_query(&schema, &q_bad_cascade),
                Err(EcsQueryError::InvalidCascade { .. })
            ));
            let q_two_cascades =
                parse_ecs_query("Transform(cascade(ChildOf)), Position(cascade(IsA))").expect("parse");
            assert!(matches!(
                validate_ecs_query(&schema, &q_two_cascades),
                Err(EcsQueryError::InvalidCascade { .. })
            ));

            // 7. Invalid access modifier refused at parse time.
            assert!(matches!(
                parse_ecs_query("[bogus] Position"),
                Err(EcsQueryError::InvalidModifier { .. })
            ));
            assert!(matches!(
                parse_ecs_query("[inout] !Disabled"),
                Err(EcsQueryError::InvalidModifier { .. })
            ));

            q_alias.drop_with(alloc);
            q_double_mut.drop_with(alloc);
            q_mut_up.drop_with(alloc);
            q_unknown.drop_with(alloc);
            q_unbound.drop_with(alloc);
            q_bad_cascade.drop_with(alloc);
            q_two_cascades.drop_with(alloc);
            arena.drop_with(alloc);
            schema.drop_with(alloc);
        }
    }

    #[test]
    fn cost_ordered_planner_places_narrow_exclusions_and_joins_before_broad_scans() {
        let alloc = test_alloc();
        with alloc = alloc {
            let schema = demo_schema();
            // Intentionally written in worst order: optional -> wildcard -> components -> var-read -> pair -> not.
            let ast = parse_ecs_query(
                "?Health, (Eats, *), $parent.Position, [in] Position, [inout] Velocity, (ChildOf, $parent), !Disabled, Active",
            )
            .expect("parse");

            let plan = plan_ecs_query(&schema, &ast).expect("plan");
            let tiers: [CostTier; 8] = [
                plan.steps()[0].tier,
                plan.steps()[1].tier,
                plan.steps()[2].tier,
                plan.steps()[3].tier,
                plan.steps()[4].tier,
                plan.steps()[5].tier,
                plan.steps()[6].tier,
                plan.steps()[7].tier,
            ];
            assert_eq!(
                tiers,
                [
                    CostTier::NotFilter,         // !Disabled
                    CostTier::RequiredTag,       // Active
                    CostTier::BoundVarPairJoin,  // (ChildOf, $parent)
                    CostTier::RequiredComponent, // Position
                    CostTier::RequiredComponent, // Velocity
                    CostTier::OpenWildcardPair,  // (Eats, *)
                    CostTier::VarSubjectTerm,    // $parent.Position
                    CostTier::OptionalFetch,     // ?Health
                ]
            );

            plan.drop_with(alloc);
            ast.drop_with(alloc);
            schema.drop_with(alloc);
        }
    }

    #[test]
    fn live_world_exec_dsl_query_end_to_end_physics_and_parent_bindings() {
        let a = test_alloc();
        with alloc = a {
            let mut world = World::new().expect("world");
            let pos_cid = world.register_copy::<Position>().expect("reg Position");
            let _ = world.register_copy::<Velocity>().expect("reg Velocity");
            let _ = world.register_copy::<Health>().expect("reg Health");
            let disabled_tag = world.tag_entity::<Disabled>().expect("Disabled tag");
            let child_of = world.child_of();

            // Spawn two parent entities.
            let parent_a = world.spawn_named("ParentA").expect("ParentA");
            world.set(parent_a, Position { x: 100, y: 0 }).expect("parent_a pos");
            let parent_b = world.spawn_named("ParentB").expect("ParentB");
            world.set(parent_b, Position { x: 200, y: 0 }).expect("parent_b pos");

            // e1: child of parent_a, has Position + Velocity + Health (MATCHES, Some(Health))
            let e1 = world.spawn().expect("e1");
            world.set(e1, Position { x: 1, y: 2 }).expect("e1 pos");
            world.set(e1, Velocity { dx: 10, dy: 20 }).expect("e1 vel");
            world.set(e1, Health(80)).expect("e1 health");
            world.add_pair(e1, child_of, parent_a).expect("e1 parent");

            // e2: child of parent_b, has Position + Velocity, NO Health (MATCHES, None Health)
            let e2 = world.spawn().expect("e2");
            world.set(e2, Position { x: 3, y: 4 }).expect("e2 pos");
            world.set(e2, Velocity { dx: 30, dy: 40 }).expect("e2 vel");
            world.add_pair(e2, child_of, parent_b).expect("e2 parent");

            // e3: child of parent_a, has Position + Velocity + Disabled (EXCLUDED by !Disabled)
            let e3 = world.spawn().expect("e3");
            world.set(e3, Position { x: 5, y: 6 }).expect("e3 pos");
            world.set(e3, Velocity { dx: 50, dy: 60 }).expect("e3 vel");
            world.add_tag(e3, disabled_tag).expect("e3 disabled");
            world.add_pair(e3, child_of, parent_a).expect("e3 parent");

            // e4: orphan (no ChildOf pair) with Position + Velocity (EXCLUDED by (ChildOf, $parent))
            let e4 = world.spawn().expect("e4");
            world.set(e4, Position { x: 7, y: 8 }).expect("e4 pos");
            world.set(e4, Velocity { dx: 70, dy: 80 }).expect("e4 vel");

            let dsl = "[in] Position, [inout] Velocity, !Disabled, ?Health, (ChildOf, $parent)";

            let mut arena = ComptimeTypeArena::new();
            let (compiled, synth_row) =
                compile_ecs_query_with_row(&world, &mut arena, dsl).expect("compile_with_row");
            assert_eq!(synth_row.field_count, 4);
            assert_eq!(synth_row.var_count, 1);

            assert_eq!(compiled.steps()[0].tier, CostTier::NotFilter);
            assert_eq!(
                compiled.steps().last().map(|s| s.tier),
                Some(CostTier::OptionalFetch)
            );

            let mut seen_e1 = false;
            let mut seen_e2 = false;
            let matched = world
                .exec_compiled_query(&compiled, |row| {
                    let ent = row.entity();
                    let parent = row.var("parent").expect("$parent bound");
                    let pos = *row.get::<Position>()?;
                    let health = row.get_opt::<Health>()?.copied();

                    assert_eq!(
                        row.get_mut::<Position>(),
                        Err(EcsError::ConflictingAccess { id: Id::Component(pos_cid) })
                    );
                    let _ = pos;

                    let (vel, pos_ref) = row.get_1_mut_1_ref::<Velocity, Position>()?;
                    vel.dx += pos_ref.x;
                    vel.dy += pos_ref.y;

                    if ent == e1 {
                        seen_e1 = true;
                        assert_eq!(parent, parent_a);
                        assert_eq!(health, Some(Health(80)));
                    } else if ent == e2 {
                        seen_e2 = true;
                        assert_eq!(parent, parent_b);
                        assert_eq!(health, None);
                    } else {
                        panic!("unexpected entity matched: {ent:?}");
                    }
                    Ok(())
                })
                .expect("exec_compiled_query");

            assert_eq!(matched, 2);
            assert!(seen_e1);
            assert!(seen_e2);

            compiled.drop_with(a);
            arena.drop_with(a);

            assert_eq!(world.get::<Velocity>(e1).expect("e1 vel"), Some(&Velocity { dx: 11, dy: 22 }));
            assert_eq!(world.get::<Velocity>(e2).expect("e2 vel"), Some(&Velocity { dx: 33, dy: 44 }));
            assert_eq!(world.get::<Velocity>(e3).expect("e3 vel"), Some(&Velocity { dx: 50, dy: 60 }));
            assert_eq!(world.get::<Velocity>(e4).expect("e4 vel"), Some(&Velocity { dx: 70, dy: 80 }));
            world.free();
        }
    }

    #[test]
    fn live_world_cascade_and_up_traversal_and_var_subject_execution() {
        let a = test_alloc();
        with alloc = a {
            let mut world = World::new().expect("world");
            let _ = world.register_copy::<Transform>().expect("Transform");
            let _ = world.register_copy::<Position>().expect("Position");
            let _ = world.register_copy::<Color>().expect("Color");
            let child_of = world.child_of();
            let is_a = world.is_a();

            let leaf = world.spawn().expect("leaf");
            let mid = world.spawn().expect("mid");
            let root = world.spawn().expect("root");

            world.set(root, Transform { world_x: 10 }).expect("root tf");
            world.set(mid, Transform { world_x: 5 }).expect("mid tf");
            world.set(leaf, Transform { world_x: 2 }).expect("leaf tf");

            world.add_pair(mid, child_of, root).expect("mid -> root");
            world.add_pair(leaf, child_of, mid).expect("leaf -> mid");

            let mut order = [Entity::NULL; 3];
            let mut n = 0usize;
            let count = world
                .exec_dsl_query("[inout] Transform(cascade(ChildOf))", |row| {
                    if let Some(slot) = order.get_mut(n) {
                        *slot = row.entity();
                    }
                    n += 1;
                    let tf = row.get_mut::<Transform>()?;
                    tf.world_x *= 2;
                    Ok(())
                })
                .expect("cascade exec");
            assert_eq!(count, 3);
            assert_eq!(order, [root, mid, leaf]);
            assert_eq!(world.get::<Transform>(root).unwrap(), Some(&Transform { world_x: 20 }));
            assert_eq!(world.get::<Transform>(mid).unwrap(), Some(&Transform { world_x: 10 }));
            assert_eq!(world.get::<Transform>(leaf).unwrap(), Some(&Transform { world_x: 4 }));

            let prefab = world.spawn_prefab("EnemyPrefab").expect("prefab");
            world.set(prefab, Color(0xFF00AA)).expect("prefab color");

            let unit = world.spawn().expect("unit");
            world.set(unit, Position { x: 1, y: 1 }).expect("unit pos");
            world.add_pair(unit, is_a, prefab).expect("unit IsA prefab");
            world.add_pair(unit, child_of, root).expect("unit ChildOf root");

            let mut observed_color = 0u32;
            let mut observed_parent_x = 0i32;
            let joined = world
                .exec_dsl_query(
                    "[in] Position, Color(self|up(IsA)), (ChildOf, $parent), $parent.Transform",
                    |row| {
                        assert_eq!(row.entity(), unit);
                        assert_eq!(row.var("parent"), Some(root));
                        observed_color = row.get::<Color>()?.0;
                        observed_parent_x = row.get_on_var::<Transform>("parent")?.world_x;
                        Ok(())
                    },
                )
                .expect("self|up + var join");
            assert_eq!(joined, 1);
            assert_eq!(observed_color, 0xFF00AA);
            assert_eq!(observed_parent_x, 20);
            world.free();
        }
    }

    #[test]
    fn live_world_or_and_read_only_access_enforcement() {
        let a = test_alloc();
        with alloc = a {
            let mut world = World::new().expect("world");
            let pos_cid = world.register_copy::<Position>().expect("Position");
            let _ = world.register_copy::<Velocity>().expect("Velocity");

            let e_pos = world.spawn().expect("e_pos");
            world.set(e_pos, Position { x: 9, y: 0 }).expect("pos");
            let e_vel = world.spawn().expect("e_vel");
            world.set(e_vel, Velocity { dx: 4, dy: 0 }).expect("vel");

            let mut found_pos = 0i32;
            let mut found_vel = 0i32;
            let n = world
                .exec_dsl_query("Position || Velocity", |row| {
                    if let Some(p) = row.get_opt::<Position>()? {
                        found_pos += p.x;
                    }
                    if let Some(v) = row.get_opt::<Velocity>()? {
                        found_vel += v.dx;
                    }
                    Ok(())
                })
                .expect("or exec");
            assert_eq!(n, 2);
            assert_eq!(found_pos, 9);
            assert_eq!(found_vel, 4);

            let ro_count = world
                .exec_dsl_query("[in] Position", |row| {
                    assert_eq!(
                        row.get_mut::<Position>(),
                        Err(EcsError::ConflictingAccess { id: Id::Component(pos_cid) })
                    );
                    Ok(())
                })
                .expect("readonly check");
            assert_eq!(ro_count, 1);

            let wo_count = world
                .exec_dsl_query("[out] Position", |row| {
                    assert_eq!(
                        row.get::<Position>(),
                        Err(EcsError::ConflictingAccess { id: Id::Component(pos_cid) })
                    );
                    let p = row.get_mut::<Position>()?;
                    p.x = 77;
                    Ok(())
                })
                .expect("writeonly check");
            assert_eq!(wo_count, 1);
            assert_eq!(world.get::<Position>(e_pos).unwrap(), Some(&Position { x: 77, y: 0 }));
            world.free();
        }
    }

    #[test]
    fn live_world_mixed_tier_chained_join_and_negated_traversal() {
        let a = test_alloc();
        with alloc = a {
            let mut world = World::new().expect("world");
            let _ = world.register_copy::<Position>().expect("Position");
            let _ = world.register_copy::<Color>().expect("Color");
            let child_of = world.child_of();

            let grandparent = world.spawn_named("Grandparent").expect("Grandparent");
            world.set(grandparent, Color(0x112233)).expect("gp color");

            let parent = world.spawn_named("Parent").expect("Parent");
            world.add_pair(parent, child_of, grandparent).expect("parent -> gp");

            let child = world.spawn().expect("child");
            world.set(child, Position { x: 1, y: 2 }).expect("child pos");
            world.add_pair(child, child_of, parent).expect("child -> parent");

            let orphan = world.spawn().expect("orphan");
            world.set(orphan, Position { x: 3, y: 4 }).expect("orphan pos");

            let mut seen_rel = Entity::NULL;
            let mut seen_parent = Entity::NULL;
            let mut seen_gp = Entity::NULL;
            let chained = world
                .exec_dsl_query("[in] Position, ($rel, $parent), $parent.(ChildOf, $gp)", |row| {
                    assert_eq!(row.entity(), child);
                    seen_rel = row.var("rel").expect("$rel");
                    seen_parent = row.var("parent").expect("$parent");
                    seen_gp = row.var("gp").expect("$gp");
                    Ok(())
                })
                .expect("chained join");
            assert_eq!(chained, 1);
            assert_eq!(seen_rel, child_of);
            assert_eq!(seen_parent, parent);
            assert_eq!(seen_gp, grandparent);

            let mut matched_ent = Entity::NULL;
            let neg_count = world
                .exec_dsl_query("[in] Position, !Color(up(ChildOf))", |row| {
                    matched_ent = row.entity();
                    Ok(())
                })
                .expect("negated traversal");
            assert_eq!(neg_count, 1);
            assert_eq!(matched_ent, orphan);
            world.free();
        }
    }

    #[test]
    fn live_world_cardinality_reordering_and_bound_var_negation() {
        let a = test_alloc();
        with alloc = a {
            let mut world = World::new().expect("world");
            let _ = world.register_copy::<Position>().expect("Position");
            let _ = world.register_copy::<Velocity>().expect("Velocity");
            let _ = world.register_copy::<Health>().expect("Health");
            let likes = world.spawn_named("Likes").expect("Likes");
            let child_of = world.child_of();

            let parent = world.spawn_named("Boss").expect("Boss");
            for i in 0..5 {
                let e = world.spawn().expect("e");
                world.set(e, Position { x: i, y: 0 }).expect("pos");
            }
            let with_health = world.spawn().expect("with_health");
            world.set(with_health, Position { x: 10, y: 0 }).expect("pos");
            world.set(with_health, Health(50)).expect("health");

            let rare = world.spawn().expect("rare");
            world.set(rare, Position { x: 99, y: 1 }).expect("pos");
            world.set(rare, Velocity { dx: 1, dy: 2 }).expect("vel");
            world.add_pair(rare, child_of, parent).expect("child_of");

            let traitor = world.spawn().expect("traitor");
            world.set(traitor, Position { x: 42, y: 2 }).expect("pos");
            world.set(traitor, Velocity { dx: 3, dy: 4 }).expect("vel");
            world.add_pair(traitor, child_of, parent).expect("child_of");
            world.add_pair(traitor, likes, parent).expect("likes parent");

            let compiled =
                compile_ecs_query(&world, "[in] Position, [inout] Velocity").expect("compile");
            assert_eq!(compiled.steps().len(), 2);
            assert_eq!(compiled.steps()[0].tier, CostTier::RequiredComponent);
            assert_eq!(compiled.steps()[1].tier, CostTier::RequiredComponent);
            assert!(compiled.steps()[0].estimated_tables < compiled.steps()[1].estimated_tables);
            assert!(compiled.steps()[0].estimated_rows < compiled.steps()[1].estimated_rows);
            compiled.drop_with(a);

            let mut matched_ent = Entity::NULL;
            let count = world
                .exec_dsl_query("[in] Position, (ChildOf, $parent), !(Likes, $parent)", |row| {
                    matched_ent = row.entity();
                    assert_eq!(row.var("parent"), Some(parent));
                    Ok(())
                })
                .expect("var negation");
            assert_eq!(count, 1);
            assert_eq!(matched_ent, rare);
            world.free();
        }
    }

    #[test]
    fn live_world_cached_dsl_query_changed_and_group_by() {
        let a = test_alloc();
        with alloc = a {
            let mut world = World::new().expect("world");
            let _ = world.register_copy::<Position>().expect("Position");
            let faction = world.spawn_named("Faction").expect("Faction");
            let red = world.spawn_named("Red").expect("Red");
            let blue = world.spawn_named("Blue").expect("Blue");

            let e1 = world.spawn().expect("e1");
            world.set(e1, Position { x: 1, y: 0 }).expect("e1 pos");
            world.add_pair(e1, faction, blue).expect("e1 blue");

            let e2 = world.spawn().expect("e2");
            world.set(e2, Position { x: 2, y: 0 }).expect("e2 pos");
            world.add_pair(e2, faction, red).expect("e2 red");

            let e3 = world.spawn().expect("e3");
            world.set(e3, Position { x: 3, y: 0 }).expect("e3 pos");
            world.add_pair(e3, faction, blue).expect("e3 blue");

            let mut cached = world
                .compile_cached_dsl_query("changed(Position), group_by(Faction)")
                .expect("compile cached");

            let mut groups = CapVec::<Option<Entity>>::new();
            let first = world
                .exec_cached_dsl_query(&mut cached, |row| {
                    groups.try_push(row.group_id()).map_err(|r| EcsError::Alloc(r.why))?;
                    Ok(())
                })
                .expect("first exec");
            assert_eq!(first, 3);
            // Grouped by Faction target: contiguous runs (red vs blue, never interleaved).
            assert!(groups.as_slice()[0] == groups.as_slice()[1] || groups.as_slice()[1] == groups.as_slice()[2]);
            groups.free();

            // Second run with no changes -> 0 rows AND causal cache hit incremented!
            let second = world.exec_cached_dsl_query(&mut cached, |_| Ok(())).expect("second exec");
            assert_eq!(second, 0);
            assert!(cached.table_sync_hits() >= 1);

            // Mutate only e2 -> third run visits ONLY e2!
            world.advance_tick();
            world.set(e2, Position { x: 99, y: 0 }).expect("e2 update");
            let mut seen = Entity::NULL;
            let third = world
                .exec_cached_dsl_query(&mut cached, |row| {
                    seen = row.entity();
                    Ok(())
                })
                .expect("third exec");
            assert_eq!(third, 1);
            assert_eq!(seen, e2);

            cached.free();
            world.free();
        }
    }
}
