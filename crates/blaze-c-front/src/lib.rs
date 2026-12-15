//! Pure-Rust Aro-style C11/C23/GNU (with C++ token support) frontend core (`blaze-c-front`):
//!
//! - [`source`]: Phase 1–2 line-splicing + newline normalization and item-relative byte [`Span`]s.
//! - [`lex`]: Zero-copy C11/C23/GNU lexer with cleanly gated `Lang::Cxx` punctuators & keywords.
//! - [`pp`]: Sans-IO C preprocessor state machine yielding [`blaze_c::FrontEffect::Read`] on
//!   `#include` / `#include_next` / `__has_include`, with Prosser hide-set blue-paint recursion
//!   prevention, `#` / `##` pasting & rescanning, variadic `__VA_ARGS__` / `__VA_OPT__`,
//!   64-bit signed/unsigned `#if` evaluation, `#pragma pack` stack, and deterministic target
//!   predefined macros (zero host clock).
//! - [`ast`]: Compact Struct-of-Arrays (SoA) AST (`u32` handles, iterative traversal
//!   bounded by [`MOST_DEPTH`]).
//! - [`parser`]: Parses preprocessed C declarations, statements, and expressions into the AST.
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]`, **zero stored allocators**
//! (compact buffers grow through the allocator capability and release via [`DropWith`]).

#![no_std]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

use blaze_c::{CDialect, CTarget, FrontEffect, FrontState, PlaceError, RelPath, SearchList};
use blaze_own::{Alloc, DropWith};

pub mod ast;
pub mod lex;
pub mod parser;
pub mod pp;
pub mod source;

#[cfg(test)]
mod tests;

pub use ast::{
    Ast, AstError, BinaryOp, BuiltinTyKind, ExtraIdx, MOST_DEPTH, NodeId, NodeKind, NodeRange,
    NodeRow, UnaryOp,
};
pub use lex::{
    Keyword, Lang, Lexer, LiteralPrefix, RawToken, TokenFlags, TokenKind, parse_char_literal,
    parse_int_literal,
};
pub use parser::{FrontParseError, ParseError, parse_tokens};
pub use pp::{
    BuiltinMacro, FIXED_DATE, FIXED_TIME, FIXED_TIMESTAMP, HideSetId, Interner, MAX_COND_DEPTH,
    MAX_EXPANDED_TOKENS, MAX_EXPANSION_DEPTH, MAX_EXPR_DEPTH, MAX_INCLUDE_DEPTH, MAX_PACK_STACK,
    MacroDef, MacroKind, MacroTable, PackEvent, PendingRead, PpError, PpInput, PpToken, PpValue,
    PpWarning, Preprocessor, Sym, is_valid_c_ident,
};
pub use source::{MAX_SOURCE_BYTES, SourceError, SourceFile, SourceMap, Span, SpliceEntry};

/// Top-level pure-Rust Aro-style C frontend state with a sans-IO preprocessor and parser.
///
/// Stores **zero** allocators; free via [`AroFrontEnd::free`] or [`DropWith::drop_with`].
#[blaze::linear]
pub struct AroFrontEnd {
    pp: Preprocessor,
    ast: Ast,
}

impl AroFrontEnd {
    /// Creates a fresh idle frontend with zero allocations.
    #[inline]
    pub const fn new() -> AroFrontEnd {
        AroFrontEnd { pp: Preprocessor::new(), ast: Ast::new() }
    }

    /// Current sans-IO machine state.
    #[inline]
    pub const fn state(&self) -> FrontState {
        self.pp.state()
    }

    /// Borrows the underlying sans-IO preprocessor.
    #[inline]
    pub const fn preprocessor(&self) -> &Preprocessor {
        &self.pp
    }

    /// Mutably borrows the underlying sans-IO preprocessor.
    #[inline]
    pub fn preprocessor_mut(&mut self) -> &mut Preprocessor {
        &mut self.pp
    }

    /// Borrows the compact SoA AST arena.
    #[inline]
    pub const fn ast(&self) -> &Ast {
        &self.ast
    }

    /// Mutably borrows the compact SoA AST arena.
    #[inline]
    pub fn ast_mut(&mut self) -> &mut Ast {
        &mut self.ast
    }

    /// Steps the frontend state machine with `input`.
    #[inline]
    pub fn step(
        &mut self,
        input: PpInput<'_>,
    ) -> Result<FrontState, PpError> using alloc: Alloc<'_> {
        self.pp.step(input)
    }

    /// Returns the pending include read request when in [`FrontState::Reading`].
    #[inline]
    pub fn pending_read(&self) -> Option<PendingRead<'_>> {
        self.pp.pending_read()
    }

    /// Populates `search_buf` and returns [`FrontEffect::Read`] when in [`FrontState::Reading`].
    #[inline]
    pub fn next_front_effect<'a, 'b>(
        &'a self,
        search_buf: &'a mut SearchList<'b>,
    ) -> Option<Result<FrontEffect<'a>, PlaceError>> {
        self.pp.next_front_effect(search_buf)
    }

    /// Preprocesses a single in-memory source buffer directly (no external includes).
    #[inline]
    pub fn preprocess_buffer(
        &mut self,
        target: CTarget<'_>,
        dialect: CDialect,
        lang: Lang,
        filename: RelPath<'_>,
        source: &[u8],
    ) -> Result<(), PpError> using alloc: Alloc<'_> {
        self.pp.preprocess_buffer(target, dialect, lang, filename, source)
    }

    /// Parses the completed preprocessor output and appends a translation unit to the AST.
    pub fn parse_preprocessed(&mut self) -> Result<NodeId, ParseError> using alloc: Alloc<'_> {
        parse_tokens(&self.pp, &mut self.ast)
    }

    /// Preprocesses and parses a single in-memory source buffer with no external includes.
    pub fn preprocess_and_parse(
        &mut self,
        target: CTarget<'_>,
        dialect: CDialect,
        lang: Lang,
        filename: RelPath<'_>,
        source: &[u8],
    ) -> Result<NodeId, FrontParseError> using alloc: Alloc<'_> {
        self.preprocess_buffer(target, dialect, lang, filename, source)
            .map_err(FrontParseError::Pp)?;
        self.parse_preprocessed().map_err(FrontParseError::Parse)
    }

    /// Releases all buffers owned by the preprocessor and AST back to `alloc`.
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.ast.free();
        self.pp.free();
    }
}

impl<'a> DropWith<Alloc<'a>> for AroFrontEnd {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx { self.free() }
    }
}
