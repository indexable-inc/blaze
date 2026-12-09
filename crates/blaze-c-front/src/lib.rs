//! Pure-Rust Aro-style C11/C23/GNU (with C++ token support) frontend core (`blaze-c-front`):
//!
//! - [`source`]: Phase 1–2 line-splicing + newline normalization and item-relative byte [`Span`]s.
//! - [`lex`]: Zero-copy C11/C23/GNU lexer with cleanly gated `Lang::Cxx` punctuators & keywords.
//! - [`pp`]: Sans-IO C preprocessor state machine yielding [`blaze_c::FrontEffect::Read`] on
//!   `#include` / `#include_next` / `__has_include`, with Prosser hide-set blue-paint recursion
//!   prevention, `#` / `##` pasting & rescanning, variadic `__VA_ARGS__` / `__VA_OPT__`,
//!   64-bit signed/unsigned `#if` evaluation, `#pragma pack` stack, and deterministic target
//!   predefined macros (zero host clock).
//! - [`ast`]: Compact Struct-of-Arrays (SoA) branded AST (`u32` handles, iterative traversal
//!   bounded by [`MOST_DEPTH`]).
//! - [`parser`]: Parses preprocessed C declarations, statements, and expressions into the AST.
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]`, **zero stored allocators**
//! (all buffers use [`blaze_own::UnmanagedVec`] / [`blaze_own::UnmanagedString`] with
//! [`blaze_own::BrandedAlloc`] and [`blaze_own::DropWith`]).

#![no_std]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

use core::alloc::Allocator;

use blaze_c::{CDialect, CTarget, FrontEffect, FrontState, PlaceError, RelPath, SearchList};
use blaze_own::{BrandedAlloc, DropWith};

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
pub struct AroFrontEnd<'id> {
    pp: Preprocessor<'id>,
    ast: Ast<'id>,
}

impl<'id> AroFrontEnd<'id> {
    /// Creates a fresh idle frontend with zero allocations.
    #[inline]
    pub const fn new() -> AroFrontEnd<'id> {
        AroFrontEnd { pp: Preprocessor::new(), ast: Ast::new() }
    }

    /// Current sans-IO machine state.
    #[inline]
    pub const fn state(&self) -> FrontState {
        self.pp.state()
    }

    /// Borrows the underlying sans-IO preprocessor.
    #[inline]
    pub const fn preprocessor(&self) -> &Preprocessor<'id> {
        &self.pp
    }

    /// Mutably borrows the underlying sans-IO preprocessor.
    #[inline]
    pub fn preprocessor_mut(&mut self) -> &mut Preprocessor<'id> {
        &mut self.pp
    }

    /// Borrows the compact SoA AST arena.
    #[inline]
    pub const fn ast(&self) -> &Ast<'id> {
        &self.ast
    }

    /// Mutably borrows the compact SoA AST arena.
    #[inline]
    pub fn ast_mut(&mut self) -> &mut Ast<'id> {
        &mut self.ast
    }

    /// Steps the frontend state machine with `input`.
    #[inline]
    pub fn step<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        input: PpInput<'_>,
    ) -> Result<FrontState, PpError> {
        self.pp.step(alloc, input)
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
    pub fn preprocess_buffer<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        target: CTarget<'_>,
        dialect: CDialect,
        lang: Lang,
        filename: RelPath<'_>,
        source: &[u8],
    ) -> Result<(), PpError> {
        self.pp.preprocess_buffer(alloc, target, dialect, lang, filename, source)
    }

    /// Parses the completed preprocessor output and appends a translation unit to the AST.
    pub fn parse_preprocessed<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<NodeId, ParseError> {
        parse_tokens(alloc, &self.pp, &mut self.ast)
    }

    /// Preprocesses and parses a single in-memory source buffer with no external includes.
    pub fn preprocess_and_parse<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        target: CTarget<'_>,
        dialect: CDialect,
        lang: Lang,
        filename: RelPath<'_>,
        source: &[u8],
    ) -> Result<NodeId, FrontParseError> {
        self.preprocess_buffer(alloc, target, dialect, lang, filename, source)
            .map_err(FrontParseError::Pp)?;
        self.parse_preprocessed(alloc).map_err(FrontParseError::Parse)
    }

    /// Releases all buffers owned by the preprocessor and AST back to `alloc`.
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.ast.free(alloc);
        self.pp.free(alloc);
    }
}

impl<'id, A: Allocator> DropWith<&BrandedAlloc<'id, A>> for AroFrontEnd<'id> {
    #[inline]
    fn drop_with(self, alloc: &BrandedAlloc<'id, A>) {
        self.free(alloc);
    }
}
