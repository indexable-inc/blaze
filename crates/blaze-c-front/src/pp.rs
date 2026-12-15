//! Sans-IO C11/C23/GNU preprocessor state machine with **zero stored allocators**.
//!
//! Yields [`blaze_c::FrontEffect::Read`] (and a zero-allocation [`PendingRead`] view) whenever
//! a root header, `#include`, `#include_next`, `__has_include`, or `__has_include_next` needs
//! filesystem bytes, preserving exact quoted vs. angled search order, `#pragma once`, and
//! classic `#ifndef GUARD` / `#define GUARD` include-guard memoization.
//!
//! Implements full object-like and function-like `#define`, `#` stringification, `##` token
//! pasting with rescanning, Prosser hide-set blue-paint recursion prevention, variadic
//! `__VA_ARGS__` / named GNU variadics / C23 `__VA_OPT__` / GNU `, ## __VA_ARGS__`,
//! 64-bit signed/unsigned `#if` constant-expression evaluation (`defined`, `__has_builtin`,
//! `__has_attribute`, `__has_feature`, `__has_extension`, `__has_include`), `#pragma pack`
//! stack tracking, and deterministic target predefined macros derived solely from
//! `CTarget` / `CAbi` / `CDialect` (fixed `__DATE__` / `__TIME__` / `__TIMESTAMP__`, zero clock).

#![blaze::sans_io]

use core::alloc::Allocator;
use core::fmt;

use blaze_c::front::SearchDir;
use blaze_c::{
    CAbi, CDialect, CTarget, Dir, Endian, FileNo, FrontEffect, FrontState, HeaderId, NONE, Place,
    PlaceError, RelPath, Request, Root, SearchList, path_digest,
};
use blaze_hash::fnv1a_64;
use blaze_ids::ContentId;
use blaze_own::{
    AllocFailure, BrandedAlloc, DropWith, LinearGuard, Refused, UnmanagedString, UnmanagedVec,
};

use crate::lex::{
    Keyword, Lang, Lexer, RawToken, TokenFlags, TokenKind, is_ident_continue, parse_char_literal,
    parse_int_literal,
};
use crate::source::{SourceError, SourceMap, Span};

/// Deterministic `__DATE__` string (Rule 25 & Rule 75: zero host clock).
pub const FIXED_DATE: &str = "\"Jan  1 1970\"";
/// Deterministic `__TIME__` string (Rule 25 & Rule 75: zero host clock).
pub const FIXED_TIME: &str = "\"00:00:00\"";
/// Deterministic `__TIMESTAMP__` string (Rule 25 & Rule 75: zero host clock).
pub const FIXED_TIMESTAMP: &str = "\"Thu Jan  1 00:00:00 1970\"";

/// Maximum `#include` nesting depth (Rule 18: bounded progress).
pub const MAX_INCLUDE_DEPTH: usize = 200;
/// Maximum nested macro expansion depth (Rule 18).
pub const MAX_EXPANSION_DEPTH: usize = 256;
/// Maximum `#if` / `#ifdef` nesting depth per file (Rule 18).
pub const MAX_COND_DEPTH: usize = 256;
/// Maximum expression nesting depth in `#if` constant expressions (Rule 18).
pub const MAX_EXPR_DEPTH: usize = 128;
/// Maximum `#pragma pack(push)` stack depth (Rule 18).
pub const MAX_PACK_STACK: usize = 128;
/// Maximum tokens produced by a single top-level macro expansion step (Rule 18).
pub const MAX_EXPANDED_TOKENS: usize = 1_048_576;

/// Interned symbol handle (`4 B`, `Copy`). [`Sym::NONE`] denotes no symbol.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Sym(pub u32);

impl Sym {
    pub const NONE: Sym = Sym(NONE);

    #[inline]
    pub const fn is_none(self) -> bool {
        self.0 == NONE
    }
}

/// Interned Prosser hide-set handle (`4 B`, `Copy`). [`HideSetId::EMPTY`] is the empty set.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct HideSetId(pub u32);

impl HideSetId {
    pub const EMPTY: HideSetId = HideSetId(0);
}

/// Zero-stored-allocator string interner (`48 B`: 3 `UnmanagedVec`s, open-addressed FNV-1a table).
#[blaze::linear]
pub struct Interner<'id> {
    bytes: UnmanagedVec<'id, u8>,
    /// `(start, len)` in `bytes` for each [`Sym`].
    spans: UnmanagedVec<'id, (u32, u32)>,
    /// Open-addressed power-of-two bucket table storing `sym_id + 1` (`0` = empty).
    buckets: UnmanagedVec<'id, u32>,
}

impl<'id> Interner<'id> {
    /// Creates an empty interner with zero allocations.
    #[inline]
    pub const fn new() -> Interner<'id> {
        Interner {
            bytes: UnmanagedVec::new(),
            spans: UnmanagedVec::new(),
            buckets: UnmanagedVec::new(),
        }
    }

    /// Number of distinct interned symbols.
    #[inline]
    pub fn len(&self) -> usize {
        self.spans.len()
    }

    /// True if empty.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.spans.is_empty()
    }

    /// Returns the raw bytes for `sym` (empty slice if invalid or [`Sym::NONE`]).
    #[inline]
    pub fn get_bytes(&self, sym: Sym) -> &[u8] {
        if sym.is_none() {
            return b"";
        }
        let Some(&(start, len)) = self.spans.get(sym.0 as usize) else {
            return b"";
        };
        let s = start as usize;
        let e = s.saturating_add(len as usize);
        self.bytes.as_slice().get(s..e).unwrap_or(b"")
    }

    /// Returns the UTF-8 string for `sym` if valid UTF-8.
    #[inline]
    pub fn get_str(&self, sym: Sym) -> Option<&str> {
        core::str::from_utf8(self.get_bytes(sym)).ok()
    }

    /// Looks up `text` without allocating.
    pub fn lookup(&self, text: &[u8]) -> Option<Sym> {
        let cap = self.buckets.len();
        if cap == 0 {
            return None;
        }
        let mask = cap - 1;
        let mut idx = (fnv1a_64(text) as usize) & mask;
        loop {
            let slot = self.buckets[idx];
            if slot == 0 {
                return None;
            }
            let sym = Sym(slot - 1);
            if self.get_bytes(sym) == text {
                return Some(sym);
            }
            idx = (idx + 1) & mask;
        }
    }

    /// Interns `text`, returning its stable [`Sym`].
    pub fn intern<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        text: &[u8],
    ) -> Result<Sym, AllocFailure> {
        if let Some(existing) = self.lookup(text) {
            return Ok(existing);
        }
        // Buckets store the symbol plus one, so NONE cannot be a symbol.
        let symbols = self.spans.len();
        if symbols >= NONE as usize {
            return Err(AllocFailure::CapacityOverflow {
                what: "Interner symbols (one-based index exceeds u32)",
                len: symbols,
                additional: 1,
            });
        }
        let offset = self.bytes.len();
        if offset > u32::MAX as usize || text.len() > u32::MAX as usize {
            return Err(AllocFailure::CapacityOverflow {
                what: "Interner bytes (offset or length exceeds u32)",
                len: offset,
                additional: text.len(),
            });
        }
        let sym_id = symbols as u32;
        let start = offset as u32;
        let len = text.len() as u32;
        // Grow hash table at 70% load factor.
        let need_grow = self.buckets.is_empty() || (self.spans.len() + 1) * 10 >= self.buckets.len() * 7;
        if need_grow {
            let new_cap = if self.buckets.is_empty() { 64 } else { self.buckets.len() * 2 };
            self.rehash(alloc, new_cap)?;
        }
        self.bytes.try_extend_from_slice(alloc, text)?;
        self.spans.try_push(alloc, (start, len)).map_err(|r| r.why)?;
        let mask = self.buckets.len() - 1;
        let mut idx = (fnv1a_64(text) as usize) & mask;
        while self.buckets[idx] != 0 {
            idx = (idx + 1) & mask;
        }
        self.buckets[idx] = sym_id + 1;
        Ok(Sym(sym_id))
    }

    fn rehash<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        new_cap: usize,
    ) -> Result<(), AllocFailure> {
        let mut next = LinearGuard::new(
            UnmanagedVec::try_with_capacity_in(alloc, new_cap)?,
            move |v: UnmanagedVec<'id, u32>| v.free(alloc),
        );
        for _ in 0..new_cap {
            next.try_push(alloc, 0).map_err(|r| r.why)?;
        }
        let mask = new_cap - 1;
        for sym_idx in 0..self.spans.len() {
            let sym = Sym(sym_idx as u32);
            let h = fnv1a_64(self.get_bytes(sym)) as usize;
            let mut idx = h & mask;
            while next[idx] != 0 {
                idx = (idx + 1) & mask;
            }
            next[idx] = (sym_idx as u32) + 1;
        }
        let old = blaze_own::replace_linear(&mut self.buckets, LinearGuard::dismiss(next));
        old.free(alloc);
        Ok(())
    }

    /// Releases all backing buffers back to `alloc`.
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.bytes.free(alloc);
        self.spans.free(alloc);
        self.buckets.free(alloc);
    }
}

impl<'id, A: Allocator> DropWith<&BrandedAlloc<'id, A>> for Interner<'id> {
    #[inline]
    fn drop_with(self, alloc: &BrandedAlloc<'id, A>) {
        self.free(alloc);
    }
}

/// A preprocessed output token (`20 B`, `Copy`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct PpToken {
    pub span: Span,
    pub sym: Sym,
    pub kind: TokenKind,
    pub flags: TokenFlags,
}

impl PpToken {
    #[inline]
    pub const fn new(kind: TokenKind, span: Span, sym: Sym, flags: TokenFlags) -> PpToken {
        PpToken { span, sym, kind, flags }
    }
}

/// Token during macro expansion, carrying its Prosser hide-set handle (`24 B`, `Copy`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct ExpToken {
    tok: PpToken,
    hide: HideSetId,
}

/// Pool of sorted Prosser hide sets with **zero stored allocators** (`32 B`).
#[blaze::linear]
struct HideSetPool<'id> {
    elems: UnmanagedVec<'id, Sym>,
    /// Index 0 is reserved for [`HideSetId::EMPTY`]; entry `k` (1-based) is `(start, len)` in `elems`.
    ranges: UnmanagedVec<'id, (u32, u32)>,
}

impl<'id> HideSetPool<'id> {
    const fn new() -> HideSetPool<'id> {
        HideSetPool { elems: UnmanagedVec::new(), ranges: UnmanagedVec::new() }
    }

    fn slice(&self, id: HideSetId) -> &[Sym] {
        if id.0 == 0 {
            return &[];
        }
        let Some(&(start, len)) = self.ranges.get((id.0 - 1) as usize) else {
            return &[];
        };
        let s = start as usize;
        let e = s.saturating_add(len as usize);
        self.elems.as_slice().get(s..e).unwrap_or(&[])
    }

    fn contains(&self, id: HideSetId, sym: Sym) -> bool {
        self.slice(id).binary_search(&sym).is_ok()
    }

    fn insert<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        id: HideSetId,
        sym: Sym,
    ) -> Result<HideSetId, AllocFailure> {
        if self.contains(id, sym) {
            return Ok(id);
        }
        let existing_len = self.slice(id).len();
        let start = self.elems.len() as u32;
        self.elems.try_reserve(alloc, existing_len + 1)?;
        // Copy sorted elements, inserting `sym` in order.
        let mut inserted = false;
        for i in 0..existing_len {
            let cur = self.slice(id)[i];
            if !inserted && sym < cur {
                self.elems.try_push(alloc, sym).map_err(|r| r.why)?;
                inserted = true;
            }
            self.elems.try_push(alloc, cur).map_err(|r| r.why)?;
        }
        if !inserted {
            self.elems.try_push(alloc, sym).map_err(|r| r.why)?;
        }
        let len = (existing_len + 1) as u32;
        self.ranges.try_push(alloc, (start, len)).map_err(|r| r.why)?;
        Ok(HideSetId(self.ranges.len() as u32))
    }

    fn union<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        a: HideSetId,
        b: HideSetId,
    ) -> Result<HideSetId, AllocFailure> {
        if a.0 == 0 {
            return Ok(b);
        }
        if b.0 == 0 || a == b {
            return Ok(a);
        }
        let alen = self.slice(a).len();
        let blen = self.slice(b).len();
        let start = self.elems.len() as u32;
        self.elems.try_reserve(alloc, alen + blen)?;
        let (mut i, mut j) = (0usize, 0usize);
        let mut pushed = 0u32;
        while i < alen || j < blen {
            let next = match (i < alen, j < blen) {
                (true, true) => {
                    let va = self.slice(a)[i];
                    let vb = self.slice(b)[j];
                    if va < vb {
                        i += 1;
                        va
                    } else if vb < va {
                        j += 1;
                        vb
                    } else {
                        i += 1;
                        j += 1;
                        va
                    }
                }
                (true, false) => {
                    let va = self.slice(a)[i];
                    i += 1;
                    va
                }
                (false, true) => {
                    let vb = self.slice(b)[j];
                    j += 1;
                    vb
                }
                (false, false) => break,
            };
            self.elems.try_push(alloc, next).map_err(|r| r.why)?;
            pushed += 1;
        }
        self.ranges.try_push(alloc, (start, pushed)).map_err(|r| r.why)?;
        Ok(HideSetId(self.ranges.len() as u32))
    }

    fn intersect<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        a: HideSetId,
        b: HideSetId,
    ) -> Result<HideSetId, AllocFailure> {
        if a.0 == 0 || b.0 == 0 {
            return Ok(HideSetId::EMPTY);
        }
        if a == b {
            return Ok(a);
        }
        let alen = self.slice(a).len();
        let blen = self.slice(b).len();
        let start = self.elems.len() as u32;
        let (mut i, mut j) = (0usize, 0usize);
        let mut pushed = 0u32;
        while i < alen && j < blen {
            let va = self.slice(a)[i];
            let vb = self.slice(b)[j];
            if va < vb {
                i += 1;
            } else if vb < va {
                j += 1;
            } else {
                self.elems.try_push(alloc, va).map_err(|r| r.why)?;
                pushed += 1;
                i += 1;
                j += 1;
            }
        }
        if pushed == 0 {
            return Ok(HideSetId::EMPTY);
        }
        self.ranges.try_push(alloc, (start, pushed)).map_err(|r| r.why)?;
        Ok(HideSetId(self.ranges.len() as u32))
    }

    fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.elems.free(alloc);
        self.ranges.free(alloc);
    }
}

/// Kind of macro definition.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MacroKind {
    Object,
    Function {
        params_start: u32,
        params_len: u32,
        /// Named variadic parameter symbol (GNU `args...`) or `__VA_ARGS__` if variadic.
        variadic: Option<Sym>,
    },
    /// Builtin dynamic macro (`__LINE__`, `__FILE__`, `__COUNTER__`, `__INCLUDE_LEVEL__`).
    Builtin(BuiltinMacro),
}

/// Dynamically evaluated predefined C macros.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BuiltinMacro {
    Line,
    File,
    Counter,
    IncludeLevel,
    Date,
    Time,
    Timestamp,
}

/// One macro entry stored flat in [`MacroTable`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct MacroDef {
    pub name: Sym,
    pub span: Span,
    pub kind: MacroKind,
    pub body_start: u32,
    pub body_len: u32,
}

/// Flat CSR macro table indexed directly by [`Sym`] (`64 B`, zero stored allocators).
#[blaze::linear]
pub struct MacroTable<'id> {
    defs: UnmanagedVec<'id, MacroDef>,
    params: UnmanagedVec<'id, Sym>,
    body: UnmanagedVec<'id, PpToken>,
    /// Direct map `sym.0 -> index into defs` (or [`NONE`] if undefined).
    by_sym: UnmanagedVec<'id, u32>,
}

impl<'id> MacroTable<'id> {
    #[inline]
    pub const fn new() -> MacroTable<'id> {
        MacroTable {
            defs: UnmanagedVec::new(),
            params: UnmanagedVec::new(),
            body: UnmanagedVec::new(),
            by_sym: UnmanagedVec::new(),
        }
    }

    #[inline]
    pub fn get(&self, sym: Sym) -> Option<&MacroDef> {
        if sym.is_none() {
            return None;
        }
        let idx = *self.by_sym.get(sym.0 as usize)?;
        if idx == NONE {
            return None;
        }
        self.defs.get(idx as usize)
    }

    #[inline]
    pub fn is_defined(&self, sym: Sym) -> bool {
        self.get(sym).is_some()
    }

    #[inline]
    pub fn params_of(&self, def: &MacroDef) -> &[Sym] {
        match def.kind {
            MacroKind::Function { params_start, params_len, .. } => {
                let s = params_start as usize;
                let e = s.saturating_add(params_len as usize);
                self.params.as_slice().get(s..e).unwrap_or(&[])
            }
            _ => &[],
        }
    }

    #[inline]
    pub fn body_of(&self, def: &MacroDef) -> &[PpToken] {
        let s = def.body_start as usize;
        let e = s.saturating_add(def.body_len as usize);
        self.body.as_slice().get(s..e).unwrap_or(&[])
    }

    pub fn define<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        name: Sym,
        span: Span,
        is_fn: bool,
        params: &[Sym],
        variadic: Option<Sym>,
        body: &[PpToken],
    ) -> Result<(), AllocFailure> {
        let params_start = self.params.len() as u32;
        if is_fn {
            self.params.try_extend_from_slice(alloc, params)?;
        }
        let body_start = self.body.len() as u32;
        self.body.try_extend_from_slice(alloc, body)?;
        let kind = if is_fn {
            MacroKind::Function { params_start, params_len: params.len() as u32, variadic }
        } else {
            MacroKind::Object
        };
        let def_idx = self.defs.len() as u32;
        self.defs
            .try_push(
                alloc,
                MacroDef { name, span, kind, body_start, body_len: body.len() as u32 },
            )
            .map_err(|r| r.why)?;
        self.set_slot(alloc, name, def_idx)
    }

    pub fn define_builtin<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        name: Sym,
        builtin: BuiltinMacro,
    ) -> Result<(), AllocFailure> {
        let def_idx = self.defs.len() as u32;
        self.defs
            .try_push(
                alloc,
                MacroDef {
                    name,
                    span: Span::SYNTHETIC,
                    kind: MacroKind::Builtin(builtin),
                    body_start: 0,
                    body_len: 0,
                },
            )
            .map_err(|r| r.why)?;
        self.set_slot(alloc, name, def_idx)
    }

    pub fn undef(&mut self, name: Sym) {
        if !name.is_none()
            && let Some(slot) = self.by_sym.get_mut(name.0 as usize)
        {
            *slot = NONE;
        }
    }

    fn set_slot<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        name: Sym,
        idx: u32,
    ) -> Result<(), AllocFailure> {
        let target = name.0 as usize;
        if target >= self.by_sym.len() {
            let grow = target + 1 - self.by_sym.len();
            self.by_sym.try_reserve(alloc, grow)?;
            for _ in 0..grow {
                self.by_sym.try_push(alloc, NONE).map_err(|r| r.why)?;
            }
        }
        self.by_sym[target] = idx;
        Ok(())
    }

    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.defs.free(alloc);
        self.params.free(alloc);
        self.body.free(alloc);
        self.by_sym.free(alloc);
    }
}

impl<'id, A: Allocator> DropWith<&BrandedAlloc<'id, A>> for MacroTable<'id> {
    #[inline]
    fn drop_with(self, alloc: &BrandedAlloc<'id, A>) {
        self.free(alloc);
    }
}

/// A `#pragma pack` alignment change recorded at a specific output token index.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct PackEvent {
    /// Index into [`Preprocessor::tokens`] where this pack alignment took effect.
    pub token_index: u32,
    /// Active maximum field alignment in bytes (`None` restores natural ABI alignment).
    pub pack: Option<u32>,
}

/// One saved entry on the `#pragma pack(push/pop)` stack.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct PackEntry {
    id: Sym,
    pack: Option<u32>,
}

/// Non-fatal preprocessor diagnostic (e.g. `#warning`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PpWarning {
    pub span: Span,
    pub message: Sym,
}

/// Typed preprocessor error (Rule 3 & Rule 19: never silently ignore).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PpError {
    Alloc(AllocFailure),
    Source(SourceError),
    Path(PlaceError),
    DirectoryOffset { offset: usize, cause: core::num::TryFromIntError },
    OutOfState { state: FrontState },
    IncludeNotFound { span: Span },
    IncludeDepthExceeded { span: Span },
    ExpansionLimitExceeded { span: Span },
    CondDepthExceeded { span: Span },
    ExprDepthExceeded { span: Span },
    UnterminatedConditional { span: Span },
    UnexpectedDirective { span: Span },
    MalformedDirective { span: Span },
    DivideByZero { span: Span },
    InvalidExpr { span: Span },
    MacroArgCountMismatch { span: Span, expected: u32, got: u32 },
    UnterminatedMacroInvocation { span: Span },
    ErrorDirective { span: Span, message: Sym },
    PackStackOverflow { span: Span },
    InvalidPackAlignment { span: Span, value: u64 },
}

impl From<AllocFailure> for PpError {
    #[inline]
    fn from(err: AllocFailure) -> PpError {
        PpError::Alloc(err)
    }
}

impl<T> From<Refused<T>> for PpError {
    #[inline]
    fn from(err: Refused<T>) -> PpError {
        PpError::Alloc(err.why)
    }
}

impl From<SourceError> for PpError {
    #[inline]
    fn from(err: SourceError) -> PpError {
        PpError::Source(err)
    }
}

impl From<PlaceError> for PpError {
    #[inline]
    fn from(err: PlaceError) -> PpError {
        PpError::Path(err)
    }
}

impl fmt::Display for PpError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            PpError::Alloc(e) => write!(f, "preprocessor allocation failed: {e}"),
            PpError::Source(e) => write!(f, "source error: {e}"),
            PpError::Path(e) => write!(f, "invalid include path: {e:?}"),
            PpError::DirectoryOffset { offset, cause } => {
                write!(f, "include directory offset {offset} does not fit u32: {cause}")
            }
            PpError::OutOfState { state } => write!(f, "preprocessor stepped out of state ({state:?})"),
            PpError::IncludeNotFound { span } => write!(f, "included file not found at {:?}", span),
            PpError::IncludeDepthExceeded { span } => write!(f, "include depth limit exceeded at {:?}", span),
            PpError::ExpansionLimitExceeded { span } => write!(f, "macro expansion limit exceeded at {:?}", span),
            PpError::CondDepthExceeded { span } => write!(f, "conditional nesting limit exceeded at {:?}", span),
            PpError::ExprDepthExceeded { span } => write!(f, "#if expression depth exceeded at {:?}", span),
            PpError::UnterminatedConditional { span } => write!(f, "unterminated #if/#ifdef at {:?}", span),
            PpError::UnexpectedDirective { span } => write!(f, "unexpected #else/#elif/#endif at {:?}", span),
            PpError::MalformedDirective { span } => write!(f, "malformed preprocessor directive at {:?}", span),
            PpError::DivideByZero { span } => write!(f, "division by zero in #if at {:?}", span),
            PpError::InvalidExpr { span } => write!(f, "invalid #if constant expression at {:?}", span),
            PpError::MacroArgCountMismatch { span, expected, got } => {
                write!(f, "macro expected {expected} args, got {got} at {:?}", span)
            }
            PpError::UnterminatedMacroInvocation { span } => {
                write!(f, "unterminated macro invocation at {:?}", span)
            }
            PpError::ErrorDirective { span, .. } => write!(f, "#error directive at {:?}", span),
            PpError::PackStackOverflow { span } => write!(f, "#pragma pack stack overflow at {:?}", span),
            PpError::InvalidPackAlignment { span, value } => {
                write!(f, "invalid #pragma pack alignment {value} at {:?}", span)
            }
        }
    }
}

/// Input stepped into [`Preprocessor::step`].
#[derive(Clone, Copy, Debug)]
pub enum PpInput<'e> {
    /// Start preprocessing a [`Request`] for `target`, `dialect`, and `lang`.
    Begin { request: &'e Request<'e>, target: CTarget<'e>, dialect: CDialect, lang: Lang },
    /// Answer to the pending read effect: the file's place and raw bytes.
    File { file: FileNo, place: Place<'e>, text: &'e [u8] },
    /// Answer to the pending read effect: no search directory contained the file.
    Missing,
    /// Step forward without I/O.
    Tick,
}

/// Zero-allocation borrowed view of a pending `#include` / `__has_include` read request.
#[derive(Clone, Copy, Debug)]
pub struct PendingRead<'m> {
    name: RelPath<'m>,
    dirs_text: &'m str,
    dirs: &'m [SearchDir],
    is_has_include: bool,
}

impl<'m> PendingRead<'m> {
    /// Included header relative path.
    #[inline]
    pub const fn name(&self) -> RelPath<'m> {
        self.name
    }

    /// Number of search directories in priority order.
    #[inline]
    pub const fn len(&self) -> usize {
        self.dirs.len()
    }

    /// True if there are no search directories.
    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.dirs.is_empty()
    }

    /// True if this read was triggered by `__has_include` / `__has_include_next` (so `Missing` is non-fatal).
    #[inline]
    pub const fn is_has_include(&self) -> bool {
        self.is_has_include
    }

    /// Returns the `k`-th search directory in order.
    pub fn dir(&self, k: usize) -> Option<Dir<'m>> {
        let d = self.dirs.get(k)?;
        let path = if d.start == d.end {
            None
        } else {
            let slice = self.dirs_text.get(d.start as usize..d.end as usize)?;
            Some(RelPath::new(slice).expect("validated when pushed"))
        };
        Some(Dir { root: d.root, path })
    }

    /// Populates `out` and yields a [`blaze_c::FrontEffect::Read`] borrowing `self` and `out`.
    pub fn to_front_effect<'b>(
        &'m self,
        out: &'m mut SearchList<'b>,
    ) -> Result<FrontEffect<'m>, PlaceError> {
        for k in 0..self.len() {
            if let Some(dir) = self.dir(k) {
                out.push(dir)?;
            }
        }
        Ok(FrontEffect::Read { name: self.name, search: out.as_search() })
    }
}

/// What triggered a pending read effect.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum PendingKind {
    RootHeader { index: u32 },
    Include { span: Span, angled: bool, is_next: bool, key: ContentId },
    HasInclude { key: ContentId, resume_offset: u32 },
}

/// Pending read buffer stored inside [`Preprocessor`] with zero stored allocators (`64 B`).
#[blaze::linear]
struct PendingInclude<'id> {
    active: bool,
    kind: PendingKind,
    name: UnmanagedString<'id>,
    dirs_text: UnmanagedString<'id>,
    dirs: UnmanagedVec<'id, SearchDir>,
}

impl<'id> PendingInclude<'id> {
    const fn new() -> PendingInclude<'id> {
        PendingInclude {
            active: false,
            kind: PendingKind::RootHeader { index: 0 },
            name: UnmanagedString::new(),
            dirs_text: UnmanagedString::new(),
            dirs: UnmanagedVec::new(),
        }
    }

    fn clear(&mut self) {
        self.active = false;
        self.name.clear();
        self.dirs_text.clear();
        self.dirs.clear();
    }

    fn push_dir<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        dir: Dir<'_>,
    ) -> Result<(), PpError> {
        let directory_offset = |offset: usize| {
            u32::try_from(offset).map_err(|cause| PpError::DirectoryOffset { offset, cause })
        };
        let start = directory_offset(self.dirs_text.len())?;
        if let Some(p) = dir.path {
            self.dirs_text.try_push_str(alloc, p.as_str())?;
        }
        let end = directory_offset(self.dirs_text.len())?;
        self.dirs.try_push(alloc, SearchDir { root: dir.root, start, end })?;
        Ok(())
    }

    fn as_pending_read(&self) -> Option<PendingRead<'_>> {
        if !self.active {
            return None;
        }
        let name = RelPath::new(self.name.as_str()).ok()?;
        Some(PendingRead {
            name,
            dirs_text: self.dirs_text.as_str(),
            dirs: self.dirs.as_slice(),
            is_has_include: matches!(self.kind, PendingKind::HasInclude { .. }),
        })
    }

    /// Finds which search directory slot produced `place`.
    fn match_dir_slot(&self, place: Place<'_>) -> Option<usize> {
        let req_name = self.name.as_str();
        for (idx, d) in self.dirs.as_slice().iter().enumerate() {
            if d.root != place.root {
                continue;
            }
            if d.start == d.end {
                if place.path.as_str() == req_name {
                    return Some(idx);
                }
            } else if let Some(prefix) = self.dirs_text.as_str().get(d.start as usize..d.end as usize)
            {
                let rest = place.path.as_str().strip_prefix(prefix);
                if let Some(after) = rest
                    && after.strip_prefix('/') == Some(req_name)
                {
                    return Some(idx);
                }
            }
        }
        None
    }

    fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.name.free(alloc);
        self.dirs_text.free(alloc);
        self.dirs.free(alloc);
    }
}

/// State of one `#if` / `#ifdef` / `#ifndef` block on the conditional stack.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct CondFrame {
    /// Outer enclosing region was active.
    parent_active: bool,
    /// This branch is currently active.
    active: bool,
    /// Some branch in this `#if`/`#elif`/`#else` chain has already been taken.
    any_taken: bool,
    /// `#else` has already been seen in this chain.
    seen_else: bool,
    /// Opening `#if` span for error reporting.
    open_span: Span,
}

/// Include-guard state machine tracked per open file frame.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum GuardDetect {
    /// Before any non-directive token or directive: looking for `#ifndef G` or `#if !defined(G)`.
    Initial,
    /// Saw opening `#ifndef G` at `cond_depth == 0`; expecting `#define G` before other content.
    SawIfndef { guard: Sym, cond_depth: u32 },
    /// Saw `#define G`; valid so far until matching `#endif`.
    Active { guard: Sym, cond_depth: u32 },
    /// Matched `#endif`; valid if EOF arrives with no trailing tokens.
    Closed { guard: Sym },
    /// File does not follow the classic include-guard pattern.
    Invalid,
}

/// One active file on the `#include` stack (zero stored allocators).
#[blaze::linear]
struct IncludeFrame<'id> {
    header: HeaderId,
    path_digest: ContentId,
    root: Root,
    /// Parent directory of this file (`""` if at root top).
    dir: UnmanagedString<'id>,
    /// Index in `include_dirs` where this file was found (`None` = quote-dir or root header,
    /// `Some(i)` = `include_dirs[i]`, `Some(u32::MAX)` = `Root::Shelf`).
    search_slot: Option<u32>,
    /// Current logical byte offset inside `SourceMap::get(header).spliced_bytes()`.
    pos: u32,
    at_line_start: bool,
    /// Line offset from `#line` directives (`effective_line = physical_line + line_delta`).
    line_delta: i32,
    /// Conditional stack base index inside `Preprocessor::cond_stack`.
    cond_base: u32,
    /// Classic include-guard detector state.
    guard: GuardDetect,
}

impl<'id> IncludeFrame<'id> {
    fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.dir.free(alloc);
    }
}

/// Cached include-guard association for a header (`path_digest -> guard_macro`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct IncludeGuardEntry {
    path_digest: ContentId,
    guard: Sym,
}

/// Cached include resolution `(lookup_key -> resolved_path_digest)` so `#pragma once` and
/// active include guards skip redundant file reads deterministically.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct ResolvedInclude {
    key: ContentId,
    path_digest: ContentId,
}

/// Cached `__has_include` probe `(lookup_key -> present)`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct HasIncludeEntry {
    key: ContentId,
    present: bool,
}

/// Flat list of strings with zero stored allocators (`32 B`).
#[blaze::linear]
struct StringList<'id> {
    bytes: UnmanagedString<'id>,
    ranges: UnmanagedVec<'id, (u32, u32)>,
}

impl<'id> StringList<'id> {
    const fn new() -> StringList<'id> {
        StringList { bytes: UnmanagedString::new(), ranges: UnmanagedVec::new() }
    }

    fn len(&self) -> usize {
        self.ranges.len()
    }

    fn get(&self, idx: usize) -> Option<&str> {
        let &(start, len) = self.ranges.get(idx)?;
        let s = start as usize;
        let e = s.saturating_add(len as usize);
        self.bytes.as_str().get(s..e)
    }

    fn push<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        text: &str,
    ) -> Result<(), AllocFailure> {
        let start = self.bytes.len() as u32;
        let len = text.len() as u32;
        self.bytes.try_push_str(alloc, text)?;
        self.ranges.try_push(alloc, (start, len)).map_err(|r| r.why)
    }

    fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.bytes.free(alloc);
        self.ranges.free(alloc);
    }
}

/// 64-bit signed/unsigned `#if` constant expression value.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PpValue {
    pub bits: u64,
    pub unsigned: bool,
}

impl PpValue {
    #[inline]
    pub const fn signed(v: i64) -> PpValue {
        PpValue { bits: v as u64, unsigned: false }
    }

    #[inline]
    pub const fn unsigned(v: u64) -> PpValue {
        PpValue { bits: v, unsigned: true }
    }

    #[inline]
    pub const fn is_truthy(self) -> bool {
        self.bits != 0
    }
}

/// Sans-IO C11/C23/GNU preprocessor state machine with **zero stored allocators**.
///
/// Drive via [`Preprocessor::step`] + [`Preprocessor::pending_read`] / [`PendingRead::to_front_effect`],
/// and release all memory with [`Preprocessor::free`] or [`DropWith::drop_with`].
#[blaze::linear]
pub struct Preprocessor<'id> {
    state: FrontState,
    dialect: CDialect,
    lang: Lang,
    counter: u32,
    next_root_header: u32,
    current_pack: Option<u32>,

    /// Well-known cached symbols (interned once on Begin).
    sym_va_args: Sym,
    sym_va_opt: Sym,
    sym_defined: Sym,
    sym_has_include: Sym,
    sym_has_include_next: Sym,
    sym_has_builtin: Sym,
    sym_has_attribute: Sym,
    sym_has_feature: Sym,
    sym_has_extension: Sym,
    sym_once: Sym,
    sym_pack: Sym,
    sym_push: Sym,
    sym_pop: Sym,
    sym_true: Sym,
    sym_false: Sym,

    sources: SourceMap<'id>,
    interner: Interner<'id>,
    macros: MacroTable<'id>,
    hides: HideSetPool<'id>,

    root_headers: StringList<'id>,
    include_dirs: StringList<'id>,

    frames: UnmanagedVec<'id, IncludeFrame<'id>>,
    cond_stack: UnmanagedVec<'id, CondFrame>,
    pack_stack: UnmanagedVec<'id, PackEntry>,
    pack_events: UnmanagedVec<'id, PackEvent>,

    pragma_once: UnmanagedVec<'id, ContentId>,
    include_guards: UnmanagedVec<'id, IncludeGuardEntry>,
    resolved_includes: UnmanagedVec<'id, ResolvedInclude>,
    has_include_cache: UnmanagedVec<'id, HasIncludeEntry>,

    pending: PendingInclude<'id>,
    output: UnmanagedVec<'id, PpToken>,
    warnings: UnmanagedVec<'id, PpWarning>,
}

impl<'id> Preprocessor<'id> {
    /// Creates a new idle preprocessor in [`FrontState::Begin`] with zero allocations.
    pub const fn new() -> Preprocessor<'id> {
        Preprocessor {
            state: FrontState::Begin,
            dialect: CDialect::Gnu11,
            lang: Lang::C,
            counter: 0,
            next_root_header: 0,
            current_pack: None,
            sym_va_args: Sym::NONE,
            sym_va_opt: Sym::NONE,
            sym_defined: Sym::NONE,
            sym_has_include: Sym::NONE,
            sym_has_include_next: Sym::NONE,
            sym_has_builtin: Sym::NONE,
            sym_has_attribute: Sym::NONE,
            sym_has_feature: Sym::NONE,
            sym_has_extension: Sym::NONE,
            sym_once: Sym::NONE,
            sym_pack: Sym::NONE,
            sym_push: Sym::NONE,
            sym_pop: Sym::NONE,
            sym_true: Sym::NONE,
            sym_false: Sym::NONE,
            sources: SourceMap::new(),
            interner: Interner::new(),
            macros: MacroTable::new(),
            hides: HideSetPool::new(),
            root_headers: StringList::new(),
            include_dirs: StringList::new(),
            frames: UnmanagedVec::new(),
            cond_stack: UnmanagedVec::new(),
            pack_stack: UnmanagedVec::new(),
            pack_events: UnmanagedVec::new(),
            pragma_once: UnmanagedVec::new(),
            include_guards: UnmanagedVec::new(),
            resolved_includes: UnmanagedVec::new(),
            has_include_cache: UnmanagedVec::new(),
            pending: PendingInclude::new(),
            output: UnmanagedVec::new(),
            warnings: UnmanagedVec::new(),
        }
    }

    /// Current state of the sans-IO state machine.
    #[inline]
    pub const fn state(&self) -> FrontState {
        self.state
    }

    /// Active `#pragma pack` alignment (`None` = natural target ABI alignment).
    #[inline]
    pub const fn current_pack(&self) -> Option<u32> {
        self.current_pack
    }

    /// All `#pragma pack` transitions indexed by output token position.
    #[inline]
    pub fn pack_events(&self) -> &[PackEvent] {
        self.pack_events.as_slice()
    }

    /// Preprocessed output token stream.
    #[inline]
    pub fn tokens(&self) -> &[PpToken] {
        self.output.as_slice()
    }

    pub(crate) fn keyword(&self, token: PpToken) -> Option<Keyword> {
        if token.kind != TokenKind::Ident {
            return None;
        }
        Keyword::from_bytes(self.interner.get_bytes(token.sym), self.dialect, self.lang)
    }

    /// Recorded `#warning` diagnostics.
    #[inline]
    pub fn warnings(&self) -> &[PpWarning] {
        self.warnings.as_slice()
    }

    /// Loaded source files and line/splice maps.
    #[inline]
    pub const fn sources(&self) -> &SourceMap<'id> {
        &self.sources
    }

    /// Interner holding all identifier and literal spellings.
    #[inline]
    pub const fn interner(&self) -> &Interner<'id> {
        &self.interner
    }

    /// Active macro table (for inspecting macro definitions in PR 2 / tests).
    #[inline]
    pub const fn macros(&self) -> &MacroTable<'id> {
        &self.macros
    }

    /// Returns the text spelling of a preprocessed token.
    #[inline]
    pub fn token_text(&self, tok: PpToken) -> &str {
        if !tok.sym.is_none() {
            self.interner.get_str(tok.sym).unwrap_or("")
        } else {
            tok.kind.punct_str().unwrap_or("")
        }
    }

    /// Returns the pending include read request when in [`FrontState::Reading`].
    #[inline]
    pub fn pending_read(&self) -> Option<PendingRead<'_>> {
        if self.state != FrontState::Reading {
            return None;
        }
        self.pending.as_pending_read()
    }

    /// Populates `search_buf` and returns [`blaze_c::FrontEffect::Read`] when [`FrontState::Reading`].
    pub fn next_front_effect<'a, 'b>(
        &'a self,
        search_buf: &'a mut SearchList<'b>,
    ) -> Option<Result<FrontEffect<'a>, PlaceError>> {
        let pending = self.pending_read()?;
        for k in 0..pending.len() {
            if let Some(dir) = pending.dir(k)
                && let Err(e) = search_buf.push(dir)
            {
                return Some(Err(e));
            }
        }
        Some(Ok(FrontEffect::Read { name: pending.name(), search: search_buf.as_search() }))
    }

    /// Convenience entrypoint for preprocessing a single in-memory source buffer with zero includes
    /// (ideal for unit/property tests and standalone snippets).
    pub fn preprocess_buffer<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        target: CTarget<'_>,
        dialect: CDialect,
        lang: Lang,
        filename: RelPath<'_>,
        source: &[u8],
    ) -> Result<(), PpError> {
        if self.state != FrontState::Begin {
            return Err(PpError::OutOfState { state: self.state });
        }
        self.init_common(alloc, target, dialect, lang)?;
        self.root_headers.push(alloc, filename.as_str())?;
        self.next_root_header = 1;
        let header = self.sources.add_file(alloc, Root::Package, filename, source)?;
        let digest = path_digest(Root::Package, filename);
        self.push_frame(alloc, header, digest, Root::Package, filename.parent(), None)?;
        self.state = FrontState::Working;
        self.run_until_wait(alloc)?;
        Ok(())
    }

    /// Steps the sans-IO state machine with `input`.
    pub fn step<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        input: PpInput<'_>,
    ) -> Result<FrontState, PpError> {
        let res = self.step_inner(alloc, input);
        if res.is_err() {
            self.state = FrontState::Failed;
            self.pending.clear();
        }
        res
    }

    fn step_inner<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        input: PpInput<'_>,
    ) -> Result<FrontState, PpError> {
        match (self.state, input) {
            (FrontState::Begin, PpInput::Begin { request, target, dialect, lang }) => {
                self.init_common(alloc, target, dialect, lang)?;
                // Store root headers and include search dirs in exact request order.
                for h in request.headers.iter() {
                    self.root_headers.push(alloc, h.as_str())?;
                }
                for d in request.include.iter() {
                    self.include_dirs.push(alloc, d.as_str())?;
                }
                // Apply user `-D` defines from the request.
                self.apply_request_defines(alloc, request)?;
                self.next_root_header = 0;
                self.state = FrontState::Working;
                self.run_until_wait(alloc)?;
                Ok(self.state)
            }
            (FrontState::Reading, PpInput::File { file: _, place, text }) => {
                let kind = self.pending.kind;
                let matched_slot = self.pending.match_dir_slot(place);
                self.pending.clear();
                match kind {
                    PendingKind::RootHeader { .. } => {
                        let digest = path_digest(place.root, place.path);
                        if !self.is_skipped_by_once_or_guard(digest) {
                            let header = self.sources.add_file(alloc, place.root, place.path, text)?;
                            self.push_frame(
                                alloc,
                                header,
                                digest,
                                place.root,
                                place.path.parent(),
                                None,
                            )?;
                        }
                    }
                    PendingKind::Include { span, angled, is_next, key } => {
                        let digest = path_digest(place.root, place.path);
                        self.record_resolved_include(alloc, key, digest)?;
                        if !self.is_skipped_by_once_or_guard(digest) {
                            if self.frames.len() >= MAX_INCLUDE_DEPTH {
                                return Err(PpError::IncludeDepthExceeded { span });
                            }
                            let search_slot = self.compute_frame_search_slot(angled, is_next, matched_slot);
                            let header = self.sources.add_file(alloc, place.root, place.path, text)?;
                            self.push_frame(
                                alloc,
                                header,
                                digest,
                                place.root,
                                place.path.parent(),
                                search_slot,
                            )?;
                        }
                    }
                    PendingKind::HasInclude { key, resume_offset } => {
                        self.record_has_include(alloc, key, true)?;
                        if let Some(frame) = self.frames.last_mut() {
                            frame.pos = resume_offset;
                            frame.at_line_start = true;
                        }
                    }
                }
                self.state = FrontState::Working;
                self.run_until_wait(alloc)?;
                Ok(self.state)
            }
            (FrontState::Reading, PpInput::Missing) => {
                let kind = self.pending.kind;
                self.pending.clear();
                match kind {
                    PendingKind::RootHeader { .. } => {
                        return Err(PpError::IncludeNotFound { span: Span::SYNTHETIC });
                    }
                    PendingKind::Include { span, .. } => {
                        return Err(PpError::IncludeNotFound { span });
                    }
                    PendingKind::HasInclude { key, resume_offset } => {
                        self.record_has_include(alloc, key, false)?;
                        if let Some(frame) = self.frames.last_mut() {
                            frame.pos = resume_offset;
                            frame.at_line_start = true;
                        }
                        self.state = FrontState::Working;
                        self.run_until_wait(alloc)?;
                        Ok(self.state)
                    }
                }
            }
            (FrontState::Working, PpInput::Tick) => {
                self.run_until_wait(alloc)?;
                Ok(self.state)
            }
            (state, _) => Err(PpError::OutOfState { state }),
        }
    }

    fn init_common<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        target: CTarget<'_>,
        dialect: CDialect,
        lang: Lang,
    ) -> Result<(), PpError> {
        self.dialect = dialect;
        self.lang = lang;
        self.sym_va_args = self.interner.intern(alloc, b"__VA_ARGS__")?;
        self.sym_va_opt = self.interner.intern(alloc, b"__VA_OPT__")?;
        self.sym_defined = self.interner.intern(alloc, b"defined")?;
        self.sym_has_include = self.interner.intern(alloc, b"__has_include")?;
        self.sym_has_include_next = self.interner.intern(alloc, b"__has_include_next")?;
        self.sym_has_builtin = self.interner.intern(alloc, b"__has_builtin")?;
        self.sym_has_attribute = self.interner.intern(alloc, b"__has_attribute")?;
        self.sym_has_feature = self.interner.intern(alloc, b"__has_feature")?;
        self.sym_has_extension = self.interner.intern(alloc, b"__has_extension")?;
        self.sym_once = self.interner.intern(alloc, b"once")?;
        self.sym_pack = self.interner.intern(alloc, b"pack")?;
        self.sym_push = self.interner.intern(alloc, b"push")?;
        self.sym_pop = self.interner.intern(alloc, b"pop")?;
        self.sym_true = self.interner.intern(alloc, b"true")?;
        self.sym_false = self.interner.intern(alloc, b"false")?;

        self.install_predefined_macros(alloc, target, dialect, lang)
    }

    fn install_predefined_macros<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        target: CTarget<'_>,
        dialect: CDialect,
        lang: Lang,
    ) -> Result<(), PpError> {
        // Dynamic built-in macros (deterministic; zero host clock).
        let builtins: [(&[u8], BuiltinMacro); 7] = [
            (b"__LINE__", BuiltinMacro::Line),
            (b"__FILE__", BuiltinMacro::File),
            (b"__COUNTER__", BuiltinMacro::Counter),
            (b"__INCLUDE_LEVEL__", BuiltinMacro::IncludeLevel),
            (b"__DATE__", BuiltinMacro::Date),
            (b"__TIME__", BuiltinMacro::Time),
            (b"__TIMESTAMP__", BuiltinMacro::Timestamp),
        ];
        for (name, kind) in builtins {
            let sym = self.interner.intern(alloc, name)?;
            self.macros.define_builtin(alloc, sym, kind)?;
        }

        // Standard + compiler identity macros.
        self.define_simple_text(alloc, "__STDC__", "1")?;
        self.define_simple_text(alloc, "__STDC_HOSTED__", "1")?;
        let stdc_ver = match dialect {
            CDialect::C11 | CDialect::Gnu11 => "201112L",
            CDialect::C17 | CDialect::Gnu17 => "201710L",
            CDialect::C23 | CDialect::Gnu23 => "202311L",
        };
        self.define_simple_text(alloc, "__STDC_VERSION__", stdc_ver)?;
        self.define_simple_text(alloc, "__GNUC__", "4")?;
        self.define_simple_text(alloc, "__GNUC_MINOR__", "2")?;
        self.define_simple_text(alloc, "__GNUC_PATCHLEVEL__", "1")?;
        self.define_simple_text(alloc, "__clang__", "1")?;
        self.define_simple_text(alloc, "__BLAZE_C__", "1")?;
        if matches!(lang, Lang::Cxx) {
            self.define_simple_text(alloc, "__cplusplus", "202002L")?;
        }

        // Target ABI macros strictly from `target.abi`.
        let abi: CAbi = target.abi;
        self.define_simple_text(alloc, "__CHAR_BIT__", "8")?;
        self.define_simple_text(alloc, "__ORDER_LITTLE_ENDIAN__", "1234")?;
        self.define_simple_text(alloc, "__ORDER_BIG_ENDIAN__", "4321")?;
        match abi.endian {
            Endian::Little => {
                self.define_simple_text(alloc, "__BYTE_ORDER__", "1234")?;
                self.define_simple_text(alloc, "__LITTLE_ENDIAN__", "1")?;
            }
            Endian::Big => {
                self.define_simple_text(alloc, "__BYTE_ORDER__", "4321")?;
                self.define_simple_text(alloc, "__BIG_ENDIAN__", "1")?;
            }
        }
        if !abi.char_signed {
            self.define_simple_text(alloc, "__CHAR_UNSIGNED__", "1")?;
        }

        self.define_u64(alloc, "__SIZEOF_POINTER__", abi.pointer.size as u64)?;
        self.define_u64(alloc, "__SIZEOF_SHORT__", abi.short.size as u64)?;
        self.define_u64(alloc, "__SIZEOF_INT__", abi.int.size as u64)?;
        self.define_u64(alloc, "__SIZEOF_LONG__", abi.long.size as u64)?;
        self.define_u64(alloc, "__SIZEOF_LONG_LONG__", abi.long_long.size as u64)?;
        self.define_u64(alloc, "__SIZEOF_FLOAT__", abi.float.size as u64)?;
        self.define_u64(alloc, "__SIZEOF_DOUBLE__", abi.double.size as u64)?;
        self.define_u64(alloc, "__SIZEOF_LONG_DOUBLE__", abi.long_double.size as u64)?;
        self.define_u64(alloc, "__SIZEOF_SIZE_T__", abi.pointer.size as u64)?;
        self.define_u64(alloc, "__SIZEOF_PTRDIFF_T__", abi.pointer.size as u64)?;
        self.define_u64(alloc, "__BIGGEST_ALIGNMENT__", abi.max_align as u64)?;
        if let Some(i128_s) = abi.int128 {
            self.define_u64(alloc, "__SIZEOF_INT128__", i128_s.size as u64)?;
        }
        if abi.pointer.size == 8 && abi.long.size == 8 && abi.int.size == 4 {
            self.define_simple_text(alloc, "__LP64__", "1")?;
            self.define_simple_text(alloc, "_LP64", "1")?;
        }

        // Exact integer type macros derived from ABI widths.
        self.define_simple_text(alloc, "__INT8_TYPE__", "signed char")?;
        self.define_simple_text(alloc, "__UINT8_TYPE__", "unsigned char")?;
        self.define_simple_text(alloc, "__INT16_TYPE__", "short")?;
        self.define_simple_text(alloc, "__UINT16_TYPE__", "unsigned short")?;
        self.define_simple_text(alloc, "__INT32_TYPE__", "int")?;
        self.define_simple_text(alloc, "__UINT32_TYPE__", "unsigned int")?;
        if abi.long.size == 8 {
            self.define_simple_text(alloc, "__INT64_TYPE__", "long")?;
            self.define_simple_text(alloc, "__UINT64_TYPE__", "unsigned long")?;
            self.define_simple_text(alloc, "__INTMAX_TYPE__", "long")?;
            self.define_simple_text(alloc, "__UINTMAX_TYPE__", "unsigned long")?;
            self.define_simple_text(alloc, "__LONG_MAX__", "9223372036854775807L")?;
        } else {
            self.define_simple_text(alloc, "__INT64_TYPE__", "long long")?;
            self.define_simple_text(alloc, "__UINT64_TYPE__", "unsigned long long")?;
            self.define_simple_text(alloc, "__INTMAX_TYPE__", "long long")?;
            self.define_simple_text(alloc, "__UINTMAX_TYPE__", "unsigned long long")?;
            self.define_simple_text(alloc, "__LONG_MAX__", "2147483647L")?;
        }
        self.define_simple_text(alloc, "__SCHAR_MAX__", "127")?;
        self.define_simple_text(alloc, "__SHRT_MAX__", "32767")?;
        self.define_simple_text(alloc, "__INT_MAX__", "2147483647")?;
        self.define_simple_text(alloc, "__LONG_LONG_MAX__", "9223372036854775807LL")?;

        if abi.pointer.size == 8 {
            let (stype, ptype) = if abi.long.size == 8 {
                ("unsigned long", "long")
            } else {
                ("unsigned long long", "long long")
            };
            self.define_simple_text(alloc, "__SIZE_TYPE__", stype)?;
            self.define_simple_text(alloc, "__PTRDIFF_TYPE__", ptype)?;
            self.define_simple_text(alloc, "__INTPTR_TYPE__", ptype)?;
            self.define_simple_text(alloc, "__UINTPTR_TYPE__", stype)?;
        } else {
            self.define_simple_text(alloc, "__SIZE_TYPE__", "unsigned int")?;
            self.define_simple_text(alloc, "__PTRDIFF_TYPE__", "int")?;
            self.define_simple_text(alloc, "__INTPTR_TYPE__", "int")?;
            self.define_simple_text(alloc, "__UINTPTR_TYPE__", "unsigned int")?;
        }

        // Architecture and OS macros strictly from `target.triple`.
        let triple = target.triple;
        if triple.starts_with("aarch64") || triple.starts_with("arm64") {
            self.define_simple_text(alloc, "__aarch64__", "1")?;
            self.define_simple_text(alloc, "__arm64__", "1")?;
            self.define_simple_text(alloc, "__ARM_64BIT_STATE", "1")?;
            self.define_simple_text(alloc, "__ARM_NEON", "1")?;
        } else if triple.starts_with("x86_64") || triple.starts_with("amd64") {
            self.define_simple_text(alloc, "__x86_64__", "1")?;
            self.define_simple_text(alloc, "__x86_64", "1")?;
            self.define_simple_text(alloc, "__amd64__", "1")?;
            self.define_simple_text(alloc, "__amd64", "1")?;
        } else if triple.starts_with("riscv64") {
            self.define_simple_text(alloc, "__riscv", "1")?;
            self.define_simple_text(alloc, "__riscv_xlen", "64")?;
        } else if triple.starts_with("wasm64") {
            self.define_simple_text(alloc, "__wasm__", "1")?;
            self.define_simple_text(alloc, "__wasm64__", "1")?;
        } else if triple.starts_with("wasm32") {
            self.define_simple_text(alloc, "__wasm__", "1")?;
            self.define_simple_text(alloc, "__wasm32__", "1")?;
        }

        if triple.contains("apple") || triple.contains("darwin") {
            self.define_simple_text(alloc, "__APPLE__", "1")?;
            self.define_simple_text(alloc, "__MACH__", "1")?;
            self.define_simple_text(alloc, "__ENVIRONMENT_MAC_OS_X_VERSION_MIN_REQUIRED__", "140000")?;
        } else if triple.contains("linux") {
            self.define_simple_text(alloc, "__linux__", "1")?;
            self.define_simple_text(alloc, "__linux", "1")?;
            self.define_simple_text(alloc, "linux", "1")?;
            self.define_simple_text(alloc, "__unix__", "1")?;
            self.define_simple_text(alloc, "__unix", "1")?;
            self.define_simple_text(alloc, "__ELF__", "1")?;
        }
        Ok(())
    }

    fn apply_request_defines<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        request: &Request<'_>,
    ) -> Result<(), PpError> {
        let mut buf = LinearGuard::new(
            UnmanagedString::new(),
            move |s: UnmanagedString<'id>| s.free(alloc),
        );
        for def in request.defines.iter() {
            buf.clear();
            match def.value {
                None => buf.try_push_str(alloc, "1")?,
                Some(v) => {
                    if v.negative {
                        buf.try_push_str(alloc, "-")?;
                    }
                    buf.try_push_str(alloc, v.text)?;
                }
            }
            self.define_simple_text(alloc, def.name, buf.as_str())?;
        }
        Ok(())
    }

    fn define_u64<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        name: &str,
        val: u64,
    ) -> Result<(), PpError> {
        let mut tmp = [0u8; 24];
        let s = format_u64_ascii(val, &mut tmp);
        self.define_simple_text(alloc, name, s)
    }

    fn define_simple_text<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        name: &str,
        body_text: &str,
    ) -> Result<(), PpError> {
        let name_sym = self.interner.intern(alloc, name.as_bytes())?;
        let mut body = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, PpToken>| v.free(alloc),
        );
        let mut lex = Lexer::new(body_text.as_bytes(), self.dialect, self.lang);
        loop {
            let rt = lex.next_token();
            if rt.kind == TokenKind::Eof || rt.kind == TokenKind::Newline {
                break;
            }
            let sym = self.intern_raw_token(alloc, body_text.as_bytes(), rt)?;
            let flags = rt.flags.without(TokenFlags::START_OF_LINE);
            body.try_push(alloc, PpToken::new(rt.kind, Span::SYNTHETIC, sym, flags))?;
        }
        self.macros.define(alloc, name_sym, Span::SYNTHETIC, false, &[], None, body.as_slice())?;
        Ok(())
    }

    fn push_frame<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        header: HeaderId,
        path_digest: ContentId,
        root: Root,
        parent_dir: Option<RelPath<'_>>,
        search_slot: Option<u32>,
    ) -> Result<(), PpError> {
        let dir = LinearGuard::new(
            match parent_dir {
                Some(p) => UnmanagedString::try_from_str_in(alloc, p.as_str())?,
                None => UnmanagedString::new(),
            },
            move |s: UnmanagedString<'id>| s.free(alloc),
        );
        let cond_base = self.cond_stack.len() as u32;
        let frame = IncludeFrame {
            header,
            path_digest,
            root,
            dir: LinearGuard::dismiss(dir),
            search_slot,
            pos: 0,
            at_line_start: true,
            line_delta: 0,
            cond_base,
            guard: GuardDetect::Initial,
        };
        let frame_guard = LinearGuard::new(frame, move |f: IncludeFrame<'id>| f.free(alloc));
        self.frames.try_reserve(alloc, 1)?;
        if let Err(refused) = self.frames.try_push(alloc, LinearGuard::dismiss(frame_guard)) {
            refused.value.free(alloc);
            return Err(PpError::Alloc(refused.why));
        }
        Ok(())
    }

    /// Runs the preprocessor loop until either an external read effect is needed
    /// ([`FrontState::Reading`]) or all root headers are finished ([`FrontState::Done`]).
    fn run_until_wait<A: Allocator>(&mut self, alloc: &BrandedAlloc<'id, A>) -> Result<(), PpError> {
        loop {
            if self.frames.is_empty() {
                if (self.next_root_header as usize) < self.root_headers.len() {
                    let idx = self.next_root_header;
                    self.next_root_header += 1;
                    self.request_root_header(alloc, idx)?;
                    self.state = FrontState::Reading;
                    return Ok(());
                }
                self.state = FrontState::Done;
                return Ok(());
            }

            let step_action = self.process_current_frame(alloc)?;
            match step_action {
                FrameStep::Continue => {}
                FrameStep::YieldRead => {
                    self.state = FrontState::Reading;
                    return Ok(());
                }
                FrameStep::FinishedFrame => {
                    let frame = self.frames.pop().expect("checked non-empty");
                    let cond_base = frame.cond_base as usize;
                    let guard = frame.guard;
                    let digest = frame.path_digest;
                    frame.free(alloc);
                    if self.cond_stack.len() > cond_base {
                        let open_span = self.cond_stack[cond_base].open_span;
                        return Err(PpError::UnterminatedConditional { span: open_span });
                    }
                    if let GuardDetect::Closed { guard } = guard {
                        self.record_include_guard(alloc, digest, guard)?;
                    }
                }
            }
        }
    }

    fn request_root_header<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        index: u32,
    ) -> Result<(), PpError> {
        self.pending.clear();
        let name = self.root_headers.get(index as usize).ok_or(PlaceError::Empty)?;
        let _ = RelPath::new(name)?;
        self.pending.name.try_push_str(alloc, name)?;
        self.pending.push_dir(alloc, Dir { root: Root::Package, path: None })?;
        self.pending.kind = PendingKind::RootHeader { index };
        self.pending.active = true;
        Ok(())
    }

    fn is_active_branch(&self) -> bool {
        self.cond_stack.last().is_none_or(|c| c.active)
    }

    fn current_file_cond_depth(&self) -> u32 {
        let base = self.frames.last().map_or(0, |f| f.cond_base);
        (self.cond_stack.len() as u32).saturating_sub(base)
    }

    fn process_current_frame<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<FrameStep, PpError> {
        loop {
            let (header, start_pos, at_line_start) = {
                let f = self.frames.last().expect("caller checks non-empty");
                (f.header, f.pos, f.at_line_start)
            };

            let (rt, next_pos, next_line_start) = {
                let sf = self.sources.get(header).expect("frame header exists");
                let mut lex =
                    resume_lexer(sf.spliced_bytes(), start_pos, at_line_start, self.dialect, self.lang);
                let tok = lex.next_token();
                let next_ls = tok.kind == TokenKind::Newline;
                (tok, lex.offset(), next_ls)
            };

            if rt.kind == TokenKind::Eof {
                return Ok(FrameStep::FinishedFrame);
            }

            // Advance frame cursor immediately.
            if let Some(f) = self.frames.last_mut() {
                f.pos = next_pos;
                f.at_line_start = next_line_start;
            }

            if rt.kind == TokenKind::Newline {
                continue;
            }

            // Directive line: `#` at start of logical line.
            if rt.kind == TokenKind::Hash && rt.flags.contains(TokenFlags::START_OF_LINE) {
                let line_start_offset = start_pos;
                let action = self.handle_directive(alloc, header, rt, line_start_offset)?;
                match action {
                    FrameStep::Continue => continue,
                    other => return Ok(other),
                }
            }

            // If inside an inactive `#if` branch, discard non-directive tokens fast.
            if !self.is_active_branch() {
                continue;
            }

            // Any real token outside the `#ifndef GUARD` block invalidates include-guard detection.
            if let Some(f) = self.frames.last_mut() {
                match f.guard {
                    GuardDetect::Initial | GuardDetect::Closed { .. } => {
                        f.guard = GuardDetect::Invalid;
                    }
                    GuardDetect::SawIfndef { .. } => {
                        f.guard = GuardDetect::Invalid;
                    }
                    GuardDetect::Active { .. } | GuardDetect::Invalid => {}
                }
            }

            // Convert raw token to PpToken and check for macro expansion.
            let pp_tok = self.materialize_raw_token(alloc, header, rt)?;
            if pp_tok.kind == TokenKind::Ident
                && !pp_tok.flags.contains(TokenFlags::DISABLE_EXPAND)
                && self.macros.is_defined(pp_tok.sym)
            {
                let mut stream = LinearGuard::new(
                    UnmanagedVec::new(),
                    move |v: UnmanagedVec<'id, ExpToken>| v.free(alloc),
                );
                stream.try_push(alloc, ExpToken { tok: pp_tok, hide: HideSetId::EMPTY })?;
                self.expand_top_level(alloc, header, &mut stream)?;
                for et in stream.as_slice() {
                    self.output.try_push(alloc, et.tok)?;
                }
            } else {
                self.output.try_push(alloc, pp_tok)?;
            }
        }
    }

    /// Reads the rest of the current logical line (up to `Newline` or `Eof`) into `out`.
    fn read_directive_line<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        header: HeaderId,
        out: &mut UnmanagedVec<'id, PpToken>,
    ) -> Result<(), PpError> {
        loop {
            let (pos, at_ls) = {
                let f = self.frames.last().expect("frame exists");
                (f.pos, f.at_line_start)
            };
            let (rt, next_pos, next_ls) = {
                let sf = self.sources.get(header).expect("header exists");
                let mut lex = resume_lexer(sf.spliced_bytes(), pos, at_ls, self.dialect, self.lang);
                let tok = lex.next_token();
                (tok, lex.offset(), tok.kind == TokenKind::Newline)
            };
            if let Some(f) = self.frames.last_mut() {
                f.pos = next_pos;
                f.at_line_start = next_ls;
            }
            if rt.kind == TokenKind::Newline || rt.kind == TokenKind::Eof {
                break;
            }
            let tok = self.materialize_raw_token(alloc, header, rt)?;
            out.try_push(alloc, tok)?;
        }
        Ok(())
    }

    fn handle_directive<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        header: HeaderId,
        hash_rt: RawToken,
        line_start_offset: u32,
    ) -> Result<FrameStep, PpError> {
        let hash_span = self.sources.map_span(header, hash_rt.start, hash_rt.end());

        // Peek directive name token.
        let (pos, at_ls) = {
            let f = self.frames.last().expect("frame exists");
            (f.pos, f.at_line_start)
        };
        let (dir_rt, next_pos, next_ls) = {
            let sf = self.sources.get(header).expect("header exists");
            let mut lex = resume_lexer(sf.spliced_bytes(), pos, at_ls, self.dialect, self.lang);
            let tok = lex.next_token();
            (tok, lex.offset(), tok.kind == TokenKind::Newline)
        };
        if let Some(f) = self.frames.last_mut() {
            f.pos = next_pos;
            f.at_line_start = next_ls;
        }

        // Null directive (`#` followed by newline/EOF).
        if dir_rt.kind == TokenKind::Newline || dir_rt.kind == TokenKind::Eof {
            return Ok(FrameStep::Continue);
        }

        let dir_tok = self.materialize_raw_token(alloc, header, dir_rt)?;
        if dir_tok.kind != TokenKind::Ident {
            // In inactive branches, ignore unknown non-ident directives (e.g. `# 1 "foo.c"` linemarkers).
            let mut rest = LinearGuard::new(
                UnmanagedVec::new(),
                move |v: UnmanagedVec<'id, PpToken>| v.free(alloc),
            );
            self.read_directive_line(alloc, header, &mut rest)?;
            return Ok(FrameStep::Continue);
        }

        // Classify directive keyword bytes.
        let dir_kind = {
            let name = self.interner.get_bytes(dir_tok.sym);
            match name {
                b"if" => DirKind::If,
                b"ifdef" => DirKind::Ifdef,
                b"ifndef" => DirKind::Ifndef,
                b"elif" => DirKind::Elif,
                b"elifdef" => DirKind::Elifdef,
                b"elifndef" => DirKind::Elifndef,
                b"else" => DirKind::Else,
                b"endif" => DirKind::Endif,
                b"include" => DirKind::Include,
                b"include_next" => DirKind::IncludeNext,
                b"define" => DirKind::Define,
                b"undef" => DirKind::Undef,
                b"pragma" => DirKind::Pragma,
                b"error" => DirKind::Error,
                b"warning" => DirKind::Warning,
                b"line" => DirKind::Line,
                _ => DirKind::Unknown,
            }
        };

        // Conditional directives are processed even inside inactive branches.
        match dir_kind {
            DirKind::If | DirKind::Ifdef | DirKind::Ifndef => {
                let mut rest = LinearGuard::new(
                    UnmanagedVec::new(),
                    move |v: UnmanagedVec<'id, PpToken>| v.free(alloc),
                );
                self.read_directive_line(alloc, header, &mut rest)?;
                let parent_active = self.is_active_branch();
                let cond_depth = self.current_file_cond_depth();
                if cond_depth as usize >= MAX_COND_DEPTH {
                    return Err(PpError::CondDepthExceeded { span: hash_span });
                }

                // Check for classic include-guard opening (`#ifndef G` or `#if !defined(G)`).
                if parent_active
                    && cond_depth == 0
                    && self.frames.last().is_some_and(|f| matches!(f.guard, GuardDetect::Initial))
                {
                    let detected_guard = match dir_kind {
                        DirKind::Ifndef if rest.len() == 1 && rest[0].kind == TokenKind::Ident => {
                            Some(rest[0].sym)
                        }
                        DirKind::If => self.detect_if_not_defined_guard(rest.as_slice()),
                        _ => None,
                    };
                    if let Some(f) = self.frames.last_mut() {
                        if let Some(guard) = detected_guard {
                            f.guard = GuardDetect::SawIfndef { guard, cond_depth: 0 };
                        } else {
                            f.guard = GuardDetect::Invalid;
                        }
                    }
                }

                let cond_true = if !parent_active {
                    false
                } else {
                    match dir_kind {
                        DirKind::Ifdef => {
                            let Some(tok) = rest.first() else {
                                return Err(PpError::MalformedDirective { span: hash_span });
                            };
                            if tok.kind != TokenKind::Ident {
                                return Err(PpError::MalformedDirective { span: tok.span });
                            }
                            self.macros.is_defined(tok.sym)
                        }
                        DirKind::Ifndef => {
                            let Some(tok) = rest.first() else {
                                return Err(PpError::MalformedDirective { span: hash_span });
                            };
                            if tok.kind != TokenKind::Ident {
                                return Err(PpError::MalformedDirective { span: tok.span });
                            }
                            !self.macros.is_defined(tok.sym)
                        }
                        DirKind::If => {
                            match self.eval_if_tokens(alloc, header, hash_span, rest.as_slice(), line_start_offset)? {
                                IfEvalOutcome::Value(v) => v.is_truthy(),
                                IfEvalOutcome::NeedRead => return Ok(FrameStep::YieldRead),
                            }
                        }
                        _ => unreachable!(),
                    }
                };

                self.cond_stack.try_push(
                    alloc,
                    CondFrame {
                        parent_active,
                        active: parent_active && cond_true,
                        any_taken: parent_active && cond_true,
                        seen_else: false,
                        open_span: hash_span,
                    },
                )?;
                return Ok(FrameStep::Continue);
            }
            DirKind::Elif | DirKind::Elifdef | DirKind::Elifndef => {
                let mut rest = LinearGuard::new(
                    UnmanagedVec::new(),
                    move |v: UnmanagedVec<'id, PpToken>| v.free(alloc),
                );
                self.read_directive_line(alloc, header, &mut rest)?;
                let base = self.frames.last().map_or(0, |f| f.cond_base) as usize;
                if self.cond_stack.len() <= base {
                    return Err(PpError::UnexpectedDirective { span: hash_span });
                }
                let top = *self.cond_stack.last().expect("checked");
                if top.seen_else {
                    return Err(PpError::UnexpectedDirective { span: hash_span });
                }
                // `#elif` at depth 0 invalidates classic single-guard detection.
                let depth_after_pop = self.current_file_cond_depth().saturating_sub(1);
                if depth_after_pop == 0
                    && let Some(f) = self.frames.last_mut()
                    && !matches!(f.guard, GuardDetect::Invalid)
                {
                    f.guard = GuardDetect::Invalid;
                }

                let should_eval = top.parent_active && !top.any_taken;
                let cond_true = if !should_eval {
                    false
                } else {
                    match dir_kind {
                        DirKind::Elifdef => {
                            let Some(tok) = rest.first() else {
                                return Err(PpError::MalformedDirective { span: hash_span });
                            };
                            if tok.kind != TokenKind::Ident {
                                return Err(PpError::MalformedDirective { span: tok.span });
                            }
                            self.macros.is_defined(tok.sym)
                        }
                        DirKind::Elifndef => {
                            let Some(tok) = rest.first() else {
                                return Err(PpError::MalformedDirective { span: hash_span });
                            };
                            if tok.kind != TokenKind::Ident {
                                return Err(PpError::MalformedDirective { span: tok.span });
                            }
                            !self.macros.is_defined(tok.sym)
                        }
                        DirKind::Elif => {
                            match self.eval_if_tokens(alloc, header, hash_span, rest.as_slice(), line_start_offset)? {
                                IfEvalOutcome::Value(v) => v.is_truthy(),
                                IfEvalOutcome::NeedRead => return Ok(FrameStep::YieldRead),
                            }
                        }
                        _ => unreachable!(),
                    }
                };
                if let Some(c) = self.cond_stack.last_mut() {
                    c.active = should_eval && cond_true;
                    c.any_taken = c.any_taken || c.active;
                }
                return Ok(FrameStep::Continue);
            }
            DirKind::Else => {
                let mut rest = LinearGuard::new(
                    UnmanagedVec::new(),
                    move |v: UnmanagedVec<'id, PpToken>| v.free(alloc),
                );
                self.read_directive_line(alloc, header, &mut rest)?;
                let base = self.frames.last().map_or(0, |f| f.cond_base) as usize;
                if self.cond_stack.len() <= base {
                    return Err(PpError::UnexpectedDirective { span: hash_span });
                }
                let depth_after_pop = self.current_file_cond_depth().saturating_sub(1);
                if depth_after_pop == 0
                    && let Some(f) = self.frames.last_mut()
                    && !matches!(f.guard, GuardDetect::Invalid)
                {
                    f.guard = GuardDetect::Invalid;
                }
                let c = self.cond_stack.last_mut().expect("checked");
                if c.seen_else {
                    return Err(PpError::UnexpectedDirective { span: hash_span });
                }
                c.seen_else = true;
                c.active = c.parent_active && !c.any_taken;
                c.any_taken = true;
                return Ok(FrameStep::Continue);
            }
            DirKind::Endif => {
                let mut rest = LinearGuard::new(
                    UnmanagedVec::new(),
                    move |v: UnmanagedVec<'id, PpToken>| v.free(alloc),
                );
                self.read_directive_line(alloc, header, &mut rest)?;
                let base = self.frames.last().map_or(0, |f| f.cond_base) as usize;
                if self.cond_stack.len() <= base {
                    return Err(PpError::UnexpectedDirective { span: hash_span });
                }
                self.cond_stack.pop();
                let new_depth = self.current_file_cond_depth();
                if let Some(f) = self.frames.last_mut() {
                    match f.guard {
                        GuardDetect::Active { guard, cond_depth } if new_depth == cond_depth => {
                            f.guard = GuardDetect::Closed { guard };
                        }
                        GuardDetect::SawIfndef { cond_depth, .. } if new_depth == cond_depth => {
                            f.guard = GuardDetect::Invalid;
                        }
                        _ => {}
                    }
                }
                return Ok(FrameStep::Continue);
            }
            _ => {}
        }

        // Skip all non-conditional directives inside inactive branches.
        if !self.is_active_branch() {
            let mut rest = LinearGuard::new(
                UnmanagedVec::new(),
                move |v: UnmanagedVec<'id, PpToken>| v.free(alloc),
            );
            self.read_directive_line(alloc, header, &mut rest)?;
            return Ok(FrameStep::Continue);
        }

        // Handle active non-conditional directives.
        match dir_kind {
            DirKind::Define => {
                self.handle_define(alloc, header, hash_span)?;
                Ok(FrameStep::Continue)
            }
            DirKind::Undef => {
                let mut rest = LinearGuard::new(
                    UnmanagedVec::new(),
                    move |v: UnmanagedVec<'id, PpToken>| v.free(alloc),
                );
                self.read_directive_line(alloc, header, &mut rest)?;
                let Some(name_tok) = rest.first() else {
                    return Err(PpError::MalformedDirective { span: hash_span });
                };
                if name_tok.kind != TokenKind::Ident {
                    return Err(PpError::MalformedDirective { span: name_tok.span });
                }
                self.macros.undef(name_tok.sym);
                self.invalidate_pending_guard_before_define();
                Ok(FrameStep::Continue)
            }
            DirKind::Include | DirKind::IncludeNext => {
                self.invalidate_pending_guard_before_define();
                let is_next = matches!(dir_kind, DirKind::IncludeNext);
                self.handle_include(alloc, header, hash_span, is_next)
            }
            DirKind::Pragma => {
                let mut rest = LinearGuard::new(
                    UnmanagedVec::new(),
                    move |v: UnmanagedVec<'id, PpToken>| v.free(alloc),
                );
                self.read_directive_line(alloc, header, &mut rest)?;
                self.handle_pragma(alloc, hash_span, rest.as_slice())?;
                Ok(FrameStep::Continue)
            }
            DirKind::Error => {
                let mut rest = LinearGuard::new(
                    UnmanagedVec::new(),
                    move |v: UnmanagedVec<'id, PpToken>| v.free(alloc),
                );
                self.read_directive_line(alloc, header, &mut rest)?;
                let msg = self.stringify_raw_slice(alloc, rest.as_slice())?;
                Err(PpError::ErrorDirective { span: hash_span, message: msg })
            }
            DirKind::Warning => {
                let mut rest = LinearGuard::new(
                    UnmanagedVec::new(),
                    move |v: UnmanagedVec<'id, PpToken>| v.free(alloc),
                );
                self.read_directive_line(alloc, header, &mut rest)?;
                let msg = self.stringify_raw_slice(alloc, rest.as_slice())?;
                self.warnings.try_push(alloc, PpWarning { span: hash_span, message: msg })?;
                Ok(FrameStep::Continue)
            }
            DirKind::Line => {
                let mut rest = LinearGuard::new(
                    UnmanagedVec::new(),
                    move |v: UnmanagedVec<'id, PpToken>| v.free(alloc),
                );
                self.read_directive_line(alloc, header, &mut rest)?;
                if let Some(first) = rest.first()
                    && first.kind == TokenKind::Number
                    && let Some((line_no, _)) = parse_int_literal(self.interner.get_bytes(first.sym))
                {
                    let phys = self.sources.line_col(hash_span).0 as i64;
                    let delta = (line_no as i64) - (phys + 1);
                    if let Some(f) = self.frames.last_mut() {
                        f.line_delta = delta.clamp(i32::MIN as i64, i32::MAX as i64) as i32;
                    }
                }
                Ok(FrameStep::Continue)
            }
            DirKind::Unknown => {
                let mut rest = LinearGuard::new(
                    UnmanagedVec::new(),
                    move |v: UnmanagedVec<'id, PpToken>| v.free(alloc),
                );
                self.read_directive_line(alloc, header, &mut rest)?;
                Ok(FrameStep::Continue)
            }
            DirKind::If
            | DirKind::Ifdef
            | DirKind::Ifndef
            | DirKind::Elif
            | DirKind::Elifdef
            | DirKind::Elifndef
            | DirKind::Else
            | DirKind::Endif => unreachable!(),
        }
    }

    fn invalidate_pending_guard_before_define(&mut self) {
        if let Some(f) = self.frames.last_mut()
            && matches!(f.guard, GuardDetect::Initial | GuardDetect::SawIfndef { .. } | GuardDetect::Closed { .. })
        {
            f.guard = GuardDetect::Invalid;
        }
    }

    fn detect_if_not_defined_guard(&self, toks: &[PpToken]) -> Option<Sym> {
        // Matches `!defined NAME` or `!defined(NAME)`.
        if toks.len() == 3
            && toks[0].kind == TokenKind::Bang
            && toks[1].kind == TokenKind::Ident
            && toks[1].sym == self.sym_defined
            && toks[2].kind == TokenKind::Ident
        {
            return Some(toks[2].sym);
        }
        if toks.len() == 5
            && toks[0].kind == TokenKind::Bang
            && toks[1].kind == TokenKind::Ident
            && toks[1].sym == self.sym_defined
            && toks[2].kind == TokenKind::LParen
            && toks[3].kind == TokenKind::Ident
            && toks[4].kind == TokenKind::RParen
        {
            return Some(toks[3].sym);
        }
        None
    }

    fn handle_define<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        header: HeaderId,
        hash_span: Span,
    ) -> Result<(), PpError> {
        let mut line = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, PpToken>| v.free(alloc),
        );
        self.read_directive_line(alloc, header, &mut line)?;
        let Some(&name_tok) = line.first() else {
            return Err(PpError::MalformedDirective { span: hash_span });
        };
        if name_tok.kind != TokenKind::Ident {
            return Err(PpError::MalformedDirective { span: name_tok.span });
        }

        // Update include-guard detector if this `#define` defines the guard macro.
        if let Some(f) = self.frames.last_mut() {
            match f.guard {
                GuardDetect::SawIfndef { guard, cond_depth } if guard == name_tok.sym => {
                    f.guard = GuardDetect::Active { guard, cond_depth };
                }
                GuardDetect::Initial | GuardDetect::SawIfndef { .. } | GuardDetect::Closed { .. } => {
                    f.guard = GuardDetect::Invalid;
                }
                GuardDetect::Active { .. } | GuardDetect::Invalid => {}
            }
        }

        // Function-like macro iff `(` immediately follows the macro name with NO leading whitespace!
        let mut idx = 1usize;
        let mut is_fn = false;
        let mut params = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, Sym>| v.free(alloc),
        );
        let mut variadic: Option<Sym> = None;

        if idx < line.len()
            && line[idx].kind == TokenKind::LParen
            && !line[idx].flags.contains(TokenFlags::LEADING_SPACE)
        {
            is_fn = true;
            idx += 1;
            let mut closed = false;
            if idx < line.len() && line[idx].kind == TokenKind::RParen {
                idx += 1;
                closed = true;
            } else {
                while idx < line.len() {
                    let t = line[idx];
                    if t.kind == TokenKind::Ellipsis {
                        variadic = Some(self.sym_va_args);
                        idx += 1;
                        if idx < line.len() && line[idx].kind == TokenKind::RParen {
                            idx += 1;
                            closed = true;
                        }
                        break;
                    } else if t.kind == TokenKind::Ident {
                        idx += 1;
                        // GNU named variadic: `args...`
                        if idx < line.len() && line[idx].kind == TokenKind::Ellipsis {
                            variadic = Some(t.sym);
                            idx += 1;
                            if idx < line.len() && line[idx].kind == TokenKind::RParen {
                                idx += 1;
                                closed = true;
                            }
                            break;
                        }
                        params.try_push(alloc, t.sym)?;
                        if idx < line.len() && line[idx].kind == TokenKind::Comma {
                            idx += 1;
                        } else if idx < line.len() && line[idx].kind == TokenKind::RParen {
                            idx += 1;
                            closed = true;
                            break;
                        } else {
                            return Err(PpError::MalformedDirective { span: t.span });
                        }
                    } else {
                        return Err(PpError::MalformedDirective { span: t.span });
                    }
                }
            }
            if !closed {
                return Err(PpError::MalformedDirective { span: hash_span });
            }
        }

        // Remaining tokens form the replacement list; strip `LEADING_SPACE` on first body token.
        let mut body = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, PpToken>| v.free(alloc),
        );
        for (k, &tok) in line.as_slice()[idx..].iter().enumerate() {
            let mut t = tok;
            t.flags = t.flags.without(TokenFlags::START_OF_LINE);
            if k == 0 {
                t.flags = t.flags.without(TokenFlags::LEADING_SPACE);
            }
            body.try_push(alloc, t)?;
        }

        self.macros.define(
            alloc,
            name_tok.sym,
            name_tok.span,
            is_fn,
            params.as_slice(),
            variadic,
            body.as_slice(),
        )?;
        Ok(())
    }

    fn handle_include<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        header: HeaderId,
        hash_span: Span,
        is_next: bool,
    ) -> Result<FrameStep, PpError> {
        // First lex using header-name mode so `<foo/bar.h>` or `"foo.h"` lexes as one token.
        let (pos, at_ls) = {
            let f = self.frames.last().expect("frame exists");
            (f.pos, f.at_line_start)
        };
        let (first_rt, next_pos, next_ls) = {
            let sf = self.sources.get(header).expect("header exists");
            let mut lex = resume_lexer(sf.spliced_bytes(), pos, at_ls, self.dialect, self.lang);
            let tok = lex.next_header_name();
            (tok, lex.offset(), tok.kind == TokenKind::Newline)
        };
        if let Some(f) = self.frames.last_mut() {
            f.pos = next_pos;
            f.at_line_start = next_ls;
        }
        if first_rt.kind == TokenKind::Newline || first_rt.kind == TokenKind::Eof {
            return Err(PpError::MalformedDirective { span: hash_span });
        }

        let first_tok = self.materialize_raw_token(alloc, header, first_rt)?;
        let mut rest = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, PpToken>| v.free(alloc),
        );
        self.read_directive_line(alloc, header, &mut rest)?;

        let mut header_name_buf = LinearGuard::new(
            UnmanagedString::new(),
            move |s: UnmanagedString<'id>| s.free(alloc),
        );
        let angled: bool;
        if first_tok.kind == TokenKind::HeaderNameAngle || first_tok.kind == TokenKind::HeaderNameQuote
        {
            angled = first_tok.kind == TokenKind::HeaderNameAngle;
            let raw = self.interner.get_str(first_tok.sym).unwrap_or("");
            let inner = raw.get(1..raw.len().saturating_sub(1)).unwrap_or("");
            header_name_buf.try_push_str(alloc, inner)?;
        } else {
            // Computed include: macro-expand the line!
            let mut exp = LinearGuard::new(
                UnmanagedVec::new(),
                move |v: UnmanagedVec<'id, ExpToken>| v.free(alloc),
            );
            exp.try_push(alloc, ExpToken { tok: first_tok, hide: HideSetId::EMPTY })?;
            for &t in rest.as_slice() {
                exp.try_push(alloc, ExpToken { tok: t, hide: HideSetId::EMPTY })?;
            }
            self.expand_token_list(alloc, header, &mut exp)?;
            let parsed = self.extract_header_from_expanded(alloc, exp.as_slice(), &mut header_name_buf)?;
            angled = parsed.ok_or(PpError::MalformedDirective { span: hash_span })?;
        }

        // Normalize `./` segments while rejecting escapes above root.
        let mut norm_name = LinearGuard::new(
            UnmanagedString::new(),
            move |s: UnmanagedString<'id>| s.free(alloc),
        );
        normalize_include_name(alloc, header_name_buf.as_str(), &mut norm_name)?;

        let lookup_key = self.include_lookup_key(norm_name.as_str(), angled, is_next);

        // If we already resolved this exact lookup key and the target is `#pragma once` or its
        // include-guard macro is still defined, skip without re-reading!
        if let Some(resolved_digest) = self.lookup_resolved_include(lookup_key)
            && self.is_skipped_by_once_or_guard(resolved_digest)
        {
            return Ok(FrameStep::Continue);
        }

        // Populate pending search request.
        self.prepare_include_search(
            alloc,
            norm_name.as_str(),
            angled,
            is_next,
            PendingKind::Include { span: hash_span, angled, is_next, key: lookup_key },
        )?;
        Ok(FrameStep::YieldRead)
    }

    fn prepare_include_search<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        name: &str,
        angled: bool,
        is_next: bool,
        kind: PendingKind,
    ) -> Result<(), PpError> {
        let _ = RelPath::new(name)?;
        self.pending.clear();
        self.pending.name.try_push_str(alloc, name)?;
        self.pending.kind = kind;

        let (cur_root, cur_slot) = self
            .frames
            .last()
            .map_or((Root::Package, None), |f| (f.root, f.search_slot));

        if is_next {
            // `#include_next`: start strictly after the search slot where the current file lived.
            let start_inc = match cur_slot {
                None => 0usize,
                Some(u32::MAX) => self.include_dirs.len() + 1, // past Shelf
                Some(i) => (i as usize) + 1,
            };
            if start_inc <= self.include_dirs.len() {
                for i in start_inc..self.include_dirs.len() {
                    if let Some(d) = self.include_dirs.get(i) {
                        let rp = RelPath::new(d)?;
                        self.pending.push_dir(alloc, Dir { root: Root::Package, path: Some(rp) })?;
                    }
                }
                self.pending.push_dir(alloc, Dir { root: Root::Shelf, path: None })?;
            }
        } else {
            // Quoted `#include "foo.h"` searches the current file's directory FIRST.
            if !angled {
                let mut cur_dir_copy = LinearGuard::new(
                    UnmanagedString::new(),
                    move |s: UnmanagedString<'id>| s.free(alloc),
                );
                if let Some(f) = self.frames.last() {
                    cur_dir_copy.try_push_str(alloc, f.dir.as_str())?;
                }
                let path = if cur_dir_copy.is_empty() {
                    None
                } else {
                    Some(RelPath::new(cur_dir_copy.as_str())?)
                };
                self.pending.push_dir(alloc, Dir { root: cur_root, path })?;
            }
            // Then `request.include` directories in exact order.
            for i in 0..self.include_dirs.len() {
                if let Some(d) = self.include_dirs.get(i) {
                    let rp = RelPath::new(d)?;
                    self.pending.push_dir(alloc, Dir { root: Root::Package, path: Some(rp) })?;
                }
            }
            // Finally the toolchain shelf (`Root::Shelf`).
            self.pending.push_dir(alloc, Dir { root: Root::Shelf, path: None })?;
        }

        self.pending.active = true;
        Ok(())
    }

    fn compute_frame_search_slot(
        &self,
        angled: bool,
        is_next: bool,
        matched_slot: Option<usize>,
    ) -> Option<u32> {
        let slot = matched_slot?;
        if is_next {
            let cur_slot = self.frames.last().and_then(|f| f.search_slot);
            let start_inc = match cur_slot {
                None => 0usize,
                Some(u32::MAX) => return Some(u32::MAX),
                Some(i) => (i as usize) + 1,
            };
            let inc_idx = start_inc + slot;
            if inc_idx < self.include_dirs.len() {
                Some(inc_idx as u32)
            } else {
                Some(u32::MAX)
            }
        } else if !angled {
            if slot == 0 {
                None
            } else if slot - 1 < self.include_dirs.len() {
                Some((slot - 1) as u32)
            } else {
                Some(u32::MAX)
            }
        } else if slot < self.include_dirs.len() {
            Some(slot as u32)
        } else {
            Some(u32::MAX)
        }
    }

    fn include_lookup_key(&self, name: &str, angled: bool, is_next: bool) -> ContentId {
        let mut h = blaze_ids::Hasher::new("blaze-c-front include key");
        h.update(&[u8::from(angled), u8::from(is_next)]);
        if let Some(f) = self.frames.last() {
            if !angled {
                h.update(&[f.root.byte()]);
                h.part(f.dir.as_str().as_bytes());
            }
            if is_next {
                let slot = f.search_slot.unwrap_or(NONE);
                h.update(&slot.to_le_bytes());
            }
        }
        h.part(name.as_bytes());
        h.finish()
    }

    fn is_skipped_by_once_or_guard(&self, digest: ContentId) -> bool {
        if self.pragma_once.as_slice().contains(&digest) {
            return true;
        }
        for entry in self.include_guards.as_slice() {
            if entry.path_digest == digest && self.macros.is_defined(entry.guard) {
                return true;
            }
        }
        false
    }

    fn record_include_guard<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        digest: ContentId,
        guard: Sym,
    ) -> Result<(), AllocFailure> {
        for entry in self.include_guards.as_mut_slice() {
            if entry.path_digest == digest {
                entry.guard = guard;
                return Ok(());
            }
        }
        self.include_guards
            .try_push(alloc, IncludeGuardEntry { path_digest: digest, guard })
            .map_err(|r| r.why)
    }

    fn lookup_resolved_include(&self, key: ContentId) -> Option<ContentId> {
        for entry in self.resolved_includes.as_slice() {
            if entry.key == key {
                return Some(entry.path_digest);
            }
        }
        None
    }

    fn record_resolved_include<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        key: ContentId,
        path_digest: ContentId,
    ) -> Result<(), AllocFailure> {
        for entry in self.resolved_includes.as_mut_slice() {
            if entry.key == key {
                entry.path_digest = path_digest;
                return Ok(());
            }
        }
        self.resolved_includes
            .try_push(alloc, ResolvedInclude { key, path_digest })
            .map_err(|r| r.why)
    }

    fn lookup_has_include(&self, key: ContentId) -> Option<bool> {
        for entry in self.has_include_cache.as_slice() {
            if entry.key == key {
                return Some(entry.present);
            }
        }
        None
    }

    fn record_has_include<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        key: ContentId,
        present: bool,
    ) -> Result<(), AllocFailure> {
        for entry in self.has_include_cache.as_mut_slice() {
            if entry.key == key {
                entry.present = present;
                return Ok(());
            }
        }
        self.has_include_cache
            .try_push(alloc, HasIncludeEntry { key, present })
            .map_err(|r| r.why)
    }

    fn handle_pragma<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        hash_span: Span,
        tokens: &[PpToken],
    ) -> Result<(), PpError> {
        let Some(&first) = tokens.first() else {
            return Ok(());
        };
        if first.kind != TokenKind::Ident {
            return Ok(());
        }
        if first.sym == self.sym_once {
            if let Some(f) = self.frames.last() {
                let d = f.path_digest;
                if !self.pragma_once.as_slice().contains(&d) {
                    self.pragma_once.try_push(alloc, d)?;
                }
            }
            return Ok(());
        }
        if first.sym == self.sym_pack {
            return self.handle_pragma_pack(alloc, hash_span, &tokens[1..]);
        }
        Ok(())
    }

    /// Handles `#pragma pack(...)`:
    /// - `#pragma pack()` -> reset to default (`None`)
    /// - `#pragma pack(n)` -> set to `Some(n)`
    /// - `#pragma pack(push)` / `push, n` / `push, id` / `push, id, n`
    /// - `#pragma pack(pop)` / `pop, n` / `pop, id` / `pop, id, n`
    fn handle_pragma_pack<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        span: Span,
        tokens: &[PpToken],
    ) -> Result<(), PpError> {
        if tokens.len() < 2
            || tokens.first().map(|t| t.kind) != Some(TokenKind::LParen)
            || tokens.last().map(|t| t.kind) != Some(TokenKind::RParen)
        {
            return Err(PpError::MalformedDirective { span });
        }
        let inner = &tokens[1..tokens.len() - 1];
        if inner.is_empty() {
            self.set_pack(alloc, None)?;
            return Ok(());
        }

        // Macro-expand inner tokens (common in MSVC/GCC headers: `#pragma pack(MY_PACK)`).
        let header = self.frames.last().map_or(HeaderId(NONE), |f| f.header);
        let mut exp = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, ExpToken>| v.free(alloc),
        );
        for &t in inner {
            exp.try_push(alloc, ExpToken { tok: t, hide: HideSetId::EMPTY })?;
        }
        self.expand_token_list(alloc, header, &mut exp)?;
        let args = exp.as_slice();
        if args.is_empty() {
            self.set_pack(alloc, None)?;
            return Ok(());
        }

        let first = args[0].tok;
        if first.kind == TokenKind::Number {
            let n = self.parse_pack_num(first)?;
            self.set_pack(alloc, n)?;
            return Ok(());
        }

        if first.kind == TokenKind::Ident && first.sym == self.sym_push {
            if self.pack_stack.len() >= MAX_PACK_STACK {
                return Err(PpError::PackStackOverflow { span });
            }
            let mut id = Sym::NONE;
            let mut new_pack: Option<Option<u32>> = None;
            let mut i = 1usize;
            while i < args.len() {
                if args[i].tok.kind == TokenKind::Comma {
                    i += 1;
                    continue;
                }
                let t = args[i].tok;
                if t.kind == TokenKind::Ident && id.is_none() && new_pack.is_none() {
                    id = t.sym;
                } else if t.kind == TokenKind::Number {
                    new_pack = Some(self.parse_pack_num(t)?);
                } else {
                    return Err(PpError::MalformedDirective { span: t.span });
                }
                i += 1;
            }
            self.pack_stack.try_push(alloc, PackEntry { id, pack: self.current_pack })?;
            if let Some(p) = new_pack {
                self.set_pack(alloc, p)?;
            }
            return Ok(());
        }

        if first.kind == TokenKind::Ident && first.sym == self.sym_pop {
            let mut id = Sym::NONE;
            let mut override_pack: Option<Option<u32>> = None;
            let mut i = 1usize;
            while i < args.len() {
                if args[i].tok.kind == TokenKind::Comma {
                    i += 1;
                    continue;
                }
                let t = args[i].tok;
                if t.kind == TokenKind::Ident && id.is_none() && override_pack.is_none() {
                    id = t.sym;
                } else if t.kind == TokenKind::Number {
                    override_pack = Some(self.parse_pack_num(t)?);
                } else {
                    return Err(PpError::MalformedDirective { span: t.span });
                }
                i += 1;
            }
            let mut restored = self.current_pack;
            if !id.is_none() {
                // Pop until matching `id` (if found).
                if let Some(pos) = self.pack_stack.as_slice().iter().rposition(|e| e.id == id) {
                    restored = self.pack_stack[pos].pack;
                    while self.pack_stack.len() > pos {
                        self.pack_stack.pop();
                    }
                }
            } else if let Some(entry) = self.pack_stack.pop() {
                restored = entry.pack;
            }
            let final_pack = override_pack.unwrap_or(restored);
            self.set_pack(alloc, final_pack)?;
            return Ok(());
        }

        Err(PpError::MalformedDirective { span: first.span })
    }

    fn parse_pack_num(&self, tok: PpToken) -> Result<Option<u32>, PpError> {
        let Some((v, _)) = parse_int_literal(self.interner.get_bytes(tok.sym)) else {
            return Err(PpError::MalformedDirective { span: tok.span });
        };
        if v == 0 {
            return Ok(None);
        }
        if matches!(v, 1 | 2 | 4 | 8 | 16) {
            Ok(Some(v as u32))
        } else {
            Err(PpError::InvalidPackAlignment { span: tok.span, value: v })
        }
    }

    fn set_pack<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        pack: Option<u32>,
    ) -> Result<(), AllocFailure> {
        self.current_pack = pack;
        let token_index = self.output.len() as u32;
        if let Some(last) = self.pack_events.last_mut()
            && last.token_index == token_index
        {
            last.pack = pack;
            return Ok(());
        }
        self.pack_events
            .try_push(alloc, PackEvent { token_index, pack })
            .map_err(|r| r.why)
    }

    // -----------------------------------------------------------------------------------------
    // Macro Expansion (Prosser hide-set blue-paint, `#`, `##`, `__VA_ARGS__`, `__VA_OPT__`)
    // -----------------------------------------------------------------------------------------

    /// Expands a top-level macro token in `stream`, pulling additional tokens from the active
    /// source file if a function-like macro invocation spans across lines.
    fn expand_top_level<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        header: HeaderId,
        stream: &mut UnmanagedVec<'id, ExpToken>,
    ) -> Result<(), PpError> {
        self.expand_loop(alloc, header, stream, true)
    }

    /// Expands a self-contained token list (e.g., `#if` expression or computed `#include`).
    fn expand_token_list<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        header: HeaderId,
        stream: &mut UnmanagedVec<'id, ExpToken>,
    ) -> Result<(), PpError> {
        self.expand_loop(alloc, header, stream, false)
    }

    fn expand_loop<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        header: HeaderId,
        stream: &mut UnmanagedVec<'id, ExpToken>,
        can_pull_from_file: bool,
    ) -> Result<(), PpError> {
        let mut out = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, ExpToken>| v.free(alloc),
        );
        // Reverse `stream` into a work stack so popping from the back is O(1).
        let mut pending = LinearGuard::new(
            UnmanagedVec::try_with_capacity_in(alloc, stream.len())?,
            move |v: UnmanagedVec<'id, ExpToken>| v.free(alloc),
        );
        while let Some(t) = stream.pop() {
            pending.try_push(alloc, t)?;
        }

        let mut steps: usize = 0;
        while let Some(mut cur) = pending.pop() {
            steps += 1;
            if steps > MAX_EXPANDED_TOKENS {
                return Err(PpError::ExpansionLimitExceeded { span: cur.tok.span });
            }

            if cur.tok.kind != TokenKind::Ident || cur.tok.flags.contains(TokenFlags::DISABLE_EXPAND) {
                out.try_push(alloc, cur)?;
                continue;
            }

            let Some(def) = self.macros.get(cur.tok.sym).copied() else {
                out.try_push(alloc, cur)?;
                continue;
            };

            // Blue-paint check: if this macro name is in the token's hide set, mark DISABLE_EXPAND.
            if self.hides.contains(cur.hide, def.name) {
                cur.tok.flags = cur.tok.flags.with(TokenFlags::DISABLE_EXPAND);
                out.try_push(alloc, cur)?;
                continue;
            }

            match def.kind {
                MacroKind::Builtin(b) => {
                    let expanded = self.expand_builtin_macro(alloc, b, cur.tok.span, cur.tok.flags)?;
                    out.try_push(alloc, ExpToken { tok: expanded, hide: cur.hide })?;
                }
                MacroKind::Object => {
                    let next_hide = self.hides.insert(alloc, cur.hide, def.name)?;
                    let mut rep = LinearGuard::new(
                        UnmanagedVec::new(),
                        move |v: UnmanagedVec<'id, ExpToken>| v.free(alloc),
                    );
                    self.substitute_object_body(alloc, &def, cur.tok.span, cur.tok.flags, next_hide, &mut rep)?;
                    // Push replacement onto pending stack in reverse order for rescanning.
                    while let Some(t) = rep.pop() {
                        pending.try_push(alloc, t)?;
                    }
                }
                MacroKind::Function { params_start, params_len, variadic } => {
                    // Check if next non-newline token is `(`.
                    let has_lparen = self.ensure_next_is_lparen(alloc, header, &mut pending, can_pull_from_file)?;
                    if !has_lparen {
                        out.try_push(alloc, cur)?;
                        continue;
                    }
                    // Consume `(`
                    let _lparen = pending.pop();

                    // Collect arguments up to balanced `)`.
                    let mut arg_tokens = LinearGuard::new(
                        UnmanagedVec::new(),
                        move |v: UnmanagedVec<'id, ExpToken>| v.free(alloc),
                    );
                    let mut arg_ranges = LinearGuard::new(
                        UnmanagedVec::new(),
                        move |v: UnmanagedVec<'id, (u32, u32)>| v.free(alloc),
                    );
                    let rparen_hide = self.collect_macro_args(
                        alloc,
                        header,
                        cur.tok.span,
                        &mut pending,
                        can_pull_from_file,
                        &mut arg_tokens,
                        &mut arg_ranges,
                    )?;

                    // Validate argument count.
                    let formal_count = params_len as usize;
                    let is_variadic = variadic.is_some();
                    let raw_arg_count = arg_ranges.len();

                    // Zero-parameter macro `F()`: empty `()` yields 1 empty range -> normalize to 0 args.
                    let actual_args = if formal_count == 0
                        && !is_variadic
                        && raw_arg_count == 1
                        && arg_ranges[0].1 == 0
                    {
                        arg_ranges.clear();
                        0
                    } else {
                        raw_arg_count
                    };

                    if is_variadic {
                        // Allow omitting trailing variadic arg (GNU/C23): `F(a)` for `F(a, ...)`.
                        if actual_args < formal_count {
                            return Err(PpError::MacroArgCountMismatch {
                                span: cur.tok.span,
                                expected: params_len,
                                got: actual_args as u32,
                            });
                        }
                    } else if actual_args != formal_count {
                        return Err(PpError::MacroArgCountMismatch {
                            span: cur.tok.span,
                            expected: params_len,
                            got: actual_args as u32,
                        });
                    }

                    // Prosser's hide set for function-like expansion:
                    // `hide = (cur.hide ∩ rparen_hide) ∪ {def.name}`!
                    let inter = self.hides.intersect(alloc, cur.hide, rparen_hide)?;
                    let next_hide = self.hides.insert(alloc, inter, def.name)?;

                    let mut rep = LinearGuard::new(
                        UnmanagedVec::new(),
                        move |v: UnmanagedVec<'id, ExpToken>| v.free(alloc),
                    );
                    self.substitute_fn_body(
                        alloc,
                        header,
                        &def,
                        params_start,
                        params_len,
                        variadic,
                        cur.tok.span,
                        cur.tok.flags,
                        next_hide,
                        arg_tokens.as_slice(),
                        arg_ranges.as_slice(),
                        &mut rep,
                    )?;

                    // Push substituted tokens in reverse order onto `pending` for rescanning!
                    while let Some(t) = rep.pop() {
                        pending.try_push(alloc, t)?;
                    }
                }
            }
        }

        let finished = LinearGuard::dismiss(out);
        let old = blaze_own::replace_linear(stream, finished);
        old.free(alloc);
        Ok(())
    }

    fn expand_builtin_macro<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        b: BuiltinMacro,
        span: Span,
        orig_flags: TokenFlags,
    ) -> Result<PpToken, PpError> {
        let flags = orig_flags.with(TokenFlags::EXPANDED).without(TokenFlags::START_OF_LINE);
        match b {
            BuiltinMacro::Line => {
                let phys = self.sources.line_col(span).0 as i64;
                let delta = self.frames.last().map_or(0, |f| f.line_delta) as i64;
                let line = (phys + delta).max(1) as u64;
                let mut tmp = [0u8; 24];
                let s = format_u64_ascii(line, &mut tmp);
                let sym = self.interner.intern(alloc, s.as_bytes())?;
                Ok(PpToken::new(TokenKind::Number, span, sym, flags))
            }
            BuiltinMacro::File => {
                let mut quoted = LinearGuard::new(
                    UnmanagedString::new(),
                    move |s: UnmanagedString<'id>| s.free(alloc),
                );
                quoted.try_push(alloc, '"')?;
                if let Some(sf) = self.frames.last().and_then(|f| self.sources.get(f.header)) {
                    for ch in sf.path().chars() {
                        if ch == '\\' || ch == '"' {
                            quoted.try_push(alloc, '\\')?;
                        }
                        quoted.try_push(alloc, ch)?;
                    }
                }
                quoted.try_push(alloc, '"')?;
                let sym = self.interner.intern(alloc, quoted.as_str().as_bytes())?;
                Ok(PpToken::new(TokenKind::StrLit, span, sym, flags))
            }
            BuiltinMacro::Counter => {
                let v = self.counter as u64;
                self.counter = self.counter.wrapping_add(1);
                let mut tmp = [0u8; 24];
                let s = format_u64_ascii(v, &mut tmp);
                let sym = self.interner.intern(alloc, s.as_bytes())?;
                Ok(PpToken::new(TokenKind::Number, span, sym, flags))
            }
            BuiltinMacro::IncludeLevel => {
                let lvl = self.frames.len().saturating_sub(1) as u64;
                let mut tmp = [0u8; 24];
                let s = format_u64_ascii(lvl, &mut tmp);
                let sym = self.interner.intern(alloc, s.as_bytes())?;
                Ok(PpToken::new(TokenKind::Number, span, sym, flags))
            }
            BuiltinMacro::Date => {
                let sym = self.interner.intern(alloc, FIXED_DATE.as_bytes())?;
                Ok(PpToken::new(TokenKind::StrLit, span, sym, flags))
            }
            BuiltinMacro::Time => {
                let sym = self.interner.intern(alloc, FIXED_TIME.as_bytes())?;
                Ok(PpToken::new(TokenKind::StrLit, span, sym, flags))
            }
            BuiltinMacro::Timestamp => {
                let sym = self.interner.intern(alloc, FIXED_TIMESTAMP.as_bytes())?;
                Ok(PpToken::new(TokenKind::StrLit, span, sym, flags))
            }
        }
    }

    fn ensure_next_is_lparen<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        header: HeaderId,
        pending: &mut UnmanagedVec<'id, ExpToken>,
        can_pull_from_file: bool,
    ) -> Result<bool, PpError> {
        if let Some(top) = pending.last() {
            return Ok(top.tok.kind == TokenKind::LParen);
        }
        if !can_pull_from_file {
            return Ok(false);
        }
        // Peek ahead in the current file (skipping newlines per C11 §6.10.3) without committing
        // unless `(` is found!
        let Some((orig_pos, orig_ls)) = self.frames.last().map(|f| (f.pos, f.at_line_start)) else {
            return Ok(false);
        };
        let sf = self.sources.get(header).expect("header exists");
        let mut lex = resume_lexer(sf.spliced_bytes(), orig_pos, orig_ls, self.dialect, self.lang);
        loop {
            let rt = lex.next_token();
            if rt.kind == TokenKind::Newline {
                continue;
            }
            if rt.kind == TokenKind::LParen {
                let next_pos = lex.offset();
                if let Some(f) = self.frames.last_mut() {
                    f.pos = next_pos;
                    f.at_line_start = false;
                }
                let tok = self.materialize_raw_token(alloc, header, rt)?;
                pending.try_push(alloc, ExpToken { tok, hide: HideSetId::EMPTY })?;
                return Ok(true);
            }
            return Ok(false);
        }
    }

    fn pull_next_exp_token<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        header: HeaderId,
        pending: &mut UnmanagedVec<'id, ExpToken>,
        can_pull_from_file: bool,
    ) -> Result<Option<ExpToken>, PpError> {
        if let Some(t) = pending.pop() {
            return Ok(Some(t));
        }
        if !can_pull_from_file {
            return Ok(None);
        }
        loop {
            let Some((pos, at_ls)) = self.frames.last().map(|f| (f.pos, f.at_line_start)) else {
                return Ok(None);
            };
            let (rt, next_pos, next_ls) = {
                let sf = self.sources.get(header).expect("header exists");
                let mut lex = resume_lexer(sf.spliced_bytes(), pos, at_ls, self.dialect, self.lang);
                let tok = lex.next_token();
                (tok, lex.offset(), tok.kind == TokenKind::Newline)
            };
            if let Some(f) = self.frames.last_mut() {
                f.pos = next_pos;
                f.at_line_start = next_ls;
            }
            if rt.kind == TokenKind::Eof {
                return Ok(None);
            }
            if rt.kind == TokenKind::Newline {
                continue;
            }
            let tok = self.materialize_raw_token(alloc, header, rt)?;
            return Ok(Some(ExpToken { tok, hide: HideSetId::EMPTY }));
        }
    }

    fn collect_macro_args<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        header: HeaderId,
        call_span: Span,
        pending: &mut UnmanagedVec<'id, ExpToken>,
        can_pull_from_file: bool,
        arg_tokens: &mut UnmanagedVec<'id, ExpToken>,
        arg_ranges: &mut UnmanagedVec<'id, (u32, u32)>,
    ) -> Result<HideSetId, PpError> {
        let mut paren_depth: u32 = 0;
        let mut cur_start = arg_tokens.len() as u32;
        loop {
            let Some(mut et) = self.pull_next_exp_token(alloc, header, pending, can_pull_from_file)?
            else {
                return Err(PpError::UnterminatedMacroInvocation { span: call_span });
            };
            match et.tok.kind {
                TokenKind::LParen => {
                    paren_depth += 1;
                    et.tok.flags = et.tok.flags.without(TokenFlags::START_OF_LINE);
                    arg_tokens.try_push(alloc, et)?;
                }
                TokenKind::RParen => {
                    if paren_depth == 0 {
                        let cur_len = (arg_tokens.len() as u32) - cur_start;
                        arg_ranges.try_push(alloc, (cur_start, cur_len))?;
                        return Ok(et.hide);
                    }
                    paren_depth -= 1;
                    et.tok.flags = et.tok.flags.without(TokenFlags::START_OF_LINE);
                    arg_tokens.try_push(alloc, et)?;
                }
                TokenKind::Comma if paren_depth == 0 => {
                    let cur_len = (arg_tokens.len() as u32) - cur_start;
                    arg_ranges.try_push(alloc, (cur_start, cur_len))?;
                    cur_start = arg_tokens.len() as u32;
                }
                _ => {
                    et.tok.flags = et.tok.flags.without(TokenFlags::START_OF_LINE);
                    arg_tokens.try_push(alloc, et)?;
                }
            }
        }
    }

    fn substitute_object_body<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        def: &MacroDef,
        call_span: Span,
        call_flags: TokenFlags,
        hide: HideSetId,
        out: &mut UnmanagedVec<'id, ExpToken>,
    ) -> Result<(), PpError> {
        let body_len = def.body_len as usize;
        let body_start = def.body_start as usize;
        let mut i = 0usize;
        while i < body_len {
            let raw_t = self.macros.body.as_slice()[body_start + i];
            // Check for `##` token pasting in object-like macro body.
            if raw_t.kind == TokenKind::HashHash {
                if let Some(lhs) = out.pop()
                    && i + 1 < body_len
                {
                    let rhs_raw = self.macros.body.as_slice()[body_start + i + 1];
                    let rhs = ExpToken {
                        tok: PpToken::new(
                            rhs_raw.kind,
                            call_span,
                            rhs_raw.sym,
                            rhs_raw.flags.with(TokenFlags::EXPANDED),
                        ),
                        hide,
                    };
                    let pasted = self.paste_tokens(alloc, lhs, rhs, call_span)?;
                    out.try_push(alloc, pasted)?;
                    i += 2;
                    continue;
                }
                i += 1;
                continue;
            }
            let mut flags = raw_t.flags.with(TokenFlags::EXPANDED);
            if out.is_empty() && call_flags.contains(TokenFlags::LEADING_SPACE) {
                flags = flags.with(TokenFlags::LEADING_SPACE);
            }
            out.try_push(
                alloc,
                ExpToken { tok: PpToken::new(raw_t.kind, call_span, raw_t.sym, flags), hide },
            )?;
            i += 1;
        }
        Ok(())
    }

    #[expect(clippy::too_many_arguments, reason = "explicit branded args with zero stored allocator")]
    fn substitute_fn_body<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        header: HeaderId,
        def: &MacroDef,
        params_start: u32,
        params_len: u32,
        variadic: Option<Sym>,
        call_span: Span,
        call_flags: TokenFlags,
        hide: HideSetId,
        arg_tokens: &[ExpToken],
        arg_ranges: &[(u32, u32)],
        out: &mut UnmanagedVec<'id, ExpToken>,
    ) -> Result<(), PpError> {
        // Build the combined variadic raw slice (joining trailing arguments with `,`).
        let mut va_raw = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, ExpToken>| v.free(alloc),
        );
        let formal_count = params_len as usize;
        if variadic.is_some() && arg_ranges.len() > formal_count {
            for (k, &(s, l)) in arg_ranges[formal_count..].iter().enumerate() {
                if k > 0 {
                    va_raw.try_push(
                        alloc,
                        ExpToken {
                            tok: PpToken::new(TokenKind::Comma, call_span, Sym::NONE, TokenFlags::NONE),
                            hide: HideSetId::EMPTY,
                        },
                    )?;
                }
                let slice = &arg_tokens[s as usize..(s + l) as usize];
                va_raw.try_extend_from_slice(alloc, slice)?;
            }
        }

        // Pre-check whether expanded variadic arguments are non-empty (for C23 `__VA_OPT__`).
        let mut va_expanded = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, ExpToken>| v.free(alloc),
        );
        if variadic.is_some() && !va_raw.is_empty() {
            va_expanded.try_extend_from_slice(alloc, va_raw.as_slice())?;
            self.expand_token_list(alloc, header, &mut va_expanded)?;
        }
        let va_has_tokens = !va_expanded.is_empty();

        // Flatten body (expanding `__VA_OPT__(...)` before substitution/pasting).
        let mut body_flat = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, PpToken>| v.free(alloc),
        );
        let body_start = def.body_start as usize;
        let body_len = def.body_len as usize;
        let mut bi = 0usize;
        while bi < body_len {
            let bt = self.macros.body.as_slice()[body_start + bi];
            if variadic.is_some()
                && bt.kind == TokenKind::Ident
                && bt.sym == self.sym_va_opt
                && bi + 1 < body_len
                && self.macros.body.as_slice()[body_start + bi + 1].kind == TokenKind::LParen
            {
                let mut depth = 1u32;
                let content_start = bi + 2;
                let mut j = content_start;
                while j < body_len && depth > 0 {
                    match self.macros.body.as_slice()[body_start + j].kind {
                        TokenKind::LParen => depth += 1,
                        TokenKind::RParen => depth -= 1,
                        _ => {}
                    }
                    j += 1;
                }
                if depth != 0 {
                    return Err(PpError::MalformedDirective { span: call_span });
                }
                if va_has_tokens {
                    let content_end = j - 1;
                    for k in content_start..content_end {
                        body_flat.try_push(alloc, self.macros.body.as_slice()[body_start + k])?;
                    }
                }
                bi = j;
                continue;
            }
            body_flat.try_push(alloc, bt)?;
            bi += 1;
        }

        // Helper closure to look up a parameter index by symbol.
        let param_of = |sym: Sym, params_slice: &[Sym]| -> Option<ParamRef> {
            if let Some(va_sym) = variadic
                && sym == va_sym
            {
                return Some(ParamRef::Variadic);
            }
            for (idx, &p) in params_slice.iter().enumerate() {
                if p == sym {
                    return Some(ParamRef::Positional(idx));
                }
            }
            None
        };

        // Track whether each emitted slot was a placemaker (empty argument next to `##`).
        let mut items = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, SubItem>| v.free(alloc),
        );

        let flat_len = body_flat.len();
        let mut i = 0usize;
        while i < flat_len {
            let t = body_flat[i];

            // GNU comma elision: `, ## __VA_ARGS__` (or named variadic) drops the comma when
            // variadic args are empty!
            if variadic.is_some()
                && t.kind == TokenKind::Comma
                && i + 2 < flat_len
                && body_flat[i + 1].kind == TokenKind::HashHash
                && body_flat[i + 2].kind == TokenKind::Ident
                && Some(body_flat[i + 2].sym) == variadic
            {
                if va_raw.is_empty() {
                    i += 3;
                    continue;
                } else {
                    items.try_push(
                        alloc,
                        SubItem::Tok(ExpToken {
                            tok: PpToken::new(t.kind, call_span, t.sym, t.flags.with(TokenFlags::EXPANDED)),
                            hide,
                        }),
                    )?;
                    for &vt in va_raw.as_slice() {
                        let mut v = vt;
                        v.hide = self.hides.union(alloc, v.hide, hide)?;
                        items.try_push(alloc, SubItem::Tok(v))?;
                    }
                    i += 3;
                    continue;
                }
            }

            // `#` stringification operator: stringifies the RAW (unexpanded) argument!
            if t.kind == TokenKind::Hash && i + 1 < flat_len && body_flat[i + 1].kind == TokenKind::Ident
            {
                let target_sym = body_flat[i + 1].sym;
                let pref = {
                    let pslice = &self.macros.params.as_slice()
                        [params_start as usize..(params_start + params_len) as usize];
                    param_of(target_sym, pslice)
                };
                if let Some(pref) = pref {
                    let raw_slice: &[ExpToken] = match pref {
                        ParamRef::Variadic => va_raw.as_slice(),
                        ParamRef::Positional(idx) => {
                            let (s, l) = arg_ranges[idx];
                            &arg_tokens[s as usize..(s + l) as usize]
                        }
                    };
                    let str_sym = self.stringify_exp_slice(alloc, raw_slice)?;
                    let mut flags = t.flags.with(TokenFlags::EXPANDED);
                    flags = flags.without(TokenFlags::START_OF_LINE);
                    items.try_push(
                        alloc,
                        SubItem::Tok(ExpToken {
                            tok: PpToken::new(TokenKind::StrLit, call_span, str_sym, flags),
                            hide,
                        }),
                    )?;
                    i += 2;
                    continue;
                }
            }

            // `##` paste operator marker (resolved in pass 2 below).
            if t.kind == TokenKind::HashHash {
                items.try_push(alloc, SubItem::PasteOp)?;
                i += 1;
                continue;
            }

            // Parameter reference.
            let pref = if t.kind == TokenKind::Ident {
                let pslice = &self.macros.params.as_slice()
                    [params_start as usize..(params_start + params_len) as usize];
                param_of(t.sym, pslice)
            } else {
                None
            };

            if let Some(pref) = pref {
                let adj_paste = (i > 0 && body_flat[i - 1].kind == TokenKind::HashHash)
                    || (i + 1 < flat_len && body_flat[i + 1].kind == TokenKind::HashHash);
                if adj_paste {
                    // Raw (unexpanded) argument substitution when adjacent to `##`!
                    let raw_slice: &[ExpToken] = match pref {
                        ParamRef::Variadic => va_raw.as_slice(),
                        ParamRef::Positional(idx) => {
                            let (s, l) = arg_ranges[idx];
                            &arg_tokens[s as usize..(s + l) as usize]
                        }
                    };
                    if raw_slice.is_empty() {
                        items.try_push(alloc, SubItem::Placemaker)?;
                    } else {
                        for (k, &rt) in raw_slice.iter().enumerate() {
                            let mut et = rt;
                            if k == 0 {
                                if t.flags.contains(TokenFlags::LEADING_SPACE) {
                                    et.tok.flags = et.tok.flags.with(TokenFlags::LEADING_SPACE);
                                } else {
                                    et.tok.flags = et.tok.flags.without(TokenFlags::LEADING_SPACE);
                                }
                            }
                            et.hide = self.hides.union(alloc, et.hide, hide)?;
                            items.try_push(alloc, SubItem::Tok(et))?;
                        }
                    }
                } else {
                    // Normal argument substitution: expand argument BEFORE substituting!
                    let mut expanded_arg = LinearGuard::new(
                        UnmanagedVec::new(),
                        move |v: UnmanagedVec<'id, ExpToken>| v.free(alloc),
                    );
                    match pref {
                        ParamRef::Variadic => {
                            expanded_arg.try_extend_from_slice(alloc, va_expanded.as_slice())?;
                        }
                        ParamRef::Positional(idx) => {
                            let (s, l) = arg_ranges[idx];
                            expanded_arg.try_extend_from_slice(
                                alloc,
                                &arg_tokens[s as usize..(s + l) as usize],
                            )?;
                            self.expand_token_list(alloc, header, &mut expanded_arg)?;
                        }
                    }
                    for (k, &et_orig) in expanded_arg.as_slice().iter().enumerate() {
                        let mut et = et_orig;
                        if k == 0 {
                            if t.flags.contains(TokenFlags::LEADING_SPACE) {
                                et.tok.flags = et.tok.flags.with(TokenFlags::LEADING_SPACE);
                            } else {
                                et.tok.flags = et.tok.flags.without(TokenFlags::LEADING_SPACE);
                            }
                        }
                        et.hide = self.hides.union(alloc, et.hide, hide)?;
                        items.try_push(alloc, SubItem::Tok(et))?;
                    }
                }
                i += 1;
                continue;
            }

            // Ordinary replacement token.
            items.try_push(
                alloc,
                SubItem::Tok(ExpToken {
                    tok: PpToken::new(t.kind, call_span, t.sym, t.flags.with(TokenFlags::EXPANDED)),
                    hide,
                }),
            )?;
            i += 1;
        }

        // Pass 2: execute all `##` pastes (handling placemakers cleanly).
        let mut p = 0usize;
        let items_len = items.len();
        while p < items_len {
            match items[p] {
                SubItem::PasteOp => {
                    if p + 1 < items_len {
                        let rhs_item = items[p + 1];
                        match (out.pop(), rhs_item) {
                            (Some(lhs), SubItem::Tok(rhs)) => {
                                let pasted = self.paste_tokens(alloc, lhs, rhs, call_span)?;
                                out.try_push(alloc, pasted)?;
                            }
                            (Some(lhs), SubItem::Placemaker) => {
                                out.try_push(alloc, lhs)?;
                            }
                            (None, SubItem::Tok(rhs)) => {
                                out.try_push(alloc, rhs)?;
                            }
                            _ => {}
                        }
                        p += 2;
                    } else {
                        p += 1;
                    }
                }
                SubItem::Placemaker => {
                    // Only meaningful as operand of `##`; dropped otherwise.
                    p += 1;
                }
                SubItem::Tok(et) => {
                    out.try_push(alloc, et)?;
                    p += 1;
                }
            }
        }

        // Preserve leading-space flag of the macro call site on the first emitted token.
        if let Some(first) = out.first_mut() {
            if call_flags.contains(TokenFlags::LEADING_SPACE) {
                first.tok.flags = first.tok.flags.with(TokenFlags::LEADING_SPACE);
            } else {
                first.tok.flags = first.tok.flags.without(TokenFlags::LEADING_SPACE);
            }
        }
        Ok(())
    }

    fn paste_tokens<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        lhs: ExpToken,
        rhs: ExpToken,
        span: Span,
    ) -> Result<ExpToken, PpError> {
        let mut joined = LinearGuard::new(
            UnmanagedString::new(),
            move |s: UnmanagedString<'id>| s.free(alloc),
        );
        joined.try_push_str(alloc, self.token_text(lhs.tok))?;
        joined.try_push_str(alloc, self.token_text(rhs.tok))?;
        let bytes = joined.as_str().as_bytes();
        let mut lex = Lexer::new(bytes, self.dialect, self.lang);
        let rt = lex.next_token();
        let sym = self.intern_raw_token(alloc, bytes, rt)?;
        let hide = self.hides.intersect(alloc, lhs.hide, rhs.hide)?;
        let flags = lhs
            .tok
            .flags
            .with(TokenFlags::EXPANDED)
            .without(TokenFlags::DISABLE_EXPAND);
        Ok(ExpToken { tok: PpToken::new(rt.kind, span, sym, flags), hide })
    }

    /// Implements C11 §6.10.3.2 stringification (`#param`) into a `StrLit` symbol.
    fn stringify_exp_slice<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        slice: &[ExpToken],
    ) -> Result<Sym, AllocFailure> {
        let mut s = LinearGuard::new(
            UnmanagedString::new(),
            move |buf: UnmanagedString<'id>| buf.free(alloc),
        );
        s.try_push(alloc, '"')?;
        for (k, et) in slice.iter().enumerate() {
            if k > 0 && et.tok.flags.contains(TokenFlags::LEADING_SPACE) {
                s.try_push(alloc, ' ')?;
            }
            let text = self.token_text(et.tok);
            let escape_quotes = et.tok.kind.is_string_lit() || et.tok.kind.is_char_lit();
            for ch in text.chars() {
                if escape_quotes && (ch == '\\' || ch == '"') {
                    s.try_push(alloc, '\\')?;
                }
                s.try_push(alloc, ch)?;
            }
        }
        s.try_push(alloc, '"')?;
        self.interner.intern(alloc, s.as_str().as_bytes())
    }

    /// Joins raw directive tokens into an unquoted message symbol (for `#error` / `#warning`).
    fn stringify_raw_slice<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        slice: &[PpToken],
    ) -> Result<Sym, AllocFailure> {
        let mut s = LinearGuard::new(
            UnmanagedString::new(),
            move |buf: UnmanagedString<'id>| buf.free(alloc),
        );
        for (k, tok) in slice.iter().enumerate() {
            if k > 0 && tok.flags.contains(TokenFlags::LEADING_SPACE) {
                s.try_push(alloc, ' ')?;
            }
            s.try_push_str(alloc, self.token_text(*tok))?;
        }
        self.interner.intern(alloc, s.as_str().as_bytes())
    }

    fn extract_header_from_expanded<A: Allocator>(
        &self,
        alloc: &BrandedAlloc<'id, A>,
        toks: &[ExpToken],
        out: &mut UnmanagedString<'id>,
    ) -> Result<Option<bool>, AllocFailure> {
        if toks.is_empty() {
            return Ok(None);
        }
        if toks.len() == 1 && toks[0].tok.kind == TokenKind::StrLit {
            let raw = self.token_text(toks[0].tok);
            let inner = raw.get(1..raw.len().saturating_sub(1)).unwrap_or("");
            out.try_push_str(alloc, inner)?;
            return Ok(Some(false));
        }
        if toks.first().map(|t| t.tok.kind) == Some(TokenKind::Lt)
            && toks.last().map(|t| t.tok.kind) == Some(TokenKind::Gt)
            && toks.len() >= 3
        {
            for (k, et) in toks[1..toks.len() - 1].iter().enumerate() {
                if k > 0 && et.tok.flags.contains(TokenFlags::LEADING_SPACE) {
                    out.try_push(alloc, ' ')?;
                }
                out.try_push_str(alloc, self.token_text(et.tok))?;
            }
            return Ok(Some(true));
        }
        Ok(None)
    }

    // -----------------------------------------------------------------------------------------
    // `#if` / `#elif` 64-bit Constant Expression Evaluator
    // -----------------------------------------------------------------------------------------

    fn eval_if_tokens<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        header: HeaderId,
        hash_span: Span,
        raw_tokens: &[PpToken],
        line_start_offset: u32,
    ) -> Result<IfEvalOutcome, PpError> {
        // Step 1: resolve `defined`, `__has_include`, `__has_include_next`, `__has_builtin`,
        // `__has_attribute`, `__has_feature`, `__has_extension` BEFORE general macro expansion
        // of their operands!
        let mut pre = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, ExpToken>| v.free(alloc),
        );
        let mut i = 0usize;
        while i < raw_tokens.len() {
            let t = raw_tokens[i];
            if t.kind == TokenKind::Ident && t.sym == self.sym_defined {
                let (name_sym, next_i) = if i + 1 < raw_tokens.len()
                    && raw_tokens[i + 1].kind == TokenKind::LParen
                {
                    if i + 3 < raw_tokens.len()
                        && raw_tokens[i + 2].kind == TokenKind::Ident
                        && raw_tokens[i + 3].kind == TokenKind::RParen
                    {
                        (raw_tokens[i + 2].sym, i + 4)
                    } else {
                        return Err(PpError::InvalidExpr { span: t.span });
                    }
                } else if i + 1 < raw_tokens.len() && raw_tokens[i + 1].kind == TokenKind::Ident {
                    (raw_tokens[i + 1].sym, i + 2)
                } else {
                    return Err(PpError::InvalidExpr { span: t.span });
                };
                let val_sym = self.interner.intern(
                    alloc,
                    if self.macros.is_defined(name_sym) { b"1" } else { b"0" },
                )?;
                pre.try_push(
                    alloc,
                    ExpToken {
                        tok: PpToken::new(TokenKind::Number, t.span, val_sym, TokenFlags::NONE),
                        hide: HideSetId::EMPTY,
                    },
                )?;
                i = next_i;
                continue;
            }

            if t.kind == TokenKind::Ident
                && (t.sym == self.sym_has_include || t.sym == self.sym_has_include_next)
            {
                let is_next = t.sym == self.sym_has_include_next;
                if i + 1 >= raw_tokens.len() || raw_tokens[i + 1].kind != TokenKind::LParen {
                    return Err(PpError::InvalidExpr { span: t.span });
                }
                let mut depth = 1u32;
                let mut j = i + 2;
                while j < raw_tokens.len() && depth > 0 {
                    match raw_tokens[j].kind {
                        TokenKind::LParen => depth += 1,
                        TokenKind::RParen => depth -= 1,
                        _ => {}
                    }
                    j += 1;
                }
                if depth != 0 {
                    return Err(PpError::InvalidExpr { span: t.span });
                }
                let inner = &raw_tokens[i + 2..j - 1];
                let mut arg_exp = LinearGuard::new(
                    UnmanagedVec::new(),
                    move |v: UnmanagedVec<'id, ExpToken>| v.free(alloc),
                );
                for &at in inner {
                    arg_exp.try_push(alloc, ExpToken { tok: at, hide: HideSetId::EMPTY })?;
                }
                self.expand_token_list(alloc, header, &mut arg_exp)?;
                let mut name_buf = LinearGuard::new(
                    UnmanagedString::new(),
                    move |s: UnmanagedString<'id>| s.free(alloc),
                );
                let angled = self
                    .extract_header_from_expanded(alloc, arg_exp.as_slice(), &mut name_buf)?
                    .ok_or(PpError::InvalidExpr { span: t.span })?;
                let mut norm = LinearGuard::new(
                    UnmanagedString::new(),
                    move |s: UnmanagedString<'id>| s.free(alloc),
                );
                normalize_include_name(alloc, name_buf.as_str(), &mut norm)?;
                let key = self.include_lookup_key(norm.as_str(), angled, is_next);
                if let Some(present) = self
                    .lookup_has_include(key)
                    .or_else(|| self.lookup_resolved_include(key).map(|_| true))
                {
                    let val_sym = self.interner.intern(alloc, if present { b"1" } else { b"0" })?;
                    pre.try_push(
                        alloc,
                        ExpToken {
                            tok: PpToken::new(TokenKind::Number, t.span, val_sym, TokenFlags::NONE),
                            hide: HideSetId::EMPTY,
                        },
                    )?;
                    i = j;
                    continue;
                }
                // Not yet probed: yield a sans-IO read and resume this exact `#if` line once answered!
                self.prepare_include_search(
                    alloc,
                    norm.as_str(),
                    angled,
                    is_next,
                    PendingKind::HasInclude { key, resume_offset: line_start_offset },
                )?;
                return Ok(IfEvalOutcome::NeedRead);
            }

            if t.kind == TokenKind::Ident
                && (t.sym == self.sym_has_builtin
                    || t.sym == self.sym_has_attribute
                    || t.sym == self.sym_has_feature
                    || t.sym == self.sym_has_extension)
            {
                if i + 3 < raw_tokens.len()
                    && raw_tokens[i + 1].kind == TokenKind::LParen
                    && raw_tokens[i + 2].kind == TokenKind::Ident
                    && raw_tokens[i + 3].kind == TokenKind::RParen
                {
                    let query = self.interner.get_bytes(raw_tokens[i + 2].sym);
                    let supported = if t.sym == self.sym_has_builtin {
                        has_builtin(query)
                    } else if t.sym == self.sym_has_attribute {
                        has_attribute(query)
                    } else {
                        has_feature_or_extension(query)
                    };
                    let val_sym =
                        self.interner.intern(alloc, if supported { b"1" } else { b"0" })?;
                    pre.try_push(
                        alloc,
                        ExpToken {
                            tok: PpToken::new(TokenKind::Number, t.span, val_sym, TokenFlags::NONE),
                            hide: HideSetId::EMPTY,
                        },
                    )?;
                    i += 4;
                    continue;
                }
                return Err(PpError::InvalidExpr { span: t.span });
            }

            pre.try_push(alloc, ExpToken { tok: t, hide: HideSetId::EMPTY })?;
            i += 1;
        }

        // Step 2: macro-expand the remaining tokens in the `#if` expression.
        self.expand_token_list(alloc, header, &mut pre)?;

        // Step 3: resolve any `defined` produced by macro expansion (GCC/Clang compatibility).
        let mut final_toks = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, PpToken>| v.free(alloc),
        );
        let mut k = 0usize;
        while k < pre.len() {
            let t = pre[k].tok;
            if t.kind == TokenKind::Ident && t.sym == self.sym_defined {
                let (name_sym, next_k) = if k + 1 < pre.len() && pre[k + 1].tok.kind == TokenKind::LParen
                {
                    if k + 3 < pre.len()
                        && pre[k + 2].tok.kind == TokenKind::Ident
                        && pre[k + 3].tok.kind == TokenKind::RParen
                    {
                        (pre[k + 2].tok.sym, k + 4)
                    } else {
                        return Err(PpError::InvalidExpr { span: t.span });
                    }
                } else if k + 1 < pre.len() && pre[k + 1].tok.kind == TokenKind::Ident {
                    (pre[k + 1].tok.sym, k + 2)
                } else {
                    return Err(PpError::InvalidExpr { span: t.span });
                };
                let val_sym = self.interner.intern(
                    alloc,
                    if self.macros.is_defined(name_sym) { b"1" } else { b"0" },
                )?;
                final_toks.try_push(alloc, PpToken::new(TokenKind::Number, t.span, val_sym, TokenFlags::NONE))?;
                k = next_k;
                continue;
            }
            final_toks.try_push(alloc, t)?;
            k += 1;
        }

        if final_toks.is_empty() {
            return Err(PpError::InvalidExpr { span: hash_span });
        }

        let mut parser = ExprEval {
            pp: self,
            toks: final_toks.as_slice(),
            pos: 0,
            depth: 0,
            fallback_span: hash_span,
        };
        let val = parser.eval_comma(false)?;
        if parser.pos != parser.toks.len() {
            return Err(PpError::InvalidExpr { span: parser.toks[parser.pos].span });
        }
        Ok(IfEvalOutcome::Value(val))
    }

    fn materialize_raw_token<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        header: HeaderId,
        rt: RawToken,
    ) -> Result<PpToken, PpError> {
        let span = self.sources.map_span(header, rt.start, rt.end());
        let sym = if rt.kind.punct_str().is_some() {
            Sym::NONE
        } else {
            let mut copy = LinearGuard::new(
                UnmanagedVec::new(),
                move |v: UnmanagedVec<'id, u8>| v.free(alloc),
            );
            {
                let sf = self.sources.get(header).expect("header exists");
                copy.try_extend_from_slice(alloc, rt.bytes(sf.spliced_bytes()))?;
            }
            self.interner.intern(alloc, copy.as_slice())?
        };
        Ok(PpToken::new(rt.kind, span, sym, rt.flags))
    }

    fn intern_raw_token<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        src: &[u8],
        rt: RawToken,
    ) -> Result<Sym, AllocFailure> {
        if rt.kind.punct_str().is_some() {
            Ok(Sym::NONE)
        } else {
            self.interner.intern(alloc, rt.bytes(src))
        }
    }

    /// Releases every buffer owned by this preprocessor back to `alloc`.
    #[blaze::consumes]
    pub fn free<A: Allocator>(mut self, alloc: &BrandedAlloc<'id, A>) {
        while let Some(frame) = self.frames.pop() {
            frame.free(alloc);
        }
        self.frames.free(alloc);
        self.cond_stack.free(alloc);
        self.pack_stack.free(alloc);
        self.pack_events.free(alloc);
        self.pragma_once.free(alloc);
        self.include_guards.free(alloc);
        self.resolved_includes.free(alloc);
        self.has_include_cache.free(alloc);
        self.pending.free(alloc);
        self.output.free(alloc);
        self.warnings.free(alloc);
        self.root_headers.free(alloc);
        self.include_dirs.free(alloc);
        self.hides.free(alloc);
        self.macros.free(alloc);
        self.interner.free(alloc);
        self.sources.free(alloc);
    }
}

impl<'id, A: Allocator> DropWith<&BrandedAlloc<'id, A>> for Preprocessor<'id> {
    #[inline]
    fn drop_with(self, alloc: &BrandedAlloc<'id, A>) {
        self.free(alloc);
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum FrameStep {
    Continue,
    YieldRead,
    FinishedFrame,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum DirKind {
    If,
    Ifdef,
    Ifndef,
    Elif,
    Elifdef,
    Elifndef,
    Else,
    Endif,
    Include,
    IncludeNext,
    Define,
    Undef,
    Pragma,
    Error,
    Warning,
    Line,
    Unknown,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum ParamRef {
    Positional(usize),
    Variadic,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum SubItem {
    Tok(ExpToken),
    PasteOp,
    Placemaker,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum IfEvalOutcome {
    Value(PpValue),
    NeedRead,
}

/// Depth-bounded (`<= MAX_EXPR_DEPTH`) 64-bit C11/C23 `#if` constant-expression evaluator.
struct ExprEval<'a, 'id> {
    pp: &'a Preprocessor<'id>,
    toks: &'a [PpToken],
    pos: usize,
    depth: usize,
    fallback_span: Span,
}

impl<'a, 'id> ExprEval<'a, 'id> {
    #[inline]
    fn peek(&self) -> Option<PpToken> {
        self.toks.get(self.pos).copied()
    }

    #[inline]
    fn bump(&mut self) -> Option<PpToken> {
        let t = self.peek()?;
        self.pos += 1;
        Some(t)
    }

    #[inline]
    fn cur_span(&self) -> Span {
        self.peek().map_or(self.fallback_span, |t| t.span)
    }

    fn eval_comma(&mut self, dead: bool) -> Result<PpValue, PpError> {
        let mut val = self.eval_ternary(dead)?;
        while self.peek().map(|t| t.kind) == Some(TokenKind::Comma) {
            self.pos += 1;
            val = self.eval_ternary(dead)?;
        }
        Ok(val)
    }

    fn eval_ternary(&mut self, dead: bool) -> Result<PpValue, PpError> {
        let cond = self.eval_binary(0, dead)?;
        if self.peek().map(|t| t.kind) == Some(TokenKind::Question) {
            self.pos += 1;
            self.depth += 1;
            if self.depth > MAX_EXPR_DEPTH {
                return Err(PpError::ExprDepthExceeded { span: self.cur_span() });
            }
            let then_dead = dead || !cond.is_truthy();
            let else_dead = dead || cond.is_truthy();
            let then_val = self.eval_comma(then_dead)?;
            if self.peek().map(|t| t.kind) != Some(TokenKind::Colon) {
                return Err(PpError::InvalidExpr { span: self.cur_span() });
            }
            self.pos += 1;
            let else_val = self.eval_ternary(else_dead)?;
            self.depth -= 1;
            // C11 §6.5.15: result signedness is usual arithmetic conversion of both branches.
            let unsigned = then_val.unsigned || else_val.unsigned;
            let bits = if cond.is_truthy() { then_val.bits } else { else_val.bits };
            Ok(PpValue { bits, unsigned })
        } else {
            Ok(cond)
        }
    }

    /// Iterative precedence-climbing binary evaluator (zero recursion across binary chains!).
    fn eval_binary(&mut self, min_prec: u8, dead: bool) -> Result<PpValue, PpError> {
        let mut lhs = self.eval_unary(dead)?;
        while let Some(op_tok) = self.peek() {
            let Some(prec) = binop_prec(op_tok.kind) else {
                break;
            };
            if prec < min_prec {
                break;
            }
            self.pos += 1;
            let rhs_dead = dead
                || (op_tok.kind == TokenKind::AmpAmp && !lhs.is_truthy())
                || (op_tok.kind == TokenKind::PipePipe && lhs.is_truthy());
            self.depth += 1;
            if self.depth > MAX_EXPR_DEPTH {
                return Err(PpError::ExprDepthExceeded { span: op_tok.span });
            }
            let rhs = self.eval_binary(prec + 1, rhs_dead)?;
            self.depth -= 1;
            lhs = apply_binop(op_tok.kind, op_tok.span, lhs, rhs, dead)?;
        }
        Ok(lhs)
    }

    fn eval_unary(&mut self, dead: bool) -> Result<PpValue, PpError> {
        // Collect consecutive unary ops iteratively so long chains `!!!!x` never recurse.
        let mut ops = [TokenKind::Eof; MAX_EXPR_DEPTH];
        let mut count = 0usize;
        while let Some(t) = self.peek() {
            if matches!(
                t.kind,
                TokenKind::Plus | TokenKind::Minus | TokenKind::Tilde | TokenKind::Bang
            ) {
                if count >= MAX_EXPR_DEPTH {
                    return Err(PpError::ExprDepthExceeded { span: t.span });
                }
                ops[count] = t.kind;
                count += 1;
                self.pos += 1;
            } else {
                break;
            }
        }
        let mut val = self.eval_primary(dead)?;
        while count > 0 {
            count -= 1;
            val = match ops[count] {
                TokenKind::Plus => val,
                TokenKind::Minus => PpValue { bits: 0u64.wrapping_sub(val.bits), unsigned: val.unsigned },
                TokenKind::Tilde => PpValue { bits: !val.bits, unsigned: val.unsigned },
                TokenKind::Bang => PpValue::signed(i64::from(val.bits == 0)),
                _ => unreachable!(),
            };
        }
        Ok(val)
    }

    fn eval_primary(&mut self, dead: bool) -> Result<PpValue, PpError> {
        let Some(t) = self.bump() else {
            return Err(PpError::InvalidExpr { span: self.fallback_span });
        };
        match t.kind {
            TokenKind::LParen => {
                self.depth += 1;
                if self.depth > MAX_EXPR_DEPTH {
                    return Err(PpError::ExprDepthExceeded { span: t.span });
                }
                let val = self.eval_comma(dead)?;
                if self.peek().map(|tok| tok.kind) != Some(TokenKind::RParen) {
                    return Err(PpError::InvalidExpr { span: self.cur_span() });
                }
                self.pos += 1;
                self.depth -= 1;
                Ok(val)
            }
            TokenKind::Number => {
                let bytes = self.pp.interner.get_bytes(t.sym);
                let Some((bits, unsigned)) = parse_int_literal(bytes) else {
                    return Err(PpError::InvalidExpr { span: t.span });
                };
                Ok(PpValue { bits, unsigned })
            }
            k if k.is_char_lit() => {
                let bytes = self.pp.interner.get_bytes(t.sym);
                let Some(v) = parse_char_literal(bytes) else {
                    return Err(PpError::InvalidExpr { span: t.span });
                };
                Ok(PpValue::signed(v))
            }
            TokenKind::Ident => {
                // C23 / C++ `true` = 1, `false` = 0; any remaining unknown identifier = 0.
                if (self.pp.dialect.is_c23() || matches!(self.pp.lang, Lang::Cxx))
                    && t.sym == self.pp.sym_true
                {
                    Ok(PpValue::signed(1))
                } else if t.sym == self.pp.sym_false {
                    Ok(PpValue::signed(0))
                } else {
                    Ok(PpValue::signed(0))
                }
            }
            _ => Err(PpError::InvalidExpr { span: t.span }),
        }
    }
}

fn binop_prec(kind: TokenKind) -> Option<u8> {
    match kind {
        TokenKind::PipePipe => Some(1),
        TokenKind::AmpAmp => Some(2),
        TokenKind::Pipe => Some(3),
        TokenKind::Caret => Some(4),
        TokenKind::Amp => Some(5),
        TokenKind::EqEq | TokenKind::BangEq => Some(6),
        TokenKind::Lt | TokenKind::LtEq | TokenKind::Gt | TokenKind::GtEq => Some(7),
        TokenKind::LtLt | TokenKind::GtGt => Some(8),
        TokenKind::Plus | TokenKind::Minus => Some(9),
        TokenKind::Star | TokenKind::Slash | TokenKind::Percent => Some(10),
        _ => None,
    }
}

fn apply_binop(
    op: TokenKind,
    span: Span,
    a: PpValue,
    b: PpValue,
    dead: bool,
) -> Result<PpValue, PpError> {
    let u = a.unsigned || b.unsigned;
    match op {
        TokenKind::PipePipe => Ok(PpValue::signed(i64::from(a.is_truthy() || b.is_truthy()))),
        TokenKind::AmpAmp => Ok(PpValue::signed(i64::from(a.is_truthy() && b.is_truthy()))),
        TokenKind::Pipe => Ok(PpValue { bits: a.bits | b.bits, unsigned: u }),
        TokenKind::Caret => Ok(PpValue { bits: a.bits ^ b.bits, unsigned: u }),
        TokenKind::Amp => Ok(PpValue { bits: a.bits & b.bits, unsigned: u }),
        TokenKind::EqEq => Ok(PpValue::signed(i64::from(a.bits == b.bits))),
        TokenKind::BangEq => Ok(PpValue::signed(i64::from(a.bits != b.bits))),
        TokenKind::Lt => {
            let r = if u { a.bits < b.bits } else { (a.bits as i64) < (b.bits as i64) };
            Ok(PpValue::signed(i64::from(r)))
        }
        TokenKind::LtEq => {
            let r = if u { a.bits <= b.bits } else { (a.bits as i64) <= (b.bits as i64) };
            Ok(PpValue::signed(i64::from(r)))
        }
        TokenKind::Gt => {
            let r = if u { a.bits > b.bits } else { (a.bits as i64) > (b.bits as i64) };
            Ok(PpValue::signed(i64::from(r)))
        }
        TokenKind::GtEq => {
            let r = if u { a.bits >= b.bits } else { (a.bits as i64) >= (b.bits as i64) };
            Ok(PpValue::signed(i64::from(r)))
        }
        TokenKind::LtLt => {
            let bits = if b.bits >= 64 { 0 } else { a.bits.wrapping_shl(b.bits as u32) };
            Ok(PpValue { bits, unsigned: a.unsigned })
        }
        TokenKind::GtGt => {
            let bits = if a.unsigned {
                if b.bits >= 64 { 0 } else { a.bits.wrapping_shr(b.bits as u32) }
            } else {
                let sa = a.bits as i64;
                let shifted = if b.bits >= 64 {
                    if sa < 0 { -1i64 } else { 0i64 }
                } else {
                    sa.wrapping_shr(b.bits as u32)
                };
                shifted as u64
            };
            Ok(PpValue { bits, unsigned: a.unsigned })
        }
        TokenKind::Plus => Ok(PpValue { bits: a.bits.wrapping_add(b.bits), unsigned: u }),
        TokenKind::Minus => Ok(PpValue { bits: a.bits.wrapping_sub(b.bits), unsigned: u }),
        TokenKind::Star => Ok(PpValue { bits: a.bits.wrapping_mul(b.bits), unsigned: u }),
        TokenKind::Slash => {
            if b.bits == 0 {
                if dead {
                    return Ok(PpValue { bits: 0, unsigned: u });
                }
                return Err(PpError::DivideByZero { span });
            }
            let bits = if u {
                a.bits / b.bits
            } else {
                (a.bits as i64).wrapping_div(b.bits as i64) as u64
            };
            Ok(PpValue { bits, unsigned: u })
        }
        TokenKind::Percent => {
            if b.bits == 0 {
                if dead {
                    return Ok(PpValue { bits: 0, unsigned: u });
                }
                return Err(PpError::DivideByZero { span });
            }
            let bits = if u {
                a.bits % b.bits
            } else {
                (a.bits as i64).wrapping_rem(b.bits as i64) as u64
            };
            Ok(PpValue { bits, unsigned: u })
        }
        _ => Err(PpError::InvalidExpr { span }),
    }
}

/// Resumes a [`Lexer`] at `pos` inside `src` (zero-copy slice advance).
fn resume_lexer<'src>(
    src: &'src [u8],
    pos: u32,
    at_line_start: bool,
    dialect: CDialect,
    lang: Lang,
) -> OffsetLexer<'src> {
    OffsetLexer { inner: Lexer::new(&src[pos as usize..], dialect, lang), base: pos, at_line_start }
}

/// Small wrapper shifting [`Lexer`] offsets by `base` without copying.
struct OffsetLexer<'src> {
    inner: Lexer<'src>,
    base: u32,
    at_line_start: bool,
}

impl<'src> OffsetLexer<'src> {
    fn next_token(&mut self) -> RawToken {
        let mut rt = self.inner.next_token();
        rt.start = rt.start.saturating_add(self.base);
        if !self.at_line_start {
            rt.flags = rt.flags.without(TokenFlags::START_OF_LINE);
        }
        self.at_line_start = rt.kind == TokenKind::Newline;
        rt
    }

    fn next_header_name(&mut self) -> RawToken {
        let mut rt = self.inner.next_header_name();
        rt.start = rt.start.saturating_add(self.base);
        if !self.at_line_start {
            rt.flags = rt.flags.without(TokenFlags::START_OF_LINE);
        }
        self.at_line_start = rt.kind == TokenKind::Newline;
        rt
    }

    fn offset(&self) -> u32 {
        self.base.saturating_add(self.inner.offset())
    }
}

/// Normalizes an `#include` path's `./` segments and duplicate `/` while strictly refusing
/// absolute paths, `\` separators, NUL bytes, or `..` escapes above root (validates as `RelPath`).
fn normalize_include_name<'id, A: Allocator>(
    alloc: &BrandedAlloc<'id, A>,
    raw: &str,
    out: &mut UnmanagedString<'id>,
) -> Result<(), PpError> {
    if raw.is_empty() {
        return Err(PpError::Path(PlaceError::Empty));
    }
    if raw.starts_with('/') {
        return Err(PpError::Path(PlaceError::Absolute));
    }
    if let Some(at) = raw.bytes().position(|b| b == b'\\' || b == 0) {
        return Err(PpError::Path(PlaceError::Byte { at: at as u32 }));
    }

    let mut segs = LinearGuard::new(
        UnmanagedVec::new(),
        move |v: UnmanagedVec<'id, (u32, u32)>| v.free(alloc),
    );
    let mut offset = 0usize;
    for part in raw.split('/') {
        let start = offset as u32;
        let len = part.len() as u32;
        offset += part.len() + 1;
        match part {
            "" | "." => continue,
            ".." => {
                if segs.pop().is_none() {
                    return Err(PpError::Path(PlaceError::Parent { at: start }));
                }
            }
            _ => {
                segs.try_push(alloc, (start, len))?;
            }
        }
    }
    if segs.is_empty() {
        return Err(PpError::Path(PlaceError::Empty));
    }
    for (k, &(start, len)) in segs.as_slice().iter().enumerate() {
        if k > 0 {
            out.try_push(alloc, '/')?;
        }
        let s = start as usize;
        let e = s + len as usize;
        out.try_push_str(alloc, &raw[s..e])?;
    }
    let _ = RelPath::new(out.as_str())?;
    Ok(())
}

/// Formats `val` in base-10 ASCII into `buf` without allocation.
fn format_u64_ascii(mut val: u64, buf: &mut [u8; 24]) -> &str {
    if val == 0 {
        buf[0] = b'0';
        return core::str::from_utf8(&buf[..1]).expect("ASCII");
    }
    let mut i = buf.len();
    while val > 0 {
        i -= 1;
        buf[i] = b'0' + (val % 10) as u8;
        val /= 10;
    }
    core::str::from_utf8(&buf[i..]).expect("ASCII")
}

/// Known Clang/GCC builtins reported by `__has_builtin(x)`.
fn has_builtin(name: &[u8]) -> bool {
    matches!(
        name,
        b"__builtin_expect"
            | b"__builtin_unreachable"
            | b"__builtin_trap"
            | b"__builtin_clz"
            | b"__builtin_clzl"
            | b"__builtin_clzll"
            | b"__builtin_ctz"
            | b"__builtin_ctzl"
            | b"__builtin_ctzll"
            | b"__builtin_popcount"
            | b"__builtin_popcountl"
            | b"__builtin_popcountll"
            | b"__builtin_bswap16"
            | b"__builtin_bswap32"
            | b"__builtin_bswap64"
            | b"__builtin_offsetof"
            | b"__builtin_constant_p"
            | b"__builtin_memcpy"
            | b"__builtin_memmove"
            | b"__builtin_memset"
            | b"__builtin_alloca"
            | b"__builtin_va_start"
            | b"__builtin_va_end"
            | b"__builtin_va_copy"
            | b"__builtin_add_overflow"
            | b"__builtin_sub_overflow"
            | b"__builtin_mul_overflow"
            | b"__builtin_types_compatible_p"
            | b"__builtin_prefetch"
    )
}

/// Known GNU/Clang attributes reported by `__has_attribute(x)`.
fn has_attribute(name: &[u8]) -> bool {
    let trimmed = name
        .strip_prefix(b"__")
        .and_then(|s| s.strip_suffix(b"__"))
        .unwrap_or(name);
    matches!(
        trimmed,
        b"packed"
            | b"aligned"
            | b"deprecated"
            | b"noreturn"
            | b"unused"
            | b"used"
            | b"weak"
            | b"visibility"
            | b"format"
            | b"nonnull"
            | b"warn_unused_result"
            | b"always_inline"
            | b"noinline"
            | b"cold"
            | b"hot"
            | b"transparent_union"
            | b"may_alias"
            | b"cleanup"
            | b"constructor"
            | b"destructor"
            | b"returns_twice"
            | b"sentinel"
            | b"availability"
            | b"fallthrough"
            | b"nodiscard"
            | b"maybe_unused"
            | b"cdecl"
            | b"stdcall"
            | b"fastcall"
            | b"ms_abi"
            | b"sysv_abi"
            | b"vector_size"
            | b"ext_vector_type"
            | b"malloc"
            | b"pure"
            | b"const"
            | b"section"
    )
}

/// Known Clang features/extensions reported by `__has_feature(x)` and `__has_extension(x)`.
fn has_feature_or_extension(name: &[u8]) -> bool {
    matches!(
        name,
        b"c_static_assert"
            | b"c_alignas"
            | b"c_alignof"
            | b"c_generic_selections"
            | b"c_atomic"
            | b"c_thread_local"
            | b"attribute_deprecated_with_message"
            | b"nullability"
            | b"c_fixed_enum"
            | b"enumerator_attributes"
    )
}

/// Helper used by tests/callers to check whether `bytes` is a valid C identifier.
#[inline]
pub fn is_valid_c_ident(bytes: &[u8]) -> bool {
    let Some(&first) = bytes.first() else {
        return false;
    };
    (first.is_ascii_alphabetic() || first == b'_' || first == b'$' || first >= 0x80)
        && bytes[1..].iter().all(|&b| is_ident_continue(b))
}
