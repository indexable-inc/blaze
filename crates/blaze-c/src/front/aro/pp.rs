//! Sans-IO C11/C23/GNU preprocessor state machine with **zero stored allocators**.
//!
//! Yields [`crate::FrontEffect::Read`] (and a zero-allocation [`PendingRead`] view) whenever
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

use core::fmt;
use core::num::NonZeroU32;

use blaze_format_core::derive_record::usize_to_u64;
use blaze_hash::fnv1a_64;
use blaze_ids::ContentId;
use blaze_own::cap::{CompactString, CompactVec};
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, Refused};

use super::ast::BinaryOp;
use super::lex::{
    IntegerLiteral, Keyword, Lang, Lexer, RawToken, TokenFlags, TokenKind, dialect_integer,
    parse_target_char_literal,
};
use super::source::{SourceError, SourceMap, Span};
use crate::front::SearchDir;
use crate::{
    CDataModel, CDialect, CTarget, Dir, Endian, FileNo, FrontEffect, FrontState, HeaderId, IntKind, NONE, Place,
    PlaceError, RelPath, Request, Root, SearchList, at, path_digest,
};

/// Deterministic `__DATE__` string (Rule 25 & Rule 75: zero host clock).
pub const FIXED_DATE: &str = "\"Jan  1 1970\"";
/// Deterministic `__TIME__` string (Rule 25 & Rule 75: zero host clock).
pub const FIXED_TIME: &str = "\"00:00:00\"";
/// Deterministic `__TIMESTAMP__` string (Rule 25 & Rule 75: zero host clock).
pub const FIXED_TIMESTAMP: &str = "\"Thu Jan  1 00:00:00 1970\"";

/// Maximum `#include` nesting depth (Rule 18: bounded progress).
pub const MAX_INCLUDE_DEPTH: usize = 200;
// Depth bounds cyclic includes. Independent cumulative caps also bound wide
// include graphs, empty files and repeated __has_include directive scans.
const MAX_INPUT_BYTES: usize = 32 * 1024 * 1024;
const MAX_INPUT_TOKENS: usize = 2 * 1024 * 1024;
const MAX_DIRECTIVE_TOKENS: usize = 65_536;
const MAX_READS: usize = 16_384;
/// Maximum nested macro expansion depth (Rule 18).
pub const MAX_EXPANSION_DEPTH: usize = 256;
/// Maximum `#if` / `#ifdef` nesting depth per file (Rule 18).
pub const MAX_COND_DEPTH: usize = 256;
/// Maximum expression nesting depth in `#if` constant expressions (Rule 18).
pub const MAX_EXPR_DEPTH: usize = 128;
/// Maximum `#pragma pack(push)` stack depth (Rule 18).
pub const MAX_PACK_STACK: usize = 128;
/// Translation-unit budget for scans, argument collection and replacement copies.
pub const MAX_EXPANDED_TOKENS: usize = 1_048_576;
const MAX_MACRO_ARGS: usize = 4096;
// Argument prescan retains the caller's substitution buffers on the native stack.
const MAX_PRESCAN_DEPTH: usize = 32;
const MAX_EXPANSION_BYTES: usize = 64 * 1024 * 1024;
const MAX_HIDE_SYMBOLS: usize = 4 * MAX_EXPANDED_TOKENS;

/// Interned symbol handle (`4 B`, `Copy`). [`Sym::NONE`] denotes no symbol.
#[derive(PartialOrd, Ord)]
pub struct Sym(pub u32);

impl Sym {
    pub const NONE: Sym = Sym(NONE);

    #[inline]
    pub const fn is_none(self) -> bool {
        self.0 == NONE
    }
}

/// Interned Prosser hide-set handle (`4 B`, `Copy`). [`HideSetId::EMPTY`] is the empty set.
pub struct HideSetId(pub u32);

impl HideSetId {
    pub const EMPTY: HideSetId = HideSetId(0);
}

/// Zero-stored-allocator string interner (`48 B`: 3 `CompactVec`s, open-addressed FNV-1a table).
#[blaze::linear]
pub struct Interner {
    bytes: CompactVec<u8>,
    /// `(start, len)` in `bytes` for each [`Sym`].
    spans: CompactVec<(u32, u32)>,
    /// Open-addressed power-of-two bucket table storing `sym_id + 1` (`0` = empty).
    buckets: CompactVec<u32>,
}

/// Preserve the entire u32 range for compact lengths, including the last offset.
fn compact_len(len: usize, what: &'static str) -> Result<u32, AllocFailure> {
    let Ok(value) = u32::try_from(len) else {
        return Err(AllocFailure::CapacityOverflow { what, len, additional: 0 });
    };
    Ok(value)
}

impl Interner {
    /// Creates an empty interner with zero allocations.
    #[inline]
    pub const fn new() -> Interner {
        Interner {
            bytes: CompactVec::new(),
            spans: CompactVec::new(),
            buckets: CompactVec::new(),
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
        let Some(&(start, len)) = self.spans.get(at(sym.0)) else {
            return b"";
        };
        let s = at(start);
        let e = s.saturating_add(at(len));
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
        let mut idx = at(crate::model::split(fnv1a_64(text)).0) & mask;
        for _ in 0..cap {
            let slot = *self.buckets.get(idx)?;
            if slot == 0 {
                return None;
            }
            let sym = Sym(slot - 1);
            if self.get_bytes(sym) == text {
                return Some(sym);
            }
            idx = (idx + 1) & mask;
        }
        None
    }

    /// Interns `text`, returning its stable [`Sym`].
    pub fn intern(&mut self, text: &[u8]) -> Result<Sym, AllocFailure> using alloc: Alloc<'_> {
        if let Some(existing) = self.lookup(text) {
            return Ok(existing);
        }
        // Buckets store the symbol plus one, so NONE cannot be a symbol.
        let symbols = self.spans.len();
        if symbols >= at(NONE) {
            return Err(AllocFailure::CapacityOverflow {
                what: "Interner symbols (one-based index exceeds u32)",
                len: symbols,
                additional: 1,
            });
        }
        let offset = self.bytes.len();
        if offset > at(u32::MAX) || text.len() > at(u32::MAX) - offset {
            return Err(AllocFailure::CapacityOverflow {
                what: "Interner bytes (end offset exceeds u32)",
                len: offset,
                additional: text.len(),
            });
        }
        let sym_id = compact_len(symbols, "Interner symbols")?;
        let start = compact_len(offset, "Interner byte offset")?;
        let len = compact_len(text.len(), "Interner text")?;
        // Grow hash table at 70% load factor.
        let need_grow = (u64::from(sym_id) + 1) * 10 >= usize_to_u64(self.buckets.len()) * 7;
        if need_grow {
            let capacity = self.buckets.len();
            let new_cap = capacity.checked_mul(2).filter(|&n| n <= at(NONE))
                .ok_or(AllocFailure::CapacityOverflow {
                    what: "Interner bucket count", len: capacity, additional: capacity,
                })?.max(64);
            self.rehash(new_cap)?;
        }
        self.bytes.try_extend_from_slice(text)?;
        self.spans.try_push((start, len)).map_err(|r| r.why)?;
        Self::insert_bucket(self.buckets.as_mut_slice(), text, sym_id)?;
        Ok(Sym(sym_id))
    }

    fn insert_bucket(buckets: &mut [u32], text: &[u8], id: u32) -> Result<(), AllocFailure> {
        let cap = buckets.len();
        let full = AllocFailure::CapacityOverflow {
            what: "Interner bucket", len: cap, additional: 1,
        };
        let mask = cap.checked_sub(1).ok_or(full)?;
        let mut idx = at(crate::model::split(fnv1a_64(text)).0) & mask;
        for _ in 0..cap {
            let slot = buckets.get_mut(idx).ok_or(full)?;
            if *slot == 0 {
                *slot = id.checked_add(1).ok_or(full)?;
                return Ok(());
            }
            idx = (idx + 1) & mask;
        }
        Err(full)
    }

    fn rehash(&mut self, new_cap: usize) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        let mut next = LinearGuard::new(
            CompactVec::try_with_capacity(new_cap)?,
            move |v: CompactVec<u32>| v.drop_with(alloc),
        );
        for _ in 0..new_cap {
            next.try_push(0).map_err(|r| r.why)?;
        }
        for sym_idx in 0..compact_len(self.spans.len(), "Interner symbols")? {
            // CompactVec lengths are u32, so every index is below NONE.
            let sym = Sym(sym_idx);
            Self::insert_bucket(next.as_mut_slice(), self.get_bytes(sym), sym.0)?;
        }
        let old = blaze_own::replace_linear(&mut self.buckets, LinearGuard::dismiss(next));
        old.free();
        Ok(())
    }

    /// Releases all backing buffers back to `alloc`.
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.bytes.free();
        self.spans.free();
        self.buckets.free();
    }
}

impl<'a> DropWith<Alloc<'a>> for Interner {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx { self.free() }
    }
}

/// A preprocessed output token (`20 B`, `Copy`).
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

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<ExpToken>() == 24);

/// Pool of sorted Prosser hide sets with **zero stored allocators** (`32 B`).
#[blaze::linear]
struct HideSetPool {
    elems: CompactVec<Sym>,
    /// Index 0 is reserved for [`HideSetId::EMPTY`]; entry `k` (1-based) is `(start, len)` in `elems`.
    ranges: CompactVec<(u32, u32)>,
}

impl HideSetPool {
    const fn new() -> HideSetPool {
        HideSetPool { elems: CompactVec::new(), ranges: CompactVec::new() }
    }

    fn slice(&self, id: HideSetId) -> &[Sym] {
        if id.0 == 0 {
            return &[];
        }
        let Some(&(start, len)) = self.ranges.get(at(id.0 - 1)) else {
            return &[];
        };
        let s = at(start);
        let e = s.saturating_add(at(len));
        self.elems.as_slice().get(s..e).unwrap_or(&[])
    }

    fn contains(&self, id: HideSetId, sym: Sym) -> bool {
        self.slice(id).binary_search(&sym).is_ok()
    }

    fn insert(
        &mut self,
        id: HideSetId,
        sym: Sym,
        span: Span,
    ) -> Result<HideSetId, PpError> using alloc: Alloc<'_> {
        if self.contains(id, sym) {
            return Ok(id);
        }
        let existing_len = self.slice(id).len();
        if existing_len >= MAX_EXPANSION_DEPTH || self.elems.len() + existing_len >= MAX_HIDE_SYMBOLS {
            return Err(PpError::ExpansionLimitExceeded { span });
        }
        let start = compact_len(self.elems.len(), "hide set elements")?;
        self.elems.try_reserve(existing_len + 1)?;
        // Copy sorted elements, inserting `sym` in order.
        let mut inserted = false;
        for i in 0..existing_len {
            let cur = *self.slice(id).get(i).ok_or(PpError::ExpansionLimitExceeded { span })?;
            if !inserted && sym < cur {
                self.elems.try_push(sym).map_err(|r| r.why)?;
                inserted = true;
            }
            self.elems.try_push(cur).map_err(|r| r.why)?;
        }
        if !inserted {
            self.elems.try_push(sym).map_err(|r| r.why)?;
        }
        let len = compact_len(existing_len + 1, "hide set size")?;
        self.ranges.try_push((start, len)).map_err(|r| r.why)?;
        Ok(HideSetId(compact_len(self.ranges.len(), "hide set ranges")?))
    }

    fn union(
        &mut self,
        a: HideSetId,
        b: HideSetId,
        span: Span,
    ) -> Result<HideSetId, PpError> using alloc: Alloc<'_> {
        if a.0 == 0 {
            return Ok(b);
        }
        if b.0 == 0 || a == b {
            return Ok(a);
        }
        let alen = self.slice(a).len();
        let blen = self.slice(b).len();
        let start = compact_len(self.elems.len(), "hide set elements")?;
        let bounds = PpError::ExpansionLimitExceeded { span };
        if self.elems.len() + alen + blen > MAX_HIDE_SYMBOLS {
            return Err(bounds);
        }
        self.elems.try_reserve(alen + blen)?;
        let (mut i, mut j) = (0usize, 0usize);
        let mut pushed = 0u32;
        while i < alen || j < blen {
            let next = match (i < alen, j < blen) {
                (true, true) => {
                    let va = *self.slice(a).get(i).ok_or(bounds)?;
                    let vb = *self.slice(b).get(j).ok_or(bounds)?;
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
                    let va = *self.slice(a).get(i).ok_or(bounds)?;
                    i += 1;
                    va
                }
                (false, true) => {
                    let vb = *self.slice(b).get(j).ok_or(bounds)?;
                    j += 1;
                    vb
                }
                (false, false) => break,
            };
            if at(pushed) >= MAX_EXPANSION_DEPTH {
                return Err(PpError::ExpansionLimitExceeded { span });
            }
            self.elems.try_push(next).map_err(|r| r.why)?;
            pushed += 1;
        }
        self.ranges.try_push((start, pushed)).map_err(|r| r.why)?;
        Ok(HideSetId(compact_len(self.ranges.len(), "hide set ranges")?))
    }

    fn intersect(
        &mut self,
        a: HideSetId,
        b: HideSetId,
        span: Span,
    ) -> Result<HideSetId, PpError> using alloc: Alloc<'_> {
        if a.0 == 0 || b.0 == 0 {
            return Ok(HideSetId::EMPTY);
        }
        if a == b {
            return Ok(a);
        }
        let alen = self.slice(a).len();
        let blen = self.slice(b).len();
        let start = compact_len(self.elems.len(), "hide set elements")?;
        let (mut i, mut j) = (0usize, 0usize);
        let mut pushed = 0u32;
        let bounds = PpError::ExpansionLimitExceeded { span };
        if self.elems.len() + alen.min(blen) > MAX_HIDE_SYMBOLS {
            return Err(bounds);
        }
        while i < alen && j < blen {
            let va = *self.slice(a).get(i).ok_or(bounds)?;
            let vb = *self.slice(b).get(j).ok_or(bounds)?;
            if va < vb {
                i += 1;
            } else if vb < va {
                j += 1;
            } else {
                self.elems.try_push(va).map_err(|r| r.why)?;
                pushed += 1;
                i += 1;
                j += 1;
            }
        }
        if pushed == 0 {
            return Ok(HideSetId::EMPTY);
        }
        self.ranges.try_push((start, pushed)).map_err(|r| r.why)?;
        Ok(HideSetId(compact_len(self.ranges.len(), "hide set ranges")?))
    }

    #[blaze::consumes]
    fn free(self) using alloc: Alloc<'_> {
        self.elems.free();
        self.ranges.free();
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
pub struct MacroDef {
    pub name: Sym,
    pub span: Span,
    pub kind: MacroKind,
    pub body_start: u32,
    pub body_len: u32,
}

/// Flat CSR macro table indexed directly by [`Sym`] (`64 B`, zero stored allocators).
#[blaze::linear]
pub struct MacroTable {
    defs: CompactVec<MacroDef>,
    params: CompactVec<Sym>,
    body: CompactVec<PpToken>,
    /// Direct map `sym.0 -> index into defs` (or [`NONE`] if undefined).
    by_sym: CompactVec<u32>,
}

impl MacroTable {
    #[inline]
    pub const fn new() -> MacroTable {
        MacroTable {
            defs: CompactVec::new(),
            params: CompactVec::new(),
            body: CompactVec::new(),
            by_sym: CompactVec::new(),
        }
    }

    #[inline]
    pub fn get(&self, sym: Sym) -> Option<&MacroDef> {
        if sym.is_none() {
            return None;
        }
        let idx = *self.by_sym.get(at(sym.0))?;
        if idx == NONE {
            return None;
        }
        self.defs.get(at(idx))
    }

    #[inline]
    pub fn is_defined(&self, sym: Sym) -> bool {
        self.get(sym).is_some()
    }

    #[inline]
    pub fn params_of(&self, def: &MacroDef) -> &[Sym] {
        match def.kind {
            MacroKind::Function { params_start, params_len, .. } => {
                let s = at(params_start);
                let e = s.saturating_add(at(params_len));
                self.params.as_slice().get(s..e).unwrap_or(&[])
            }
            MacroKind::Object | MacroKind::Builtin(_) => &[],
        }
    }

    #[inline]
    pub fn body_of(&self, def: &MacroDef) -> &[PpToken] {
        let s = at(def.body_start);
        let e = s.saturating_add(at(def.body_len));
        self.body.as_slice().get(s..e).unwrap_or(&[])
    }

    pub fn define(
        &mut self,
        name: Sym,
        span: Span,
        is_fn: bool,
        params: &[Sym],
        variadic: Option<Sym>,
        body: &[PpToken],
    ) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        // CompactVec stores u32 lengths. Check the borrowed slices before appending.
        let body_start = compact_len(self.body.len(), "macro replacement")?;
        let Ok(body_len) = u32::try_from(body.len()) else {
            return Err(AllocFailure::CapacityOverflow {
                what: "macro replacement", len: self.body.len(), additional: body.len(),
            });
        };
        let kind = if is_fn {
            let params_start = compact_len(self.params.len(), "macro parameters")?;
            let Ok(params_len) = u32::try_from(params.len()) else {
                return Err(AllocFailure::CapacityOverflow {
                    what: "macro parameters", len: self.params.len(), additional: params.len(),
                });
            };
            self.params.try_extend_from_slice(params)?;
            MacroKind::Function { params_start, params_len, variadic }
        } else {
            MacroKind::Object
        };
        self.body.try_extend_from_slice(body)?;
        let def_idx = compact_len(self.defs.len(), "macro definitions")?;
        self.defs
            .try_push(MacroDef { name, span, kind, body_start, body_len })
            .map_err(|r| r.why)?;
        self.set_slot(name, def_idx)
    }

    pub fn define_builtin(
        &mut self,
        name: Sym,
        builtin: BuiltinMacro,
    ) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        let def_idx = compact_len(self.defs.len(), "macro definitions")?;
        self.defs
            .try_push(
                MacroDef {
                    name,
                    span: Span::SYNTHETIC,
                    kind: MacroKind::Builtin(builtin),
                    body_start: 0,
                    body_len: 0,
                },
            )
            .map_err(|r| r.why)?;
        self.set_slot(name, def_idx)
    }

    pub fn undef(&mut self, name: Sym) {
        if name.is_none() {
            return;
        }
        if let Some(slot) = self.by_sym.get_mut(at(name.0)) {
            *slot = NONE;
        }
    }

    fn set_slot(
        &mut self,
        name: Sym,
        idx: u32,
    ) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        if name.is_none() {
            return Err(AllocFailure::CapacityOverflow {
                what: "reserved macro symbol", len: at(NONE), additional: 1,
            });
        }
        let target = at(name.0);
        if target >= self.by_sym.len() {
            let grow = target + 1 - self.by_sym.len();
            self.by_sym.try_reserve(grow)?;
            for _ in 0..grow {
                self.by_sym.try_push(NONE).map_err(|r| r.why)?;
            }
        }
        let len = self.by_sym.len();
        *self.by_sym.get_mut(target).ok_or(AllocFailure::CapacityOverflow {
            what: "macro symbol index", len, additional: 1,
        })? = idx;
        Ok(())
    }

    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.defs.free();
        self.params.free();
        self.body.free();
        self.by_sym.free();
    }
}

impl<'a> DropWith<Alloc<'a>> for MacroTable {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx { self.free() }
    }
}

/// A `#pragma pack` alignment change recorded at a specific output token index.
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
    pack: Option<NonZeroU32>,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<PackEntry>() == 8);

/// Non-fatal preprocessor diagnostic (e.g. `#warning`).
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
    UnsupportedAbi,
    OutOfState { state: FrontState },
    NoRootHeader,
    UnexpectedFileNumber { expected: FileNo, got: FileNo },
    UnexpectedFilePlace { file: FileNo },
    IncludeNotFound { span: Span },
    IncludeDepthExceeded { span: Span },
    InputLimitExceeded { span: Span },
    ExpansionLimitExceeded { span: Span },
    CondDepthExceeded { span: Span },
    ExprDepthExceeded { span: Span },
    UnterminatedConditional { span: Span },
    UnterminatedToken { span: Span },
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

impl<T: Copy> From<Refused<T>> for PpError {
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
            PpError::UnsupportedAbi => write!(f, "invalid scalar layout or unsupported C integer data model"),
            PpError::OutOfState { state } => write!(f, "preprocessor stepped out of state ({state:?})"),
            PpError::NoRootHeader => write!(f, "request contains no root header"),
            PpError::UnexpectedFileNumber { expected, got } => {
                write!(f, "expected file {}, received {}", expected.0, got.0)
            }
            PpError::UnexpectedFilePlace { file } => {
                write!(f, "file {} does not match the pending search", file.0)
            }
            PpError::IncludeNotFound { span } => write!(f, "included file not found at {:?}", span),
            PpError::IncludeDepthExceeded { span } => write!(f, "include depth limit exceeded at {:?}", span),
            PpError::InputLimitExceeded { span } => write!(f, "preprocessor input limit exceeded at {:?}", span),
            PpError::ExpansionLimitExceeded { span } => write!(f, "macro expansion limit exceeded at {:?}", span),
            PpError::CondDepthExceeded { span } => write!(f, "conditional nesting limit exceeded at {:?}", span),
            PpError::ExprDepthExceeded { span } => write!(f, "#if expression depth exceeded at {:?}", span),
            PpError::UnterminatedConditional { span } => write!(f, "unterminated #if/#ifdef at {:?}", span),
            PpError::UnterminatedToken { span } => write!(f, "unterminated comment or literal at {:?}", span),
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
        self.dirs.get(k)?.dir(self.dirs_text)
    }

    /// Populates `out` and yields a [`crate::FrontEffect::Read`] borrowing `self` and `out`.
    pub fn to_front_effect<'b>(
        &self,
        out: &'m mut SearchList<'b>,
    ) -> Result<FrontEffect<'m>, PlaceError> {
        out.clear();
        for &entry in self.dirs {
            let dir = entry.dir(self.dirs_text)
                .ok_or(PlaceError::NotCanonical { at: entry.start })?;
            out.push(dir)?;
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

/// Pending read buffer stored inside [`Preprocessor`] with zero stored allocators.
#[blaze::linear]
struct PendingInclude {
    /// Counts successful replies across searches, including probes and skipped files.
    next_file: FileNo,
    kind: PendingKind,
    name: CompactString,
    dirs_text: CompactString,
    dirs: CompactVec<SearchDir>,
}

impl PendingInclude {
    const fn new() -> PendingInclude {
        PendingInclude {
            next_file: FileNo(0),
            kind: PendingKind::RootHeader { index: 0 },
            name: CompactString::new(),
            dirs_text: CompactString::new(),
            dirs: CompactVec::new(),
        }
    }

    fn clear(&mut self) {
        self.name.clear();
        self.dirs_text.clear();
        self.dirs.clear();
    }

    fn push_dir(&mut self, dir: Dir<'_>) -> Result<(), PpError> using alloc: Alloc<'_> {
        let directory_offset = |offset: usize| {
            u32::try_from(offset).map_err(|cause| PpError::DirectoryOffset { offset, cause })
        };
        let start = directory_offset(self.dirs_text.len())?;
        if let Some(p) = dir.path {
            self.dirs_text.try_push_str(p.as_str())?;
        }
        let end = directory_offset(self.dirs_text.len())?;
        self.dirs.try_push(SearchDir { root: dir.root, start, end })?;
        Ok(())
    }

    fn as_pending_read(&self) -> Result<PendingRead<'_>, PlaceError> {
        let name = RelPath::new(self.name.as_str())?;
        Ok(PendingRead {
            name,
            dirs_text: self.dirs_text.as_str(),
            dirs: self.dirs.as_slice(),
            is_has_include: matches!(self.kind, PendingKind::HasInclude { .. }),
        })
    }

    /// Finds which search directory slot produced `place`.
    fn match_dir_slot(&self, place: Place<'_>) -> Result<Option<usize>, PlaceError> {
        let read = self.as_pending_read()?;
        Ok((0..read.len()).find(|&i| read.dir(i).is_some_and(|dir| dir.contains(read.name(), place))))
    }

    #[blaze::consumes]
    fn free(self) using alloc: Alloc<'_> {
        self.name.free();
        self.dirs_text.free();
        self.dirs.free();
    }
}

/// Only Waiting can select a later branch. Skipped covers both an inactive
/// parent and a chain that already selected an earlier branch.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum CondBranch {
    Waiting,
    Active,
    Skipped,
    Else { active: bool },
}

impl CondBranch {
    fn evaluated(value: bool) -> Self {
        if value { Self::Active } else { Self::Waiting }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct CondFrame {
    // The include frame supplies the header for this logical range.
    open_start: u32,
    open_end: u32,
    branch: CondBranch,
}

impl CondFrame {
    fn active(&self) -> bool {
        matches!(self.branch, CondBranch::Active | CondBranch::Else { active: true })
    }
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<CondFrame>() == 12);

/// Include-guard state machine tracked per open file frame.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum GuardDetect {
    /// Before any non-directive token or directive: looking for `#ifndef G` or `#if !defined(G)`.
    Initial,
    /// Saw opening `#ifndef G` at `cond_depth == 0`; expecting `#define G` before other content.
    SawIfndef { guard: Sym },
    /// Saw `#define G`; valid so far until matching `#endif`.
    Active { guard: Sym },
    /// Matched `#endif`; valid if EOF arrives with no trailing tokens.
    Closed { guard: Sym },
    /// File does not follow the classic include-guard pattern.
    Invalid,
}

/// One active file on the include stack. The source map owns its path.
#[derive(Clone, Copy)]
struct IncludeFrame {
    header: HeaderId,
    /// Prefix length avoids rescanning the filename on every quoted include.
    dir_len: u32,
    /// Index in `include_dirs` where this file was found (`None` = quote-dir or root header,
    /// `Some(i)` = `include_dirs[i]`, `Some(u32::MAX)` = `Root::Shelf`).
    search_slot: Option<u32>,
    /// Current logical byte offset inside `SourceMap::get(header).spliced_bytes()`.
    pos: u32,
    /// Line offset from `#line` directives (`effective_line = physical_line + line_delta`).
    line_delta: i32,
    /// Presumed filename as an already quoted string literal, local to this inclusion.
    line_file: Sym,
    /// Conditional stack base index inside `Preprocessor::cond_stack`.
    cond_base: u32,
    /// Classic include-guard detector state.
    guard: GuardDetect,
    path_digest: ContentId,
    at_line_start: bool,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<IncludeFrame>() == 76);

impl IncludeFrame {
    fn directory<'a>(&self, sources: &'a SourceMap, state: FrontState) -> Result<(Root, &'a str), PpError> {
        let missing = PpError::OutOfState { state };
        let file = sources.get(self.header).ok_or(missing)?;
        let dir = file.path().get(..at(self.dir_len)).ok_or(missing)?;
        Ok((file.root(), dir))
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
struct StringList {
    bytes: CompactString,
    ranges: CompactVec<(u32, u32)>,
}

impl StringList {
    const fn new() -> StringList {
        StringList { bytes: CompactString::new(), ranges: CompactVec::new() }
    }

    fn len(&self) -> usize {
        self.ranges.len()
    }

    fn get(&self, idx: usize) -> Option<&str> {
        let &(start, len) = self.ranges.get(idx)?;
        let s = at(start);
        let e = s.saturating_add(at(len));
        self.bytes.as_str().get(s..e)
    }

    fn push(&mut self, text: &str) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        let start = compact_len(self.bytes.len(), "header path")?;
        let Ok(len) = u32::try_from(text.len()) else {
            return Err(AllocFailure::CapacityOverflow {
                what: "header path", len: self.bytes.len(), additional: text.len(),
            });
        };
        self.bytes.try_push_str(text)?;
        self.ranges.try_push((start, len)).map_err(|r| r.why)
    }

    #[blaze::consumes]
    fn free(self) using alloc: Alloc<'_> {
        self.bytes.free();
        self.ranges.free();
    }
}

/// 64-bit signed/unsigned `#if` constant expression value.
pub struct PpValue {
    pub bits: u64,
    pub unsigned: bool,
}

impl PpValue {
    #[inline]
    pub const fn signed(v: i64) -> PpValue {
        PpValue { bits: u64::from_le_bytes(v.to_le_bytes()), unsigned: false }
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
pub struct Preprocessor {
    state: FrontState,
    pub(super) dialect: CDialect,
    pub(super) lang: Lang,
    pub(super) char_signed: bool,
    pub(super) long_is_64: bool,
    pub(super) wchar_kind: IntKind,
    pub(super) has_int128: bool,
    counter: u32,
    expansion_left: usize,
    spelling_left: usize,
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

    sources: SourceMap,
    interner: Interner,
    macros: MacroTable,
    hides: HideSetPool,

    root_headers: StringList,
    include_dirs: StringList,

    frames: CompactVec<IncludeFrame>,
    input_bytes_left: usize,
    input_tokens_left: usize,
    reads_left: usize,
    cond_stack: CompactVec<CondFrame>,
    pack_stack: CompactVec<PackEntry>,
    pack_events: CompactVec<PackEvent>,

    pragma_once: CompactVec<ContentId>,
    include_guards: CompactVec<IncludeGuardEntry>,
    resolved_includes: CompactVec<ResolvedInclude>,
    has_include_cache: CompactVec<HasIncludeEntry>,

    pending: PendingInclude,
    output: CompactVec<PpToken>,
    warnings: CompactVec<PpWarning>,
}

impl Preprocessor {
    /// Creates a new idle preprocessor in [`FrontState::Begin`] with zero allocations.
    pub const fn new() -> Preprocessor {
        Preprocessor {
            state: FrontState::Begin,
            dialect: CDialect::Gnu11,
            lang: Lang::C,
            char_signed: true,
            long_is_64: false,
            wchar_kind: IntKind::Int,
            has_int128: false,
            counter: 0,
            expansion_left: MAX_EXPANDED_TOKENS,
            spelling_left: MAX_EXPANSION_BYTES,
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
            sources: SourceMap::new(),
            interner: Interner::new(),
            macros: MacroTable::new(),
            hides: HideSetPool::new(),
            root_headers: StringList::new(),
            include_dirs: StringList::new(),
            frames: CompactVec::new(),
            input_bytes_left: MAX_INPUT_BYTES,
            input_tokens_left: MAX_INPUT_TOKENS,
            reads_left: MAX_READS,
            cond_stack: CompactVec::new(),
            pack_stack: CompactVec::new(),
            pack_events: CompactVec::new(),
            pragma_once: CompactVec::new(),
            include_guards: CompactVec::new(),
            resolved_includes: CompactVec::new(),
            has_include_cache: CompactVec::new(),
            pending: PendingInclude::new(),
            output: CompactVec::new(),
            warnings: CompactVec::new(),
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

    pub(super) fn keyword(&self, token: PpToken) -> Option<Keyword> {
        if token.kind != TokenKind::Ident {
            return None;
        }
        Keyword::from_bytes(self.interner.get_bytes(token.sym), self.dialect, self.lang)
    }

    pub(super) fn integer_literal(&self, token: PpToken) -> Option<IntegerLiteral> {
        dialect_integer(self.interner.get_bytes(token.sym), self.dialect, self.lang)
    }

    pub(super) fn char_literal(&self, token: PpToken) -> Option<i64> {
        parse_target_char_literal(self.interner.get_bytes(token.sym), self.char_signed, self.wchar_kind)
    }

    /// Recorded `#warning` diagnostics.
    #[inline]
    pub fn warnings(&self) -> &[PpWarning] {
        self.warnings.as_slice()
    }

    /// Loaded source files and line/splice maps.
    #[inline]
    pub const fn sources(&self) -> &SourceMap {
        &self.sources
    }

    /// Interner holding all identifier and literal spellings.
    #[inline]
    pub const fn interner(&self) -> &Interner {
        &self.interner
    }

    /// Active macro table (for inspecting macro definitions in PR 2 / tests).
    #[inline]
    pub const fn macros(&self) -> &MacroTable {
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
        match self.pending.as_pending_read() {
            Ok(read) => Some(read),
            Err(_) => None,
        }
    }

    /// Populates `search_buf` and returns [`crate::FrontEffect::Read`] when [`FrontState::Reading`].
    pub fn next_front_effect<'a, 'b>(
        &'a self,
        search_buf: &'a mut SearchList<'b>,
    ) -> Option<Result<FrontEffect<'a>, PlaceError>> {
        if self.state != FrontState::Reading {
            return None;
        }
        Some(match self.pending.as_pending_read() {
            Ok(read) => read.to_front_effect(search_buf),
            Err(error) => Err(error),
        })
    }

    /// Convenience entrypoint for preprocessing a single in-memory source buffer with zero includes
    /// (ideal for unit/property tests and standalone snippets).
    pub fn preprocess_buffer(
        &mut self,
        target: CTarget<'_>,
        dialect: CDialect,
        lang: Lang,
        filename: RelPath<'_>,
        source: &[u8],
    ) -> Result<(), PpError> using alloc: Alloc<'_> {
        if self.state != FrontState::Begin {
            return Err(PpError::OutOfState { state: self.state });
        }
        // Setup mutates the source map and macro tables. A partial setup cannot
        // be retried, and a directive error must never be resumable via Tick.
        self.state = FrontState::Failed;
        self.init_common(target, dialect, lang)?;
        self.input_bytes_left = self.input_bytes_left.checked_sub(source.len())
            .and_then(|n| n.checked_sub(filename.as_str().len()))
            .ok_or(PpError::InputLimitExceeded { span: Span::SYNTHETIC })?;
        let header = self.sources.add_file(Root::Package, filename, source)?;
        let digest = path_digest(Root::Package, filename);
        self.push_frame(header, digest, filename.parent(), None)?;
        self.state = FrontState::Working;
        // This driver has no external files. Complete probes with false and
        // report regular includes at the directive instead of returning partial tokens.
        self.step(PpInput::Tick)?;
        while self.state == FrontState::Reading {
            self.step(PpInput::Missing)?;
        }
        Ok(())
    }

    /// Steps the sans-IO state machine with `input`.
    pub fn step(
        &mut self,
        input: PpInput<'_>,
    ) -> Result<FrontState, PpError> using alloc: Alloc<'_> {
        let res = self.step_inner(input);
        if res.is_err() {
            self.state = FrontState::Failed;
            self.pending.clear();
        }
        res
    }

    fn step_inner(
        &mut self,
        input: PpInput<'_>,
    ) -> Result<FrontState, PpError> using alloc: Alloc<'_> {
        match (self.state, input) {
            (FrontState::Begin, PpInput::Begin { request, target, dialect, lang }) => {
                if request.headers.is_empty() {
                    return Err(PpError::NoRootHeader);
                }
                self.init_common(target, dialect, lang)?;
                if request.headers.len() > MAX_READS || request.include.len() > MAX_READS
                    || request.defines.len() > MAX_DIRECTIVE_TOKENS
                {
                    return Err(PpError::InputLimitExceeded { span: Span::SYNTHETIC });
                }
                // Store root headers and include search dirs in exact request order.
                for h in request.headers.iter() {
                    self.input_bytes_left = self.input_bytes_left.checked_sub(h.as_str().len())
                        .ok_or(PpError::InputLimitExceeded { span: Span::SYNTHETIC })?;
                    self.root_headers.push(h.as_str())?;
                }
                for d in request.include.iter() {
                    self.input_bytes_left = self.input_bytes_left.checked_sub(d.as_str().len())
                        .ok_or(PpError::InputLimitExceeded { span: Span::SYNTHETIC })?;
                    self.include_dirs.push(d.as_str())?;
                }
                // Apply user `-D` defines from the request.
                self.apply_request_defines(request)?;
                self.next_root_header = 0;
                self.state = FrontState::Working;
                self.run_until_wait()?;
                Ok(self.state)
            }
            (FrontState::Reading, PpInput::File { file, place, text }) => {
                let kind = self.pending.kind;
                let expected = self.pending.next_file;
                if file != expected {
                    return Err(PpError::UnexpectedFileNumber { expected, got: file });
                }
                let matched_slot = self.pending.match_dir_slot(place)?
                    .ok_or(PpError::UnexpectedFilePlace { file })?;
                self.pending.next_file = FileNo(file.0.checked_add(1).ok_or(SourceError::TooManyFiles)?);
                self.pending.clear();
                match kind {
                    PendingKind::RootHeader { .. } => {
                        let digest = path_digest(place.root, place.path);
                        if !self.is_skipped_by_once_or_guard(digest) {
                            self.input_bytes_left = self.input_bytes_left.checked_sub(text.len())
                                .and_then(|n| n.checked_sub(place.path.as_str().len()))
                                .ok_or(PpError::InputLimitExceeded { span: Span::SYNTHETIC })?;
                            let header = self.sources.add_file(place.root, place.path, text)?;
                            self.push_frame(header, digest, place.path.parent(), None)?;
                        }
                    }
                    PendingKind::Include { span, angled, is_next, key } => {
                        let digest = path_digest(place.root, place.path);
                        self.record_resolved_include(key, digest)?;
                        if !self.is_skipped_by_once_or_guard(digest) {
                            if self.frames.len() >= MAX_INCLUDE_DEPTH {
                                return Err(PpError::IncludeDepthExceeded { span });
                            }
                            let search_slot = self.compute_frame_search_slot(angled, is_next, matched_slot)?;
                            self.input_bytes_left = self.input_bytes_left.checked_sub(text.len())
                                .and_then(|n| n.checked_sub(place.path.as_str().len()))
                                .ok_or(PpError::InputLimitExceeded { span })?;
                            let header = self.sources.add_file(place.root, place.path, text)?;
                            self.push_frame(header, digest, place.path.parent(), search_slot)?;
                        }
                    }
                    PendingKind::HasInclude { key, resume_offset } => {
                        self.record_has_include(key, true)?;
                        if let Some(frame) = self.current_frame_mut() {
                            frame.pos = resume_offset;
                            frame.at_line_start = true;
                        }
                    }
                }
                self.state = FrontState::Working;
                self.run_until_wait()?;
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
                        self.record_has_include(key, false)?;
                        if let Some(frame) = self.current_frame_mut() {
                            frame.pos = resume_offset;
                            frame.at_line_start = true;
                        }
                        self.state = FrontState::Working;
                        self.run_until_wait()?;
                        Ok(self.state)
                    }
                }
            }
            (FrontState::Working, PpInput::Tick) => {
                self.run_until_wait()?;
                Ok(self.state)
            }
            (FrontState::Begin, PpInput::File { .. } | PpInput::Missing | PpInput::Tick)
            | (FrontState::Reading, PpInput::Begin { .. } | PpInput::Tick)
            | (FrontState::Working, PpInput::Begin { .. } | PpInput::File { .. } | PpInput::Missing)
            | (FrontState::Done | FrontState::Failed, PpInput::Begin { .. } | PpInput::File { .. } | PpInput::Missing | PpInput::Tick) => {
                Err(PpError::OutOfState { state: self.state })
            }
        }
    }

    fn init_common(
        &mut self,
        target: CTarget<'_>,
        dialect: CDialect,
        lang: Lang,
    ) -> Result<(), PpError> using alloc: Alloc<'_> {
        self.char_signed = target.abi.char_signed;
        let model = target.abi.data_model().ok_or(PpError::UnsupportedAbi)?;
        self.long_is_64 = model == CDataModel::Lp64;
        self.wchar_kind = target.wchar_kind();
        self.has_int128 = target.abi.int128.is_some();
        self.dialect = dialect;
        self.lang = lang;
        self.sym_va_args = self.interner.intern(b"__VA_ARGS__")?;
        self.sym_va_opt = self.interner.intern(b"__VA_OPT__")?;
        self.sym_defined = self.interner.intern(b"defined")?;
        self.sym_has_include = self.interner.intern(b"__has_include")?;
        self.sym_has_include_next = self.interner.intern(b"__has_include_next")?;
        self.sym_has_builtin = self.interner.intern(b"__has_builtin")?;
        self.sym_has_attribute = self.interner.intern(b"__has_attribute")?;
        self.sym_has_feature = self.interner.intern(b"__has_feature")?;
        self.sym_has_extension = self.interner.intern(b"__has_extension")?;
        self.sym_once = self.interner.intern(b"once")?;
        self.sym_pack = self.interner.intern(b"pack")?;
        self.sym_push = self.interner.intern(b"push")?;
        self.sym_pop = self.interner.intern(b"pop")?;
        self.sym_true = self.interner.intern(b"true")?;

        self.install_predefined_macros(target, model, dialect, lang)
    }

    fn gnu_extensions(&self) -> bool {
        matches!(self.dialect, CDialect::Gnu11 | CDialect::Gnu17 | CDialect::Gnu23)
    }

    fn install_predefined_macros(
        &mut self,
        target: CTarget<'_>,
        model: CDataModel,
        dialect: CDialect,
        lang: Lang,
    ) -> Result<(), PpError> using alloc: Alloc<'_> {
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
            let sym = self.interner.intern(name)?;
            self.macros.define_builtin(sym, kind)?;
        }

        // Standard + compiler identity macros.
        self.define_simple_text("__STDC__", "1")?;
        self.define_simple_text("__STDC_HOSTED__", "1")?;
        let stdc_ver = match dialect {
            CDialect::C11 | CDialect::Gnu11 => "201112L",
            CDialect::C17 | CDialect::Gnu17 => "201710L",
            CDialect::C23 | CDialect::Gnu23 => "202311L",
        };
        if lang == Lang::C {
            self.define_simple_text("__STDC_VERSION__", stdc_ver)?;
        }
        if !self.gnu_extensions() {
            self.define_simple_text("__STRICT_ANSI__", "1")?;
        }
        self.define_simple_text("__GNUC__", "4")?;
        self.define_simple_text("__GNUC_MINOR__", "2")?;
        self.define_simple_text("__GNUC_PATCHLEVEL__", "1")?;
        self.define_simple_text("__clang__", "1")?;
        self.define_simple_text("__BLAZE_C__", "1")?;
        if matches!(lang, Lang::Cxx) {
            self.define_simple_text("__cplusplus", "202002L")?;
        }

        // Target ABI macros strictly from `target.abi`.
        let abi = target.abi;
        self.define_simple_text("__CHAR_BIT__", "8")?;
        self.define_simple_text("__ORDER_LITTLE_ENDIAN__", "1234")?;
        self.define_simple_text("__ORDER_BIG_ENDIAN__", "4321")?;
        match abi.endian {
            Endian::Little => {
                self.define_simple_text("__BYTE_ORDER__", "1234")?;
                self.define_simple_text("__LITTLE_ENDIAN__", "1")?;
            }
            Endian::Big => {
                self.define_simple_text("__BYTE_ORDER__", "4321")?;
                self.define_simple_text("__BIG_ENDIAN__", "1")?;
            }
        }
        if !abi.char_signed {
            self.define_simple_text("__CHAR_UNSIGNED__", "1")?;
        }

        self.define_u64("__SIZEOF_POINTER__", u64::from(abi.pointer.size))?;
        self.define_u64("__SIZEOF_BOOL__", u64::from(abi.bool_.size))?;
        self.define_u64("__POINTER_WIDTH__", u64::from(abi.pointer.size) * 8)?;
        self.define_u64("__INT_WIDTH__", u64::from(abi.int.size) * 8)?;
        self.define_u64("__LONG_WIDTH__", u64::from(abi.long.size) * 8)?;
        self.define_u64("__LONG_LONG_WIDTH__", u64::from(abi.long_long.size) * 8)?;
        let wchar = abi.integer(self.wchar_kind).ok_or(PpError::UnsupportedAbi)?;
        self.define_u64("__SIZEOF_WCHAR_T__", u64::from(wchar.size))?;
        self.define_u64("__WCHAR_WIDTH__", u64::from(wchar.size) * 8)?;
        let (wtype, wmax) = match self.wchar_kind {
            IntKind::UShort => ("unsigned short", "65535"),
            IntKind::UInt => ("unsigned int", "4294967295U"),
            IntKind::Int => ("int", "2147483647"),
            IntKind::Char | IntKind::SChar | IntKind::UChar | IntKind::Short | IntKind::Long
            | IntKind::ULong | IntKind::LongLong | IntKind::ULongLong | IntKind::Int128
            | IntKind::UInt128 => return Err(PpError::UnsupportedAbi),
        };
        self.define_simple_text("__WCHAR_TYPE__", wtype)?;
        self.define_simple_text("__WCHAR_MAX__", wmax)?;
        if !self.wchar_kind.is_signed(abi.char_signed) {
            self.define_simple_text("__WCHAR_UNSIGNED__", "1")?;
        }
        self.define_u64("__SIZEOF_SHORT__", u64::from(abi.short.size))?;
        self.define_u64("__SIZEOF_INT__", u64::from(abi.int.size))?;
        self.define_u64("__SIZEOF_LONG__", u64::from(abi.long.size))?;
        self.define_u64("__SIZEOF_LONG_LONG__", u64::from(abi.long_long.size))?;
        self.define_u64("__SIZEOF_FLOAT__", u64::from(abi.float.size))?;
        self.define_u64("__SIZEOF_DOUBLE__", u64::from(abi.double.size))?;
        self.define_u64("__SIZEOF_LONG_DOUBLE__", u64::from(abi.long_double.size))?;
        self.define_u64("__SIZEOF_SIZE_T__", u64::from(abi.pointer.size))?;
        self.define_u64("__SIZEOF_PTRDIFF_T__", u64::from(abi.pointer.size))?;
        self.define_u64("__BIGGEST_ALIGNMENT__", u64::from(abi.biggest_alignment()))?;
        if let Some(i128_s) = abi.int128 {
            self.define_u64("__SIZEOF_INT128__", u64::from(i128_s.size))?;
        }
        match model {
            CDataModel::Lp64 => {
                self.define_simple_text("__LP64__", "1")?;
                self.define_simple_text("_LP64", "1")?;
            }
            CDataModel::Ilp32 => {
                self.define_simple_text("__ILP32__", "1")?;
                self.define_simple_text("_ILP32", "1")?;
            }
            CDataModel::Llp64 => self.define_simple_text("__LLP64__", "1")?,
        }

        // Exact integer type macros derived from ABI widths.
        self.define_simple_text("__INT8_TYPE__", "signed char")?;
        self.define_simple_text("__UINT8_TYPE__", "unsigned char")?;
        self.define_simple_text("__INT16_TYPE__", "short")?;
        self.define_simple_text("__UINT16_TYPE__", "unsigned short")?;
        self.define_simple_text("__INT32_TYPE__", "int")?;
        self.define_simple_text("__UINT32_TYPE__", "unsigned int")?;
        // Darwin's int64_t is long long even when long is 64 bits.
        let apple = target.is_apple();
        let (i64_type, u64_type) = if self.long_is_64 && !apple {
            ("long", "unsigned long")
        } else {
            ("long long", "unsigned long long")
        };
        self.define_simple_text("__INT64_TYPE__", i64_type)?;
        self.define_simple_text("__UINT64_TYPE__", u64_type)?;
        // Darwin LP64 uses long for intmax_t even though int64_t is long long.
        self.define_simple_text("__INTMAX_TYPE__", if self.long_is_64 { "long" } else { i64_type })?;
        self.define_simple_text("__UINTMAX_TYPE__", if self.long_is_64 { "unsigned long" } else { u64_type })?;
        self.define_simple_text("__LONG_MAX__", if self.long_is_64 { "9223372036854775807L" } else { "2147483647L" })?;
        self.define_simple_text("__SCHAR_MAX__", "127")?;
        self.define_simple_text("__SHRT_MAX__", "32767")?;
        self.define_simple_text("__INT_MAX__", "2147483647")?;
        self.define_simple_text("__LONG_LONG_MAX__", "9223372036854775807LL")?;

        let (ptype, stype) = model.pointer_types();
        let (ptrdiff_max, size_max) = match model {
            CDataModel::Ilp32 => ("2147483647", "4294967295U"),
            CDataModel::Lp64 => ("9223372036854775807L", "18446744073709551615UL"),
            CDataModel::Llp64 => ("9223372036854775807LL", "18446744073709551615ULL"),
        };
        self.define_simple_text("__SIZE_MAX__", size_max)?;
        self.define_simple_text("__PTRDIFF_MAX__", ptrdiff_max)?;
        self.define_simple_text("__INTPTR_MAX__", ptrdiff_max)?;
        self.define_simple_text("__UINTPTR_MAX__", size_max)?;
        self.define_simple_text("__SIZE_TYPE__", stype)?;
        self.define_simple_text("__PTRDIFF_TYPE__", ptype)?;
        self.define_simple_text("__INTPTR_TYPE__", ptype)?;
        self.define_simple_text("__UINTPTR_TYPE__", stype)?;
        self.define_u64("__SIZE_WIDTH__", u64::from(abi.pointer.size) * 8)?;
        self.define_u64("__PTRDIFF_WIDTH__", u64::from(abi.pointer.size) * 8)?;

        // Architecture and OS macros strictly from `target.triple`.
        let triple = target.triple;
        if triple.starts_with("aarch64") || triple.starts_with("arm64") {
            self.define_simple_text("__aarch64__", "1")?;
            self.define_simple_text("__arm64__", "1")?;
            self.define_simple_text("__ARM_64BIT_STATE", "1")?;
            self.define_simple_text("__ARM_NEON", "1")?;
        } else if triple.starts_with("x86_64") || triple.starts_with("amd64") {
            self.define_simple_text("__x86_64__", "1")?;
            self.define_simple_text("__x86_64", "1")?;
            self.define_simple_text("__amd64__", "1")?;
            self.define_simple_text("__amd64", "1")?;
        } else if triple.starts_with("riscv64") {
            self.define_simple_text("__riscv", "1")?;
            self.define_simple_text("__riscv_xlen", "64")?;
        } else if triple.starts_with("wasm64") {
            self.define_simple_text("__wasm__", "1")?;
            self.define_simple_text("__wasm64__", "1")?;
        } else if triple.starts_with("wasm32") {
            self.define_simple_text("__wasm__", "1")?;
            self.define_simple_text("__wasm32__", "1")?;
        }

        if target.is_windows() {
            self.define_simple_text("_WIN32", "1")?;
            if abi.pointer.size == 8 {
                self.define_simple_text("_WIN64", "1")?;
            }
        } else if apple {
            self.define_simple_text("__APPLE__", "1")?;
            self.define_simple_text("__MACH__", "1")?;
            // The request carries no deployment version. Do not invent one.
        } else if triple.contains("linux") {
            self.define_simple_text("__linux__", "1")?;
            self.define_simple_text("__linux", "1")?;
            if self.gnu_extensions() {
                self.define_simple_text("linux", "1")?;
            }
            self.define_simple_text("__unix__", "1")?;
            self.define_simple_text("__unix", "1")?;
            self.define_simple_text("__ELF__", "1")?;
        }
        Ok(())
    }

    fn apply_request_defines(
        &mut self,
        request: &Request<'_>,
    ) -> Result<(), PpError> using alloc: Alloc<'_> {
        let mut buf = LinearGuard::new(
            CompactString::new(),
            move |s: CompactString| s.drop_with(alloc),
        );
        for def in request.defines.iter() {
            self.input_bytes_left = self.input_bytes_left.checked_sub(def.name.len())
                .and_then(|n| n.checked_sub(def.value.map_or(1, |v| v.text.len())))
                .ok_or(PpError::InputLimitExceeded { span: Span::SYNTHETIC })?;
            if !is_valid_c_ident(def.name.as_bytes()) || def.name == "defined" {
                return Err(PpError::MalformedDirective { span: Span::SYNTHETIC });
            }
            buf.clear();
            match def.value {
                None => buf.try_push_str("1")?,
                Some(v) => {
                    if v.negative {
                        buf.try_push_str("-")?;
                    }
                    buf.try_push_str(v.text)?;
                }
            }
            self.define_simple_text(def.name, buf.as_str())?;
        }
        Ok(())
    }

    fn define_u64(
        &mut self,
        name: &str,
        val: u64,
    ) -> Result<(), PpError> using alloc: Alloc<'_> {
        let mut tmp = [0u8; 24];
        let s = format_u64_ascii(val, &mut tmp)?;
        self.define_simple_text(name, s)
    }

    fn define_simple_text(
        &mut self,
        name: &str,
        body_text: &str,
    ) -> Result<(), PpError> using alloc: Alloc<'_> {
        let name_sym = self.interner.intern(name.as_bytes())?;
        let mut body = LinearGuard::new(
            CompactVec::new(),
            move |v: CompactVec<PpToken>| v.drop_with(alloc),
        );
        let mut lex = Lexer::new(body_text.as_bytes(), self.dialect, self.lang);
        loop {
            let rt = lex.next_token();
            if rt.flags.contains(TokenFlags::INCOMPLETE) {
                return Err(PpError::UnterminatedToken { span: Span::SYNTHETIC });
            }
            if rt.kind == TokenKind::Eof {
                break;
            }
            if rt.kind == TokenKind::Newline {
                return Err(PpError::MalformedDirective { span: Span::SYNTHETIC });
            }
            if body.len() >= MAX_DIRECTIVE_TOKENS {
                return Err(PpError::InputLimitExceeded { span: Span::SYNTHETIC });
            }
            self.input_tokens_left = self.input_tokens_left.checked_sub(1)
                .ok_or(PpError::InputLimitExceeded { span: Span::SYNTHETIC })?;
            let sym = self.intern_raw_token(body_text.as_bytes(), rt)?;
            let flags = rt.flags.without(TokenFlags::START_OF_LINE);
            body.try_push(PpToken::new(rt.kind, Span::SYNTHETIC, sym, flags))?;
        }
        self.macros.define(name_sym, Span::SYNTHETIC, false, &[], None, body.as_slice())?;
        Ok(())
    }

    fn push_frame(
        &mut self,
        header: HeaderId,
        path_digest: ContentId,
        parent_dir: Option<RelPath<'_>>,
        search_slot: Option<u32>,
    ) -> Result<(), PpError> using alloc: Alloc<'_> {
        let dir_len = compact_len(parent_dir.map_or(0, |p| p.as_str().len()), "include directory")?;
        let cond_base = compact_len(self.cond_stack.len(), "conditional stack")?;
        self.frames.try_push(IncludeFrame {
            header,
            dir_len,
            search_slot,
            pos: 0,
            line_delta: 0,
            line_file: Sym::NONE,
            cond_base,
            guard: GuardDetect::Initial,
            path_digest,
            at_line_start: true,
        })?;
        Ok(())
    }

    /// Runs the preprocessor loop until either an external read effect is needed
    /// ([`FrontState::Reading`]) or all root headers are finished ([`FrontState::Done`]).
    fn run_until_wait(&mut self) -> Result<(), PpError> using alloc: Alloc<'_> {
        loop {
            if self.frames.is_empty() {
                if at(self.next_root_header) < self.root_headers.len() {
                    let idx = self.next_root_header;
                    self.next_root_header = idx.checked_add(1).ok_or(SourceError::TooManyFiles)?;
                    self.request_root_header(idx)?;
                    self.state = FrontState::Reading;
                    return Ok(());
                }
                self.state = FrontState::Done;
                return Ok(());
            }

            let step_action = self.process_current_frame()?;
            match step_action {
                FrameStep::Continue => {}
                FrameStep::YieldRead => {
                    self.state = FrontState::Reading;
                    return Ok(());
                }
                FrameStep::FinishedFrame => {
                    let frame = self.frames.pop().ok_or(PpError::OutOfState { state: self.state })?;
                    let cond_base = at(frame.cond_base);
                    let guard = frame.guard;
                    let digest = frame.path_digest;
                    if let Some(open) = self.cond_stack.get(cond_base) {
                        let span = self.sources.map_span(frame.header, open.open_start, open.open_end);
                        return Err(PpError::UnterminatedConditional { span });
                    }
                    if let GuardDetect::Closed { guard } = guard {
                        self.record_include_guard(digest, guard)?;
                    }
                }
            }
        }
    }

    fn request_root_header(&mut self, index: u32) -> Result<(), PpError> using alloc: Alloc<'_> {
        self.reads_left = self.reads_left.checked_sub(1).ok_or(SourceError::TooManyFiles)?;
        self.pending.clear();
        let name = self.root_headers.get(at(index)).ok_or(PlaceError::Empty)?;
        let path = RelPath::new(name)?;
        self.pending.name.try_push_str(path.as_str())?;
        self.pending.push_dir(Dir { root: Root::Package, path: None })?;
        self.pending.kind = PendingKind::RootHeader { index };
        Ok(())
    }

    /// Feature-test operators have special operand expansion rules but are
    /// visible to both defined(...) and the conditional directives.
    fn is_defined(&self, sym: Sym) -> bool {
        self.macros.is_defined(sym) || [
            self.sym_has_include, self.sym_has_include_next, self.sym_has_builtin,
            self.sym_has_attribute, self.sym_has_feature, self.sym_has_extension,
        ].contains(&sym)
    }

    fn is_active_branch(&self) -> bool {
        self.cond_stack.last().map_or(true, CondFrame::active)
    }

    fn current_frame_mut(&mut self) -> Option<&mut IncludeFrame> {
        let index = self.frames.len().checked_sub(1)?;
        self.frames.get_mut_at(index)
    }

    fn current_file_cond_depth(&self) -> usize {
        let base = self.frames.last().map_or(0, |f| f.cond_base);
        self.cond_stack.len().saturating_sub(at(base))
    }

    fn process_current_frame(&mut self) -> Result<FrameStep, PpError> using alloc: Alloc<'_> {
        loop {
            let (header, start_pos, at_line_start) = {
                let f = self.frames.last().ok_or(PpError::OutOfState { state: self.state })?;
                (f.header, f.pos, f.at_line_start)
            };

            let (rt, next_pos, next_line_start) = {
                let sf = self.sources.get(header).ok_or(PpError::OutOfState { state: self.state })?;
                let mut lex =
                    resume_lexer(sf.spliced_bytes(), start_pos, at_line_start, self.dialect, self.lang)?;
                let tok = lex.next_token();
                let next_ls = tok.kind == TokenKind::Newline;
                (tok, lex.offset(), next_ls)
            };

            if rt.kind == TokenKind::Eof {
                return Ok(FrameStep::FinishedFrame);
            }

            // Advance frame cursor immediately.
            if let Some(f) = self.current_frame_mut() {
                f.pos = next_pos;
                f.at_line_start = next_line_start;
            }

            if rt.kind == TokenKind::Newline {
                continue;
            }

            // Directive line: `#` at start of logical line.
            if rt.kind == TokenKind::Hash && rt.flags.contains(TokenFlags::START_OF_LINE) {
                let line_start_offset = start_pos;
                let action = self.handle_directive(header, rt, line_start_offset)?;
                match action {
                    FrameStep::Continue => continue,
                    FrameStep::YieldRead | FrameStep::FinishedFrame => return Ok(action),
                }
            }

            // If inside an inactive `#if` branch, discard non-directive tokens fast.
            if !self.is_active_branch() {
                if rt.flags.contains(TokenFlags::INCOMPLETE) {
                    return Err(PpError::UnterminatedToken {
                        span: self.sources.map_span(header, rt.start, rt.end()),
                    });
                }
                continue;
            }

            // Any real token outside the `#ifndef GUARD` block invalidates include-guard detection.
            if let Some(f) = self.current_frame_mut() {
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
            let pp_tok = self.materialize_raw_token(header, rt)?;
            if pp_tok.kind == TokenKind::Ident
                && !pp_tok.flags.contains(TokenFlags::DISABLE_EXPAND)
                && self.macros.is_defined(pp_tok.sym)
            {
                let mut stream = LinearGuard::new(
                    CompactVec::new(),
                    move |v: CompactVec<ExpToken>| v.drop_with(alloc),
                );
                stream.try_push(ExpToken { tok: pp_tok, hide: HideSetId::EMPTY })?;
                self.expand_top_level(header, &mut stream)?;
                if stream.len() > MAX_EXPANDED_TOKENS.saturating_sub(self.output.len()) {
                    return Err(PpError::ExpansionLimitExceeded { span: pp_tok.span });
                }
                for et in stream.as_slice() {
                    self.output.try_push(et.tok)?;
                }
            } else {
                if self.output.len() >= MAX_EXPANDED_TOKENS {
                    return Err(PpError::ExpansionLimitExceeded { span: pp_tok.span });
                }
                self.output.try_push(pp_tok)?;
            }
        }
    }

    /// Reads the rest of the current logical line (up to `Newline` or `Eof`) into `out`.
    fn read_directive_line(
        &mut self,
        header: HeaderId,
        out: &mut CompactVec<PpToken>,
    ) -> Result<(), PpError> using alloc: Alloc<'_> {
        loop {
            let (pos, at_ls) = {
                let f = self.frames.last().ok_or(PpError::OutOfState { state: self.state })?;
                (f.pos, f.at_line_start)
            };
            let (rt, next_pos, next_ls) = {
                let sf = self.sources.get(header).ok_or(PpError::OutOfState { state: self.state })?;
                let mut lex = resume_lexer(sf.spliced_bytes(), pos, at_ls, self.dialect, self.lang)?;
                let tok = lex.next_token();
                (tok, lex.offset(), tok.kind == TokenKind::Newline)
            };
            if let Some(f) = self.current_frame_mut() {
                f.pos = next_pos;
                f.at_line_start = next_ls;
            }
            if rt.kind == TokenKind::Newline || rt.kind == TokenKind::Eof {
                break;
            }
            let tok = self.materialize_raw_token(header, rt)?;
            if out.len() >= MAX_DIRECTIVE_TOKENS {
                return Err(PpError::InputLimitExceeded { span: tok.span });
            }
            out.try_push(tok)?;
        }
        Ok(())
    }

    fn handle_directive(
        &mut self,
        header: HeaderId,
        hash_rt: RawToken,
        line_start_offset: u32,
    ) -> Result<FrameStep, PpError> using alloc: Alloc<'_> {
        let hash_span = self.sources.map_span(header, hash_rt.start, hash_rt.end());

        // Peek directive name token.
        let (pos, at_ls) = {
            let f = self.frames.last().ok_or(PpError::OutOfState { state: self.state })?;
            (f.pos, f.at_line_start)
        };
        let (dir_rt, next_pos, next_ls) = {
            let sf = self.sources.get(header).ok_or(PpError::OutOfState { state: self.state })?;
            let mut lex = resume_lexer(sf.spliced_bytes(), pos, at_ls, self.dialect, self.lang)?;
            let tok = lex.next_token();
            (tok, lex.offset(), tok.kind == TokenKind::Newline)
        };
        if let Some(f) = self.current_frame_mut() {
            f.pos = next_pos;
            f.at_line_start = next_ls;
        }

        // Null directive (`#` followed by newline/EOF).
        if dir_rt.kind == TokenKind::Newline || dir_rt.kind == TokenKind::Eof {
            return Ok(FrameStep::Continue);
        }

        let dir_tok = self.materialize_raw_token(header, dir_rt)?;
        if dir_tok.kind != TokenKind::Ident {
            if self.is_active_branch() {
                return Err(PpError::MalformedDirective { span: dir_tok.span });
            }
            let mut rest = LinearGuard::new(
                CompactVec::new(),
                move |v: CompactVec<PpToken>| v.drop_with(alloc),
            );
            self.read_directive_line(header, &mut rest)?;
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

        // A guard must enclose the entire file. Even an inactive trailing #if
        // can produce tokens on the next inclusion, and pragmas can change ABI.
        let cond_depth = self.current_file_cond_depth();
        if let Some(f) = self.current_frame_mut() {
            let invalid = match f.guard {
                GuardDetect::Initial => !matches!(dir_kind, DirKind::If | DirKind::Ifndef),
                GuardDetect::SawIfndef { .. } => dir_kind != DirKind::Define,
                GuardDetect::Active { .. } => cond_depth == 1 && matches!(
                    dir_kind,
                    DirKind::Elif | DirKind::Elifdef | DirKind::Elifndef | DirKind::Else
                ),
                GuardDetect::Closed { .. } => true,
                GuardDetect::Invalid => false,
            };
            if invalid {
                f.guard = GuardDetect::Invalid;
            }
        }

        // Conditional directives are processed even inside inactive branches.
        match dir_kind {
            DirKind::If | DirKind::Ifdef | DirKind::Ifndef => {
                let mut rest = LinearGuard::new(
                    CompactVec::new(),
                    move |v: CompactVec<PpToken>| v.drop_with(alloc),
                );
                self.read_directive_line(header, &mut rest)?;
                let parent_active = self.is_active_branch();
                if cond_depth >= MAX_COND_DEPTH {
                    return Err(PpError::CondDepthExceeded { span: hash_span });
                }

                // Check for classic include-guard opening (`#ifndef G` or `#if !defined(G)`).
                if parent_active
                    && cond_depth == 0
                    && self.frames.last().is_some_and(|f| matches!(f.guard, GuardDetect::Initial))
                {
                    let detected_guard = if dir_kind == DirKind::If {
                        self.detect_if_not_defined_guard(rest.as_slice())
                    } else if let [tok] = rest.as_slice() {
                        (tok.kind == TokenKind::Ident).then_some(tok.sym)
                    } else {
                        None
                    };
                    if let Some(f) = self.current_frame_mut() {
                        if let Some(guard) = detected_guard {
                            f.guard = GuardDetect::SawIfndef { guard };
                        } else {
                            f.guard = GuardDetect::Invalid;
                        }
                    }
                }

                let branch = if !parent_active {
                    CondBranch::Skipped
                } else if dir_kind == DirKind::If {
                    match self.eval_if_tokens(header, hash_span, rest.as_slice(), line_start_offset)? {
                        IfEvalOutcome::Value(v) => CondBranch::evaluated(v.is_truthy()),
                        IfEvalOutcome::NeedRead => return Ok(FrameStep::YieldRead),
                    }
                } else {
                    let [tok] = rest.as_slice() else {
                        return Err(PpError::MalformedDirective { span: hash_span });
                    };
                    if tok.kind != TokenKind::Ident {
                        return Err(PpError::MalformedDirective { span: tok.span });
                    }
                    CondBranch::evaluated(self.is_defined(tok.sym) == (dir_kind == DirKind::Ifdef))
                };
                self.cond_stack.try_push(CondFrame {
                    open_start: hash_rt.start,
                    open_end: hash_rt.end(),
                    branch,
                })?;
                return Ok(FrameStep::Continue);
            }
            DirKind::Elif | DirKind::Elifdef | DirKind::Elifndef => {
                let mut rest = LinearGuard::new(
                    CompactVec::new(),
                    move |v: CompactVec<PpToken>| v.drop_with(alloc),
                );
                self.read_directive_line(header, &mut rest)?;
                let base = self.frames.last().map_or(0, |f| at(f.cond_base));
                if self.cond_stack.len() <= base {
                    return Err(PpError::UnexpectedDirective { span: hash_span });
                }
                let top = *self.cond_stack.last().ok_or(PpError::UnexpectedDirective { span: hash_span })?;
                let should_eval = match top.branch {
                    CondBranch::Waiting => true,
                    CondBranch::Active | CondBranch::Skipped => false,
                    CondBranch::Else { .. } => return Err(PpError::UnexpectedDirective { span: hash_span }),
                };
                let branch = if !should_eval {
                    CondBranch::Skipped
                } else if dir_kind == DirKind::Elif {
                    match self.eval_if_tokens(header, hash_span, rest.as_slice(), line_start_offset)? {
                        IfEvalOutcome::Value(v) => CondBranch::evaluated(v.is_truthy()),
                        IfEvalOutcome::NeedRead => return Ok(FrameStep::YieldRead),
                    }
                } else {
                    let [tok] = rest.as_slice() else {
                        return Err(PpError::MalformedDirective { span: hash_span });
                    };
                    if tok.kind != TokenKind::Ident {
                        return Err(PpError::MalformedDirective { span: tok.span });
                    }
                    CondBranch::evaluated(self.is_defined(tok.sym) == (dir_kind == DirKind::Elifdef))
                };
                let c = self.cond_stack.last_mut().ok_or(PpError::UnexpectedDirective { span: hash_span })?;
                c.branch = branch;
                return Ok(FrameStep::Continue);
            }
            DirKind::Else => {
                let mut rest = LinearGuard::new(
                    CompactVec::new(),
                    move |v: CompactVec<PpToken>| v.drop_with(alloc),
                );
                self.read_directive_line(header, &mut rest)?;
                let base = self.frames.last().map_or(0, |f| at(f.cond_base));
                if self.cond_stack.len() <= base {
                    return Err(PpError::UnexpectedDirective { span: hash_span });
                }
                let (c, outer) = self.cond_stack.as_mut_slice().split_last_mut()
                    .ok_or(PpError::UnexpectedDirective { span: hash_span })?;
                if outer.last().map_or(true, CondFrame::active) {
                    if let Some(tok) = rest.first() {
                        return Err(PpError::MalformedDirective { span: tok.span });
                    }
                }
                if matches!(c.branch, CondBranch::Else { .. }) {
                    return Err(PpError::UnexpectedDirective { span: hash_span });
                }
                c.branch = CondBranch::Else { active: c.branch == CondBranch::Waiting };
                return Ok(FrameStep::Continue);
            }
            DirKind::Endif => {
                let mut rest = LinearGuard::new(
                    CompactVec::new(),
                    move |v: CompactVec<PpToken>| v.drop_with(alloc),
                );
                self.read_directive_line(header, &mut rest)?;
                let base = self.frames.last().map_or(0, |f| at(f.cond_base));
                if self.cond_stack.len() <= base {
                    return Err(PpError::UnexpectedDirective { span: hash_span });
                }
                let (_, outer) = self.cond_stack.as_slice().split_last()
                    .ok_or(PpError::UnexpectedDirective { span: hash_span })?;
                if outer.last().map_or(true, CondFrame::active) {
                    if let Some(tok) = rest.first() {
                        return Err(PpError::MalformedDirective { span: tok.span });
                    }
                }
                self.cond_stack.pop();
                if cond_depth == 1 {
                    if let Some(f) = self.current_frame_mut() {
                        if let GuardDetect::Active { guard } = f.guard {
                            f.guard = GuardDetect::Closed { guard };
                        }
                    }
                }
                return Ok(FrameStep::Continue);
            }
            DirKind::Define | DirKind::Undef | DirKind::Include | DirKind::IncludeNext
            | DirKind::Pragma | DirKind::Error | DirKind::Warning | DirKind::Line
            | DirKind::Unknown => {}
        }

        // Skip all non-conditional directives inside inactive branches.
        if !self.is_active_branch() {
            let mut rest = LinearGuard::new(
                CompactVec::new(),
                move |v: CompactVec<PpToken>| v.drop_with(alloc),
            );
            self.read_directive_line(header, &mut rest)?;
            return Ok(FrameStep::Continue);
        }

        // Handle active non-conditional directives.
        match dir_kind {
            DirKind::Define => {
                self.handle_define(header, hash_span)?;
                Ok(FrameStep::Continue)
            }
            DirKind::Undef => {
                let mut rest = LinearGuard::new(
                    CompactVec::new(),
                    move |v: CompactVec<PpToken>| v.drop_with(alloc),
                );
                self.read_directive_line(header, &mut rest)?;
                let [name_tok] = rest.as_slice() else {
                    return Err(PpError::MalformedDirective { span: hash_span });
                };
                if name_tok.kind != TokenKind::Ident || name_tok.sym == self.sym_defined {
                    return Err(PpError::MalformedDirective { span: name_tok.span });
                }
                self.macros.undef(name_tok.sym);
                Ok(FrameStep::Continue)
            }
            DirKind::Include | DirKind::IncludeNext => {
                let is_next = matches!(dir_kind, DirKind::IncludeNext);
                self.handle_include(header, hash_span, is_next)
            }
            DirKind::Pragma => {
                let mut rest = LinearGuard::new(
                    CompactVec::new(),
                    move |v: CompactVec<PpToken>| v.drop_with(alloc),
                );
                self.read_directive_line(header, &mut rest)?;
                self.handle_pragma(hash_span, rest.as_slice())?;
                Ok(FrameStep::Continue)
            }
            DirKind::Error => {
                let mut rest = LinearGuard::new(
                    CompactVec::new(),
                    move |v: CompactVec<PpToken>| v.drop_with(alloc),
                );
                self.read_directive_line(header, &mut rest)?;
                let msg = self.stringify_raw_slice(rest.as_slice())?;
                Err(PpError::ErrorDirective { span: hash_span, message: msg })
            }
            DirKind::Warning => {
                let mut rest = LinearGuard::new(
                    CompactVec::new(),
                    move |v: CompactVec<PpToken>| v.drop_with(alloc),
                );
                self.read_directive_line(header, &mut rest)?;
                let msg = self.stringify_raw_slice(rest.as_slice())?;
                self.warnings.try_push(PpWarning { span: hash_span, message: msg })?;
                Ok(FrameStep::Continue)
            }
            DirKind::Line => {
                let mut rest = LinearGuard::new(
                    CompactVec::new(),
                    move |v: CompactVec<PpToken>| v.drop_with(alloc),
                );
                self.read_directive_line(header, &mut rest)?;
                let mut expanded = LinearGuard::new(
                    CompactVec::new(),
                    move |v: CompactVec<ExpToken>| v.drop_with(alloc),
                );
                for &tok in rest.as_slice() {
                    expanded.try_push(ExpToken { tok, hide: HideSetId::EMPTY })?;
                }
                self.expand_token_list(header, &mut expanded)?;
                let malformed = || PpError::MalformedDirective { span: hash_span };
                let first = expanded.first().ok_or_else(malformed)?.tok;
                let filename = expanded.get(1).map(|t| t.tok);
                if expanded.len() > 2 || filename.is_some_and(|tok| tok.kind != TokenKind::StrLit) {
                    return Err(malformed());
                }
                // #line takes decimal digits even with a leading zero, and no integer suffix.
                let bytes = self.interner.get_bytes(first.sym);
                if first.kind != TokenKind::Number || !bytes.iter().all(u8::is_ascii_digit) {
                    return Err(malformed());
                }
                let line_no = bytes.iter().try_fold(0i32, |n, &d| {
                    n.checked_mul(10)?.checked_add(i32::from(d - b'0'))
                }).ok_or_else(malformed)?;
                if line_no == 0 {
                    return Err(malformed());
                }
                // A spliced directive can end several physical lines after its '#'.
                let state_error = PpError::OutOfState { state: self.state };
                let end = self.frames.last().ok_or(state_error)?.pos.saturating_sub(1);
                let phys = i64::from(self.sources.get(header).ok_or(state_error)?.logical_line(end));
                let Ok(delta) = i32::try_from(i64::from(line_no) - (phys + 1)) else {
                    return Err(malformed());
                };
                if let Some(f) = self.current_frame_mut() {
                    f.line_delta = delta;
                    if let Some(tok) = filename {
                        f.line_file = tok.sym;
                    }
                }
                Ok(FrameStep::Continue)
            }
            DirKind::Unknown => Err(PpError::MalformedDirective { span: dir_tok.span }),
            DirKind::If
            | DirKind::Ifdef
            | DirKind::Ifndef
            | DirKind::Elif
            | DirKind::Elifdef
            | DirKind::Elifndef
            | DirKind::Else
            | DirKind::Endif => Err(PpError::UnexpectedDirective { span: hash_span }),
        }
    }

    fn detect_if_not_defined_guard(&self, toks: &[PpToken]) -> Option<Sym> {
        // Matches `!defined NAME` or `!defined(NAME)`.
        let [bang, defined, args @ ..] = toks else { return None };
        let name = if let [name] = args {
            name
        } else {
            let [left, name, right] = args else { return None };
            if left.kind != TokenKind::LParen || right.kind != TokenKind::RParen {
                return None;
            }
            name
        };
        (bang.kind == TokenKind::Bang
            && defined.kind == TokenKind::Ident
            && defined.sym == self.sym_defined
            && name.kind == TokenKind::Ident).then_some(name.sym)
    }

    fn handle_define(
        &mut self,
        header: HeaderId,
        hash_span: Span,
    ) -> Result<(), PpError> using alloc: Alloc<'_> {
        let mut line = LinearGuard::new(
            CompactVec::new(),
            move |v: CompactVec<PpToken>| v.drop_with(alloc),
        );
        self.read_directive_line(header, &mut line)?;
        let Some(&name_tok) = line.first() else {
            return Err(PpError::MalformedDirective { span: hash_span });
        };
        if name_tok.kind != TokenKind::Ident || name_tok.sym == self.sym_defined {
            return Err(PpError::MalformedDirective { span: name_tok.span });
        }

        // Update include-guard detector if this `#define` defines the guard macro.
        if let Some(f) = self.current_frame_mut() {
            match f.guard {
                GuardDetect::SawIfndef { guard } if guard == name_tok.sym => {
                    f.guard = GuardDetect::Active { guard };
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
            CompactVec::new(),
            move |v: CompactVec<Sym>| v.drop_with(alloc),
        );
        let mut variadic: Option<Sym> = None;

        if line.get(idx).is_some_and(|t| {
            t.kind == TokenKind::LParen && !t.flags.contains(TokenFlags::LEADING_SPACE)
        }) {
            is_fn = true;
            idx += 1;
            let mut closed = false;
            if line.get(idx).is_some_and(|t| t.kind == TokenKind::RParen) {
                idx += 1;
                closed = true;
            } else {
                while let Some(&t) = line.get(idx) {
                    if params.len() >= MAX_MACRO_ARGS {
                        return Err(PpError::ExpansionLimitExceeded { span: t.span });
                    }
                    if t.kind == TokenKind::Ellipsis {
                        variadic = Some(self.sym_va_args);
                        idx += 1;
                        if line.get(idx).is_some_and(|t| t.kind == TokenKind::RParen) {
                            idx += 1;
                            closed = true;
                        }
                        break;
                    } else if t.kind == TokenKind::Ident {
                        if t.sym == self.sym_va_args || params.as_slice().contains(&t.sym) {
                            return Err(PpError::MalformedDirective { span: t.span });
                        }
                        idx += 1;
                        // GNU named variadic: `args...`
                        if line.get(idx).is_some_and(|t| t.kind == TokenKind::Ellipsis) {
                            if self.lang == Lang::C && !self.gnu_extensions() {
                                return Err(PpError::MalformedDirective { span: t.span });
                            }
                            variadic = Some(t.sym);
                            idx += 1;
                            if line.get(idx).is_some_and(|t| t.kind == TokenKind::RParen) {
                                idx += 1;
                                closed = true;
                            }
                            break;
                        }
                        params.try_push(t.sym)?;
                        if line.get(idx).is_some_and(|t| t.kind == TokenKind::Comma) {
                            idx += 1;
                        } else if line.get(idx).is_some_and(|t| t.kind == TokenKind::RParen) {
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
            CompactVec::new(),
            move |v: CompactVec<PpToken>| v.drop_with(alloc),
        );
        let replacement = line.as_slice().get(idx..)
            .ok_or(PpError::MalformedDirective { span: hash_span })?;
        for (k, &tok) in replacement.iter().enumerate() {
            if is_fn && tok.kind == TokenKind::Hash
                && !replacement.get(k + 1).is_some_and(|target| {
                    target.kind == TokenKind::Ident
                        && (Some(target.sym) == variadic || params.as_slice().contains(&target.sym))
                })
            {
                return Err(PpError::MalformedDirective { span: tok.span });
            }
            if tok.kind == TokenKind::HashHash
                && (k == 0 || k + 1 == replacement.len()
                    || body.last().is_some_and(|t| t.kind == TokenKind::HashHash))
            {
                return Err(PpError::MalformedDirective { span: tok.span });
            }
            if variadic.is_some() && tok.kind == TokenKind::Ident && tok.sym == self.sym_va_opt
                && replacement.get(k + 1).map(|t| t.kind) != Some(TokenKind::LParen)
            {
                return Err(PpError::MalformedDirective { span: tok.span });
            }
            let mut t = tok;
            t.flags = t.flags.without(TokenFlags::START_OF_LINE);
            if k == 0 {
                t.flags = t.flags.without(TokenFlags::LEADING_SPACE);
            }
            body.try_push(t)?;
        }

        self.macros.define(
            name_tok.sym,
            name_tok.span,
            is_fn,
            params.as_slice(),
            variadic,
            body.as_slice(),
        )?;
        Ok(())
    }

    fn handle_include(
        &mut self,
        header: HeaderId,
        hash_span: Span,
        is_next: bool,
    ) -> Result<FrameStep, PpError> using alloc: Alloc<'_> {
        // First lex using header-name mode so `<foo/bar.h>` or `"foo.h"` lexes as one token.
        let (pos, at_ls) = {
            let f = self.frames.last().ok_or(PpError::OutOfState { state: self.state })?;
            (f.pos, f.at_line_start)
        };
        let (first_rt, next_pos, next_ls) = {
            let sf = self.sources.get(header).ok_or(PpError::OutOfState { state: self.state })?;
            let mut lex = resume_lexer(sf.spliced_bytes(), pos, at_ls, self.dialect, self.lang)?;
            let tok = lex.next_header_name();
            (tok, lex.offset(), tok.kind == TokenKind::Newline)
        };
        if let Some(f) = self.current_frame_mut() {
            f.pos = next_pos;
            f.at_line_start = next_ls;
        }
        if first_rt.kind == TokenKind::Newline || first_rt.kind == TokenKind::Eof {
            return Err(PpError::MalformedDirective { span: hash_span });
        }

        let first_tok = self.materialize_raw_token(header, first_rt)?;
        let mut rest = LinearGuard::new(
            CompactVec::new(),
            move |v: CompactVec<PpToken>| v.drop_with(alloc),
        );
        self.read_directive_line(header, &mut rest)?;

        let mut header_name_buf = LinearGuard::new(
            CompactString::new(),
            move |s: CompactString| s.drop_with(alloc),
        );
        let angled: bool;
        if first_tok.kind == TokenKind::HeaderNameAngle || first_tok.kind == TokenKind::HeaderNameQuote
        {
            if let Some(extra) = rest.as_slice().first() {
                return Err(PpError::MalformedDirective { span: extra.span });
            }
            angled = first_tok.kind == TokenKind::HeaderNameAngle;
            let inner = self.interner.get_str(first_tok.sym)
                .and_then(|raw| raw.get(1..raw.len().saturating_sub(1)))
                .ok_or(PpError::MalformedDirective { span: first_tok.span })?;
            header_name_buf.try_push_str(inner)?;
        } else {
            // Computed include: macro-expand the line!
            let mut exp = LinearGuard::new(
                CompactVec::new(),
                move |v: CompactVec<ExpToken>| v.drop_with(alloc),
            );
            exp.try_push(ExpToken { tok: first_tok, hide: HideSetId::EMPTY })?;
            for &t in rest.as_slice() {
                exp.try_push(ExpToken { tok: t, hide: HideSetId::EMPTY })?;
            }
            self.expand_token_list(header, &mut exp)?;
            let parsed = self.extract_header_from_expanded(exp.as_slice(), &mut header_name_buf)?;
            angled = parsed.ok_or(PpError::MalformedDirective { span: hash_span })?;
        }

        // Normalize `./` segments while rejecting escapes above root.
        let mut norm_name = LinearGuard::new(
            CompactString::new(),
            move |s: CompactString| s.drop_with(alloc),
        );
        let path = normalize_include_name(header_name_buf.as_str(), &mut norm_name)?;
        let lookup_key = self.include_lookup_key(path, angled, is_next)?;

        // If we already resolved this exact lookup key and the target is `#pragma once` or its
        // include-guard macro is still defined, skip without re-reading!
        if let Some(resolved_digest) = self.lookup_resolved_include(lookup_key) {
            if self.is_skipped_by_once_or_guard(resolved_digest) {
                return Ok(FrameStep::Continue);
            }
        }

        // Populate pending search request.
        self.prepare_include_search(
            path,
            angled,
            is_next,
            PendingKind::Include { span: hash_span, angled, is_next, key: lookup_key },
        )?;
        Ok(FrameStep::YieldRead)
    }

    fn prepare_include_search(
        &mut self,
        path: RelPath<'_>,
        angled: bool,
        is_next: bool,
        kind: PendingKind,
    ) -> Result<(), PpError> using alloc: Alloc<'_> {
        self.reads_left = self.reads_left.checked_sub(1).ok_or(SourceError::TooManyFiles)?;
        let name = path.as_str();
        let limit = PpError::InputLimitExceeded { span: Span::SYNTHETIC };
        self.input_bytes_left = self.input_bytes_left.checked_sub(name.len()).ok_or(limit)?;
        self.pending.clear();
        self.pending.name.try_push_str(name)?;
        self.pending.kind = kind;

        // Charge only the directory bytes actually copied on this search.
        let start_inc = if is_next {
            match self.frames.last().and_then(|f| f.search_slot) {
                None => 0,
                Some(u32::MAX) => return Ok(()), // past Shelf
                Some(i) => at(i).checked_add(1).ok_or(limit)?,
            }
        } else {
            if !angled {
                let (root, dir) = match self.frames.last() {
                    Some(frame) => frame.directory(&self.sources, self.state)?,
                    None => (Root::Package, ""),
                };
                self.input_bytes_left = self.input_bytes_left.checked_sub(dir.len()).ok_or(limit)?;
                let path = if dir.is_empty() { None } else { Some(RelPath::new(dir)?) };
                self.pending.push_dir(Dir { root, path })?;
            }
            0
        };
        for i in start_inc..self.include_dirs.len() {
            let dir = self.include_dirs.get(i).ok_or(PpError::OutOfState { state: self.state })?;
            self.input_bytes_left = self.input_bytes_left.checked_sub(dir.len()).ok_or(limit)?;
            self.pending.push_dir(Dir { root: Root::Package, path: Some(RelPath::new(dir)?) })?;
        }
        self.pending.push_dir(Dir { root: Root::Shelf, path: None })?;
        Ok(())
    }

    fn compute_frame_search_slot(
        &self,
        angled: bool,
        is_next: bool,
        slot: usize,
    ) -> Result<Option<u32>, PpError> {
        let offset = if is_next {
            let start = match self.frames.last().and_then(|f| f.search_slot) {
                None => 0,
                Some(u32::MAX) => return Ok(Some(u32::MAX)),
                Some(i) => at(i) + 1,
            };
            start.checked_add(slot).ok_or(PpError::OutOfState { state: self.state })?
        } else if angled {
            slot
        } else if let Some(dir) = slot.checked_sub(1) {
            dir
        } else {
            return Ok(None);
        };
        if offset >= self.include_dirs.len() {
            return Ok(Some(u32::MAX));
        }
        let index = u32::try_from(offset).map_err(|cause| PpError::DirectoryOffset { offset, cause })?;
        if index == u32::MAX {
            return Err(PpError::OutOfState { state: self.state });
        }
        Ok(Some(index))
    }

    fn include_lookup_key(&self, path: RelPath<'_>, angled: bool, is_next: bool) -> Result<ContentId, PpError> {
        let mut h = blaze_ids::Hasher::new("blaze-c-front include key");
        h.update(&[u8::from(angled), u8::from(is_next)]);
        if let Some(f) = self.frames.last() {
            if !angled {
                let (root, dir) = f.directory(&self.sources, self.state)?;
                h.update(&[root.byte()]);
                h.part(dir.as_bytes());
            }
            if is_next {
                // None starts at the first include directory. Some(u32::MAX)
                // is already on the shelf, with no directories left to search.
                h.update(&[u8::from(f.search_slot.is_some())]);
                if let Some(slot) = f.search_slot {
                    h.update(&slot.to_le_bytes());
                }
            }
        }
        h.part(path.as_str().as_bytes());
        Ok(h.finish())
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

    fn record_include_guard(
        &mut self,
        digest: ContentId,
        guard: Sym,
    ) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        for entry in self.include_guards.as_mut_slice() {
            if entry.path_digest == digest {
                entry.guard = guard;
                return Ok(());
            }
        }
        self.include_guards
            .try_push(IncludeGuardEntry { path_digest: digest, guard })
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

    fn record_resolved_include(
        &mut self,
        key: ContentId,
        path_digest: ContentId,
    ) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        for entry in self.resolved_includes.as_mut_slice() {
            if entry.key == key {
                entry.path_digest = path_digest;
                return Ok(());
            }
        }
        self.resolved_includes
            .try_push(ResolvedInclude { key, path_digest })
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

    fn record_has_include(
        &mut self,
        key: ContentId,
        present: bool,
    ) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        for entry in self.has_include_cache.as_mut_slice() {
            if entry.key == key {
                entry.present = present;
                return Ok(());
            }
        }
        self.has_include_cache
            .try_push(HasIncludeEntry { key, present })
            .map_err(|r| r.why)
    }

    fn handle_pragma(
        &mut self,
        hash_span: Span,
        tokens: &[PpToken],
    ) -> Result<(), PpError> using alloc: Alloc<'_> {
        let Some((&first, rest)) = tokens.split_first() else {
            return Ok(());
        };
        if first.kind != TokenKind::Ident {
            return Ok(());
        }
        if first.sym == self.sym_once {
            if let Some(f) = self.frames.last() {
                let d = f.path_digest;
                if !self.pragma_once.as_slice().contains(&d) {
                    self.pragma_once.try_push(d)?;
                }
            }
            return Ok(());
        }
        if first.sym == self.sym_pack {
            return self.handle_pragma_pack(hash_span, rest);
        }
        Ok(())
    }

    /// Handles `#pragma pack(...)`:
    /// - `#pragma pack()` -> reset to default (`None`)
    /// - `#pragma pack(n)` -> set to `Some(n)`
    /// - `#pragma pack(push)` / `push, n` / `push, id` / `push, id, n`
    /// - `#pragma pack(pop)` / `pop, n` / `pop, id` / `pop, id, n`
    fn handle_pragma_pack(
        &mut self,
        span: Span,
        tokens: &[PpToken],
    ) -> Result<(), PpError> using alloc: Alloc<'_> {
        let [open, inner @ .., close] = tokens else {
            return Err(PpError::MalformedDirective { span });
        };
        if open.kind != TokenKind::LParen || close.kind != TokenKind::RParen {
            return Err(PpError::MalformedDirective { span });
        }
        if inner.is_empty() {
            self.set_pack(None)?;
            return Ok(());
        }

        // Macro-expand inner tokens (common in MSVC/GCC headers: `#pragma pack(MY_PACK)`).
        let header = self.frames.last().map_or(HeaderId(NONE), |f| f.header);
        let mut exp = LinearGuard::new(
            CompactVec::new(),
            move |v: CompactVec<ExpToken>| v.drop_with(alloc),
        );
        for &t in inner {
            exp.try_push(ExpToken { tok: t, hide: HideSetId::EMPTY })?;
        }
        self.expand_token_list(header, &mut exp)?;
        let Some((head, tail)) = exp.as_slice().split_first() else {
            self.set_pack(None)?;
            return Ok(());
        };

        let first = head.tok;
        if first.kind == TokenKind::Number {
            if let Some(extra) = tail.first() {
                return Err(PpError::MalformedDirective { span: extra.tok.span });
            }
            let n = self.parse_pack_num(first)?;
            self.set_pack(n)?;
            return Ok(());
        }

        if first.kind != TokenKind::Ident || (first.sym != self.sym_push && first.sym != self.sym_pop) {
            return Err(PpError::MalformedDirective { span: first.span });
        }
        // Both stack operations take [, id] [, alignment]. Validate the whole
        // argument list before changing the stack or emitting a pack event.
        let mut id = Sym::NONE;
        let mut override_pack = None;
        let mut rest = tail.iter();
        while let Some(separator) = rest.next() {
            if separator.tok.kind != TokenKind::Comma {
                return Err(PpError::MalformedDirective { span: separator.tok.span });
            }
            let t = rest.next().ok_or(PpError::MalformedDirective { span: separator.tok.span })?.tok;
            if t.kind == TokenKind::Ident && id.is_none() && override_pack.is_none() {
                id = t.sym;
            } else if t.kind == TokenKind::Number && override_pack.is_none() {
                override_pack = Some(self.parse_pack_num(t)?);
            } else {
                return Err(PpError::MalformedDirective { span: t.span });
            }
        }

        if first.sym == self.sym_push {
            if self.pack_stack.len() >= MAX_PACK_STACK {
                return Err(PpError::PackStackOverflow { span });
            }
            // parse_pack_num normalizes zero to natural alignment (None).
            let pack = self.current_pack.and_then(NonZeroU32::new);
            self.pack_stack.try_push(PackEntry { id, pack })?;
            if let Some(p) = override_pack {
                self.set_pack(p)?;
            }
        } else {
            let mut restored = self.current_pack;
            if !id.is_none() {
                // Pop until matching `id` (if found).
                let found = self.pack_stack.as_slice().iter().enumerate().rfind(|(_, e)| e.id == id);
                if let Some((pos, entry)) = found {
                    restored = entry.pack.map(NonZeroU32::get);
                    while self.pack_stack.len() > pos {
                        self.pack_stack.pop();
                    }
                }
            } else if let Some(entry) = self.pack_stack.pop() {
                restored = entry.pack.map(NonZeroU32::get);
            }
            let final_pack = override_pack.unwrap_or(restored);
            self.set_pack(final_pack)?;
        }
        Ok(())
    }

    fn parse_pack_num(&self, tok: PpToken) -> Result<Option<u32>, PpError> {
        let Some(literal) = self.integer_literal(tok) else {
            return Err(PpError::MalformedDirective { span: tok.span });
        };
        let v = literal.bits;
        if v == 0 {
            return Ok(None);
        }
        let Ok(alignment @ (1 | 2 | 4 | 8 | 16)) = u32::try_from(v) else {
            return Err(PpError::InvalidPackAlignment { span: tok.span, value: v });
        };
        Ok(Some(alignment))
    }

    fn set_pack(&mut self, pack: Option<u32>) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        let token_index = compact_len(self.output.len(), "pragma pack token index")?;
        self.current_pack = pack;
        if let Some(last) = self.pack_events.last_mut().filter(|last| {
            last.token_index == token_index
        }) {
            last.pack = pack;
            return Ok(());
        }
        self.pack_events
            .try_push(PackEvent { token_index, pack })
            .map_err(|r| r.why)
    }

    // -----------------------------------------------------------------------------------------
    // Macro Expansion (Prosser hide-set blue-paint, `#`, `##`, `__VA_ARGS__`, `__VA_OPT__`)
    // -----------------------------------------------------------------------------------------

    /// Expands a top-level macro token in `stream`, pulling additional tokens from the active
    /// source file if a function-like macro invocation spans across lines.
    fn expand_top_level(
        &mut self,
        header: HeaderId,
        stream: &mut CompactVec<ExpToken>,
    ) -> Result<(), PpError> using alloc: Alloc<'_> {
        self.expand_loop(header, stream, true, 0)
    }

    /// Expands a self-contained token list (e.g., `#if` expression or computed `#include`).
    fn expand_token_list(
        &mut self,
        header: HeaderId,
        stream: &mut CompactVec<ExpToken>,
    ) -> Result<(), PpError> using alloc: Alloc<'_> {
        self.expand_loop(header, stream, false, 0)
    }

    fn charge(left: &mut usize, amount: usize, span: Span) -> Result<(), PpError> {
        *left = left.checked_sub(amount).ok_or(PpError::ExpansionLimitExceeded { span })?;
        Ok(())
    }

    fn expand_loop(
        &mut self,
        header: HeaderId,
        stream: &mut CompactVec<ExpToken>,
        can_pull_from_file: bool,
        depth: usize,
    ) -> Result<(), PpError> using alloc: Alloc<'_> {
        // Only the tokens of the current rescan and its argument scans carry hide IDs.
        if depth == 0 {
            self.hides.elems.clear();
            self.hides.ranges.clear();
        }
        let mut out = LinearGuard::new(
            CompactVec::new(),
            move |v: CompactVec<ExpToken>| v.drop_with(alloc),
        );
        // Reverse `stream` into a work stack so popping from the back is O(1).
        let mut pending = LinearGuard::new(
            CompactVec::try_with_capacity(stream.len())?,
            move |v: CompactVec<ExpToken>| v.drop_with(alloc),
        );
        while let Some(t) = stream.pop() {
            pending.try_push(t)?;
        }

        while let Some(mut cur) = pending.pop() {
            Self::charge(&mut self.expansion_left, 1, cur.tok.span)?;
            let bytes = self.token_text(cur.tok).len();
            Self::charge(&mut self.spelling_left, bytes, cur.tok.span)?;

            if cur.tok.kind != TokenKind::Ident || cur.tok.flags.contains(TokenFlags::DISABLE_EXPAND) {
                out.try_push(cur)?;
                continue;
            }

            let Some(def) = self.macros.get(cur.tok.sym).copied() else {
                out.try_push(cur)?;
                continue;
            };

            // Blue-paint check: if this macro name is in the token's hide set, mark DISABLE_EXPAND.
            if self.hides.contains(cur.hide, def.name) {
                cur.tok.flags = cur.tok.flags.with(TokenFlags::DISABLE_EXPAND);
                out.try_push(cur)?;
                continue;
            }

            match def.kind {
                MacroKind::Builtin(b) => {
                    let expanded = self.expand_builtin_macro(b, cur.tok.span, cur.tok.flags)?;
                    out.try_push(ExpToken { tok: expanded, hide: cur.hide })?;
                }
                MacroKind::Object => {
                    Self::charge(&mut self.expansion_left, at(def.body_len), cur.tok.span)?;
                    let next_hide = self.hides.insert(cur.hide, def.name, cur.tok.span)?;
                    let mut rep = LinearGuard::new(
                        CompactVec::new(),
                        move |v: CompactVec<ExpToken>| v.drop_with(alloc),
                    );
                    self.substitute_object_body(&def, cur.tok.span, cur.tok.flags, next_hide, &mut rep)?;
                    // Push replacement onto pending stack in reverse order for rescanning.
                    while let Some(t) = rep.pop() {
                        pending.try_push(t)?;
                    }
                }
                MacroKind::Function { params_start, params_len, variadic } => {
                    // Check if next non-newline token is `(`.
                    let has_lparen = self.ensure_next_is_lparen(header, &mut pending, can_pull_from_file)?;
                    if !has_lparen {
                        out.try_push(cur)?;
                        continue;
                    }
                    // Argument prescan recurses. All scans share the original token budget.
                    if depth >= MAX_PRESCAN_DEPTH {
                        return Err(PpError::ExpansionLimitExceeded { span: cur.tok.span });
                    }
                    // Consume `(`
                    let _lparen = pending.pop();

                    // Collect arguments up to balanced `)`.
                    let mut arg_tokens = LinearGuard::new(
                        CompactVec::new(),
                        move |v: CompactVec<ExpToken>| v.drop_with(alloc),
                    );
                    let mut arg_ranges = LinearGuard::new(
                        CompactVec::new(),
                        move |v: CompactVec<(u32, u32)>| v.drop_with(alloc),
                    );
                    let rparen_hide = self.collect_macro_args(
                        header,
                        cur.tok.span,
                        &mut pending,
                        can_pull_from_file,
                        &mut arg_tokens,
                        &mut arg_ranges,
                    )?;

                    // Validate argument count.
                    let formal_count = at(params_len);
                    let is_variadic = variadic.is_some();
                    let raw_arg_count = arg_ranges.len();

                    // Zero-parameter macro `F()`: empty `()` yields 1 empty range -> normalize to 0 args.
                    let actual_args = if formal_count == 0
                        && !is_variadic
                        && raw_arg_count == 1
                        && arg_ranges.as_slice().first().is_some_and(|range| range.1 == 0)
                    {
                        arg_ranges.clear();
                        0
                    } else {
                        raw_arg_count
                    };

                    // C11/C17 require an argument for the ellipsis, even if empty.
                    // F(x,) supplies one more range than F(x).
                    let require_tail = is_variadic && self.lang == Lang::C
                        && !self.gnu_extensions() && !self.dialect.is_c23();
                    let expected = params_len.checked_add(u32::from(require_tail))
                        .ok_or(PpError::ExpansionLimitExceeded { span: cur.tok.span })?;
                    if actual_args < at(expected) || (!is_variadic && actual_args > formal_count) {
                        let Ok(got) = u32::try_from(actual_args) else {
                            return Err(PpError::ExpansionLimitExceeded { span: cur.tok.span });
                        };
                        return Err(PpError::MacroArgCountMismatch {
                            span: cur.tok.span,
                            expected,
                            got,
                        });
                    }

                    // Prosser's hide set for function-like expansion:
                    // `hide = (cur.hide ∩ rparen_hide) ∪ {def.name}`!
                    let inter = self.hides.intersect(cur.hide, rparen_hide, cur.tok.span)?;
                    let next_hide = self.hides.insert(inter, def.name, cur.tok.span)?;

                    let mut rep = LinearGuard::new(
                        CompactVec::new(),
                        move |v: CompactVec<ExpToken>| v.drop_with(alloc),
                    );
                    self.substitute_fn_body(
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
                        depth + 1,
                        &mut rep,
                    )?;

                    // Push substituted tokens in reverse order onto `pending` for rescanning!
                    while let Some(t) = rep.pop() {
                        pending.try_push(t)?;
                    }
                }
            }
        }

        let finished = LinearGuard::dismiss(out);
        let old = blaze_own::replace_linear(stream, finished);
        old.free();
        Ok(())
    }

    fn expand_builtin_macro(
        &mut self,
        b: BuiltinMacro,
        span: Span,
        orig_flags: TokenFlags,
    ) -> Result<PpToken, PpError> using alloc: Alloc<'_> {
        let flags = orig_flags.with(TokenFlags::EXPANDED).without(TokenFlags::START_OF_LINE);
        match b {
            BuiltinMacro::Line => {
                let phys = i64::from(self.sources.line_col(span).0);
                let delta = self.frames.last().map_or(0, |f| i64::from(f.line_delta));
                let Ok(line) = u64::try_from((phys + delta).max(1)) else {
                    return Err(PpError::InvalidExpr { span });
                };
                let mut tmp = [0u8; 24];
                let s = format_u64_ascii(line, &mut tmp)?;
                let sym = self.interner.intern(s.as_bytes())?;
                Ok(PpToken::new(TokenKind::Number, span, sym, flags))
            }
            BuiltinMacro::File => {
                if let Some(sym) = self.frames.last().map(|f| f.line_file).filter(|s| !s.is_none()) {
                    let bytes = self.interner.get_bytes(sym).len();
                    Self::charge(&mut self.spelling_left, bytes, span)?;
                    return Ok(PpToken::new(TokenKind::StrLit, span, sym, flags));
                }
                let mut quoted = LinearGuard::new(
                    CompactString::new(),
                    move |s: CompactString| s.drop_with(alloc),
                );
                quoted.try_push('"')?;
                if let Some(sf) = self.frames.last().and_then(|f| self.sources.get(f.header)) {
                    let bytes = sf.path().len().saturating_mul(2);
                    Self::charge(&mut self.spelling_left, bytes, span)?;
                    for ch in sf.path().chars() {
                        if ch == '\\' || ch == '"' {
                            quoted.try_push('\\')?;
                        }
                        quoted.try_push(ch)?;
                    }
                }
                quoted.try_push('"')?;
                let sym = self.interner.intern(quoted.as_str().as_bytes())?;
                Ok(PpToken::new(TokenKind::StrLit, span, sym, flags))
            }
            BuiltinMacro::Counter => {
                let v = u64::from(self.counter);
                self.counter = self.counter.checked_add(1).ok_or(PpError::ExpansionLimitExceeded { span })?;
                let mut tmp = [0u8; 24];
                let s = format_u64_ascii(v, &mut tmp)?;
                let sym = self.interner.intern(s.as_bytes())?;
                Ok(PpToken::new(TokenKind::Number, span, sym, flags))
            }
            BuiltinMacro::IncludeLevel => {
                let lvl = usize_to_u64(self.frames.len().saturating_sub(1));
                let mut tmp = [0u8; 24];
                let s = format_u64_ascii(lvl, &mut tmp)?;
                let sym = self.interner.intern(s.as_bytes())?;
                Ok(PpToken::new(TokenKind::Number, span, sym, flags))
            }
            BuiltinMacro::Date => {
                let sym = self.interner.intern(FIXED_DATE.as_bytes())?;
                Ok(PpToken::new(TokenKind::StrLit, span, sym, flags))
            }
            BuiltinMacro::Time => {
                let sym = self.interner.intern(FIXED_TIME.as_bytes())?;
                Ok(PpToken::new(TokenKind::StrLit, span, sym, flags))
            }
            BuiltinMacro::Timestamp => {
                let sym = self.interner.intern(FIXED_TIMESTAMP.as_bytes())?;
                Ok(PpToken::new(TokenKind::StrLit, span, sym, flags))
            }
        }
    }

    fn ensure_next_is_lparen(
        &mut self,
        header: HeaderId,
        pending: &mut CompactVec<ExpToken>,
        can_pull_from_file: bool,
    ) -> Result<bool, PpError> using alloc: Alloc<'_> {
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
        let sf = self.sources.get(header).ok_or(PpError::OutOfState { state: self.state })?;
        let mut lex = resume_lexer(sf.spliced_bytes(), orig_pos, orig_ls, self.dialect, self.lang)?;
        loop {
            let rt = lex.next_token();
            if rt.kind == TokenKind::Newline {
                continue;
            }
            if rt.kind == TokenKind::LParen {
                let next_pos = lex.offset();
                if let Some(f) = self.current_frame_mut() {
                    f.pos = next_pos;
                    f.at_line_start = false;
                }
                let tok = self.materialize_raw_token(header, rt)?;
                pending.try_push(ExpToken { tok, hide: HideSetId::EMPTY })?;
                return Ok(true);
            }
            return Ok(false);
        }
    }

    fn pull_next_exp_token(
        &mut self,
        header: HeaderId,
        pending: &mut CompactVec<ExpToken>,
        can_pull_from_file: bool,
    ) -> Result<Option<ExpToken>, PpError> using alloc: Alloc<'_> {
        if let Some(t) = pending.pop() {
            return Ok(Some(t));
        }
        if !can_pull_from_file {
            return Ok(None);
        }
        let mut newline = false;
        loop {
            let Some((pos, at_ls)) = self.frames.last().map(|f| (f.pos, f.at_line_start)) else {
                return Ok(None);
            };
            let (rt, next_pos, next_ls) = {
                let sf = self.sources.get(header).ok_or(PpError::OutOfState { state: self.state })?;
                let mut lex = resume_lexer(sf.spliced_bytes(), pos, at_ls, self.dialect, self.lang)?;
                let tok = lex.next_token();
                (tok, lex.offset(), tok.kind == TokenKind::Newline)
            };
            if let Some(f) = self.current_frame_mut() {
                f.pos = next_pos;
                f.at_line_start = next_ls;
            }
            if rt.kind == TokenKind::Eof {
                return Ok(None);
            }
            if rt.kind == TokenKind::Newline {
                newline = true;
                continue;
            }
            let mut tok = self.materialize_raw_token(header, rt)?;
            if newline {
                tok.flags = tok.flags.with(TokenFlags::LEADING_SPACE);
            }
            return Ok(Some(ExpToken { tok, hide: HideSetId::EMPTY }));
        }
    }

    fn collect_macro_args(
        &mut self,
        header: HeaderId,
        call_span: Span,
        pending: &mut CompactVec<ExpToken>,
        can_pull_from_file: bool,
        arg_tokens: &mut CompactVec<ExpToken>,
        arg_ranges: &mut CompactVec<(u32, u32)>,
    ) -> Result<HideSetId, PpError> using alloc: Alloc<'_> {
        let mut paren_depth: u32 = 0;
        // Half-open ranges keep the end offset representable without adding a length.
        let offset = |len: usize| {
            let Ok(value) = u32::try_from(len) else {
                return Err(PpError::ExpansionLimitExceeded { span: call_span });
            };
            Ok(value)
        };
        let mut cur_start = offset(arg_tokens.len())?;
        loop {
            let Some(mut et) = self.pull_next_exp_token(header, pending, can_pull_from_file)?
            else {
                return Err(PpError::UnterminatedMacroInvocation { span: call_span });
            };
            Self::charge(&mut self.expansion_left, 1, call_span)?;
            if arg_ranges.len() >= MAX_MACRO_ARGS {
                return Err(PpError::ExpansionLimitExceeded { span: call_span });
            }
            let separator = et.tok.kind == TokenKind::Comma && paren_depth == 0;
            if et.tok.kind == TokenKind::LParen {
                paren_depth += 1;
            } else if et.tok.kind == TokenKind::RParen {
                if paren_depth == 0 {
                    arg_ranges.try_push((cur_start, offset(arg_tokens.len())?))?;
                    return Ok(et.hide);
                }
                paren_depth -= 1;
            } else if separator {
                arg_ranges.try_push((cur_start, offset(arg_tokens.len())?))?;
            }
            // Keep commas for variadic stringification, outside the positional ranges.
            et.tok.flags = et.tok.flags.without(TokenFlags::START_OF_LINE);
            arg_tokens.try_push(et)?;
            if separator {
                cur_start = offset(arg_tokens.len())?;
            }
        }
    }

    fn substitute_object_body(
        &mut self,
        def: &MacroDef,
        call_span: Span,
        call_flags: TokenFlags,
        hide: HideSetId,
        out: &mut CompactVec<ExpToken>,
    ) -> Result<(), PpError> using alloc: Alloc<'_> {
        let invalid = || PpError::MalformedDirective { span: call_span };
        let mut positions = 0..at(def.body_len);
        while let Some(i) = positions.next() {
            let body = self.macros.body.as_slice().get(at(def.body_start)..)
                .and_then(|s| s.get(..at(def.body_len))).ok_or_else(invalid)?;
            let raw_t = *body.get(i).ok_or_else(invalid)?;
            // Check for `##` token pasting in object-like macro body.
            if raw_t.kind == TokenKind::HashHash {
                let lhs = out.pop().ok_or(PpError::MalformedDirective { span: call_span })?;
                let rhs_raw = *positions.next().and_then(|j| body.get(j)).ok_or_else(invalid)?;
                let rhs = ExpToken {
                    tok: PpToken::new(
                        rhs_raw.kind,
                        call_span,
                        rhs_raw.sym,
                        rhs_raw.flags.with(TokenFlags::EXPANDED),
                    ),
                    hide,
                };
                out.try_push(self.paste_tokens(lhs, rhs, call_span)?)?;
                continue;
            }
            let mut flags = raw_t.flags.with(TokenFlags::EXPANDED);
            if out.is_empty() {
                flags = flags.without(TokenFlags::LEADING_SPACE);
                if call_flags.contains(TokenFlags::LEADING_SPACE) {
                    flags = flags.with(TokenFlags::LEADING_SPACE);
                }
            }
            out.try_push(
                ExpToken { tok: PpToken::new(raw_t.kind, call_span, raw_t.sym, flags), hide },
            )?;
        }
        Ok(())
    }

    // function macro substitution inputs and scratch buffers
    fn substitute_fn_body(
        &mut self,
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
        prescan_depth: usize,
        out: &mut CompactVec<ExpToken>,
    ) -> Result<(), PpError> using alloc: Alloc<'_> {
        // Charge discarded tokens and placemakers too. Each identifier can
        // scan the full parameter list, so count each block of 32 comparisons.
        let formal_count = at(params_len);
        let work = at(def.body_len).saturating_mul(1 + formal_count / 32);
        Self::charge(&mut self.expansion_left, work, call_span)?;
        let invalid = || PpError::MalformedDirective { span: call_span };
        let va_raw = match arg_ranges.get(formal_count) {
            Some(&(start, _)) => arg_tokens.get(at(start)..).ok_or_else(invalid)?,
            None => &[],
        };
        let positional = |idx: u32| {
            let &(start, end) = arg_ranges.get(at(idx)).ok_or_else(invalid)?;
            arg_tokens.get(at(start)..at(end)).ok_or_else(invalid)
        };
        // Cache each argument's prescan once, including empty expansions. Raw-only
        // uses (#, ##) and discarded arguments must never advance __COUNTER__.
        let mut ranges = LinearGuard::new(
            CompactVec::new(),
            move |v: CompactVec<Option<(u32, u32)>>| v.drop_with(alloc),
        );
        for _ in 0..formal_count {
            ranges.try_push(None)?;
        }
        let mut cache = LinearGuard::new(
            CompactVec::new(),
            move |v: CompactVec<ExpToken>| v.drop_with(alloc),
        );
        let mut va_expanded = LinearGuard::new(
            CompactVec::new(),
            move |v: CompactVec<ExpToken>| v.drop_with(alloc),
        );
        let mut va_ready = false;

        // Flatten body (expanding `__VA_OPT__(...)` before substitution/pasting).
        let mut body_flat = LinearGuard::new(
            CompactVec::new(),
            move |v: CompactVec<PpToken>| v.drop_with(alloc),
        );
        let body_len = at(def.body_len);
        let body_start = at(def.body_start);
        let replacement = |table: &MacroTable, i: usize| {
            table.body.as_slice().get(body_start..).and_then(|s| s.get(i)).copied().ok_or_else(invalid)
        };
        let mut bi = 0usize;
        while bi < body_len {
            let bt = replacement(&self.macros, bi)?;
            if variadic.is_some()
                && bt.kind == TokenKind::Ident
                && bt.sym == self.sym_va_opt
                && bi + 1 < body_len
                && replacement(&self.macros, bi + 1)?.kind == TokenKind::LParen
            {
                let mut depth = 1u32;
                let content_start = bi + 2;
                let mut j = content_start;
                while j < body_len && depth > 0 {
                    let kind = replacement(&self.macros, j)?.kind;
                    if kind == TokenKind::LParen {
                        depth += 1;
                    } else if kind == TokenKind::RParen {
                        depth -= 1;
                    }
                    j += 1;
                }
                if depth != 0 {
                    return Err(PpError::MalformedDirective { span: call_span });
                }
                if !va_ready {
                    va_expanded.try_extend_from_slice(va_raw)?;
                    self.expand_loop(header, &mut va_expanded, false, prescan_depth)?;
                    va_ready = true;
                }
                if va_expanded.is_empty() || content_start == j - 1 {
                    // Retain an empty operand through the paste pass. Removing it
                    // here could paste two unrelated neighbors or leave a dangling ##.
                    body_flat.try_push(bt)?;
                } else {
                    let content_end = j - 1;
                    for k in content_start..content_end {
                        body_flat.try_push(replacement(&self.macros, k)?)?;
                    }
                }
                bi = j;
                continue;
            }
            body_flat.try_push(bt)?;
            bi += 1;
        }

        // Helper closure to look up a parameter index by symbol.
        let param_of = |sym: Sym, table: &MacroTable| -> Result<Option<ParamRef>, PpError> {
            let params_slice = table.params.as_slice().get(at(params_start)..)
                .and_then(|s| s.get(..formal_count)).ok_or_else(invalid)?;
            if variadic == Some(sym) {
                return Ok(Some(ParamRef::Variadic));
            }
            for (idx, &p) in params_slice.iter().enumerate() {
                if p == sym {
                    let index = u32::try_from(idx).map_err(|_| invalid())?;
                    return Ok(Some(ParamRef::Positional(index)));
                }
            }
            Ok(None)
        };

        // Track whether each emitted slot was a placemaker (empty argument next to `##`).
        let mut items = LinearGuard::new(
            CompactVec::new(),
            move |v: CompactVec<SubItem>| v.drop_with(alloc),
        );

        let flat_len = body_flat.len();
        let flat = |index: usize| body_flat.as_slice().get(index).copied().ok_or_else(invalid);
        let mut i = 0usize;
        while i < flat_len {
            let t = flat(i)?;
            if variadic.is_some() && t.kind == TokenKind::Ident && t.sym == self.sym_va_opt {
                items.try_push(SubItem::Placemaker)?;
                i += 1;
                continue;
            }

            // GNU drops the comma for an omitted tail, but keeps it for an explicit
            // empty tail. ISO C uses the ordinary ## placemaker rules in both cases.
            if self.gnu_extensions() && variadic.is_some()
                && t.kind == TokenKind::Comma
                && i + 2 < flat_len
                && flat(i + 1)?.kind == TokenKind::HashHash
                && flat(i + 2)?.kind == TokenKind::Ident
                && Some(flat(i + 2)?.sym) == variadic
            {
                if arg_ranges.len() == formal_count || (formal_count == 0 && va_raw.is_empty()) {
                    i += 3;
                    continue;
                } else {
                    items.try_push(
                        SubItem::Tok(ExpToken {
                            tok: PpToken::new(t.kind, call_span, t.sym, t.flags.with(TokenFlags::EXPANDED)),
                            hide,
                        }),
                    )?;
                    if !va_ready {
                        va_expanded.try_extend_from_slice(va_raw)?;
                        self.expand_loop(header, &mut va_expanded, false, prescan_depth)?;
                        va_ready = true;
                    }
                    Self::charge(&mut self.expansion_left, va_expanded.len(), call_span)?;
                    for &vt in va_expanded.as_slice() {
                        let mut v = vt;
                        v.hide = self.hides.union(v.hide, hide, call_span)?;
                        items.try_push(SubItem::Tok(v))?;
                    }
                    i += 3;
                    continue;
                }
            }

            // `#` stringification operator: stringifies the RAW (unexpanded) argument!
            if t.kind == TokenKind::Hash && i + 1 < flat_len && flat(i + 1)?.kind == TokenKind::Ident
            {
                let target_sym = flat(i + 1)?.sym;
                let pref = param_of(target_sym, &self.macros)?;
                if let Some(pref) = pref {
                    let raw_slice: &[ExpToken] = match pref {
                        ParamRef::Variadic => va_raw,
                        ParamRef::Positional(idx) => positional(idx)?,
                    };
                    let str_sym = self.stringify_exp_slice(raw_slice, call_span)?;
                    let mut flags = t.flags.with(TokenFlags::EXPANDED);
                    flags = flags.without(TokenFlags::START_OF_LINE);
                    items.try_push(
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
                items.try_push(SubItem::PasteOp)?;
                i += 1;
                continue;
            }

            // Parameter reference.
            let pref = if t.kind == TokenKind::Ident {
                param_of(t.sym, &self.macros)?
            } else {
                None
            };

            if let Some(pref) = pref {
                let adj_paste = (i > 0 && flat(i - 1)?.kind == TokenKind::HashHash)
                    || (i + 1 < flat_len && flat(i + 1)?.kind == TokenKind::HashHash);
                if adj_paste {
                    // Raw (unexpanded) argument substitution when adjacent to `##`!
                    let raw_slice: &[ExpToken] = match pref {
                        ParamRef::Variadic => va_raw,
                        ParamRef::Positional(idx) => positional(idx)?,
                    };
                    if raw_slice.is_empty() {
                        items.try_push(SubItem::Placemaker)?;
                    } else {
                        Self::charge(&mut self.expansion_left, raw_slice.len(), call_span)?;
                        for (k, &rt) in raw_slice.iter().enumerate() {
                            let mut et = rt;
                            if k == 0 {
                                if t.flags.contains(TokenFlags::LEADING_SPACE) {
                                    et.tok.flags = et.tok.flags.with(TokenFlags::LEADING_SPACE);
                                } else {
                                    et.tok.flags = et.tok.flags.without(TokenFlags::LEADING_SPACE);
                                }
                            }
                            et.hide = self.hides.union(et.hide, hide, call_span)?;
                            items.try_push(SubItem::Tok(et))?;
                        }
                    }
                } else {
                    let expanded = match pref {
                        ParamRef::Variadic => {
                            if !va_ready {
                                va_expanded.try_extend_from_slice(va_raw)?;
                                self.expand_loop(header, &mut va_expanded, false, prescan_depth)?;
                                va_ready = true;
                            }
                            va_expanded.as_slice()
                        }
                        ParamRef::Positional(idx) => {
                            let slot = ranges.as_mut_slice().get_mut(at(idx)).ok_or_else(invalid)?;
                            let (start, end) = match *slot {
                                Some(range) => range,
                                None => {
                                    let mut expanded_arg = LinearGuard::new(
                                        CompactVec::new(),
                                        move |v: CompactVec<ExpToken>| v.drop_with(alloc),
                                    );
                                    expanded_arg.try_extend_from_slice(positional(idx)?)?;
                                    self.expand_loop(header, &mut expanded_arg, false, prescan_depth)?;
                                    let start = compact_len(cache.len(), "argument start")?;
                                    cache.try_extend_from_slice(expanded_arg.as_slice())?;
                                    let range = (start, compact_len(cache.len(), "argument end")?);
                                    *slot = Some(range);
                                    range
                                }
                            };
                            cache.as_slice().get(at(start)..at(end)).ok_or_else(invalid)?
                        }
                    };
                    Self::charge(&mut self.expansion_left, expanded.len(), call_span)?;
                    for (k, &et_orig) in expanded.iter().enumerate() {
                        let mut et = et_orig;
                        if k == 0 {
                            if t.flags.contains(TokenFlags::LEADING_SPACE) {
                                et.tok.flags = et.tok.flags.with(TokenFlags::LEADING_SPACE);
                            } else {
                                et.tok.flags = et.tok.flags.without(TokenFlags::LEADING_SPACE);
                            }
                        }
                        et.hide = self.hides.union(et.hide, hide, call_span)?;
                        items.try_push(SubItem::Tok(et))?;
                    }
                }
                i += 1;
                continue;
            }

            // Ordinary replacement token.
            items.try_push(
                SubItem::Tok(ExpToken {
                    tok: PpToken::new(t.kind, call_span, t.sym, t.flags.with(TokenFlags::EXPANDED)),
                    hide,
                }),
            )?;
            i += 1;
        }

        // Reduce each paste chain before emitting it. A placemaker is an empty
        // operand, never permission to consume the preceding unrelated token.
        let mut chain = items.as_slice().iter().copied().peekable();
        while let Some(item) = chain.next() {
            let mut lhs = match item {
                SubItem::Tok(et) => Some(et),
                SubItem::Placemaker => None,
                SubItem::PasteOp => return Err(invalid()),
            };
            while chain.peek() == Some(&SubItem::PasteOp) {
                let _paste = chain.next();
                match chain.next() {
                    Some(SubItem::Tok(rhs)) => {
                        lhs = Some(match lhs {
                            Some(left) => self.paste_tokens(left, rhs, call_span)?,
                            None => rhs,
                        });
                    }
                    Some(SubItem::Placemaker) => {}
                    Some(SubItem::PasteOp) | None => return Err(invalid()),
                }
            }
            if let Some(token) = lhs {
                out.try_push(token)?;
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

    fn paste_tokens(
        &mut self,
        lhs: ExpToken,
        rhs: ExpToken,
        span: Span,
    ) -> Result<ExpToken, PpError> using alloc: Alloc<'_> {
        let size = self.token_text(lhs.tok).len().saturating_add(self.token_text(rhs.tok).len());
        Self::charge(&mut self.spelling_left, size, span)?;
        let mut joined = LinearGuard::new(
            CompactString::new(),
            move |s: CompactString| s.drop_with(alloc),
        );
        joined.try_push_str(self.token_text(lhs.tok))?;
        joined.try_push_str(self.token_text(rhs.tok))?;
        let bytes = joined.as_str().as_bytes();
        let mut lex = Lexer::new(bytes, self.dialect, self.lang);
        let rt = lex.next_token();
        if matches!(rt.kind, TokenKind::Invalid | TokenKind::Eof | TokenKind::Newline)
            || rt.start != 0 || at(rt.len) != bytes.len()
        {
            return Err(PpError::MalformedDirective { span });
        }
        let sym = self.intern_raw_token(bytes, rt)?;
        let hide = self.hides.intersect(lhs.hide, rhs.hide, span)?;
        let flags = lhs
            .tok
            .flags
            .with(TokenFlags::EXPANDED)
            .without(TokenFlags::DISABLE_EXPAND);
        Ok(ExpToken { tok: PpToken::new(rt.kind, span, sym, flags), hide })
    }

    /// Implements C11 §6.10.3.2 stringification (`#param`) into a `StrLit` symbol.
    fn stringify_exp_slice(
        &mut self,
        slice: &[ExpToken],
        span: Span,
    ) -> Result<Sym, PpError> using alloc: Alloc<'_> {
        Self::charge(&mut self.spelling_left, 2, span)?;
        let mut s = LinearGuard::new(
            CompactString::new(),
            move |buf: CompactString| buf.drop_with(alloc),
        );
        s.try_push('"')?;
        for (k, et) in slice.iter().enumerate() {
            // At most one escape per byte and one separating space per token.
            let bytes = self.token_text(et.tok).len().saturating_mul(2).saturating_add(1);
            Self::charge(&mut self.spelling_left, bytes, span)?;
            if k > 0 && et.tok.flags.contains(TokenFlags::LEADING_SPACE) {
                s.try_push(' ')?;
            }
            let text = self.token_text(et.tok);
            let escape_quotes = et.tok.kind.is_string_lit() || et.tok.kind.is_char_lit();
            for ch in text.chars() {
                if escape_quotes && (ch == '\\' || ch == '"') {
                    s.try_push('\\')?;
                }
                s.try_push(ch)?;
            }
        }
        s.try_push('"')?;
        Ok(self.interner.intern(s.as_str().as_bytes())?)
    }

    /// Joins raw directive tokens into an unquoted message symbol (for `#error` / `#warning`).
    fn stringify_raw_slice(
        &mut self,
        slice: &[PpToken],
    ) -> Result<Sym, AllocFailure> using alloc: Alloc<'_> {
        let mut s = LinearGuard::new(
            CompactString::new(),
            move |buf: CompactString| buf.drop_with(alloc),
        );
        for (k, tok) in slice.iter().enumerate() {
            if k > 0 && tok.flags.contains(TokenFlags::LEADING_SPACE) {
                s.try_push(' ')?;
            }
            s.try_push_str(self.token_text(*tok))?;
        }
        self.interner.intern(s.as_str().as_bytes())
    }

    fn extract_header_from_expanded(
        &self,
        toks: &[ExpToken],
        out: &mut CompactString,
    ) -> Result<Option<bool>, AllocFailure> using alloc: Alloc<'_> {
        if let [only] = toks {
            if only.tok.kind != TokenKind::StrLit {
                return Ok(None);
            }
            let raw = self.token_text(only.tok);
            let Some(inner) = raw.strip_prefix('"').and_then(|s| s.strip_suffix('"')) else {
                return Ok(None);
            };
            out.try_push_str(inner)?;
            return Ok(Some(false));
        }
        if let [first, inner @ .., last] = toks {
            if first.tok.kind != TokenKind::Lt || last.tok.kind != TokenKind::Gt || inner.is_empty() {
                return Ok(None);
            }
            for (k, et) in inner.iter().enumerate() {
                if et.tok.kind == TokenKind::Gt {
                    return Ok(None);
                }
                if k > 0 && et.tok.flags.contains(TokenFlags::LEADING_SPACE) {
                    out.try_push(' ')?;
                }
                out.try_push_str(self.token_text(et.tok))?;
            }
            return Ok(Some(true));
        }
        Ok(None)
    }

    // -----------------------------------------------------------------------------------------
    // `#if` / `#elif` 64-bit Constant Expression Evaluator
    // -----------------------------------------------------------------------------------------

    fn eval_if_tokens(
        &mut self,
        header: HeaderId,
        hash_span: Span,
        raw_tokens: &[PpToken],
        line_start_offset: u32,
    ) -> Result<IfEvalOutcome, PpError> using alloc: Alloc<'_> {
        // Every uncached __has_include replays the directive from the start.
        // Bound both the number of replays and the work in each pass.
        const MAX_IF_PROBES: usize = 128;
        if raw_tokens.len() > MAX_DIRECTIVE_TOKENS {
            return Err(PpError::ExpansionLimitExceeded { span: hash_span });
        }
        let mut probes = 0usize;
        let counter_before_line = self.counter;
        // Step 1: resolve `defined`, `__has_include`, `__has_include_next`, `__has_builtin`,
        // `__has_attribute`, `__has_feature`, `__has_extension` BEFORE general macro expansion
        // of their operands!
        let mut pre = LinearGuard::new(
            CompactVec::new(),
            move |v: CompactVec<ExpToken>| v.drop_with(alloc),
        );
        let mut i = 0usize;
        while let Some(&t) = raw_tokens.get(i) {
            let invalid = || PpError::InvalidExpr { span: t.span };
            let tail = raw_tokens.get(i + 1..).ok_or_else(invalid)?;
            if t.kind == TokenKind::Ident && t.sym == self.sym_defined {
                let (name_sym, consumed) = defined_operand(tail.iter().copied(), t.span)?;
                let val_sym = self.interner.intern(
                    if self.is_defined(name_sym) { b"1" } else { b"0" },
                )?;
                pre.try_push(
                    ExpToken {
                        tok: PpToken::new(TokenKind::Number, t.span, val_sym, TokenFlags::NONE),
                        hide: HideSetId::EMPTY,
                    },
                )?;
                i += consumed + 1;
                continue;
            }

            if t.kind == TokenKind::Ident
                && (t.sym == self.sym_has_include || t.sym == self.sym_has_include_next)
            {
                probes += 1;
                if probes > MAX_IF_PROBES {
                    return Err(PpError::ExpansionLimitExceeded { span: t.span });
                }
                let is_next = t.sym == self.sym_has_include_next;
                let Some((open, args)) = tail.split_first() else {
                    return Err(invalid());
                };
                if open.kind != TokenKind::LParen {
                    return Err(invalid());
                }
                let mut depth = 1usize;
                let mut end = 0;
                for token in args {
                    if token.kind == TokenKind::LParen {
                        depth += 1;
                        if depth > MAX_EXPR_DEPTH {
                            return Err(PpError::ExprDepthExceeded { span: token.span });
                        }
                    } else if token.kind == TokenKind::RParen {
                        depth -= 1;
                        if depth == 0 {
                            break;
                        }
                    }
                    end += 1;
                }
                if depth != 0 {
                    return Err(invalid());
                }
                let inner = args.get(..end).ok_or_else(invalid)?;
                let mut arg_exp = LinearGuard::new(
                    CompactVec::new(),
                    move |v: CompactVec<ExpToken>| v.drop_with(alloc),
                );
                for &at in inner {
                    arg_exp.try_push(ExpToken { tok: at, hide: HideSetId::EMPTY })?;
                }
                // A literal <header> is a header name, even if an identifier
                // inside it also names a macro. Only computed names expand.
                if inner.first().map(|tok| tok.kind) != Some(TokenKind::Lt) {
                    self.expand_token_list(header, &mut arg_exp)?;
                }
                let mut name_buf = LinearGuard::new(
                    CompactString::new(),
                    move |s: CompactString| s.drop_with(alloc),
                );
                let angled = self
                    .extract_header_from_expanded(arg_exp.as_slice(), &mut name_buf)?
                    .ok_or(PpError::InvalidExpr { span: t.span })?;
                let mut norm = LinearGuard::new(
                    CompactString::new(),
                    move |s: CompactString| s.drop_with(alloc),
                );
                let path = normalize_include_name(name_buf.as_str(), &mut norm)?;
                let key = self.include_lookup_key(path, angled, is_next)?;
                if let Some(present) = self
                    .lookup_has_include(key)
                    .or_else(|| self.lookup_resolved_include(key).map(|_| true))
                {
                    let val_sym = self.interner.intern(if present { b"1" } else { b"0" })?;
                    pre.try_push(
                        ExpToken {
                            tok: PpToken::new(TokenKind::Number, t.span, val_sym, TokenFlags::NONE),
                            hide: HideSetId::EMPTY,
                        },
                    )?;
                    i += end + 3;
                    continue;
                }
                // Not yet probed: yield a sans-IO read and resume this exact `#if` line once answered!
                self.prepare_include_search(
                    path,
                    angled,
                    is_next,
                    PendingKind::HasInclude { key, resume_offset: line_start_offset },
                )?;
                // Replaying this directive must expand the same computed header name.
                self.counter = counter_before_line;
                return Ok(IfEvalOutcome::NeedRead);
            }

            if t.kind == TokenKind::Ident
                && (t.sym == self.sym_has_builtin
                    || t.sym == self.sym_has_attribute
                    || t.sym == self.sym_has_feature
                    || t.sym == self.sym_has_extension)
            {
                let [open, name, close, ..] = tail else {
                    return Err(invalid());
                };
                if open.kind == TokenKind::LParen && name.kind == TokenKind::Ident && close.kind == TokenKind::RParen {
                    let query = self.interner.get_bytes(name.sym);
                    let supported = if t.sym == self.sym_has_builtin {
                        has_builtin(query)
                    } else if t.sym == self.sym_has_attribute {
                        has_attribute(query)
                    } else {
                        has_feature_or_extension(query)
                    };
                    let val_sym =
                        self.interner.intern(if supported { b"1" } else { b"0" })?;
                    pre.try_push(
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

            pre.try_push(ExpToken { tok: t, hide: HideSetId::EMPTY })?;
            i += 1;
        }

        // Step 2: macro-expand the remaining tokens in the `#if` expression.
        self.expand_token_list(header, &mut pre)?;
        if pre.as_slice().len() > MAX_DIRECTIVE_TOKENS {
            return Err(PpError::ExpansionLimitExceeded { span: hash_span });
        }

        // Step 3: resolve any `defined` produced by macro expansion (GCC/Clang compatibility).
        let mut final_toks = LinearGuard::new(
            CompactVec::new(),
            move |v: CompactVec<PpToken>| v.drop_with(alloc),
        );
        let mut k = 0usize;
        while let Some(et) = pre.as_slice().get(k) {
            let t = et.tok;
            if t.kind == TokenKind::Ident && t.sym == self.sym_defined {
                let tail = pre.as_slice().get(k + 1..).ok_or(PpError::InvalidExpr { span: t.span })?;
                let (name_sym, consumed) = defined_operand(tail.iter().map(|et| et.tok), t.span)?;
                let val_sym = self.interner.intern(
                    if self.is_defined(name_sym) { b"1" } else { b"0" },
                )?;
                final_toks.try_push(PpToken::new(TokenKind::Number, t.span, val_sym, TokenFlags::NONE))?;
                k += consumed + 1;
                continue;
            }
            final_toks.try_push(t)?;
            k += 1;
        }

        if final_toks.is_empty() {
            return Err(PpError::InvalidExpr { span: hash_span });
        }

        let mut parser = ExprEval {
            pp: self,
            toks: final_toks.as_slice(),
            depth: 0,
            fallback_span: hash_span,
        };
        let val = parser.eval_comma(false)?;
        if !parser.toks.is_empty() {
            return Err(PpError::InvalidExpr { span: parser.cur_span() });
        }
        Ok(IfEvalOutcome::Value(val))
    }

    fn materialize_raw_token(
        &mut self,
        header: HeaderId,
        rt: RawToken,
    ) -> Result<PpToken, PpError> using alloc: Alloc<'_> {
        let span = self.sources.map_span(header, rt.start, rt.end());
        self.input_tokens_left = self.input_tokens_left.checked_sub(1)
            .ok_or(PpError::InputLimitExceeded { span })?;
        if rt.flags.contains(TokenFlags::INCOMPLETE) {
            return Err(PpError::UnterminatedToken { span });
        }
        let sym = if rt.kind.punct_str().is_some() {
            Sym::NONE
        } else {
            let mut copy = LinearGuard::new(
                CompactVec::new(),
                move |v: CompactVec<u8>| v.drop_with(alloc),
            );
            {
                let sf = self.sources.get(header).ok_or(PpError::OutOfState { state: self.state })?;
                copy.try_extend_from_slice(rt.bytes(sf.spliced_bytes()))?;
            }
            self.interner.intern(copy.as_slice())?
        };
        Ok(PpToken::new(rt.kind, span, sym, rt.flags))
    }

    fn intern_raw_token(
        &mut self,
        src: &[u8],
        rt: RawToken,
    ) -> Result<Sym, AllocFailure> using alloc: Alloc<'_> {
        if rt.kind.punct_str().is_some() {
            Ok(Sym::NONE)
        } else {
            self.interner.intern(rt.bytes(src))
        }
    }

    /// Releases every buffer owned by this preprocessor back to `alloc`.
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.frames.free();
        self.cond_stack.free();
        self.pack_stack.free();
        self.pack_events.free();
        self.pragma_once.free();
        self.include_guards.free();
        self.resolved_includes.free();
        self.has_include_cache.free();
        self.pending.free();
        self.output.free();
        self.warnings.free();
        self.root_headers.free();
        self.include_dirs.free();
        self.hides.free();
        self.macros.free();
        self.interner.free();
        self.sources.free();
    }
}

impl<'a> DropWith<Alloc<'a>> for Preprocessor {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx { self.free() }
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
    Positional(u32),
    Variadic,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<ParamRef>() == 8);

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<Option<(u32, u32)>>() == 12);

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
struct ExprEval<'a> {
    pp: &'a Preprocessor,
    toks: &'a [PpToken],
    fallback_span: Span,
    depth: u8,
}

// Allow one extra level for the failing depth check.
const _: () = assert!(MAX_EXPR_DEPTH < 255);

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<ExprEval<'_>>() == 40);

impl<'a> ExprEval<'a> {
    #[inline]
    fn peek(&self) -> Option<PpToken> {
        self.toks.first().copied()
    }

    #[inline]
    fn bump(&mut self) -> Result<PpToken, PpError> {
        let (&token, rest) = self.toks.split_first()
            .ok_or(PpError::InvalidExpr { span: self.fallback_span })?;
        self.toks = rest;
        Ok(token)
    }

    #[inline]
    fn cur_span(&self) -> Span {
        self.peek().map_or(self.fallback_span, |t| t.span)
    }

    fn eval_comma(&mut self, dead: bool) -> Result<PpValue, PpError> {
        let mut val = self.eval_ternary(dead)?;
        while self.peek().map(|t| t.kind) == Some(TokenKind::Comma) {
            // C permits the comma operator in a constant expression only in
            // an unevaluated subexpression (C11 6.6p3).
            if !dead && matches!(self.pp.lang, Lang::C) {
                return Err(PpError::InvalidExpr { span: self.cur_span() });
            }
            self.bump()?;
            val = self.eval_ternary(dead)?;
        }
        Ok(val)
    }

    fn eval_ternary(&mut self, dead: bool) -> Result<PpValue, PpError> {
        let cond = self.eval_binary(super::parser::CONDITIONAL, dead)?;
        if self.peek().map(|t| t.kind) == Some(TokenKind::Question) {
            self.bump()?;
            self.depth += 1;
            if usize::from(self.depth) > MAX_EXPR_DEPTH {
                return Err(PpError::ExprDepthExceeded { span: self.cur_span() });
            }
            let then_dead = dead || !cond.is_truthy();
            let else_dead = dead || cond.is_truthy();
            let then_val = self.eval_comma(then_dead)?;
            if self.peek().map(|t| t.kind) != Some(TokenKind::Colon) {
                return Err(PpError::InvalidExpr { span: self.cur_span() });
            }
            self.bump()?;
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

    /// Same-precedence chains iterate. Higher precedence recurses under the shared depth limit.
    fn eval_binary(&mut self, min_prec: u8, dead: bool) -> Result<PpValue, PpError> {
        let mut lhs = self.eval_unary(dead)?;
        while let Some(op_tok) = self.peek() {
            let Some((op, prec)) = super::parser::infix(op_tok.kind) else {
                break;
            };
            if prec < min_prec {
                break;
            }
            self.bump()?;
            let rhs_dead = dead
                || (op_tok.kind == TokenKind::AmpAmp && !lhs.is_truthy())
                || (op_tok.kind == TokenKind::PipePipe && lhs.is_truthy());
            self.depth += 1;
            if usize::from(self.depth) > MAX_EXPR_DEPTH {
                return Err(PpError::ExprDepthExceeded { span: op_tok.span });
            }
            let rhs = self.eval_binary(prec + 1, rhs_dead)?;
            self.depth -= 1;
            lhs = apply_binop(op, op_tok.span, lhs, rhs, dead)?;
        }
        Ok(lhs)
    }

    fn eval_unary(&mut self, dead: bool) -> Result<PpValue, PpError> {
        // Collect consecutive unary ops iteratively so long chains `!!!!x` never recurse.
        let start = self.toks;
        while let Some(t) = self.peek() {
            if !matches!(t.kind, TokenKind::Plus | TokenKind::Minus | TokenKind::Tilde | TokenKind::Bang) {
                break;
            }
            if start.len() - self.toks.len() >= MAX_EXPR_DEPTH {
                return Err(PpError::ExprDepthExceeded { span: t.span });
            }
            self.bump()?;
        }
        let unary = start.get(..start.len() - self.toks.len())
            .ok_or(PpError::InvalidExpr { span: self.cur_span() })?;
        let mut val = self.eval_primary(dead)?;
        for t in unary.iter().rev() {
            if t.kind == TokenKind::Minus {
                val = apply_binop(BinaryOp::Sub, t.span, PpValue::signed(0), val, dead)?;
            } else if t.kind == TokenKind::Tilde {
                val.bits = !val.bits;
            } else if t.kind == TokenKind::Bang {
                val = PpValue::signed(i64::from(!val.is_truthy()));
            }
        }
        Ok(val)
    }

    fn eval_primary(&mut self, dead: bool) -> Result<PpValue, PpError> {
        let t = self.bump()?;
        match t.kind {
            TokenKind::LParen => {
                self.depth += 1;
                if usize::from(self.depth) > MAX_EXPR_DEPTH {
                    return Err(PpError::ExprDepthExceeded { span: t.span });
                }
                let val = self.eval_comma(dead)?;
                if self.peek().map(|tok| tok.kind) != Some(TokenKind::RParen) {
                    return Err(PpError::InvalidExpr { span: self.cur_span() });
                }
                self.bump()?;
                self.depth -= 1;
                Ok(val)
            }
            TokenKind::Number => {
                let Some(literal) = self.pp.integer_literal(t) else {
                    return Err(PpError::InvalidExpr { span: t.span });
                };
                Ok(PpValue { bits: literal.bits, unsigned: literal.unsigned })
            }
            TokenKind::CharLit | TokenKind::U8CharLit | TokenKind::U16CharLit
            | TokenKind::U32CharLit | TokenKind::WideCharLit => {
                let Some(v) = self.pp.char_literal(t) else {
                    return Err(PpError::InvalidExpr { span: t.span });
                };
                // char32_t and unsigned 32-bit wchar_t do not promote to int.
                let unsigned = t.kind == TokenKind::U32CharLit
                    || (t.kind == TokenKind::WideCharLit && self.pp.wchar_kind == IntKind::UInt);
                Ok(PpValue { bits: u64::from_le_bytes(v.to_le_bytes()), unsigned })
            }
            TokenKind::Ident => {
                // C23 / C++ `true` = 1, `false` = 0; any remaining unknown identifier = 0.
                if (self.pp.dialect.is_c23() || matches!(self.pp.lang, Lang::Cxx))
                    && t.sym == self.pp.sym_true
                {
                    Ok(PpValue::signed(1))
                } else {
                    Ok(PpValue::signed(0))
                }
            }
            TokenKind::Eof | TokenKind::Newline | TokenKind::StrLit | TokenKind::U8StrLit
            | TokenKind::U16StrLit | TokenKind::U32StrLit | TokenKind::WideStrLit
            | TokenKind::HeaderNameAngle | TokenKind::HeaderNameQuote | TokenKind::RParen
            | TokenKind::LBracket | TokenKind::RBracket | TokenKind::LBrace | TokenKind::RBrace
            | TokenKind::Dot | TokenKind::Ellipsis | TokenKind::Arrow | TokenKind::Comma
            | TokenKind::Semi | TokenKind::Colon | TokenKind::Question | TokenKind::Tilde
            | TokenKind::Bang | TokenKind::BangEq | TokenKind::Plus | TokenKind::PlusPlus
            | TokenKind::PlusEq | TokenKind::Minus | TokenKind::MinusMinus | TokenKind::MinusEq
            | TokenKind::Star | TokenKind::StarEq | TokenKind::Slash | TokenKind::SlashEq
            | TokenKind::Percent | TokenKind::PercentEq | TokenKind::Amp | TokenKind::AmpAmp
            | TokenKind::AmpEq | TokenKind::Pipe | TokenKind::PipePipe | TokenKind::PipeEq
            | TokenKind::Caret | TokenKind::CaretEq | TokenKind::Eq | TokenKind::EqEq
            | TokenKind::Lt | TokenKind::LtEq | TokenKind::LtLt | TokenKind::LtLtEq
            | TokenKind::Gt | TokenKind::GtEq | TokenKind::GtGt | TokenKind::GtGtEq
            | TokenKind::Hash | TokenKind::HashHash | TokenKind::ColonColon | TokenKind::ArrowStar
            | TokenKind::DotStar | TokenKind::Spaceship | TokenKind::Invalid => {
                Err(PpError::InvalidExpr { span: t.span })
            }
        }
    }
}

/// Read the operand following `defined` before or after expansion.
fn defined_operand(mut tokens: impl Iterator<Item = PpToken>, span: Span) -> Result<(Sym, usize), PpError> {
    let invalid = || PpError::InvalidExpr { span };
    let first = tokens.next().ok_or_else(invalid)?;
    if first.kind == TokenKind::Ident {
        return Ok((first.sym, 1));
    }
    let name = tokens.next().ok_or_else(invalid)?;
    if first.kind != TokenKind::LParen || name.kind != TokenKind::Ident
        || tokens.next().map(|t| t.kind) != Some(TokenKind::RParen)
    {
        return Err(invalid());
    }
    Ok((name.sym, 3))
}

fn apply_binop(
    op: BinaryOp,
    span: Span,
    a: PpValue,
    b: PpValue,
    dead: bool,
) -> Result<PpValue, PpError> {
    use BinaryOp as B;
    let unsigned = a.unsigned || b.unsigned;
    let (x, y) = (a.bits, b.bits);
    let (sx, sy) = (i64::from_le_bytes(x.to_le_bytes()), i64::from_le_bytes(y.to_le_bytes()));
    let invalid = || PpError::InvalidExpr { span };
    let boolean = |v: bool| PpValue::signed(i64::from(v));
    // Unevaluated operands still contribute their type to the conditional operator.
    let signed = |value: Option<i64>| {
        if dead {
            Ok(PpValue::signed(0))
        } else {
            value.map(PpValue::signed).ok_or_else(invalid)
        }
    };
    let bits = match op {
        B::LogOr => return Ok(boolean(a.is_truthy() || b.is_truthy())),
        B::LogAnd => return Ok(boolean(a.is_truthy() && b.is_truthy())),
        B::BitOr => x | y,
        B::BitXor => x ^ y,
        B::BitAnd => x & y,
        B::Eq => return Ok(boolean(x == y)),
        B::Ne => return Ok(boolean(x != y)),
        B::Lt => return Ok(boolean(if unsigned { x < y } else { sx < sy })),
        B::Le => return Ok(boolean(if unsigned { x <= y } else { sx <= sy })),
        B::Gt => return Ok(boolean(if unsigned { x > y } else { sx > sy })),
        B::Ge => return Ok(boolean(if unsigned { x >= y } else { sx >= sy })),
        B::Shl | B::Shr => {
            // Shift operands are promoted independently. Negative counts also exceed the limit after conversion to u64.
            if dead {
                return Ok(PpValue { bits: 0, unsigned: a.unsigned });
            }
            if y >= 64 {
                return Err(invalid());
            }
            let bits = if op == B::Shr {
                if a.unsigned { x >> y } else { u64::from_le_bytes((sx >> y).to_le_bytes()) }
            } else {
                if !a.unsigned && x > ((u64::MAX >> 1) >> y) {
                    return Err(invalid());
                }
                x << y
            };
            return Ok(PpValue { bits, unsigned: a.unsigned });
        }
        B::Add if unsigned => x.wrapping_add(y),
        B::Sub if unsigned => x.wrapping_sub(y),
        B::Mul if unsigned => x.wrapping_mul(y),
        B::Add => return signed(sx.checked_add(sy)),
        B::Sub => return signed(sx.checked_sub(sy)),
        B::Mul => return signed(sx.checked_mul(sy)),
        B::Div | B::Rem if dead => 0,
        B::Div | B::Rem if y == 0 => return Err(PpError::DivideByZero { span }),
        B::Div if unsigned => x / y,
        B::Rem if unsigned => x % y,
        B::Div => return signed(sx.checked_div(sy)),
        B::Rem => return signed(sx.checked_rem(sy)),
        B::Assign | B::MulAssign | B::DivAssign | B::RemAssign | B::AddAssign
        | B::SubAssign | B::ShlAssign | B::ShrAssign | B::AndAssign | B::XorAssign
        | B::OrAssign | B::Comma => return Err(invalid()),
    };
    Ok(PpValue { bits, unsigned })
}

/// Resume directly in the file so token spans and the cursor stay file-relative.
fn resume_lexer<'src>(
    src: &'src [u8],
    pos: u32,
    at_line_start: bool,
    dialect: CDialect,
    lang: Lang,
) -> Result<Lexer<'src>, PpError> {
    Lexer::resume(src, pos, at_line_start, dialect, lang)
        .ok_or(PpError::MalformedDirective { span: Span::SYNTHETIC })
}

/// Normalizes an `#include` path's `./` segments and duplicate `/` while strictly refusing
/// absolute paths, `\` separators, NUL bytes, or `..` escapes above root (validates as `RelPath`).
/// Borrow canonical input directly. Only rewritten paths need the caller's empty buffer.
fn normalize_include_name<'a>(
    raw: &'a str,
    out: &'a mut CompactString,
) -> Result<RelPath<'a>, PpError> using alloc: Alloc<'_> {
    // Validate the original prefix before cancelling components. Otherwise
    // "C:/../local.h" could silently turn into a package-relative request.
    match RelPath::new(raw) {
        Ok(path) => return Ok(path),
        Err(PlaceError::Parent { .. } | PlaceError::NotCanonical { .. }) => {}
        Err(e) => return Err(PpError::Path(e)),
    }

    let mut segs = LinearGuard::new(
        CompactVec::new(),
        move |v: CompactVec<&str>| v.drop_with(alloc),
    );
    // RelPath already bounded raw to MOST bytes. Keep the borrowed UTF-8 components.
    let mut offset = 0usize;
    for part in raw.split('/') {
        let start = offset;
        offset += part.len() + 1;
        match part {
            "" | "." => continue,
            ".." => {
                if segs.pop().is_none() {
                    let Ok(at) = u32::try_from(start) else {
                        return Err(PpError::Path(PlaceError::TooLong));
                    };
                    return Err(PpError::Path(PlaceError::Parent { at }));
                }
            }
            _ => {
                if segs.is_empty() {
                    RelPath::new(part)?;
                }
                segs.try_push(part)?;
            }
        }
    }
    if segs.is_empty() {
        return Err(PpError::Path(PlaceError::Empty));
    }
    for (k, &part) in segs.as_slice().iter().enumerate() {
        if k > 0 {
            out.try_push('/')?;
        }
        out.try_push_str(part)?;
    }
    Ok(RelPath::new(out.as_str())?)
}

/// Formats `val` in base-10 ASCII into `buf` without allocation.
fn format_u64_ascii(mut val: u64, buf: &mut [u8; 24]) -> Result<&str, PpError> {
    let mut remaining = buf.as_mut_slice();
    loop {
        let (digit, rest) = remaining.split_last_mut()
            .ok_or(PpError::InvalidExpr { span: Span::SYNTHETIC })?;
        let Ok(remainder) = u8::try_from(val % 10) else {
            return Err(PpError::InvalidExpr { span: Span::SYNTHETIC });
        };
        *digit = b'0' + remainder;
        remaining = rest;
        val /= 10;
        if val == 0 {
            break;
        }
    }
    let start = remaining.len();
    let digits = buf.get(start..).ok_or(PpError::InvalidExpr { span: Span::SYNTHETIC })?;
    let Ok(text) = core::str::from_utf8(digits) else {
        return Err(PpError::InvalidExpr { span: Span::SYNTHETIC });
    };
    Ok(text)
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

/// Names accepted by the declaration model. The lexer also accepts extended spellings.
#[inline]
pub fn is_valid_c_ident(bytes: &[u8]) -> bool {
    core::str::from_utf8(bytes).is_ok_and(crate::model::is_c_identifier)
}
