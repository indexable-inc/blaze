//! Zero-copy SoA columnar views over [`TypedSnapshot`] and a bounded, stratified semi-naive
//! Datalog fixpoint query engine (plus relational `select` filter / sort / top-K).
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]`, **zero stored allocators**
//! (`BrandedAlloc` / capability-threaded collections / `DropWith`).
//!
//! - [`SnapshotColumns<'a, 'id>`]: Zero-copy columnar views (`items`, `params`, `fields`, `edges`,
//!   `impls`, `attestations`) borrowing all `&'a str` names/types directly from [`TypedSnapshot`].
//! - [`DatalogProgram`] + [`evaluate_datalog`]: Stratified semi-naive fixpoint engine with
//!   explicit iteration & row budgets (Rule 18), negative-cycle rejection, and cycle termination.
//! - [`DatalogResult<'a, 'id>`]: Packs ALL EDB + derived IDB relations into **one contiguous
//!   row buffer** with O(1) zero-copy slice lookup (`rows(pred)`) and relational
//!   [`DatalogResult::select`] (filter / sort / top-K).

#![blaze::sans_io]

use core::alloc::Allocator;
use core::cmp::Ordering;
use core::marker::PhantomData;

use blaze_item_merkle::{EdgeKind, ItemKind};
use blaze_own::cap::CompactVec;
use blaze_own::{Alloc, BrandedAlloc, DropWith, Erased, LinearGuard, UnmanagedVec};

use crate::format::{CodeDbError, CommandVerdict};
use crate::query::{AttestationSummary, GraphEdge, IndexedItem, TypedSnapshot};

/// Built-in EDB predicate: `item(item_idx, item_kind, name_str, module_path_str)`.
pub const EDB_ITEM: PredId = PredId(0);
/// Built-in EDB predicate: `item_pub(item_idx)` (items with `pub` visibility).
pub const EDB_ITEM_PUB: PredId = PredId(1);
/// Built-in EDB predicate: `param(item_idx, param_pos, param_name_str)`.
pub const EDB_PARAM: PredId = PredId(2);
/// Built-in EDB predicate: `param_ty(item_idx, param_pos, param_name_str, param_type_str)`.
pub const EDB_PARAM_TY: PredId = PredId(3);
/// Built-in EDB predicate: `field(item_idx, field_pos, field_name_str, field_type_str)`.
pub const EDB_FIELD: PredId = PredId(4);
/// Built-in EDB predicate: `edge(from_idx, edge_kind, to_idx)`.
pub const EDB_EDGE: PredId = PredId(5);
/// Built-in EDB predicate: `impl_of(impl_idx, target_idx, trait_str, self_ty_str)`.
pub const EDB_IMPL: PredId = PredId(6);
/// Built-in EDB predicate: `attestation(item_idx, verdict, att_idx)`.
pub const EDB_ATTESTATION: PredId = PredId(7);
/// First predicate ID available for user-defined IDB predicates.
pub const FIRST_USER_PRED: u16 = 16;

/// Maximum arity of any relation or atom in this Datalog engine.
pub const MAX_ARITY: usize = 4;
/// Maximum body atoms in a single Datalog rule.
pub const MAX_BODY_ATOMS: usize = 8;
/// Maximum distinct variables in a single Datalog rule.
pub const MAX_RULE_VARS: usize = 16;

// ---------------------------------------------------------------------------
// 1. Zero-Copy SoA Columnar Views over `TypedSnapshot`
// ---------------------------------------------------------------------------

/// Zero-copy SoA columnar projection over a [`TypedSnapshot`] (`items`, `params`, `fields`,
/// `edges`, `impls`, `attestations`).
///
/// Every string column borrows directly from `snapshot`'s verified `BZMN01` nodes with zero
/// string allocations; stores **no allocator**.
#[blaze::linear]
#[derive(Debug)]
pub struct SnapshotColumns<'a, 'id> {
    snapshot: &'a TypedSnapshot<'id>,
    // `params` SoA columns
    pub param_item_idx: UnmanagedVec<'id, u32>,
    pub param_pos: UnmanagedVec<'id, u16>,
    pub param_name: UnmanagedVec<'id, &'a str>,
    pub param_type: UnmanagedVec<'id, &'a str>,
    // `fields` SoA columns
    pub field_item_idx: UnmanagedVec<'id, u32>,
    pub field_pos: UnmanagedVec<'id, u16>,
    pub field_name: UnmanagedVec<'id, &'a str>,
    pub field_type: UnmanagedVec<'id, &'a str>,
    pub field_vis: UnmanagedVec<'id, &'a str>,
    // `impls` SoA columns
    pub impl_item_idx: UnmanagedVec<'id, u32>,
    pub impl_target_idx: UnmanagedVec<'id, u32>,
    pub impl_trait: UnmanagedVec<'id, &'a str>,
    pub impl_self_ty: UnmanagedVec<'id, &'a str>,
}

impl<'a, 'id> SnapshotColumns<'a, 'id> {
    /// Extracts zero-copy SoA columnar tables directly from `snapshot`.
    pub fn from_snapshot<A: Allocator>(
        snapshot: &'a TypedSnapshot<'id>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<SnapshotColumns<'a, 'id>, CodeDbError> {
        let mut param_item_idx = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, u32>| v.free(alloc),
        );
        let mut param_pos = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, u16>| v.free(alloc),
        );
        let mut param_name = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, &'a str>| v.free(alloc),
        );
        let mut param_type = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, &'a str>| v.free(alloc),
        );

        let mut field_item_idx = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, u32>| v.free(alloc),
        );
        let mut field_pos = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, u16>| v.free(alloc),
        );
        let mut field_name = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, &'a str>| v.free(alloc),
        );
        let mut field_type = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, &'a str>| v.free(alloc),
        );
        let mut field_vis = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, &'a str>| v.free(alloc),
        );

        let mut impl_item_idx = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, u32>| v.free(alloc),
        );
        let mut impl_target_idx = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, u32>| v.free(alloc),
        );
        let mut impl_trait = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, &'a str>| v.free(alloc),
        );
        let mut impl_self_ty = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, &'a str>| v.free(alloc),
        );

        let fwd = snapshot.fwd_edges();

        for (idx, it) in snapshot.items().iter().enumerate() {
            let idx_u32 = u32::try_from(idx).map_err(|_| CodeDbError::LengthOverflow)?;
            let surf = snapshot.item_surface_str(idx).unwrap_or("");
            match it.kind {
                ItemKind::Fn => {
                    let mut pos = 0u16;
                    for (pname, pty) in iter_fn_params(surf) {
                        param_item_idx.try_push(alloc, idx_u32).map_err(|_| CodeDbError::AllocFailure)?;
                        param_pos.try_push(alloc, pos).map_err(|_| CodeDbError::AllocFailure)?;
                        param_name.try_push(alloc, pname).map_err(|_| CodeDbError::AllocFailure)?;
                        param_type.try_push(alloc, pty).map_err(|_| CodeDbError::AllocFailure)?;
                        pos = pos.saturating_add(1);
                    }
                }
                ItemKind::Struct => {
                    let mut pos = 0u16;
                    for (fvis, fname, fty) in iter_struct_fields(surf) {
                        field_item_idx.try_push(alloc, idx_u32).map_err(|_| CodeDbError::AllocFailure)?;
                        field_pos.try_push(alloc, pos).map_err(|_| CodeDbError::AllocFailure)?;
                        field_name.try_push(alloc, fname).map_err(|_| CodeDbError::AllocFailure)?;
                        field_type.try_push(alloc, fty).map_err(|_| CodeDbError::AllocFailure)?;
                        field_vis.try_push(alloc, fvis).map_err(|_| CodeDbError::AllocFailure)?;
                        pos = pos.saturating_add(1);
                    }
                }
                ItemKind::Impl => {
                    let meta = snapshot.item_meta(idx);
                    let tr = meta.map_or("", |m| m.impl_trait);
                    let sty = meta.map_or("", |m| m.impl_self_ty);
                    // Resolve target via ImplTarget edge if present, else u32::MAX.
                    let mut target = u32::MAX;
                    let edge_pos = fwd.partition_point(|e| e.from_idx < idx_u32);
                    for e in fwd.get(edge_pos..).unwrap_or(&[]) {
                        if e.from_idx != idx_u32 {
                            break;
                        }
                        if e.edge_kind == EdgeKind::ImplTarget {
                            target = e.to_idx;
                            break;
                        }
                    }
                    impl_item_idx.try_push(alloc, idx_u32).map_err(|_| CodeDbError::AllocFailure)?;
                    impl_target_idx.try_push(alloc, target).map_err(|_| CodeDbError::AllocFailure)?;
                    impl_trait.try_push(alloc, tr).map_err(|_| CodeDbError::AllocFailure)?;
                    impl_self_ty.try_push(alloc, sty).map_err(|_| CodeDbError::AllocFailure)?;
                }
                _ => {}
            }
        }

        Ok(SnapshotColumns {
            snapshot,
            param_item_idx: LinearGuard::dismiss(param_item_idx),
            param_pos: LinearGuard::dismiss(param_pos),
            param_name: LinearGuard::dismiss(param_name),
            param_type: LinearGuard::dismiss(param_type),
            field_item_idx: LinearGuard::dismiss(field_item_idx),
            field_pos: LinearGuard::dismiss(field_pos),
            field_name: LinearGuard::dismiss(field_name),
            field_type: LinearGuard::dismiss(field_type),
            field_vis: LinearGuard::dismiss(field_vis),
            impl_item_idx: LinearGuard::dismiss(impl_item_idx),
            impl_target_idx: LinearGuard::dismiss(impl_target_idx),
            impl_trait: LinearGuard::dismiss(impl_trait),
            impl_self_ty: LinearGuard::dismiss(impl_self_ty),
        })
    }

    /// Direct zero-copy slice of indexed items.
    #[inline]
    pub fn items(&self) -> &'a [IndexedItem] {
        self.snapshot.items()
    }

    /// Direct zero-copy slice of sorted forward edges.
    #[inline]
    pub fn edges(&self) -> &'a [GraphEdge] {
        self.snapshot.fwd_edges()
    }

    /// Direct zero-copy slice of verified `BZAT01` attestations.
    #[inline]
    pub fn attestations(&self) -> &'a [AttestationSummary] {
        self.snapshot.attestations()
    }

    #[inline]
    pub fn param_count(&self) -> usize {
        self.param_item_idx.len()
    }

    #[inline]
    pub fn field_count(&self) -> usize {
        self.field_item_idx.len()
    }

    #[inline]
    pub fn impl_count(&self) -> usize {
        self.impl_item_idx.len()
    }

    #[inline]
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let SnapshotColumns {
            snapshot: _,
            param_item_idx,
            param_pos,
            param_name,
            param_type,
            field_item_idx,
            field_pos,
            field_name,
            field_type,
            field_vis,
            impl_item_idx,
            impl_target_idx,
            impl_trait,
            impl_self_ty,
        } = self;
        let _g1 = LinearGuard::new(impl_self_ty, move |v| v.free(alloc));
        let _g2 = LinearGuard::new(impl_trait, move |v| v.free(alloc));
        let _g3 = LinearGuard::new(impl_target_idx, move |v| v.free(alloc));
        let _g4 = LinearGuard::new(impl_item_idx, move |v| v.free(alloc));
        let _g5 = LinearGuard::new(field_vis, move |v| v.free(alloc));
        let _g6 = LinearGuard::new(field_type, move |v| v.free(alloc));
        let _g7 = LinearGuard::new(field_name, move |v| v.free(alloc));
        let _g8 = LinearGuard::new(field_pos, move |v| v.free(alloc));
        let _g9 = LinearGuard::new(field_item_idx, move |v| v.free(alloc));
        let _g10 = LinearGuard::new(param_type, move |v| v.free(alloc));
        let _g11 = LinearGuard::new(param_name, move |v| v.free(alloc));
        let _g12 = LinearGuard::new(param_pos, move |v| v.free(alloc));
        param_item_idx.free(alloc);
    }
}

impl<'a, 'b, 'id, A: Allocator> DropWith<&'b BrandedAlloc<'id, A>> for SnapshotColumns<'a, 'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'b BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Zero-copy iterator extracting `(param_name, param_type)` pairs from a canonical Rust `fn` surface.
fn iter_fn_params(surface: &str) -> impl Iterator<Item = (&str, &str)> {
    let bytes = surface.as_bytes();
    // Find `fn ` keyword then the first top-level `(` ... matching `)`.
    let param_slice = if let Some(fn_pos) = find_kw(surface, "fn") {
        let after_fn = &surface[fn_pos + 2..];
        if let Some(open) = find_top_level_char(after_fn, b'(') {
            let inside = &after_fn[open + 1..];
            if let Some(close) = find_matching_delim(inside, b'(', b')') {
                &inside[..close]
            } else {
                ""
            }
        } else {
            ""
        }
    } else if bytes.is_empty() {
        ""
    } else {
        ""
    };

    SplitTopLevelComma { rest: param_slice }.filter_map(|raw| {
        let trimmed = raw.trim();
        if trimmed.is_empty() {
            return None;
        }
        if let Some(colon) = find_top_level_char(trimmed, b':') {
            let lhs = trimmed[..colon].trim();
            let rhs = trimmed[colon + 1..].trim();
            let name = lhs.strip_prefix("mut ").unwrap_or(lhs).trim();
            Some((name, rhs))
        } else if trimmed.contains("self") {
            Some(("self", trimmed))
        } else {
            None
        }
    })
}

/// Zero-copy iterator extracting `(visibility, field_name, field_type)` from a Rust `struct` surface.
fn iter_struct_fields(surface: &str) -> impl Iterator<Item = (&str, &str, &str)> {
    let body_slice = if let Some(open) = find_top_level_char(surface, b'{') {
        let inside = &surface[open + 1..];
        if let Some(close) = find_matching_delim(inside, b'{', b'}') {
            &inside[..close]
        } else {
            ""
        }
    } else {
        ""
    };

    SplitTopLevelComma { rest: body_slice }.filter_map(|raw| {
        let trimmed = raw.trim();
        if trimmed.is_empty() {
            return None;
        }
        // Skip leading attributes (`#[...]`) on fields.
        let mut s = trimmed;
        while s.starts_with("#[") {
            if let Some(end) = find_matching_delim(&s[2..], b'[', b']') {
                s = s[2 + end + 1..].trim_start();
            } else {
                break;
            }
        }
        let colon = find_top_level_char(s, b':')?;
        let lhs = s[..colon].trim();
        let fty = s[colon + 1..].trim();
        let (vis, fname) = if let Some(rest) = lhs.strip_prefix("pub") {
            if let Some(after_paren) = rest.trim_start().strip_prefix('(') {
                if let Some(close) = find_matching_delim(after_paren, b'(', b')') {
                    let vis_end = lhs.len() - after_paren.len() + close + 1;
                    (lhs[..vis_end].trim(), lhs[vis_end..].trim())
                } else {
                    ("pub", rest.trim())
                }
            } else {
                ("pub", rest.trim())
            }
        } else {
            ("", lhs)
        };
        if fname.is_empty() {
            None
        } else {
            Some((vis, fname, fty))
        }
    })
}

struct SplitTopLevelComma<'a> {
    rest: &'a str,
}

impl<'a> Iterator for SplitTopLevelComma<'a> {
    type Item = &'a str;

    fn next(&mut self) -> Option<&'a str> {
        if self.rest.is_empty() {
            return None;
        }
        let b = self.rest.as_bytes();
        let mut depth_paren = 0u32;
        let mut depth_angle = 0u32;
        let mut depth_brack = 0u32;
        let mut depth_brace = 0u32;
        for (i, &ch) in b.iter().enumerate() {
            match ch {
                b'(' => depth_paren += 1,
                b')' => depth_paren = depth_paren.saturating_sub(1),
                b'<' => depth_angle += 1,
                b'>' => {
                    // Ignore `->` arrow so return types don't underflow angle depth.
                    if i == 0 || b[i - 1] != b'-' {
                        depth_angle = depth_angle.saturating_sub(1);
                    }
                }
                b'[' => depth_brack += 1,
                b']' => depth_brack = depth_brack.saturating_sub(1),
                b'{' => depth_brace += 1,
                b'}' => depth_brace = depth_brace.saturating_sub(1),
                b',' if depth_paren == 0
                    && depth_angle == 0
                    && depth_brack == 0
                    && depth_brace == 0 =>
                {
                    let part = &self.rest[..i];
                    self.rest = &self.rest[i + 1..];
                    return Some(part);
                }
                _ => {}
            }
        }
        let tail = self.rest;
        self.rest = "";
        Some(tail)
    }
}

fn find_kw(s: &str, kw: &str) -> Option<usize> {
    let sb = s.as_bytes();
    let kb = kw.as_bytes();
    if sb.len() < kb.len() {
        return None;
    }
    for i in 0..=sb.len() - kb.len() {
        if &sb[i..i + kb.len()] == kb {
            let prev_ok = i == 0 || !is_ident_byte(sb[i - 1]);
            let next_ok = i + kb.len() == sb.len() || !is_ident_byte(sb[i + kb.len()]);
            if prev_ok && next_ok {
                return Some(i);
            }
        }
    }
    None
}

#[inline]
fn is_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn find_top_level_char(s: &str, target: u8) -> Option<usize> {
    let b = s.as_bytes();
    let mut depth_paren = 0u32;
    let mut depth_angle = 0u32;
    let mut depth_brack = 0u32;
    let mut depth_brace = 0u32;
    for (i, &ch) in b.iter().enumerate() {
        if ch == target
            && depth_paren == 0
            && depth_angle == 0
            && depth_brack == 0
            && depth_brace == 0
        {
            return Some(i);
        }
        match ch {
            b'(' => depth_paren += 1,
            b')' => depth_paren = depth_paren.saturating_sub(1),
            b'<' => depth_angle += 1,
            b'>' => {
                if i == 0 || b[i - 1] != b'-' {
                    depth_angle = depth_angle.saturating_sub(1);
                }
            }
            b'[' => depth_brack += 1,
            b']' => depth_brack = depth_brack.saturating_sub(1),
            b'{' => depth_brace += 1,
            b'}' => depth_brace = depth_brace.saturating_sub(1),
            _ => {}
        }
    }
    None
}

fn find_matching_delim(s: &str, open: u8, close: u8) -> Option<usize> {
    let mut depth = 1u32;
    for (i, &ch) in s.as_bytes().iter().enumerate() {
        if ch == open {
            depth += 1;
        } else if ch == close {
            depth -= 1;
            if depth == 0 {
                return Some(i);
            }
        }
    }
    None
}

// ---------------------------------------------------------------------------
// 2. Stratified Semi-Naive Datalog IR & Fixpoint Engine
// ---------------------------------------------------------------------------

/// Identifier of an EDB or IDB relation.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct PredId(pub u16);

/// Interned string handle referencing a zero-copy `&'a str` in [`DatalogResult`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct StrId(pub u32);

/// Compact scalar value stored in Datalog tuples (`8` bytes, `Copy`, zero heap allocation).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Val {
    /// Dense item index inside `TypedSnapshot::items()`.
    Item(u32),
    /// Unsigned integer (parameter position, field position, attestation index, etc.).
    Int(u32),
    /// Interned string ID (resolves to `&'a str` in `DatalogResult::resolve_str`).
    Str(StrId),
    /// Typed `MerkleEdge` kind.
    EdgeKind(EdgeKind),
    /// Typed Rust `ItemKind`.
    ItemKind(ItemKind),
    /// Typed `BZAT01` attestation verdict.
    Verdict(CommandVerdict),
}

/// Fixed-capacity Datalog tuple (`32` bytes, `Copy`, zero per-row heap allocation).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Row(pub [Val; MAX_ARITY]);

impl Row {
    pub const ZERO: Row = Row([Val::Int(0); MAX_ARITY]);

    #[inline]
    pub const fn new1(a: Val) -> Row {
        Row([a, Val::Int(0), Val::Int(0), Val::Int(0)])
    }

    #[inline]
    pub const fn new2(a: Val, b: Val) -> Row {
        Row([a, b, Val::Int(0), Val::Int(0)])
    }

    #[inline]
    pub const fn new3(a: Val, b: Val, c: Val) -> Row {
        Row([a, b, c, Val::Int(0)])
    }

    #[inline]
    pub const fn new4(a: Val, b: Val, c: Val, d: Val) -> Row {
        Row([a, b, c, d])
    }

    #[inline]
    pub const fn col(&self, idx: usize) -> Val {
        self.0[idx]
    }
}

/// Term inside a Datalog atom: either a rule-local variable (`0..16`) or a constant [`Val`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Term {
    Var(u8),
    Const(Val),
}

/// Positive or negated Datalog literal (up to `MAX_ARITY = 4` arguments, `Copy`, zero alloc).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Atom {
    pub pred: PredId,
    pub negated: bool,
    pub arity: u8,
    pub args: [Term; MAX_ARITY],
}

impl Atom {
    /// Positive literal `pred(args...)`.
    pub const fn pos(pred: PredId, args: &[Term]) -> Atom {
        Self::make(pred, false, args)
    }

    /// Stratified negated literal `!pred(args...)`.
    pub const fn neg(pred: PredId, args: &[Term]) -> Atom {
        Self::make(pred, true, args)
    }

    const fn make(pred: PredId, negated: bool, args: &[Term]) -> Atom {
        let mut arr = [Term::Const(Val::Int(0)); MAX_ARITY];
        let mut i = 0;
        while i < args.len() && i < MAX_ARITY {
            arr[i] = args[i];
            i += 1;
        }
        Atom { pred, negated, arity: args.len() as u8, args: arr }
    }
}

/// One Datalog Horn clause (`head :- body[0], body[1], ...`, `Copy`, zero alloc).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Rule {
    pub head: Atom,
    pub body: [Atom; MAX_BODY_ATOMS],
    pub body_len: u8,
}

impl Rule {
    /// Constructs a Datalog rule `head :- body...`.
    pub const fn new(head: Atom, body: &[Atom]) -> Rule {
        let mut arr = [Atom::pos(PredId(0), &[]); MAX_BODY_ATOMS];
        let mut i = 0;
        while i < body.len() && i < MAX_BODY_ATOMS {
            arr[i] = body[i];
            i += 1;
        }
        Rule { head, body: arr, body_len: body.len() as u8 }
    }

    #[inline]
    pub fn body_slice(&self) -> &[Atom] {
        &self.body[..self.body_len as usize]
    }
}

/// Explicit fixpoint execution bounds (Rule 18 bounded progress).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct DatalogLimits {
    pub max_iterations: u32,
    pub max_rows_per_relation: usize,
    pub max_total_rows: usize,
}

impl DatalogLimits {
    pub const DEFAULT: DatalogLimits = DatalogLimits {
        max_iterations: 1024,
        max_rows_per_relation: 100_000,
        max_total_rows: 500_000,
    };
}

/// Zero-copy string interner used when building Datalog rules and inspecting results.
///
/// Stores **no allocator** (`16` bytes on 64-bit).
#[blaze::linear]
pub struct StrInterner<'a, 'id> {
    brand: PhantomData<fn(&'id ()) -> &'id ()>,
    strings: CompactVec<&'a str>,
}

impl core::fmt::Debug for StrInterner<'_, '_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("StrInterner").field("strings", &self.strings.as_slice()).finish()
    }
}

impl<'a, 'id> StrInterner<'a, 'id> {
    #[inline]
    pub const fn new() -> StrInterner<'a, 'id> {
        StrInterner { brand: PhantomData, strings: CompactVec::new() }
    }

    /// Interns `s` (borrowing `&'a str` with zero string copies) and returns its [`StrId`].
    pub fn intern<A: Allocator>(
        &mut self,
        s: &'a str,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<StrId, CodeDbError> {
        let erased = Erased::new(alloc.alloc());
        with alloc = erased.handle() {
            self.intern_in(s)
        }
    }

    fn intern_in(&mut self, s: &'a str) -> Result<StrId, CodeDbError> using alloc: Alloc<'_> {
        for (i, &existing) in self.strings.as_slice().iter().enumerate() {
            if existing == s {
                return Ok(StrId(i as u32));
            }
        }
        let id = u32::try_from(self.strings.len()).map_err(|_| CodeDbError::LengthOverflow)?;
        self.strings.try_push(s).map_err(|_| CodeDbError::AllocFailure)?;
        Ok(StrId(id))
    }

    #[inline]
    pub fn resolve(&self, id: StrId) -> Option<&'a str> {
        self.strings.as_slice().get(id.0 as usize).copied()
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.strings.len()
    }

    #[inline]
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let erased = Erased::new(alloc.alloc());
        self.strings.drop_with(erased.handle());
    }
}

impl<'a, 'b, 'id, A: Allocator> DropWith<&'b BrandedAlloc<'id, A>> for StrInterner<'a, 'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'b BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Metadata entry for one materialized relation inside [`DatalogResult`]'s single contiguous row buffer.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RelationMeta {
    pub pred: PredId,
    pub arity: u8,
    pub start: u32,
    pub len: u32,
}

/// Sort direction for [`SelectSpec`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SortDir {
    Asc,
    Desc,
}

/// Comparison operator for [`ColFilter`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FilterOp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

/// One column predicate inside [`SelectSpec`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ColFilter {
    pub col: u8,
    pub op: FilterOp,
    pub value: Val,
}

/// Relational `select` query specification (filter + deterministic sort + top-K limit).
#[derive(Clone, Copy, Debug)]
pub struct SelectSpec<'a> {
    pub pred: PredId,
    pub filters: &'a [ColFilter],
    pub sort_by: Option<(u8, SortDir)>,
    pub limit: Option<usize>,
}

/// Result of [`evaluate_datalog`]: packs ALL EDB + derived IDB relations into **one contiguous
/// row buffer** with O(1) zero-copy slice lookup and zero stored allocators.
#[blaze::linear]
pub struct DatalogResult<'a, 'id> {
    pub iterations_run: u32,
    pub strata_count: u16,
    relations: CompactVec<RelationMeta>,
    rows: CompactVec<Row>,
    strings: StrInterner<'a, 'id>,
}

impl core::fmt::Debug for DatalogResult<'_, '_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("DatalogResult")
            .field("iterations_run", &self.iterations_run)
            .field("strata_count", &self.strata_count)
            .field("relations", &self.relations.as_slice())
            .field("rows", &self.rows.as_slice())
            .field("strings", &self.strings)
            .finish()
    }
}

impl<'a, 'id> DatalogResult<'a, 'id> {
    /// Zero-copy slice of all sorted, deduplicated tuples for predicate `pred`.
    pub fn rows(&self, pred: PredId) -> &[Row] {
        for m in self.relations.as_slice() {
            if m.pred == pred {
                let s = m.start as usize;
                let e = s + m.len as usize;
                return self.rows.as_slice().get(s..e).unwrap_or(&[]);
            }
        }
        &[]
    }

    /// Resolves an interned [`StrId`] back to its zero-copy `&'a str`.
    #[inline]
    pub fn resolve_str(&self, id: StrId) -> Option<&'a str> {
        self.strings.resolve(id)
    }

    /// Total number of materialized tuples across all relations.
    #[inline]
    pub fn total_rows(&self) -> usize {
        self.rows.len()
    }

    /// Relational `select(...)` helper: filters `spec.pred`, sorts deterministically by
    /// `spec.sort_by` (tie-breaking by full row tuple), and truncates to `spec.limit` (top-K).
    pub fn select<A: Allocator>(
        &self,
        spec: &SelectSpec<'_>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<UnmanagedVec<'id, Row>, CodeDbError> {
        let src = self.rows(spec.pred);
        let mut out = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, Row>| v.free(alloc),
        );
        for &row in src {
            let mut keep = true;
            for f in spec.filters {
                let c = usize::from(f.col);
                if c >= MAX_ARITY {
                    keep = false;
                    break;
                }
                let v = row.0[c];
                let ord = v.cmp(&f.value);
                let ok = match f.op {
                    FilterOp::Eq => ord == Ordering::Equal,
                    FilterOp::Ne => ord != Ordering::Equal,
                    FilterOp::Lt => ord == Ordering::Less,
                    FilterOp::Le => ord != Ordering::Greater,
                    FilterOp::Gt => ord == Ordering::Greater,
                    FilterOp::Ge => ord != Ordering::Less,
                };
                if !ok {
                    keep = false;
                    break;
                }
            }
            if keep {
                out.try_push(alloc, row).map_err(|_| CodeDbError::AllocFailure)?;
            }
        }
        if let Some((col, dir)) = spec.sort_by {
            let c = usize::from(col).min(MAX_ARITY - 1);
            out.sort_unstable_by(|a, b| {
                let primary = a.0[c].cmp(&b.0[c]);
                let directed = match dir {
                    SortDir::Asc => primary,
                    SortDir::Desc => primary.reverse(),
                };
                directed.then_with(|| a.cmp(b))
            });
        }
        if let Some(k) = spec.limit
            && out.len() > k
        {
            out.truncate(k);
        }
        Ok(LinearGuard::dismiss(out))
    }

    #[inline]
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let DatalogResult { iterations_run: _, strata_count: _, relations, rows, strings } = self;
        let _g1 = LinearGuard::new(strings, move |s| s.free(alloc));
        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();
        let _g2 = LinearGuard::new(rows, move |v| v.drop_with(alloc_cap));
        relations.drop_with(alloc_cap);
    }
}

impl<'a, 'b, 'id, A: Allocator> DropWith<&'b BrandedAlloc<'id, A>> for DatalogResult<'a, 'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'b BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Evaluates a stratified semi-naive Datalog program (`rules`) over `columns` (built from a
/// [`TypedSnapshot`]) with string constants pre-interned in `interner`.
///
/// - Rejects unstratifiable negative cycles (`CodeDbError::Datalog`).
/// - Enforces strict iteration and row budgets (`limits`, Rule 18).
/// - Uses genuine semi-naive delta joins inside every recursive stratum and terminates cleanly on
///   arbitrary cyclic call/type graphs.
pub fn evaluate_datalog<'a, 'id, A: Allocator>(
    columns: &SnapshotColumns<'a, 'id>,
    interner: StrInterner<'a, 'id>,
    rules: &[Rule],
    limits: DatalogLimits,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<DatalogResult<'a, 'id>, CodeDbError> {
    let branded_alloc = alloc;
    let erased = Erased::new(branded_alloc.alloc());
    with alloc = erased.handle() {
        evaluate_datalog_in(columns, interner, rules, limits, branded_alloc)
    }
}

fn evaluate_datalog_in<'a, 'id, A: Allocator>(
    columns: &SnapshotColumns<'a, 'id>,
    interner: StrInterner<'a, 'id>,
    rules: &[Rule],
    limits: DatalogLimits,
    branded_alloc: &BrandedAlloc<'id, A>,
) -> Result<DatalogResult<'a, 'id>, CodeDbError> using alloc: Alloc<'_> {
    let mut interner_guard =
        LinearGuard::new(interner, move |s: StrInterner<'a, 'id>| s.free(branded_alloc));

    // Validate rules: arity bounds, head must be positive and non-EDB, var bounds.
    for r in rules {
        if r.head.negated {
            return Err(CodeDbError::Datalog { what: "rule head cannot be negated" });
        }
        if r.head.pred.0 < FIRST_USER_PRED {
            return Err(CodeDbError::Datalog { what: "cannot derive built-in EDB predicate" });
        }
        if usize::from(r.head.arity) > MAX_ARITY || usize::from(r.body_len) > MAX_BODY_ATOMS {
            return Err(CodeDbError::Datalog { what: "rule exceeds MAX_ARITY or MAX_BODY_ATOMS" });
        }
        for b in r.body_slice() {
            if usize::from(b.arity) > MAX_ARITY {
                return Err(CodeDbError::Datalog { what: "body atom exceeds MAX_ARITY" });
            }
            for t in &b.args[..usize::from(b.arity)] {
                if let Term::Var(v) = *t
                    && usize::from(v) >= MAX_RULE_VARS
                {
                    return Err(CodeDbError::Datalog { what: "variable id exceeds MAX_RULE_VARS" });
                }
            }
        }
    }

    // Collect distinct predicate IDs (EDB + all IDB predicates mentioned in rules).
    let mut preds = LinearGuard::new(
        CompactVec::new(),
        move |v: CompactVec<(PredId, u8)>| v.drop_with(alloc),
    );
    let builtin_preds = [
        (EDB_ITEM, 4u8),
        (EDB_ITEM_PUB, 1u8),
        (EDB_PARAM, 3u8),
        (EDB_PARAM_TY, 4u8),
        (EDB_FIELD, 4u8),
        (EDB_EDGE, 3u8),
        (EDB_IMPL, 4u8),
        (EDB_ATTESTATION, 3u8),
    ];
    for p in builtin_preds {
        preds.try_push(p).map_err(|_| CodeDbError::AllocFailure)?;
    }
    for r in rules {
        register_pred(&mut preds, r.head.pred, r.head.arity)?;
        for b in r.body_slice() {
            register_pred(&mut preds, b.pred, b.arity)?;
        }
    }

    let pred_count = preds.len();

    // Stratification: assign stratum 0 to EDBs and relax strata for IDBs.
    let mut strata = LinearGuard::new(
        CompactVec::try_from_elem(0, pred_count).map_err(|_| CodeDbError::AllocFailure)?,
        move |v: CompactVec<u16>| v.drop_with(alloc),
    );

    let max_stratum_bound = u16::try_from(pred_count).map_err(|_| CodeDbError::LengthOverflow)?;
    for _ in 0..=pred_count {
        let mut changed = false;
        for r in rules {
            let Some(h_idx) = pred_slot(preds.as_slice(), r.head.pred) else { continue };
            for b in r.body_slice() {
                let Some(b_idx) = pred_slot(preds.as_slice(), b.pred) else { continue };
                let need = if b.negated { strata[b_idx].saturating_add(1) } else { strata[b_idx] };
                if need > strata[h_idx] {
                    if need > max_stratum_bound {
                        return Err(CodeDbError::Datalog {
                            what: "unstratifiable negative cycle",
                        });
                    }
                    strata[h_idx] = need;
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    // Verify no negative edge violates strict stratum ordering.
    for r in rules {
        let Some(h_idx) = pred_slot(preds.as_slice(), r.head.pred) else { continue };
        for b in r.body_slice() {
            let Some(b_idx) = pred_slot(preds.as_slice(), b.pred) else { continue };
            if b.negated && strata[h_idx] <= strata[b_idx] {
                return Err(CodeDbError::Datalog { what: "unstratifiable negative cycle" });
            }
        }
    }

    let max_stratum = strata.as_slice().iter().copied().max().unwrap_or(0);

    // Working per-predicate tables (`total` and `delta`), each sorted & deduplicated.
    let mut tables = LinearGuard::new(
        CompactVec::try_with_capacity(pred_count).map_err(|_| CodeDbError::AllocFailure)?,
        move |v: CompactVec<CompactVec<Row>>| v.drop_with_alloc_elems(alloc),
    );
    let mut deltas = LinearGuard::new(
        CompactVec::try_with_capacity(pred_count).map_err(|_| CodeDbError::AllocFailure)?,
        move |v: CompactVec<CompactVec<Row>>| v.drop_with_alloc_elems(alloc),
    );
    for _ in 0..pred_count {
        if let Err(r) = tables.try_push(CompactVec::new()) {
            r.value.drop_with(alloc);
            return Err(CodeDbError::AllocFailure);
        }
        if let Err(r) = deltas.try_push(CompactVec::new()) {
            r.value.drop_with(alloc);
            return Err(CodeDbError::AllocFailure);
        }
    }

    // Populate built-in EDB relations directly from zero-copy `SnapshotColumns`.
    populate_edbs(columns, &mut interner_guard, &mut tables, limits)?;

    let mut total_row_count: usize = tables.as_slice().iter().map(|t| t.len()).sum();
    let mut iterations_run = 0u32;

    // Evaluate stratum by stratum (0..=max_stratum) via semi-naive fixpoint!
    for stratum in 0..=max_stratum {
        // Check if any rules belong to this stratum.
        let has_stratum_rules = rules.iter().any(|r| {
            pred_slot(preds.as_slice(), r.head.pred).is_some_and(|hi| strata[hi] == stratum)
        });
        if !has_stratum_rules {
            continue;
        }

        // Clear deltas for predicates in this stratum.
        for p in 0..pred_count {
            if strata[p] == stratum && preds[p].0.0 >= FIRST_USER_PRED {
                deltas[p].clear();
            }
        }

        // Round 0: full evaluation over all rules in this stratum to seed initial deltas.
        let mut next_deltas = LinearGuard::new(
            CompactVec::try_with_capacity(pred_count).map_err(|_| CodeDbError::AllocFailure)?,
            move |v: CompactVec<CompactVec<Row>>| v.drop_with_alloc_elems(alloc),
        );
        for _ in 0..pred_count {
            if let Err(r) = next_deltas.try_push(CompactVec::new()) {
                r.value.drop_with(alloc);
                return Err(CodeDbError::AllocFailure);
            }
        }

        // Iterative semi-naive loop (round 0 uses full `tables`; rounds >= 1 join >= 1 body atom
        // against `deltas`!).
        let mut round = 0u32;
        loop {
            if iterations_run >= limits.max_iterations {
                return Err(CodeDbError::Datalog { what: "DatalogLimits::max_iterations exceeded" });
            }
            iterations_run = iterations_run.saturating_add(1);

            for nd in next_deltas.as_mut_slice() {
                nd.clear();
            }

            for r in rules {
                let Some(h_idx) = pred_slot(preds.as_slice(), r.head.pred) else { continue };
                if strata[h_idx] != stratum {
                    continue;
                }
                if round == 0 {
                    // Seed pass: evaluate rule using full `tables`.
                    eval_rule_into(
                        r,
                        None,
                        preds.as_slice(),
                        tables.as_slice(),
                        deltas.as_slice(),
                        &mut next_deltas[h_idx],
                        limits.max_rows_per_relation,
                    )?;
                } else {
                    // Semi-naive pass: for each positive body atom whose pred is in this stratum
                    // and has non-empty delta, join that atom against `deltas`!
                    for (bi, b) in r.body_slice().iter().enumerate() {
                        if b.negated {
                            continue;
                        }
                        let Some(b_slot) = pred_slot(preds.as_slice(), b.pred) else { continue };
                        if strata[b_slot] == stratum
                            && b.pred.0 >= FIRST_USER_PRED
                            && !deltas[b_slot].is_empty()
                        {
                            eval_rule_into(
                                r,
                                Some(bi),
                                preds.as_slice(),
                                tables.as_slice(),
                                deltas.as_slice(),
                                &mut next_deltas[h_idx],
                                limits.max_rows_per_relation,
                            )?;
                        }
                    }
                }
            }

            // Merge genuinely new rows from `next_deltas` into `tables` and move them to `deltas`.
            let mut any_new = false;
            for p in 0..pred_count {
                if strata[p] != stratum || preds[p].0.0 < FIRST_USER_PRED {
                    continue;
                }
                deltas[p].clear();
                if next_deltas[p].is_empty() {
                    continue;
                }
                next_deltas[p].sort_unstable();
                dedup_rows(&mut next_deltas[p]);

                for &cand in next_deltas[p].as_slice() {
                    if tables[p].as_slice().binary_search(&cand).is_err() {
                        deltas[p].try_push(cand).map_err(|_| CodeDbError::AllocFailure)?;
                    }
                }
                if !deltas[p].is_empty() {
                    any_new = true;
                    if tables[p].len().saturating_add(deltas[p].len())
                        > limits.max_rows_per_relation
                    {
                        return Err(CodeDbError::Datalog {
                            what: "DatalogLimits::max_rows_per_relation exceeded",
                        });
                    }
                    total_row_count = total_row_count.saturating_add(deltas[p].len());
                    if total_row_count > limits.max_total_rows {
                        return Err(CodeDbError::Datalog {
                            what: "DatalogLimits::max_total_rows exceeded",
                        });
                    }
                    tables[p]
                        .try_extend_from_slice(deltas[p].as_slice())
                        .map_err(|_| CodeDbError::AllocFailure)?;
                    tables[p].sort_unstable();
                }
            }

            round = round.saturating_add(1);
            if !any_new {
                break;
            }
        }
    }

    // Pack ALL EDB + IDB relations into ONE contiguous row buffer.
    let mut flat_rows = LinearGuard::new(
        CompactVec::try_with_capacity(total_row_count).map_err(|_| CodeDbError::AllocFailure)?,
        move |v: CompactVec<Row>| v.drop_with(alloc),
    );
    let mut rel_meta = LinearGuard::new(
        CompactVec::try_with_capacity(pred_count).map_err(|_| CodeDbError::AllocFailure)?,
        move |v: CompactVec<RelationMeta>| v.drop_with(alloc),
    );
    for (p, &(pred, arity)) in preds.as_slice().iter().enumerate() {
        let start = u32::try_from(flat_rows.len()).map_err(|_| CodeDbError::LengthOverflow)?;
        let len = u32::try_from(tables[p].len()).map_err(|_| CodeDbError::LengthOverflow)?;
        flat_rows
            .try_extend_from_slice(tables[p].as_slice())
            .map_err(|_| CodeDbError::AllocFailure)?;
        rel_meta
            .try_push(RelationMeta { pred, arity, start, len })
            .map_err(|_| CodeDbError::AllocFailure)?;
    }

    Ok(DatalogResult {
        iterations_run,
        strata_count: max_stratum.saturating_add(1),
        relations: LinearGuard::dismiss(rel_meta),
        rows: LinearGuard::dismiss(flat_rows),
        strings: LinearGuard::dismiss(interner_guard),
    })
}

fn populate_edbs<'a, 'id>(
    cols: &SnapshotColumns<'a, 'id>,
    interner: &mut StrInterner<'a, 'id>,
    tables: &mut CompactVec<CompactVec<Row>>,
    limits: DatalogLimits,
) -> Result<(), CodeDbError> using alloc: Alloc<'_> {
    let snap = cols.snapshot;

    // 0: EDB_ITEM(item_idx, kind, name_str, mod_str) and 1: EDB_ITEM_PUB(item_idx)
    for (idx, it) in cols.items().iter().enumerate() {
        let idx_u32 = u32::try_from(idx).map_err(|_| CodeDbError::LengthOverflow)?;
        let meta = snap.item_meta(idx);
        let name_id = interner.intern_in(meta.map_or("", |m| m.item_name))?;
        let mod_id = interner.intern_in(meta.map_or("", |m| m.module_path))?;
        tables[0]
            .try_push(
                Row::new4(Val::Item(idx_u32), Val::ItemKind(it.kind), Val::Str(name_id), Val::Str(mod_id)),
            )
            .map_err(|_| CodeDbError::AllocFailure)?;
        if meta.is_some_and(|m| m.visibility.starts_with("pub")) {
            tables[1]
                .try_push(Row::new1(Val::Item(idx_u32)))
                .map_err(|_| CodeDbError::AllocFailure)?;
        }
    }

    // 2: EDB_PARAM(item_idx, pos, name) and 3: EDB_PARAM_TY(item_idx, pos, name, ty)
    for i in 0..cols.param_count() {
        let item_idx = cols.param_item_idx[i];
        let pos = u32::from(cols.param_pos[i]);
        let name_id = interner.intern_in(cols.param_name[i])?;
        let ty_id = interner.intern_in(cols.param_type[i])?;
        tables[2]
            .try_push(Row::new3(Val::Item(item_idx), Val::Int(pos), Val::Str(name_id)))
            .map_err(|_| CodeDbError::AllocFailure)?;
        tables[3]
            .try_push(
                Row::new4(Val::Item(item_idx), Val::Int(pos), Val::Str(name_id), Val::Str(ty_id)),
            )
            .map_err(|_| CodeDbError::AllocFailure)?;
    }

    // 4: EDB_FIELD(item_idx, pos, name, ty)
    for i in 0..cols.field_count() {
        let item_idx = cols.field_item_idx[i];
        let pos = u32::from(cols.field_pos[i]);
        let name_id = interner.intern_in(cols.field_name[i])?;
        let ty_id = interner.intern_in(cols.field_type[i])?;
        tables[4]
            .try_push(
                Row::new4(Val::Item(item_idx), Val::Int(pos), Val::Str(name_id), Val::Str(ty_id)),
            )
            .map_err(|_| CodeDbError::AllocFailure)?;
    }

    // 5: EDB_EDGE(from_idx, edge_kind, to_idx)
    for e in cols.edges() {
        tables[5]
            .try_push(Row::new3(Val::Item(e.from_idx), Val::EdgeKind(e.edge_kind), Val::Item(e.to_idx)))
            .map_err(|_| CodeDbError::AllocFailure)?;
    }

    // 6: EDB_IMPL(impl_idx, target_idx, trait_str, self_ty_str)
    for i in 0..cols.impl_count() {
        let tr_id = interner.intern_in(cols.impl_trait[i])?;
        let sty_id = interner.intern_in(cols.impl_self_ty[i])?;
        tables[6]
            .try_push(
                Row::new4(
                    Val::Item(cols.impl_item_idx[i]),
                    Val::Item(cols.impl_target_idx[i]),
                    Val::Str(tr_id),
                    Val::Str(sty_id),
                ),
            )
            .map_err(|_| CodeDbError::AllocFailure)?;
    }

    // 7: EDB_ATTESTATION(item_idx, verdict, att_idx)
    for (att_idx, att) in cols.attestations().iter().enumerate() {
        let att_u32 = u32::try_from(att_idx).map_err(|_| CodeDbError::LengthOverflow)?;
        for (item_idx, it) in cols.items().iter().enumerate() {
            if snap.attestation_covers_node(att_idx, it.node_digest) {
                let item_u32 = u32::try_from(item_idx).map_err(|_| CodeDbError::LengthOverflow)?;
                tables[7]
                    .try_push(
                        Row::new3(Val::Item(item_u32), Val::Verdict(att.verdict), Val::Int(att_u32)),
                    )
                    .map_err(|_| CodeDbError::AllocFailure)?;
            }
        }
    }

    for i in 0..8 {
        let t = &mut tables[i];
        t.sort_unstable();
        dedup_rows(t);
        if t.len() > limits.max_rows_per_relation {
            return Err(CodeDbError::Datalog { what: "EDB exceeds max_rows_per_relation" });
        }
    }
    Ok(())
}

/// Evaluates one rule using an iterative explicit-stack backtracking join (zero recursion!).
fn eval_rule_into(
    rule: &Rule,
    delta_atom_idx: Option<usize>,
    preds: &[(PredId, u8)],
    tables: &[CompactVec<Row>],
    deltas: &[CompactVec<Row>],
    out: &mut CompactVec<Row>,
    max_rows: usize,
) -> Result<(), CodeDbError> using alloc: Alloc<'_> {
    // Partition body into positive atoms first, then negated atoms (checked once positive vars
    // are bound!).
    let mut pos_order = [0usize; MAX_BODY_ATOMS];
    let mut pos_len = 0usize;
    let mut neg_order = [0usize; MAX_BODY_ATOMS];
    let mut neg_len = 0usize;

    // Put the delta atom first (if present) for fast semi-naive join pruning!
    if let Some(di) = delta_atom_idx {
        pos_order[pos_len] = di;
        pos_len += 1;
    }
    for (i, b) in rule.body_slice().iter().enumerate() {
        if Some(i) == delta_atom_idx {
            continue;
        }
        if b.negated {
            neg_order[neg_len] = i;
            neg_len += 1;
        } else {
            pos_order[pos_len] = i;
            pos_len += 1;
        }
    }

    // Special case: ground fact rule with empty positive body.
    if pos_len == 0 {
        let env = [None; MAX_RULE_VARS];
        if check_negated(rule, &neg_order[..neg_len], &env, preds, tables)
            && let Some(row) = materialize_head(&rule.head, &env)
        {
            out.try_push(row).map_err(|_| CodeDbError::AllocFailure)?;
        }
        return Ok(());
    }

    // Explicit join stack (fixed max depth = MAX_BODY_ATOMS = 8 -> zero heap allocations!).
    let mut env_stack = [[None::<Val>; MAX_RULE_VARS]; MAX_BODY_ATOMS + 1];
    let mut cursor_stack = [0usize; MAX_BODY_ATOMS];
    let mut depth = 0usize;

    loop {
        if depth == pos_len {
            if check_negated(rule, &neg_order[..neg_len], &env_stack[depth], preds, tables)
                && let Some(row) = materialize_head(&rule.head, &env_stack[depth])
            {
                if out.len() >= max_rows {
                    return Err(CodeDbError::Datalog {
                        what: "DatalogLimits::max_rows_per_relation exceeded",
                    });
                }
                out.try_push(row).map_err(|_| CodeDbError::AllocFailure)?;
            }
            depth -= 1;
            continue;
        }

        let body_idx = pos_order[depth];
        let atom = &rule.body[body_idx];
        let Some(slot) = pred_slot(preds, atom.pred) else {
            if depth == 0 {
                break;
            }
            depth -= 1;
            continue;
        };
        let rel = if Some(body_idx) == delta_atom_idx {
            deltas[slot].as_slice()
        } else {
            tables[slot].as_slice()
        };

        // Advance cursor at `depth` until a matching row is found (using binary search on col 0
        // when col 0 is already bound!).
        if cursor_stack[depth] == 0
            && atom.arity > 0
            && let Some(bound0) = resolve_term(atom.args[0], &env_stack[depth])
        {
            cursor_stack[depth] = rel.partition_point(|row| row.0[0] < bound0);
        }

        let mut matched = false;
        while cursor_stack[depth] < rel.len() {
            let row = rel[cursor_stack[depth]];
            cursor_stack[depth] += 1;

            // Early exit when sorted col 0 passes bound0!
            if atom.arity > 0
                && let Some(bound0) = resolve_term(atom.args[0], &env_stack[depth])
                && row.0[0] > bound0
            {
                cursor_stack[depth] = rel.len();
                break;
            }

            let mut next_env = env_stack[depth];
            if unify_atom(atom, &row, &mut next_env) {
                env_stack[depth + 1] = next_env;
                if depth + 1 < pos_len {
                    cursor_stack[depth + 1] = 0;
                }
                depth += 1;
                matched = true;
                break;
            }
        }

        if !matched {
            if depth == 0 {
                break;
            }
            depth -= 1;
        }
    }

    Ok(())
}

#[inline]
fn resolve_term(t: Term, env: &[Option<Val>; MAX_RULE_VARS]) -> Option<Val> {
    match t {
        Term::Const(v) => Some(v),
        Term::Var(idx) => env[usize::from(idx)],
    }
}

fn unify_atom(atom: &Atom, row: &Row, env: &mut [Option<Val>; MAX_RULE_VARS]) -> bool {
    for i in 0..usize::from(atom.arity) {
        match atom.args[i] {
            Term::Const(c) => {
                if row.0[i] != c {
                    return false;
                }
            }
            Term::Var(v) => {
                let slot = &mut env[usize::from(v)];
                match *slot {
                    Some(existing) if existing != row.0[i] => return false,
                    Some(_) => {}
                    None => *slot = Some(row.0[i]),
                }
            }
        }
    }
    true
}

fn check_negated(
    rule: &Rule,
    neg_indices: &[usize],
    env: &[Option<Val>; MAX_RULE_VARS],
    preds: &[(PredId, u8)],
    tables: &[CompactVec<Row>],
) -> bool {
    for &ni in neg_indices {
        let atom = &rule.body[ni];
        let Some(slot) = pred_slot(preds, atom.pred) else { continue };
        let rel = tables[slot].as_slice();
        // If all args are ground, O(log N) binary search; else scan matching prefix.
        let mut ground = Row::ZERO;
        let mut all_ground = true;
        for i in 0..usize::from(atom.arity) {
            if let Some(v) = resolve_term(atom.args[i], env) {
                ground.0[i] = v;
            } else {
                all_ground = false;
                break;
            }
        }
        if all_ground {
            if rel.binary_search(&ground).is_ok() {
                return false;
            }
        } else {
            for row in rel {
                let mut tmp = *env;
                if unify_atom(atom, row, &mut tmp) {
                    return false;
                }
            }
        }
    }
    true
}

fn materialize_head(head: &Atom, env: &[Option<Val>; MAX_RULE_VARS]) -> Option<Row> {
    let mut row = Row::ZERO;
    for i in 0..usize::from(head.arity) {
        row.0[i] = resolve_term(head.args[i], env)?;
    }
    Some(row)
}

fn register_pred(
    preds: &mut CompactVec<(PredId, u8)>,
    pred: PredId,
    arity: u8,
) -> Result<(), CodeDbError> using alloc: Alloc<'_> {
    for &(p, a) in preds.as_slice() {
        if p == pred {
            if a != arity {
                return Err(CodeDbError::Datalog { what: "inconsistent predicate arity" });
            }
            return Ok(());
        }
    }
    preds.try_push((pred, arity)).map_err(|_| CodeDbError::AllocFailure)?;
    Ok(())
}

#[inline]
fn pred_slot(preds: &[(PredId, u8)], pred: PredId) -> Option<usize> {
    preds.iter().position(|&(p, _)| p == pred)
}

fn dedup_rows(rows: &mut CompactVec<Row>) {
    let mut w = 0usize;
    for r in 0..rows.len() {
        let cur = rows[r];
        if w == 0 || rows[w - 1] != cur {
            rows[w] = cur;
            w += 1;
        }
    }
    rows.truncate(w);
}
