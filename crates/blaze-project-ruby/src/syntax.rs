//! Typed-snapshot Rust → DHH-clean Ruby syntax projection (`syntax.rs`).
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]`, **zero stored allocators**.
//!
//! - Unifies every `struct` / `enum` with ALL of its inherent and trait `impl` blocks across
//!   modules (via `ImplTarget` `MerkleEdge`s + self-type matching) into ONE clean `class Name ... end`.
//! - Rewrites Rust bodies into idiomatic Ruby (`def method(args)`, `def self.ctor`, `case`/`when`,
//!   `items.map { |x| ... }`, `items.select { |x| ... }`, `attr_accessor :x, :y`, `include Trait`).
//! - Elides Rust ceremony (`'a`/`'id` lifetimes, `&BrandedAlloc`/`&Cx` capability params,
//!   `pub(crate)`, verbose `where` bounds, turbofish `::<...>`) from Ruby output while packing
//!   100% of it into single-allocation [`RubyHoverMeta`] for interactive hover popovers!

#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_code_db::{CommandVerdict, TypedSnapshot};
use blaze_id::ItemKey;
use blaze_item_merkle::{ItemKind, NodeDigest};
use blaze_own::{BrandedAlloc, DropWith, LinearGuard, UnmanagedString, UnmanagedVec};
use blaze_project::ProjectError;

/// Compact 1-byte inferred effect bitset displayed in hover popovers (`EffectSet`).
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct EffectSet(pub u8);

impl EffectSet {
    pub const PURE: EffectSet = EffectSet(0);
    pub const ALLOC: u8 = 1 << 0;
    pub const IO: u8 = 1 << 1;
    pub const MUT: u8 = 1 << 2;
    pub const FALLIBLE: u8 = 1 << 3;
    pub const UNSAFE: u8 = 1 << 4;
    pub const ASYNC: u8 = 1 << 5;

    #[inline]
    pub const fn is_pure(self) -> bool {
        self.0 == 0
    }

    #[inline]
    pub const fn has(self, flag: u8) -> bool {
        self.0 & flag != 0
    }

    /// Formats a comma-separated human-readable effect label (`"pure"` or `"alloc, fallible"`).
    pub fn push_label<'id, A: Allocator>(
        self,
        out: &mut UnmanagedString<'id>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), ProjectError> {
        if self.is_pure() {
            out.try_push_str(alloc, "pure").map_err(|_| ProjectError::AllocFailure)?;
            return Ok(());
        }
        let flags = [
            (Self::ALLOC, "alloc"),
            (Self::IO, "io"),
            (Self::MUT, "mut"),
            (Self::FALLIBLE, "fallible"),
            (Self::UNSAFE, "unsafe"),
            (Self::ASYNC, "async"),
        ];
        let mut first = true;
        for (bit, name) in flags {
            if self.has(bit) {
                if !first {
                    out.try_push_str(alloc, ", ").map_err(|_| ProjectError::AllocFailure)?;
                }
                out.try_push_str(alloc, name).map_err(|_| ProjectError::AllocFailure)?;
                first = false;
            }
        }
        Ok(())
    }
}

/// Structured hover metadata preserving EVERY elided Rust detail in **one contiguous string
/// allocation** (`[u32; 8]` section boundaries, zero stored allocators).
#[blaze::linear]
#[derive(Debug)]
pub struct RubyHoverMeta<'id> {
    pub item_key: ItemKey,
    pub node_digest: NodeDigest,
    pub kind: ItemKind,
    pub effects: EffectSet,
    pub attestation: Option<CommandVerdict>,
    /// Packed sections: `[0]` ruby_name, `[1]` module_path, `[2]` rust_signature,
    /// `[3]` hidden_lifetimes, `[4]` hidden_capabilities, `[5]` hidden_where_bounds,
    /// `[6]` visibility.
    text: UnmanagedString<'id>,
    bounds: [u32; 8],
}

impl<'id> RubyHoverMeta<'id> {
    #[inline]
    fn section(&self, idx: usize) -> &str {
        let s = self.bounds[idx] as usize;
        let e = self.bounds[idx + 1] as usize;
        self.text.as_str().get(s..e).unwrap_or("")
    }

    #[inline]
    pub fn ruby_name(&self) -> &str {
        self.section(0)
    }

    #[inline]
    pub fn module_path(&self) -> &str {
        self.section(1)
    }

    #[inline]
    pub fn rust_signature(&self) -> &str {
        self.section(2)
    }

    #[inline]
    pub fn hidden_lifetimes(&self) -> &str {
        self.section(3)
    }

    #[inline]
    pub fn hidden_capabilities(&self) -> &str {
        self.section(4)
    }

    #[inline]
    pub fn hidden_where_bounds(&self) -> &str {
        self.section(5)
    }

    #[inline]
    pub fn visibility(&self) -> &str {
        self.section(6)
    }

    #[inline]
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.text.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for RubyHoverMeta<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// One projected DHH-clean Ruby unit (a unified `class Name ... end` merging `struct` + all its
/// cross-module `impl`s, a `module TraitName ... end`, a `def fn_name ... end`, or a constant),
/// paired with its exact original Rust code for instant `Ruby <-> Full Rust` toggling!
#[blaze::linear]
#[derive(Debug)]
pub struct RubyUnit<'id> {
    pub primary_key: ItemKey,
    pub meta: RubyHoverMeta<'id>,
    pub ruby_code: UnmanagedString<'id>,
    pub rust_code: UnmanagedString<'id>,
    /// All [`ItemKey`]s folded into this unit (`primary_key` + every unified `impl` block key).
    pub member_keys: UnmanagedVec<'id, ItemKey>,
}

impl<'id> RubyUnit<'id> {
    #[inline]
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let RubyUnit { primary_key: _, meta, ruby_code, rust_code, member_keys } = self;
        let _g1 = LinearGuard::new(member_keys, move |v| v.free(alloc));
        let _g2 = LinearGuard::new(rust_code, move |s| s.free(alloc));
        let _g3 = LinearGuard::new(ruby_code, move |s| s.free(alloc));
        meta.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for RubyUnit<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Complete Ruby projection of a [`TypedSnapshot`] (`units` ordered deterministically by
/// `(module_path, ruby_name)`), zero stored allocators.
#[blaze::linear]
#[derive(Debug)]
pub struct RubyProjectionModel<'id> {
    pub units: UnmanagedVec<'id, RubyUnit<'id>>,
}

impl<'id> RubyProjectionModel<'id> {
    #[inline]
    pub fn len(&self) -> usize {
        self.units.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.units.is_empty()
    }

    /// Finds the unit containing `key` (matching either `primary_key` or any unified `impl` key).
    pub fn unit_for_key(&self, key: ItemKey) -> Option<&RubyUnit<'id>> {
        for u in self.units.as_slice() {
            if u.primary_key == key || u.member_keys.as_slice().contains(&key) {
                return Some(u);
            }
        }
        None
    }

    #[inline]
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.units.free_elements_with(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for RubyProjectionModel<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Projects an entire [`TypedSnapshot`] into DHH-clean [`RubyUnit`]s, unifying every `struct` /
/// `enum` with ALL of its inherent & trait `impl` blocks across modules via `ImplTarget`
/// `MerkleEdge`s + self-type matching!
pub fn project_snapshot_to_ruby<'id, A: Allocator>(
    snapshot: &TypedSnapshot<'id>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<RubyProjectionModel<'id>, ProjectError> {
    let n = snapshot.item_count();
    let mut consumed = LinearGuard::new(
        UnmanagedVec::try_with_capacity_in(alloc, n).map_err(|_| ProjectError::AllocFailure)?,
        move |v: UnmanagedVec<'id, bool>| v.free(alloc),
    );
    consumed.try_resize(alloc, n, false).map_err(|_| ProjectError::AllocFailure)?;

    let mut units = LinearGuard::new(
        UnmanagedVec::new(),
        move |v: UnmanagedVec<'id, RubyUnit<'id>>| v.free_elements_with(alloc),
    );

    // Pass 1: Project every `Struct` and `Enum` unified with ALL its `impl` blocks across modules!
    for (idx, it) in snapshot.items().iter().enumerate() {
        if !matches!(it.kind, ItemKind::Struct | ItemKind::Enum) {
            continue;
        }
        consumed[idx] = true;
        let unit = project_type_with_impls(snapshot, idx, &mut consumed, alloc)?;
        if let Err(r) = units.try_push(alloc, unit) {
            r.value.free(alloc);
            return Err(ProjectError::AllocFailure);
        }
    }

    // Pass 2: Project remaining standalone items (`Trait`, `Fn`, `Const`, `Static`, `TypeAlias`,
    // and any orphan `Impl` whose target type lives outside this snapshot).
    for (idx, _it) in snapshot.items().iter().enumerate() {
        if consumed[idx] {
            continue;
        }
        consumed[idx] = true;
        let unit = project_standalone_item(snapshot, idx, alloc)?;
        if let Err(r) = units.try_push(alloc, unit) {
            r.value.free(alloc);
            return Err(ProjectError::AllocFailure);
        }
    }

    // Sort units deterministically by `(module_path, ruby_name, primary_key)`!
    sort_units(&mut units, alloc);

    Ok(RubyProjectionModel { units: LinearGuard::dismiss(units) })
}

fn project_type_with_impls<'id, A: Allocator>(
    snapshot: &TypedSnapshot<'id>,
    type_idx: usize,
    consumed: &mut UnmanagedVec<'id, bool>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<RubyUnit<'id>, ProjectError> {
    let it = snapshot.items()[type_idx];
    let meta = snapshot.item_meta(type_idx);
    let type_name = meta.map_or("Anonymous", |m| m.item_name);
    let mod_path = meta.map_or("lib.rs", |m| m.module_path);
    let vis = meta.map_or("", |m| m.visibility);
    let type_surf = snapshot.item_surface_str(type_idx).unwrap_or("");

    // Gather ALL `impl` blocks targeting this type across ALL modules:
    // 1. Direct `ImplTarget` MerkleEdges (`snapshot.impls_of`),
    // 2. Fallback self-type name match for cross-module impls whose target type name matches.
    let mut impl_indices = LinearGuard::new(
        UnmanagedVec::new(),
        move |v: UnmanagedVec<'id, usize>| v.free(alloc),
    );
    let edge_impls = LinearGuard::new(
        snapshot.impls_of(it.key, alloc)?,
        move |v: UnmanagedVec<'id, ItemKey>| v.free(alloc),
    );
    for &ikey in edge_impls.as_slice() {
        if let Some(iidx) = snapshot.index_of_key(ikey)
            && !impl_indices.as_slice().contains(&iidx)
        {
            impl_indices.try_push(alloc, iidx).map_err(|_| ProjectError::AllocFailure)?;
        }
    }
    for (cand_idx, cand) in snapshot.items().iter().enumerate() {
        if cand.kind != ItemKind::Impl || impl_indices.as_slice().contains(&cand_idx) {
            continue;
        }
        if let Some(cm) = snapshot.item_meta(cand_idx)
            && strip_generics(cm.impl_self_ty) == type_name
        {
            impl_indices.try_push(alloc, cand_idx).map_err(|_| ProjectError::AllocFailure)?;
        }
    }
    impl_indices.sort_unstable();

    let mut member_keys = LinearGuard::new(
        UnmanagedVec::new(),
        move |v: UnmanagedVec<'id, ItemKey>| v.free(alloc),
    );
    member_keys.try_push(alloc, it.key).map_err(|_| ProjectError::AllocFailure)?;

    let mut ruby = LinearGuard::new(
        UnmanagedString::new(),
        move |s: UnmanagedString<'id>| s.free(alloc),
    );
    let mut rust = LinearGuard::new(
        UnmanagedString::new(),
        move |s: UnmanagedString<'id>| s.free(alloc),
    );
    let mut all_lifetimes = LinearGuard::new(
        UnmanagedString::new(),
        move |s: UnmanagedString<'id>| s.free(alloc),
    );
    let mut all_caps = LinearGuard::new(
        UnmanagedString::new(),
        move |s: UnmanagedString<'id>| s.free(alloc),
    );
    let mut all_wheres = LinearGuard::new(
        UnmanagedString::new(),
        move |s: UnmanagedString<'id>| s.free(alloc),
    );
    let mut combined_effects = infer_effects(type_surf, "");

    rust.try_push_str(alloc, type_surf).map_err(|_| ProjectError::AllocFailure)?;
    rust.try_push(alloc, '\n').map_err(|_| ProjectError::AllocFailure)?;
    extract_lifetimes_into(type_surf, &mut all_lifetimes, alloc)?;
    extract_where_into(type_surf, &mut all_wheres, alloc)?;

    // Emit unified `class Name` header!
    ruby.try_push_str(alloc, "class ").map_err(|_| ProjectError::AllocFailure)?;
    ruby.try_push_str(alloc, type_name).map_err(|_| ProjectError::AllocFailure)?;
    ruby.try_push(alloc, '\n').map_err(|_| ProjectError::AllocFailure)?;

    // Collect `include Trait` declarations from trait impls (sorted & deduped).
    for &iidx in impl_indices.as_slice() {
        consumed[iidx] = true;
        member_keys
            .try_push(alloc, snapshot.items()[iidx].key)
            .map_err(|_| ProjectError::AllocFailure)?;
        if let Some(im) = snapshot.item_meta(iidx)
            && !im.impl_trait.is_empty()
        {
            ruby.try_push_str(alloc, "  include ").map_err(|_| ProjectError::AllocFailure)?;
            ruby.try_push_str(alloc, strip_generics(im.impl_trait))
                .map_err(|_| ProjectError::AllocFailure)?;
            ruby.try_push(alloc, '\n').map_err(|_| ProjectError::AllocFailure)?;
        }
    }

    // Emit `attr_accessor :field1, :field2` for struct fields (or variant constants for enums).
    if it.kind == ItemKind::Struct {
        emit_struct_attrs(type_surf, &mut ruby, alloc)?;
    } else if it.kind == ItemKind::Enum {
        emit_enum_variants(type_surf, &mut ruby, alloc)?;
    }

    // Emit every method from every unified `impl` block across all modules!
    for &iidx in impl_indices.as_slice() {
        let isurf = snapshot.item_surface_str(iidx).unwrap_or("");
        rust.try_push(alloc, '\n').map_err(|_| ProjectError::AllocFailure)?;
        rust.try_push_str(alloc, isurf).map_err(|_| ProjectError::AllocFailure)?;
        rust.try_push(alloc, '\n').map_err(|_| ProjectError::AllocFailure)?;

        extract_lifetimes_into(isurf, &mut all_lifetimes, alloc)?;
        extract_where_into(isurf, &mut all_wheres, alloc)?;
        combined_effects.0 |= infer_effects(isurf, "").0;

        emit_impl_methods_as_ruby(isurf, &mut ruby, &mut all_lifetimes, &mut all_caps, &mut all_wheres, alloc)?;
    }

    ruby.try_push_str(alloc, "end\n").map_err(|_| ProjectError::AllocFailure)?;

    // Determine combined attestation verdict across type + unified impls.
    let mut att = snapshot.attestation_verdict_for_node(it.node_digest);
    for &iidx in impl_indices.as_slice() {
        if let Some(v) = snapshot.attestation_verdict_for_node(snapshot.items()[iidx].node_digest) {
            att = merge_verdict(att, v);
        }
    }

    let hover = build_hover_meta(
        it.key,
        it.node_digest,
        it.kind,
        combined_effects,
        att,
        type_name,
        mod_path,
        first_line(type_surf),
        all_lifetimes.as_str(),
        all_caps.as_str(),
        all_wheres.as_str(),
        vis,
        alloc,
    )?;

    Ok(RubyUnit {
        primary_key: it.key,
        meta: hover,
        ruby_code: LinearGuard::dismiss(ruby),
        rust_code: LinearGuard::dismiss(rust),
        member_keys: LinearGuard::dismiss(member_keys),
    })
}

fn project_standalone_item<'id, A: Allocator>(
    snapshot: &TypedSnapshot<'id>,
    idx: usize,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<RubyUnit<'id>, ProjectError> {
    let it = snapshot.items()[idx];
    let meta = snapshot.item_meta(idx);
    let name = meta.map_or("item", |m| m.item_name);
    let mod_path = meta.map_or("lib.rs", |m| m.module_path);
    let vis = meta.map_or("", |m| m.visibility);
    let surf = snapshot.item_surface_str(idx).unwrap_or("");
    let body = snapshot.item_body_str(idx).unwrap_or("");

    let mut rust = LinearGuard::new(
        UnmanagedString::new(),
        move |s: UnmanagedString<'id>| s.free(alloc),
    );
    rust.try_push_str(alloc, surf).map_err(|_| ProjectError::AllocFailure)?;
    if !body.is_empty() {
        rust.try_push(alloc, ' ').map_err(|_| ProjectError::AllocFailure)?;
        rust.try_push_str(alloc, body).map_err(|_| ProjectError::AllocFailure)?;
    }
    rust.try_push(alloc, '\n').map_err(|_| ProjectError::AllocFailure)?;

    let mut lifetimes = LinearGuard::new(
        UnmanagedString::new(),
        move |s: UnmanagedString<'id>| s.free(alloc),
    );
    let mut caps = LinearGuard::new(
        UnmanagedString::new(),
        move |s: UnmanagedString<'id>| s.free(alloc),
    );
    let mut wheres = LinearGuard::new(
        UnmanagedString::new(),
        move |s: UnmanagedString<'id>| s.free(alloc),
    );
    extract_lifetimes_into(surf, &mut lifetimes, alloc)?;
    extract_where_into(surf, &mut wheres, alloc)?;

    let mut ruby = LinearGuard::new(
        UnmanagedString::new(),
        move |s: UnmanagedString<'id>| s.free(alloc),
    );

    match it.kind {
        ItemKind::Fn => {
            emit_ruby_fn(
                surf,
                body,
                false,
                "",
                &mut ruby,
                &mut lifetimes,
                &mut caps,
                &mut wheres,
                alloc,
            )?;
        }
        ItemKind::Trait => {
            ruby.try_push_str(alloc, "module ").map_err(|_| ProjectError::AllocFailure)?;
            ruby.try_push_str(alloc, name).map_err(|_| ProjectError::AllocFailure)?;
            ruby.try_push(alloc, '\n').map_err(|_| ProjectError::AllocFailure)?;
            emit_impl_methods_as_ruby(surf, &mut ruby, &mut lifetimes, &mut caps, &mut wheres, alloc)?;
            ruby.try_push_str(alloc, "end\n").map_err(|_| ProjectError::AllocFailure)?;
        }
        ItemKind::Impl => {
            let sty = meta.map_or("Object", |m| strip_generics(m.impl_self_ty));
            ruby.try_push_str(alloc, "class ").map_err(|_| ProjectError::AllocFailure)?;
            ruby.try_push_str(alloc, if sty.is_empty() { "Object" } else { sty })
                .map_err(|_| ProjectError::AllocFailure)?;
            ruby.try_push(alloc, '\n').map_err(|_| ProjectError::AllocFailure)?;
            emit_impl_methods_as_ruby(surf, &mut ruby, &mut lifetimes, &mut caps, &mut wheres, alloc)?;
            ruby.try_push_str(alloc, "end\n").map_err(|_| ProjectError::AllocFailure)?;
        }
        ItemKind::Const | ItemKind::Static => {
            ruby.try_push_str(alloc, name).map_err(|_| ProjectError::AllocFailure)?;
            let val = body.trim().strip_prefix('=').unwrap_or(body.trim()).trim();
            let val = val.strip_suffix(';').unwrap_or(val).trim();
            ruby.try_push_str(alloc, " = ").map_err(|_| ProjectError::AllocFailure)?;
            rewrite_rust_expr_to_ruby(val, &mut ruby, alloc)?;
            ruby.try_push(alloc, '\n').map_err(|_| ProjectError::AllocFailure)?;
        }
        _ => {
            ruby.try_push_str(alloc, "# ").map_err(|_| ProjectError::AllocFailure)?;
            ruby.try_push_str(alloc, first_line(surf)).map_err(|_| ProjectError::AllocFailure)?;
            ruby.try_push(alloc, '\n').map_err(|_| ProjectError::AllocFailure)?;
        }
    }

    let mut member_keys = LinearGuard::new(
        UnmanagedVec::new(),
        move |v: UnmanagedVec<'id, ItemKey>| v.free(alloc),
    );
    member_keys.try_push(alloc, it.key).map_err(|_| ProjectError::AllocFailure)?;

    let hover = build_hover_meta(
        it.key,
        it.node_digest,
        it.kind,
        infer_effects(surf, body),
        snapshot.attestation_verdict_for_node(it.node_digest),
        name,
        mod_path,
        first_line(surf),
        lifetimes.as_str(),
        caps.as_str(),
        wheres.as_str(),
        vis,
        alloc,
    )?;

    Ok(RubyUnit {
        primary_key: it.key,
        meta: hover,
        ruby_code: LinearGuard::dismiss(ruby),
        rust_code: LinearGuard::dismiss(rust),
        member_keys: LinearGuard::dismiss(member_keys),
    })
}

// ---------------------------------------------------------------------------
// Rust -> DHH-Clean Ruby Syntax Rewriters
// ---------------------------------------------------------------------------

fn emit_ruby_fn<'id, A: Allocator>(
    sig: &str,
    body: &str,
    in_class: bool,
    indent: &str,
    out: &mut UnmanagedString<'id>,
    lifetimes: &mut UnmanagedString<'id>,
    caps: &mut UnmanagedString<'id>,
    wheres: &mut UnmanagedString<'id>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), ProjectError> {
    extract_lifetimes_into(sig, lifetimes, alloc)?;
    extract_where_into(sig, wheres, alloc)?;

    let fn_pos = find_kw(sig, "fn").unwrap_or(0);
    let after_fn = sig.get(fn_pos + 2..).unwrap_or("").trim_start();
    let name_end = after_fn
        .find(|c: char| !c.is_ascii_alphanumeric() && c != '_')
        .unwrap_or(after_fn.len());
    let fn_name = &after_fn[..name_end];
    let after_name = &after_fn[name_end..];

    let param_slice = if let Some(open) = find_top_level_char(after_name, b'(') {
        let inside = &after_name[open + 1..];
        if let Some(close) = find_matching_delim(inside, b'(', b')') {
            &inside[..close]
        } else {
            ""
        }
    } else {
        ""
    };

    let mut has_self = false;
    let mut clean_params = LinearGuard::new(
        UnmanagedString::new(),
        move |s: UnmanagedString<'id>| s.free(alloc),
    );
    let mut param_count = 0usize;

    for raw in SplitTopLevelComma::new(param_slice) {
        let trimmed = raw.trim();
        if trimmed.is_empty() {
            continue;
        }
        if is_self_param(trimmed) {
            has_self = true;
            continue;
        }
        if let Some(colon) = find_top_level_char(trimmed, b':') {
            let pname = trimmed[..colon].trim();
            let pname = pname.strip_prefix("mut ").unwrap_or(pname).trim();
            let pty = trimmed[colon + 1..].trim();
            if is_capability_param(pname, pty) {
                push_comma_item(caps, trimmed, alloc)?;
                continue;
            }
            if param_count > 0 {
                clean_params.try_push_str(alloc, ", ").map_err(|_| ProjectError::AllocFailure)?;
            }
            clean_params.try_push_str(alloc, pname).map_err(|_| ProjectError::AllocFailure)?;
            param_count += 1;
        }
    }

    out.try_push_str(alloc, indent).map_err(|_| ProjectError::AllocFailure)?;
    out.try_push_str(alloc, "def ").map_err(|_| ProjectError::AllocFailure)?;
    if in_class && !has_self {
        out.try_push_str(alloc, "self.").map_err(|_| ProjectError::AllocFailure)?;
    }
    out.try_push_str(alloc, fn_name).map_err(|_| ProjectError::AllocFailure)?;
    if param_count > 0 {
        out.try_push(alloc, '(').map_err(|_| ProjectError::AllocFailure)?;
        out.try_push_str(alloc, clean_params.as_str()).map_err(|_| ProjectError::AllocFailure)?;
        out.try_push(alloc, ')').map_err(|_| ProjectError::AllocFailure)?;
    }
    out.try_push(alloc, '\n').map_err(|_| ProjectError::AllocFailure)?;

    // Rewrite body statements into clean Ruby!
    let inner = strip_outer_braces(body.trim());
    if inner.is_empty() {
        out.try_push_str(alloc, indent).map_err(|_| ProjectError::AllocFailure)?;
        out.try_push_str(alloc, "  # abstract\n").map_err(|_| ProjectError::AllocFailure)?;
    } else {
        let mut body_indent = LinearGuard::new(
            UnmanagedString::new(),
            move |s: UnmanagedString<'id>| s.free(alloc),
        );
        body_indent.try_push_str(alloc, indent).map_err(|_| ProjectError::AllocFailure)?;
        body_indent.try_push_str(alloc, "  ").map_err(|_| ProjectError::AllocFailure)?;
        rewrite_rust_block_to_ruby(inner, body_indent.as_str(), out, alloc)?;
    }

    out.try_push_str(alloc, indent).map_err(|_| ProjectError::AllocFailure)?;
    out.try_push_str(alloc, "end\n").map_err(|_| ProjectError::AllocFailure)?;
    Ok(())
}

fn emit_struct_attrs<'id, A: Allocator>(
    surface: &str,
    out: &mut UnmanagedString<'id>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), ProjectError> {
    let Some(open) = find_top_level_char(surface, b'{') else {
        return Ok(());
    };
    let inside = &surface[open + 1..];
    let Some(close) = find_matching_delim(inside, b'{', b'}') else {
        return Ok(());
    };
    let body = &inside[..close];

    let mut names = LinearGuard::new(
        UnmanagedString::new(),
        move |s: UnmanagedString<'id>| s.free(alloc),
    );
    let mut count = 0usize;
    for raw in SplitTopLevelComma::new(body) {
        let mut s = raw.trim();
        while s.starts_with("#[") {
            if let Some(end) = find_matching_delim(&s[2..], b'[', b']') {
                s = s[2 + end + 1..].trim_start();
            } else {
                break;
            }
        }
        let Some(colon) = find_top_level_char(s, b':') else { continue };
        let lhs = strip_visibility_prefix(s[..colon].trim());
        if lhs.is_empty() {
            continue;
        }
        if count > 0 {
            names.try_push_str(alloc, ", ").map_err(|_| ProjectError::AllocFailure)?;
        }
        names.try_push(alloc, ':').map_err(|_| ProjectError::AllocFailure)?;
        names.try_push_str(alloc, lhs).map_err(|_| ProjectError::AllocFailure)?;
        count += 1;
    }

    if count > 0 {
        out.try_push_str(alloc, "  attr_accessor ").map_err(|_| ProjectError::AllocFailure)?;
        out.try_push_str(alloc, names.as_str()).map_err(|_| ProjectError::AllocFailure)?;
        out.try_push(alloc, '\n').map_err(|_| ProjectError::AllocFailure)?;
    }
    Ok(())
}

fn emit_enum_variants<'id, A: Allocator>(
    surface: &str,
    out: &mut UnmanagedString<'id>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), ProjectError> {
    let Some(open) = find_top_level_char(surface, b'{') else {
        return Ok(());
    };
    let inside = &surface[open + 1..];
    let Some(close) = find_matching_delim(inside, b'{', b'}') else {
        return Ok(());
    };
    let body = &inside[..close];
    for raw in SplitTopLevelComma::new(body) {
        let v = raw.trim();
        if v.is_empty() {
            continue;
        }
        let vname_end = v.find(|c: char| !c.is_ascii_alphanumeric() && c != '_').unwrap_or(v.len());
        let vname = &v[..vname_end];
        if !vname.is_empty() {
            out.try_push_str(alloc, "  # variant :").map_err(|_| ProjectError::AllocFailure)?;
            out.try_push_str(alloc, vname).map_err(|_| ProjectError::AllocFailure)?;
            out.try_push(alloc, '\n').map_err(|_| ProjectError::AllocFailure)?;
        }
    }
    Ok(())
}

fn emit_impl_methods_as_ruby<'id, A: Allocator>(
    block_text: &str,
    out: &mut UnmanagedString<'id>,
    lifetimes: &mut UnmanagedString<'id>,
    caps: &mut UnmanagedString<'id>,
    wheres: &mut UnmanagedString<'id>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), ProjectError> {
    let Some(open) = find_top_level_char(block_text, b'{') else {
        return Ok(());
    };
    let inside = &block_text[open + 1..];
    let Some(close) = find_matching_delim(inside, b'{', b'}') else {
        return Ok(());
    };
    let mut cur = &inside[..close];

    // Scan top-level `fn` items inside this `impl` or `trait` block!
    while let Some(fn_pos) = find_kw(cur, "fn") {
        // Walk backwards to start of signature (keep `pub`/`async`/`const` for effect analysis).
        let sig_start = cur[..fn_pos].rfind(['\n', ';', '}']).map_or(0, |p| p + 1);
        let from_fn = &cur[fn_pos..];
        let Some(open_paren) = find_top_level_char(from_fn, b'(') else { break };
        let after_paren_open = &from_fn[open_paren + 1..];
        let Some(close_paren) = find_matching_delim(after_paren_open, b'(', b')') else { break };
        let after_params = &after_paren_open[close_paren + 1..];

        // Find `{` (method body) OR `;` (trait method declaration without default body).
        let brace_pos = find_top_level_char(after_params, b'{');
        let semi_pos = find_top_level_char(after_params, b';');
        match (brace_pos, semi_pos) {
            (Some(bp), sp) if sp.is_none_or(|s| bp < s) => {
                let sig_end_rel = (fn_pos + open_paren + 1 + close_paren + 1) + bp;
                let sig = cur[sig_start..sig_end_rel].trim();
                let body_inside = &cur[sig_end_rel + 1..];
                let Some(body_close) = find_matching_delim(body_inside, b'{', b'}') else {
                    break;
                };
                let full_body = &cur[sig_end_rel..sig_end_rel + 1 + body_close + 1];
                out.try_push(alloc, '\n').map_err(|_| ProjectError::AllocFailure)?;
                emit_ruby_fn(sig, full_body, true, "  ", out, lifetimes, caps, wheres, alloc)?;
                cur = &cur[sig_end_rel + 1 + body_close + 1..];
            }
            (_, Some(sp)) => {
                let sig_end_rel = (fn_pos + open_paren + 1 + close_paren + 1) + sp;
                let sig = cur[sig_start..sig_end_rel].trim();
                out.try_push(alloc, '\n').map_err(|_| ProjectError::AllocFailure)?;
                emit_ruby_fn(sig, "", true, "  ", out, lifetimes, caps, wheres, alloc)?;
                cur = &cur[sig_end_rel + 1..];
            }
            _ => break,
        }
    }
    Ok(())
}

/// Rewrites a Rust block body into clean Ruby statements (`case`/`when`, `items.map { |x| ... }`,
/// `x = expr`, stripped turbofish & semicolons).
fn rewrite_rust_block_to_ruby<'id, A: Allocator>(
    block: &str,
    indent: &str,
    out: &mut UnmanagedString<'id>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), ProjectError> {
    let trimmed = block.trim();
    if trimmed.is_empty() {
        return Ok(());
    }

    // Handle `match <scrutinee> { Pat => expr, _ => fallback }` -> `case <scrutinee> / when ... / else ... / end`!
    if let Some(after_match) = trimmed.strip_prefix("match ")
        && let Some(open) = find_top_level_char(after_match, b'{')
        && let Some(close) = find_matching_delim(&after_match[open + 1..], b'{', b'}')
    {
        let scrutinee = after_match[..open].trim();
        let arms_body = &after_match[open + 1..open + 1 + close];
        out.try_push_str(alloc, indent).map_err(|_| ProjectError::AllocFailure)?;
        out.try_push_str(alloc, "case ").map_err(|_| ProjectError::AllocFailure)?;
        rewrite_rust_expr_to_ruby(scrutinee, out, alloc)?;
        out.try_push(alloc, '\n').map_err(|_| ProjectError::AllocFailure)?;

        for arm in SplitTopLevelComma::new(arms_body) {
            let arm = arm.trim();
            if arm.is_empty() {
                continue;
            }
            if let Some(arrow) = arm.find("=>") {
                let pat = arm[..arrow].trim();
                let rhs = arm[arrow + 2..].trim().trim_end_matches(',');
                out.try_push_str(alloc, indent).map_err(|_| ProjectError::AllocFailure)?;
                if pat == "_" {
                    out.try_push_str(alloc, "else\n").map_err(|_| ProjectError::AllocFailure)?;
                } else {
                    out.try_push_str(alloc, "when ").map_err(|_| ProjectError::AllocFailure)?;
                    out.try_push_str(alloc, pat).map_err(|_| ProjectError::AllocFailure)?;
                    out.try_push(alloc, '\n').map_err(|_| ProjectError::AllocFailure)?;
                }
                out.try_push_str(alloc, indent).map_err(|_| ProjectError::AllocFailure)?;
                out.try_push_str(alloc, "  ").map_err(|_| ProjectError::AllocFailure)?;
                rewrite_rust_expr_to_ruby(strip_outer_braces(rhs), out, alloc)?;
                out.try_push(alloc, '\n').map_err(|_| ProjectError::AllocFailure)?;
            }
        }
        out.try_push_str(alloc, indent).map_err(|_| ProjectError::AllocFailure)?;
        out.try_push_str(alloc, "end\n").map_err(|_| ProjectError::AllocFailure)?;
        return Ok(());
    }

    // Split top-level statements by `;` (respecting braces/parens).
    let mut rest = trimmed;
    while !rest.is_empty() {
        let (stmt, next) = split_next_stmt(rest);
        rest = next.trim_start();
        let stmt = stmt.trim();
        if stmt.is_empty() {
            continue;
        }

        // Check nested `match` inside a statement sequence.
        if stmt.starts_with("match ") {
            rewrite_rust_block_to_ruby(stmt, indent, out, alloc)?;
            continue;
        }

        out.try_push_str(alloc, indent).map_err(|_| ProjectError::AllocFailure)?;
        if let Some(after_let) = stmt.strip_prefix("let ") {
            let after_mut = after_let.trim_start().strip_prefix("mut ").unwrap_or(after_let).trim();
            if let Some(eq) = find_top_level_char(after_mut, b'=') {
                let lhs = after_mut[..eq].trim();
                let var = find_top_level_char(lhs, b':').map_or(lhs, |c| lhs[..c].trim());
                let rhs = after_mut[eq + 1..].trim();
                out.try_push_str(alloc, var).map_err(|_| ProjectError::AllocFailure)?;
                out.try_push_str(alloc, " = ").map_err(|_| ProjectError::AllocFailure)?;
                rewrite_rust_expr_to_ruby(rhs, out, alloc)?;
                out.try_push(alloc, '\n').map_err(|_| ProjectError::AllocFailure)?;
                continue;
            }
        }
        let stmt = stmt.strip_prefix("return ").unwrap_or(stmt).trim();
        rewrite_rust_expr_to_ruby(stmt, out, alloc)?;
        out.try_push(alloc, '\n').map_err(|_| ProjectError::AllocFailure)?;
    }
    Ok(())
}

/// Rewrites a Rust expression into idiomatic Ruby:
/// - Strips turbofish `::<...>`
/// - Rewrites `.iter().map(|x| body).collect()` -> `.map { |x| body }`
/// - Rewrites `.filter(|x| cond)` -> `.select { |x| cond }`
/// - Rewrites `self.field` -> `field`
pub fn rewrite_rust_expr_to_ruby<'id, A: Allocator>(
    expr: &str,
    out: &mut UnmanagedString<'id>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), ProjectError> {
    let mut s = LinearGuard::new(
        UnmanagedString::new(),
        move |v: UnmanagedString<'id>| v.free(alloc),
    );
    strip_turbofish_into(expr.trim().trim_end_matches(';'), &mut s, alloc)?;

    // Clean `.iter()`, `.into_iter()`, `.collect()`, `self.` / `self . ` (canonicalized tokens).
    let mut cur = s.as_str();
    while !cur.is_empty() {
        if let Some(rest) = cur.strip_prefix(".iter()") {
            cur = rest;
            continue;
        }
        if let Some(rest) = cur.strip_prefix(".into_iter()") {
            cur = rest;
            continue;
        }
        if let Some(rest) = cur.strip_prefix(".collect()") {
            cur = rest;
            continue;
        }
        if let Some(rest) = cur.strip_prefix("self . ") {
            cur = rest;
            continue;
        }
        if let Some(rest) = cur.strip_prefix("self.") {
            cur = rest;
            continue;
        }
        if let Some(rest) = cur.strip_prefix(" . ") {
            out.try_push(alloc, '.').map_err(|_| ProjectError::AllocFailure)?;
            cur = rest;
            continue;
        }
        // Rewrite `.map(|args| body)` -> `.map { |args| body }` and `.filter(|args| body)` -> `.select { |args| body }`!
        if let Some((rb_method, after_open)) = match_closure_combinator(cur)
            && let Some(close) = find_matching_delim(after_open, b'(', b')')
        {
            let closure = after_open[..close].trim();
            out.try_push_str(alloc, rb_method).map_err(|_| ProjectError::AllocFailure)?;
            out.try_push_str(alloc, " { ").map_err(|_| ProjectError::AllocFailure)?;
            rewrite_rust_expr_to_ruby(closure, out, alloc)?;
            out.try_push_str(alloc, " }").map_err(|_| ProjectError::AllocFailure)?;
            cur = &after_open[close + 1..];
            continue;
        }
        let ch = cur.chars().next().unwrap();
        if matches!(ch, '+' | '*')
            && !out.is_empty()
            && !out.as_str().ends_with(' ')
            && cur.get(1..).is_some_and(|r| !r.starts_with('=') && !r.starts_with(' '))
        {
            out.try_push(alloc, ' ').map_err(|_| ProjectError::AllocFailure)?;
            out.try_push(alloc, ch).map_err(|_| ProjectError::AllocFailure)?;
            out.try_push(alloc, ' ').map_err(|_| ProjectError::AllocFailure)?;
            cur = &cur[1..];
            continue;
        }
        out.try_push(alloc, ch).map_err(|_| ProjectError::AllocFailure)?;
        cur = &cur[ch.len_utf8()..];
    }
    Ok(())
}

fn match_closure_combinator(s: &str) -> Option<(&'static str, &str)> {
    if let Some(rest) = s.strip_prefix(".map(") {
        return Some((".map", rest));
    }
    if let Some(rest) = s.strip_prefix(".filter(") {
        return Some((".select", rest));
    }
    if let Some(rest) = s.strip_prefix(".for_each(") {
        return Some((".each", rest));
    }
    None
}

fn strip_turbofish_into<'id, A: Allocator>(
    input: &str,
    out: &mut UnmanagedString<'id>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), ProjectError> {
    let mut cur = input;
    while !cur.is_empty() {
        if let Some(rest) = cur.strip_prefix("::<")
            && let Some(close) = find_matching_delim(rest, b'<', b'>')
        {
            cur = &rest[close + 1..];
            continue;
        }
        let ch = cur.chars().next().unwrap();
        out.try_push(alloc, ch).map_err(|_| ProjectError::AllocFailure)?;
        cur = &cur[ch.len_utf8()..];
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Ceremony Extraction & Effect Inference Helpers
// ---------------------------------------------------------------------------

fn build_hover_meta<'id, A: Allocator>(
    item_key: ItemKey,
    node_digest: NodeDigest,
    kind: ItemKind,
    effects: EffectSet,
    attestation: Option<CommandVerdict>,
    ruby_name: &str,
    module_path: &str,
    rust_signature: &str,
    hidden_lifetimes: &str,
    hidden_capabilities: &str,
    hidden_where_bounds: &str,
    visibility: &str,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<RubyHoverMeta<'id>, ProjectError> {
    let parts = [
        ruby_name,
        module_path,
        rust_signature,
        hidden_lifetimes,
        hidden_capabilities,
        hidden_where_bounds,
        visibility,
    ];
    let mut text = LinearGuard::new(
        UnmanagedString::new(),
        move |s: UnmanagedString<'id>| s.free(alloc),
    );
    let mut bounds = [0u32; 8];
    for (i, p) in parts.iter().enumerate() {
        text.try_push_str(alloc, p).map_err(|_| ProjectError::AllocFailure)?;
        bounds[i + 1] = u32::try_from(text.len()).map_err(|_| ProjectError::LengthOverflow)?;
    }
    Ok(RubyHoverMeta {
        item_key,
        node_digest,
        kind,
        effects,
        attestation,
        text: LinearGuard::dismiss(text),
        bounds,
    })
}

fn infer_effects(sig: &str, body: &str) -> EffectSet {
    let mut bits = 0u8;
    if sig.contains("Alloc")
        || sig.contains("BrandedAlloc")
        || sig.contains("Frame")
        || body.contains("try_push")
    {
        bits |= EffectSet::ALLOC;
    }
    if sig.contains("Io") || sig.contains("BlockIo") || sig.contains("Cx") {
        bits |= EffectSet::IO;
    }
    if sig.contains("&mut ") {
        bits |= EffectSet::MUT;
    }
    if sig.contains("Result<") || body.contains('?') {
        bits |= EffectSet::FALLIBLE;
    }
    if sig.contains("unsafe ") || body.contains("unsafe ") {
        bits |= EffectSet::UNSAFE;
    }
    if sig.contains("async ") {
        bits |= EffectSet::ASYNC;
    }
    EffectSet(bits)
}

fn is_self_param(p: &str) -> bool {
    let t = p.trim();
    t == "self"
        || t == "mut self"
        || t == "&self"
        || t == "&mut self"
        || (t.starts_with('&') && t.ends_with(" self"))
}

fn is_capability_param(name: &str, ty: &str) -> bool {
    matches!(name, "alloc" | "cx" | "ctx" | "io" | "frame" | "brand")
        || ty.contains("BrandedAlloc")
        || ty.contains("Allocator")
        || ty.contains("Cx")
        || ty.contains("Ctx")
        || ty.contains("BlockIo")
        || ty.contains("Frame")
}

fn extract_lifetimes_into<'id, A: Allocator>(
    sig: &str,
    out: &mut UnmanagedString<'id>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), ProjectError> {
    let b = sig.as_bytes();
    let mut i = 0usize;
    while i + 1 < b.len() {
        if b[i] == b'\'' && (b[i + 1].is_ascii_alphabetic() || b[i + 1] == b'_') {
            let start = i;
            i += 2;
            while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
                i += 1;
            }
            // Skip char literals like `'a'`.
            if i < b.len() && b[i] == b'\'' {
                i += 1;
                continue;
            }
            if let Some(lt) = sig.get(start..i) {
                push_comma_item(out, lt, alloc)?;
            }
        } else {
            i += 1;
        }
    }
    Ok(())
}

fn extract_where_into<'id, A: Allocator>(
    sig: &str,
    out: &mut UnmanagedString<'id>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), ProjectError> {
    let Some(wpos) = find_kw(sig, "where") else {
        return Ok(());
    };
    let rest = sig[wpos..].trim();
    let end = find_top_level_char(rest, b'{').unwrap_or(rest.len());
    let clause = rest[..end].trim();
    if !clause.is_empty() {
        push_comma_item(out, clause, alloc)?;
    }
    Ok(())
}

fn push_comma_item<'id, A: Allocator>(
    out: &mut UnmanagedString<'id>,
    item: &str,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), ProjectError> {
    if item.is_empty() || out.as_str().split(", ").any(|x| x == item) {
        return Ok(());
    }
    if !out.is_empty() {
        out.try_push_str(alloc, ", ").map_err(|_| ProjectError::AllocFailure)?;
    }
    out.try_push_str(alloc, item).map_err(|_| ProjectError::AllocFailure)?;
    Ok(())
}

fn merge_verdict(cur: Option<CommandVerdict>, next: CommandVerdict) -> Option<CommandVerdict> {
    match (cur, next) {
        (_, CommandVerdict::Fail) | (Some(CommandVerdict::Fail), _) => Some(CommandVerdict::Fail),
        (_, CommandVerdict::Partial) | (Some(CommandVerdict::Partial), _) => {
            Some(CommandVerdict::Partial)
        }
        _ => Some(CommandVerdict::Pass),
    }
}

fn strip_generics(s: &str) -> &str {
    let t = s.trim();
    t.find('<').map_or(t, |i| t[..i].trim())
}

fn strip_visibility_prefix(s: &str) -> &str {
    let t = s.trim();
    if let Some(rest) = t.strip_prefix("pub") {
        let r = rest.trim_start();
        if let Some(after_p) = r.strip_prefix('(')
            && let Some(close) = find_matching_delim(after_p, b'(', b')')
        {
            return after_p[close + 1..].trim();
        }
        return r;
    }
    t
}

fn strip_outer_braces(s: &str) -> &str {
    let t = s.trim();
    if t.starts_with('{') && t.ends_with('}') && t.len() >= 2 {
        t[1..t.len() - 1].trim()
    } else {
        t
    }
}

fn first_line(s: &str) -> &str {
    s.lines().next().unwrap_or(s).trim()
}

fn split_next_stmt(s: &str) -> (&str, &str) {
    let b = s.as_bytes();
    let mut dp = 0u32;
    let mut db = 0u32;
    for (i, &ch) in b.iter().enumerate() {
        match ch {
            b'(' => dp += 1,
            b')' => dp = dp.saturating_sub(1),
            b'{' => db += 1,
            b'}' => db = db.saturating_sub(1),
            b';' if dp == 0 && db == 0 => return (&s[..i], &s[i + 1..]),
            _ => {}
        }
    }
    (s, "")
}

struct SplitTopLevelComma<'a> {
    rest: &'a str,
}

impl<'a> SplitTopLevelComma<'a> {
    fn new(rest: &'a str) -> Self {
        Self { rest }
    }
}

impl<'a> Iterator for SplitTopLevelComma<'a> {
    type Item = &'a str;

    fn next(&mut self) -> Option<&'a str> {
        if self.rest.is_empty() {
            return None;
        }
        let b = self.rest.as_bytes();
        let mut dp = 0u32;
        let mut da = 0u32;
        let mut dbr = 0u32;
        let mut dbc = 0u32;
        for (i, &ch) in b.iter().enumerate() {
            match ch {
                b'(' => dp += 1,
                b')' => dp = dp.saturating_sub(1),
                b'<' => da += 1,
                b'>' if i == 0 || b[i - 1] != b'-' && b[i - 1] != b'=' => {
                    da = da.saturating_sub(1);
                }
                b'[' => dbr += 1,
                b']' => dbr = dbr.saturating_sub(1),
                b'{' => dbc += 1,
                b'}' => dbc = dbc.saturating_sub(1),
                b',' if dp == 0 && da == 0 && dbr == 0 && dbc == 0 => {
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
            let prev_ok = i == 0 || !is_ident(sb[i - 1]);
            let next_ok = i + kb.len() == sb.len() || !is_ident(sb[i + kb.len()]);
            if prev_ok && next_ok {
                return Some(i);
            }
        }
    }
    None
}

#[inline]
fn is_ident(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn find_top_level_char(s: &str, target: u8) -> Option<usize> {
    let b = s.as_bytes();
    let mut dp = 0u32;
    let mut da = 0u32;
    let mut dbr = 0u32;
    let mut dbc = 0u32;
    for (i, &ch) in b.iter().enumerate() {
        if ch == target && dp == 0 && da == 0 && dbr == 0 && dbc == 0 {
            return Some(i);
        }
        match ch {
            b'(' => dp += 1,
            b')' => dp = dp.saturating_sub(1),
            b'<' => da += 1,
            b'>' if i == 0 || b[i - 1] != b'-' && b[i - 1] != b'=' => {
                da = da.saturating_sub(1);
            }
            b'[' => dbr += 1,
            b']' => dbr = dbr.saturating_sub(1),
            b'{' => dbc += 1,
            b'}' => dbc = dbc.saturating_sub(1),
            _ => {}
        }
    }
    None
}

fn find_matching_delim(s: &str, open: u8, close: u8) -> Option<usize> {
    let b = s.as_bytes();
    let mut depth = 1u32;
    for (i, &ch) in b.iter().enumerate() {
        if ch == open {
            depth += 1;
        } else if ch == close {
            if close == b'>' && i > 0 && (b[i - 1] == b'-' || b[i - 1] == b'=') {
                continue;
            }
            depth -= 1;
            if depth == 0 {
                return Some(i);
            }
        }
    }
    None
}

fn sort_units<'id, A: Allocator>(
    units: &mut UnmanagedVec<'id, RubyUnit<'id>>,
    alloc: &BrandedAlloc<'id, A>,
) {
    let n = units.len();
    for i in 1..n {
        let mut j = i;
        while j > 0 && unit_gt(&units[j - 1], &units[j]) {
            let dummy = empty_dummy_unit();
            let right = blaze_own::replace_linear(&mut units[j], dummy);
            let left = blaze_own::replace_linear(&mut units[j - 1], right);
            let old_dummy = blaze_own::replace_linear(&mut units[j], left);
            old_dummy.free(alloc);
            j -= 1;
        }
    }
}

fn unit_gt(a: &RubyUnit<'_>, b: &RubyUnit<'_>) -> bool {
    (a.meta.module_path(), a.meta.ruby_name(), a.primary_key)
        > (b.meta.module_path(), b.meta.ruby_name(), b.primary_key)
}

fn empty_dummy_unit<'id>() -> RubyUnit<'id> {
    RubyUnit {
        primary_key: ItemKey(blaze_id::ContentId([0u8; 32])),
        meta: RubyHoverMeta {
            item_key: ItemKey(blaze_id::ContentId([0u8; 32])),
            node_digest: NodeDigest::EMPTY,
            kind: ItemKind::Fn,
            effects: EffectSet::PURE,
            attestation: None,
            text: UnmanagedString::new(),
            bounds: [0; 8],
        },
        ruby_code: UnmanagedString::new(),
        rust_code: UnmanagedString::new(),
        member_keys: UnmanagedVec::new(),
    }
}
