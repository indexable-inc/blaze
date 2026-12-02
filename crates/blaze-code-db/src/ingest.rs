//! Pure `#![no_std]` `#![blaze::sans_io]` streaming Rust workspace ingest and Git PACK bridge.
//!
//! - Reuses [`blaze_file_items::OutlineScratch`] + [`blaze_item_merkle::canonicalize_surface_text`]
//!   to decompose Rust source files into `BZMN01` item nodes (with topological [`MerkleEdge`]
//!   linking), `BZMT01` module trees, `BZMD01` logical module records, and `BZSN01` snapshots.
//! - Reuses [`blaze_git::pack_write`] (`write_pack_from_store` / `unpack_pack_into_store`),
//!   [`blaze_git::storage`] (`MemStore`, `encode_tree`, `encode_commit`), and
//!   [`blaze_git::objects::TreeIter`] for lossless Git PACK v2 export/import with
//!   `Blaze-Snapshot:` and `Blaze-Attestation:` commit trailers.
//! - Zero stored allocators (`BrandedAlloc` / `UnmanagedVec` / `UnmanagedString` / `DropWith`).

#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_blake3::Hasher;
use blaze_file_items::OutlineScratch;
use blaze_git::objects::TreeIter;
use blaze_git::pack_write::{PackWriteOpts, unpack_pack_into_store, write_pack_from_store};
use blaze_git::storage::{
    MemStore, ObjectStore, Signature, TreeBuildEntry, encode_commit, encode_tree,
};
use blaze_git::{ObjectKind, Oid};
use blaze_git_fetch::PackLimits;
use blaze_id::{ContentId, ItemKey};
use blaze_item_merkle::{
    EdgeKind, ItemKind, ItemNodeInput, MerkleEdge, ModuleTreeRecord, NodeDigest, TreeDigest,
    TreeEntry, VerifiedItemNode, VerifiedModuleTree, canonicalize_surface_text, encode_item_node,
};
use blaze_lex::{Cpu, FrontmatterAllowed, TokenKind, tokenize};
use blaze_own::planted::Planted;
use blaze_own::{BrandedAlloc, DropWith, Erased, LinearGuard, UnmanagedString, UnmanagedVec};
use blaze_surface::{Edition, ItemDetail, ItemKind as SurfaceItemKind};
use bstd::block::BlockIoExt;

use crate::format::{
    AttestationDigest, CodeDbError, ModuleDigest, ModuleRecordInput, RecordKind,
    SnapshotAssetRow, SnapshotCrateRow, SnapshotDigest, SnapshotInput, SnapshotModuleRow,
    SnapshotOriginRow, VerifiedModuleRecord, VerifiedSnapshot, alloc_vec, blob_content_id,
    encode_blob_record, encode_module_record, encode_snapshot_record, push_bytes, read_u32_le,
    validate_rel_path,
};
use crate::plant::CodeDbPlant;
use crate::store::{CodeDb, CodeDbTx, read_asset_bytes};

const DOMAIN_CRATE_KEY: &str = "blaze-code-db v1 crate-key";
const DOMAIN_ITEM_KEY: &str = "blaze-code-db v1 item-key";
const ITEM_META_MAGIC: [u8; 4] = *b"BZIM";

/// Input file passed to [`import_workspace`].
#[derive(Clone, Copy, Debug)]
pub struct WorkspaceFile<'a> {
    /// Crate name owning this file (e.g. `"my_crate"` or `"workspace"` for root assets).
    pub crate_name: &'a str,
    /// Normalized relative path (e.g. `"crates/foo/src/lib.rs"` or `"Cargo.toml"`).
    pub rel_path: &'a str,
    /// Raw file bytes.
    pub bytes: &'a [u8],
}

/// Options controlling [`import_workspace`].
#[derive(Clone, Copy, Debug)]
pub struct IngestOpts {
    pub edition: Edition,
    pub timestamp_ns: u64,
    /// When `true`, records each file's verbatim input bytes digest in `BZSN01.origin_map`
    /// (enabling `--preserve-untouched` upstream PR export).
    pub preserve_origin_map: bool,
}

impl IngestOpts {
    pub const DEFAULT: IngestOpts =
        IngestOpts { edition: Edition::E2024, timestamp_ns: 0, preserve_origin_map: false };
}

/// Summary returned by [`import_rust_file`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ImportedModule {
    pub module_digest: ModuleDigest,
    pub tree_digest: TreeDigest,
    pub item_count: usize,
}

/// Decoded item metadata stored inside a `BZMN01` node's `bindings_bytes` section.
///
/// Zero-copy view over `VerifiedItemNode::bindings_bytes()` (Rule 74).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ItemMeta<'b> {
    pub crate_name: &'b str,
    pub module_path: &'b str,
    pub item_name: &'b str,
    pub visibility: &'b str,
    pub impl_trait: &'b str,
    pub impl_self_ty: &'b str,
    pub disambiguator: u32,
}

impl<'b> ItemMeta<'b> {
    /// Encodes `self` into canonical `bindings_bytes` for a `BZMN01` node.
    pub fn encode<'id, A: Allocator>(
        &self,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<UnmanagedVec<'id, u8>, CodeDbError> {
        let cap = 32
            + self.crate_name.len()
            + self.module_path.len()
            + self.item_name.len()
            + self.visibility.len()
            + self.impl_trait.len()
            + self.impl_self_ty.len();
        let mut out = LinearGuard::new(
            alloc_vec(alloc, cap)?,
            move |v: UnmanagedVec<'id, u8>| v.free(alloc),
        );
        push_bytes(&mut out, &ITEM_META_MAGIC, alloc)?;
        push_bytes(&mut out, &self.disambiguator.to_le_bytes(), alloc)?;
        push_len_str(&mut out, self.crate_name, alloc)?;
        push_len_str(&mut out, self.module_path, alloc)?;
        push_len_str(&mut out, self.item_name, alloc)?;
        push_len_str(&mut out, self.visibility, alloc)?;
        push_len_str(&mut out, self.impl_trait, alloc)?;
        push_len_str(&mut out, self.impl_self_ty, alloc)?;
        Ok(LinearGuard::dismiss(out))
    }

    /// Decodes zero-copy [`ItemMeta`] from a `BZMN01` node's `bindings_bytes`.
    pub fn decode(bytes: &'b [u8]) -> Option<ItemMeta<'b>> {
        if bytes.len() < 8 || bytes.get(0..4) != Some(&ITEM_META_MAGIC) {
            return None;
        }
        let disambiguator = read_u32_le(bytes, 4).ok()?;
        let mut cur = 8usize;
        let crate_name = read_len_str(bytes, &mut cur)?;
        let module_path = read_len_str(bytes, &mut cur)?;
        let item_name = read_len_str(bytes, &mut cur)?;
        let visibility = read_len_str(bytes, &mut cur)?;
        let impl_trait = read_len_str(bytes, &mut cur)?;
        let impl_self_ty = read_len_str(bytes, &mut cur)?;
        if cur != bytes.len() {
            return None;
        }
        Some(ItemMeta {
            crate_name,
            module_path,
            item_name,
            visibility,
            impl_trait,
            impl_self_ty,
            disambiguator,
        })
    }
}

fn push_len_str<'id, A: Allocator>(
    out: &mut UnmanagedVec<'id, u8>,
    s: &str,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), CodeDbError> {
    let len = u32::try_from(s.len()).map_err(|_| CodeDbError::LengthOverflow)?;
    push_bytes(out, &len.to_le_bytes(), alloc)?;
    push_bytes(out, s.as_bytes(), alloc)
}

fn read_len_str<'b>(bytes: &'b [u8], cur: &mut usize) -> Option<&'b str> {
    let len = read_u32_le(bytes, *cur).ok()? as usize;
    let start = cur.checked_add(4)?;
    let end = start.checked_add(len)?;
    let s = core::str::from_utf8(bytes.get(start..end)?).ok()?;
    *cur = end;
    Some(s)
}

/// Derives a deterministic, position-free [`blaze_id::ItemKey`] matching `ItemKey::crate_prefix`.
pub fn derive_item_key(
    crate_name: &str,
    module_path: &str,
    kind: ItemKind,
    item_name: &str,
    disambiguator: u32,
) -> ItemKey {
    let crate_hash = blaze_blake3::derive_key(DOMAIN_CRATE_KEY, crate_name.as_bytes());
    let mut h = Hasher::new_derive_key(DOMAIN_ITEM_KEY);
    h.update(&crate_hash);
    h.update(&(module_path.len() as u32).to_le_bytes());
    h.update(module_path.as_bytes());
    h.update(&[kind.as_u8()]);
    h.update(&(item_name.len() as u32).to_le_bytes());
    h.update(item_name.as_bytes());
    h.update(&disambiguator.to_le_bytes());
    let mut raw = h.finalize();
    // Bytes 0..8 carry the crate prefix; byte 8 top bit is cleared for top-level module items.
    raw[..8].copy_from_slice(&crate_hash[..8]);
    raw[8] &= !ItemKey::INNER;
    ItemKey(ContentId(raw))
}

#[inline]
pub(crate) const fn edition_to_u8(edition: Edition) -> u8 {
    match edition {
        Edition::E2015 => 0,
        Edition::E2018 => 1,
        Edition::E2021 => 2,
        Edition::E2024 => 3,
    }
}

#[inline]
pub(crate) const fn edition_from_u8(tag: u8) -> Edition {
    match tag {
        0 => Edition::E2015,
        1 => Edition::E2018,
        2 => Edition::E2021,
        _ => Edition::E2024,
    }
}

fn map_surface_kind(kind: SurfaceItemKind) -> Option<ItemKind> {
    match kind {
        SurfaceItemKind::Function => Some(ItemKind::Fn),
        SurfaceItemKind::Struct | SurfaceItemKind::Union => Some(ItemKind::Struct),
        SurfaceItemKind::Enum => Some(ItemKind::Enum),
        SurfaceItemKind::Trait | SurfaceItemKind::TraitAlias => Some(ItemKind::Trait),
        SurfaceItemKind::Impl => Some(ItemKind::Impl),
        SurfaceItemKind::Const => Some(ItemKind::Const),
        SurfaceItemKind::Static => Some(ItemKind::Static),
        SurfaceItemKind::TypeAlias => Some(ItemKind::TypeAlias),
        SurfaceItemKind::Module => Some(ItemKind::Mod),
        SurfaceItemKind::MacroRules | SurfaceItemKind::Macro2 => Some(ItemKind::Macro),
        _ => None,
    }
}

/// Intermediate parsed item before topological `BZMN01` encoding (zero stored allocator).
#[blaze::linear]
struct ParsedItem<'id> {
    key: ItemKey,
    kind: ItemKind,
    crate_name: UnmanagedString<'id>,
    module_path: UnmanagedString<'id>,
    item_name: UnmanagedString<'id>,
    visibility: UnmanagedString<'id>,
    impl_trait: UnmanagedString<'id>,
    impl_self_ty: UnmanagedString<'id>,
    disambiguator: u32,
    surface_bytes: UnmanagedVec<'id, u8>,
    body_bytes: UnmanagedVec<'id, u8>,
    raw_full_text: UnmanagedString<'id>,
}

impl<'id> ParsedItem<'id> {
    #[blaze::consumes]
    fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let ParsedItem {
            key: _,
            kind: _,
            crate_name,
            module_path,
            item_name,
            visibility,
            impl_trait,
            impl_self_ty,
            disambiguator: _,
            surface_bytes,
            body_bytes,
            raw_full_text,
        } = self;
        let _g1 = LinearGuard::new(raw_full_text, move |s| s.free(alloc));
        let _g2 = LinearGuard::new(body_bytes, move |v| v.free(alloc));
        let _g3 = LinearGuard::new(surface_bytes, move |v| v.free(alloc));
        let _g4 = LinearGuard::new(impl_self_ty, move |s| s.free(alloc));
        let _g5 = LinearGuard::new(impl_trait, move |s| s.free(alloc));
        let _g6 = LinearGuard::new(visibility, move |s| s.free(alloc));
        let _g7 = LinearGuard::new(item_name, move |s| s.free(alloc));
        let _g8 = LinearGuard::new(module_path, move |s| s.free(alloc));
        crate_name.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for ParsedItem<'id> {
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

#[blaze::linear]
struct ParsedModule<'id> {
    crate_name: UnmanagedString<'id>,
    rel_path: UnmanagedString<'id>,
    edition: u8,
    inner_attrs: UnmanagedString<'id>,
    ordered_prelude: UnmanagedString<'id>,
    item_indices: UnmanagedVec<'id, usize>,
}

impl<'id> ParsedModule<'id> {
    #[blaze::consumes]
    fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let ParsedModule {
            crate_name,
            rel_path,
            edition: _,
            inner_attrs,
            ordered_prelude,
            item_indices,
        } = self;
        let _g1 = LinearGuard::new(item_indices, move |v| v.free(alloc));
        let _g2 = LinearGuard::new(ordered_prelude, move |s| s.free(alloc));
        let _g3 = LinearGuard::new(inner_attrs, move |s| s.free(alloc));
        let _g4 = LinearGuard::new(rel_path, move |s| s.free(alloc));
        crate_name.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for ParsedModule<'id> {
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Parses a single Rust file into `ParsedModule` + `ParsedItem`s using `blaze_file_items`.
fn parse_rust_file_into<'id, A: Allocator>(
    crate_name: &str,
    rel_path: &str,
    source: &str,
    edition: Edition,
    items_out: &mut UnmanagedVec<'id, ParsedItem<'id>>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<ParsedModule<'id>, CodeDbError> {
    validate_rel_path(rel_path)?;

    let erased = Erased::new(alloc.alloc());
    let handle = erased.handle();
    let mut scratch = OutlineScratch::new_in(handle);
    let outline = scratch.outline(source, edition, handle);

    let mut inner_attrs = LinearGuard::new(
        UnmanagedString::new(),
        move |s: UnmanagedString<'id>| s.free(alloc),
    );
    for attr in outline.file_attrs() {
        let text = attr.range.of(source).trim();
        if !text.is_empty() {
            if !inner_attrs.is_empty() {
                inner_attrs.try_push(alloc, '\n').map_err(|_| CodeDbError::AllocFailure)?;
            }
            inner_attrs.try_push_str(alloc, text).map_err(|_| CodeDbError::AllocFailure)?;
        }
    }

    let mut ordered_prelude = LinearGuard::new(
        UnmanagedString::new(),
        move |s: UnmanagedString<'id>| s.free(alloc),
    );
    let mut item_indices = LinearGuard::new(
        UnmanagedVec::new(),
        move |v: UnmanagedVec<'id, usize>| v.free(alloc),
    );

    for (_idx, item) in outline.children(None) {
        let full_text = item.range.of(source);
        // Preserve order-sensitive declarations (`use`, `extern crate`, `macro_rules!`,
        // `#[macro_use] mod`, external `mod foo;`, top-level macro calls) in `ordered_prelude`.
        let goes_in_prelude = match item.detail {
            ItemDetail::Use { .. }
            | ItemDetail::ExternCrate { .. }
            | ItemDetail::MacroRules { .. }
            | ItemDetail::MacroCall { .. }
            | ItemDetail::ExternBlock { .. } => true,
            ItemDetail::Mod { inline: false, .. } => true,
            ItemDetail::Mod { inline: true, .. } => full_text.contains("macro_use"),
            _ => false,
        };

        if goes_in_prelude {
            let trimmed = full_text.trim();
            if !trimmed.is_empty() {
                if !ordered_prelude.is_empty() {
                    ordered_prelude.try_push(alloc, '\n').map_err(|_| CodeDbError::AllocFailure)?;
                }
                ordered_prelude
                    .try_push_str(alloc, trimmed)
                    .map_err(|_| CodeDbError::AllocFailure)?;
            }
            continue;
        }

        let Some(merkle_kind) = map_surface_kind(item.kind()) else {
            continue;
        };

        // Extract name, impl trait/self-type, and visibility.
        let mut impl_trait_slice: &str = "";
        let mut impl_self_slice: &str = "";
        let mut impl_display_name = LinearGuard::new(
            UnmanagedString::new(),
            move |s: UnmanagedString<'id>| s.free(alloc),
        );
        let item_name_slice: &str = if merkle_kind == ItemKind::Impl {
            let (tr, sty) = extract_impl_header_names(item.text(source, item.signature));
            impl_trait_slice = tr;
            impl_self_slice = sty;
            impl_display_name.try_push_str(alloc, "impl ").map_err(|_| CodeDbError::AllocFailure)?;
            if !impl_trait_slice.is_empty() {
                impl_display_name
                    .try_push_str(alloc, impl_trait_slice)
                    .map_err(|_| CodeDbError::AllocFailure)?;
                impl_display_name
                    .try_push_str(alloc, " for ")
                    .map_err(|_| CodeDbError::AllocFailure)?;
            }
            impl_display_name
                .try_push_str(alloc, if !impl_self_slice.is_empty() { impl_self_slice } else { "_" })
                .map_err(|_| CodeDbError::AllocFailure)?;
            impl_display_name.as_str()
        } else if let Some(nr) = item.name {
            item.text(source, nr)
        } else {
            "_"
        };

        let vis_slice = extract_visibility_prefix(full_text);

        // Separate surface vs body so body-only edits on Fn/Const/Static keep SurfaceDigest identical!
        let (surface_raw, body_raw): (&str, &str) = match merkle_kind {
            ItemKind::Fn => {
                if let Some(br) = item.body {
                    let bstart = br.start as usize;
                    let sig = full_text.get(..bstart).unwrap_or(full_text);
                    let body = full_text.get(bstart..).unwrap_or("");
                    (sig, body)
                } else {
                    (full_text, "")
                }
            }
            ItemKind::Const | ItemKind::Static => {
                if let Some(eq_pos) = find_top_level_eq(full_text) {
                    let sig = full_text.get(..eq_pos).unwrap_or(full_text);
                    let body = full_text.get(eq_pos..).unwrap_or("");
                    (sig, body)
                } else {
                    (full_text, "")
                }
            }
            _ => (full_text, ""),
        };

        let surface_bytes = LinearGuard::new(
            canonicalize_surface_text(surface_raw.as_bytes(), alloc)?,
            move |v: UnmanagedVec<'id, u8>| v.free(alloc),
        );
        let mut body_bytes = LinearGuard::new(
            alloc_vec(alloc, body_raw.len())?,
            move |v: UnmanagedVec<'id, u8>| v.free(alloc),
        );
        body_bytes
            .try_extend_from_slice(alloc, body_raw.as_bytes())
            .map_err(|_| CodeDbError::AllocFailure)?;

        let key = if merkle_kind == ItemKind::Impl && !impl_trait_slice.is_empty() {
            let mut key_name = LinearGuard::new(
                UnmanagedString::new(),
                move |s: UnmanagedString<'id>| s.free(alloc),
            );
            key_name.try_push_str(alloc, impl_trait_slice).map_err(|_| CodeDbError::AllocFailure)?;
            key_name.try_push_str(alloc, "::for::").map_err(|_| CodeDbError::AllocFailure)?;
            key_name.try_push_str(alloc, item_name_slice).map_err(|_| CodeDbError::AllocFailure)?;
            derive_item_key(
                crate_name,
                rel_path,
                merkle_kind,
                key_name.as_str(),
                item.disambiguator,
            )
        } else {
            derive_item_key(
                crate_name,
                rel_path,
                merkle_kind,
                item_name_slice,
                item.disambiguator,
            )
        };

        let s_crate = LinearGuard::new(
            UnmanagedString::try_from_str_in(alloc, crate_name)
                .map_err(|_| CodeDbError::AllocFailure)?,
            move |s: UnmanagedString<'id>| s.free(alloc),
        );
        let s_module = LinearGuard::new(
            UnmanagedString::try_from_str_in(alloc, rel_path)
                .map_err(|_| CodeDbError::AllocFailure)?,
            move |s: UnmanagedString<'id>| s.free(alloc),
        );
        let s_item = LinearGuard::new(
            UnmanagedString::try_from_str_in(alloc, item_name_slice)
                .map_err(|_| CodeDbError::AllocFailure)?,
            move |s: UnmanagedString<'id>| s.free(alloc),
        );
        let s_vis = LinearGuard::new(
            UnmanagedString::try_from_str_in(alloc, vis_slice)
                .map_err(|_| CodeDbError::AllocFailure)?,
            move |s: UnmanagedString<'id>| s.free(alloc),
        );
        let s_trait = LinearGuard::new(
            UnmanagedString::try_from_str_in(alloc, impl_trait_slice)
                .map_err(|_| CodeDbError::AllocFailure)?,
            move |s: UnmanagedString<'id>| s.free(alloc),
        );
        let s_self_ty = LinearGuard::new(
            UnmanagedString::try_from_str_in(alloc, impl_self_slice)
                .map_err(|_| CodeDbError::AllocFailure)?,
            move |s: UnmanagedString<'id>| s.free(alloc),
        );
        let s_raw = LinearGuard::new(
            UnmanagedString::try_from_str_in(alloc, full_text)
                .map_err(|_| CodeDbError::AllocFailure)?,
            move |s: UnmanagedString<'id>| s.free(alloc),
        );

        let parsed = ParsedItem {
            key,
            kind: merkle_kind,
            crate_name: LinearGuard::dismiss(s_crate),
            module_path: LinearGuard::dismiss(s_module),
            item_name: LinearGuard::dismiss(s_item),
            visibility: LinearGuard::dismiss(s_vis),
            impl_trait: LinearGuard::dismiss(s_trait),
            impl_self_ty: LinearGuard::dismiss(s_self_ty),
            disambiguator: item.disambiguator,
            surface_bytes: LinearGuard::dismiss(surface_bytes),
            body_bytes: LinearGuard::dismiss(body_bytes),
            raw_full_text: LinearGuard::dismiss(s_raw),
        };

        let item_global_idx = items_out.len();
        if let Err(r) = items_out.try_push(alloc, parsed) {
            r.value.free(alloc);
            return Err(CodeDbError::AllocFailure);
        }
        item_indices.try_push(alloc, item_global_idx).map_err(|_| CodeDbError::AllocFailure)?;
    }

    let mod_crate = LinearGuard::new(
        UnmanagedString::try_from_str_in(alloc, crate_name)
            .map_err(|_| CodeDbError::AllocFailure)?,
        move |s: UnmanagedString<'id>| s.free(alloc),
    );
    let mod_rel = LinearGuard::new(
        UnmanagedString::try_from_str_in(alloc, rel_path).map_err(|_| CodeDbError::AllocFailure)?,
        move |s: UnmanagedString<'id>| s.free(alloc),
    );
    Ok(ParsedModule {
        crate_name: LinearGuard::dismiss(mod_crate),
        rel_path: LinearGuard::dismiss(mod_rel),
        edition: edition_to_u8(edition),
        inner_attrs: LinearGuard::dismiss(inner_attrs),
        ordered_prelude: LinearGuard::dismiss(ordered_prelude),
        item_indices: LinearGuard::dismiss(item_indices),
    })
}

/// Extracts `(trait_name, self_type_name)` from an `impl` signature string via `blaze_lex`.
fn extract_impl_header_names(sig: &str) -> (&str, &str) {
    let mut idents: [&str; 16] = [""; 16];
    let mut count = 0usize;
    let mut for_pos: Option<usize> = None;
    let mut off = 0usize;
    let mut angle_depth = 0usize;
    let mut seen_impl = false;

    for tok in tokenize(sig, FrontmatterAllowed::No, Cpu::BASELINE) {
        let len = tok.len as usize;
        let start = off;
        let end = off.saturating_add(len);
        off = end;
        match tok.kind {
            TokenKind::Lt => angle_depth = angle_depth.saturating_add(1),
            TokenKind::Gt => angle_depth = angle_depth.saturating_sub(1),
            TokenKind::Ident if angle_depth == 0 => {
                let text = sig.get(start..end).unwrap_or("");
                if !seen_impl {
                    if text == "impl" {
                        seen_impl = true;
                    }
                    continue;
                }
                if text == "where" {
                    break;
                }
                if text == "for" && for_pos.is_none() {
                    for_pos = Some(count);
                    continue;
                }
                if count < idents.len() {
                    idents[count] = text;
                    count += 1;
                }
            }
            _ => {}
        }
    }

    match for_pos {
        Some(fp) if fp > 0 && fp < count => (idents[fp - 1], idents[count - 1]),
        _ if count > 0 => ("", idents[count - 1]),
        _ => ("", ""),
    }
}

fn extract_visibility_prefix(item_text: &str) -> &str {
    let mut off = 0usize;
    let mut in_attr = false;
    let mut bracket_depth = 0usize;
    let mut pub_start: Option<usize> = None;
    let mut pub_end = 0usize;
    let mut paren_depth = 0usize;

    for tok in tokenize(item_text, FrontmatterAllowed::No, Cpu::BASELINE) {
        let len = tok.len as usize;
        let start = off;
        let end = off.saturating_add(len);
        off = end;

        if matches!(
            tok.kind,
            TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. }
        ) {
            continue;
        }
        if tok.kind == TokenKind::Pound && pub_start.is_none() {
            in_attr = true;
            continue;
        }
        if in_attr {
            if tok.kind == TokenKind::OpenBracket {
                bracket_depth += 1;
            } else if tok.kind == TokenKind::CloseBracket {
                bracket_depth = bracket_depth.saturating_sub(1);
                if bracket_depth == 0 {
                    in_attr = false;
                }
            }
            continue;
        }
        if let Some(ps) = pub_start {
            if tok.kind == TokenKind::OpenParen && paren_depth == 0 && pub_end == ps + 3 {
                paren_depth = 1;
                continue;
            }
            if paren_depth > 0 {
                if tok.kind == TokenKind::OpenParen {
                    paren_depth += 1;
                } else if tok.kind == TokenKind::CloseParen {
                    paren_depth -= 1;
                    if paren_depth == 0 {
                        pub_end = end;
                        break;
                    }
                }
                continue;
            }
            break;
        } else {
            let text = item_text.get(start..end).unwrap_or("");
            if text == "pub" {
                pub_start = Some(start);
                pub_end = end;
            } else {
                break;
            }
        }
    }

    match pub_start {
        Some(ps) => item_text.get(ps..pub_end).unwrap_or("pub"),
        None => "",
    }
}

fn find_top_level_eq(src: &str) -> Option<usize> {
    let mut off = 0usize;
    let mut depth = 0usize;
    let mut prev_eq = false;
    for tok in tokenize(src, FrontmatterAllowed::No, Cpu::BASELINE) {
        let len = tok.len as usize;
        let start = off;
        let end = off.saturating_add(len);
        off = end;
        match tok.kind {
            TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace => {
                depth = depth.saturating_add(1);
                prev_eq = false;
            }
            TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace => {
                depth = depth.saturating_sub(1);
                prev_eq = false;
            }
            TokenKind::Eq if depth == 0 && !prev_eq => return Some(start),
            _ => prev_eq = false,
        }
    }
    None
}

/// Discovers symbolic `(reader_idx, EdgeKind, target_idx)` edges across all parsed items in one
/// token scan per item via `blaze_lex`.
fn discover_symbolic_edges<'id, A: Allocator>(
    items: &[ParsedItem<'id>],
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UnmanagedVec<'id, (usize, EdgeKind, usize)>, CodeDbError> {
    let mut edges = LinearGuard::new(
        UnmanagedVec::new(),
        move |v: UnmanagedVec<'id, (usize, EdgeKind, usize)>| v.free(alloc),
    );

    // Collect significant `(kind, start, end)` tokens per item on the fly and match against known
    // item names in the workspace.
    let mut tok_buf = LinearGuard::new(
        UnmanagedVec::new(),
        move |v: UnmanagedVec<'id, (TokenKind, usize, usize)>| v.free(alloc),
    );

    for (reader_idx, item) in items.iter().enumerate() {
        // Explicit impl edges: `impl Trait for SelfTy` -> `ImplTarget(SelfTy)` & `TraitBound(Trait)`.
        if item.kind == ItemKind::Impl {
            if !item.impl_self_ty.is_empty() {
                for (target_idx, cand) in items.iter().enumerate() {
                    if target_idx != reader_idx
                        && matches!(cand.kind, ItemKind::Struct | ItemKind::Enum | ItemKind::TypeAlias)
                        && cand.item_name.as_str() == item.impl_self_ty.as_str()
                    {
                        edges
                            .try_push(alloc, (reader_idx, EdgeKind::ImplTarget, target_idx))
                            .map_err(|_| CodeDbError::AllocFailure)?;
                    }
                }
            }
            if !item.impl_trait.is_empty() {
                for (target_idx, cand) in items.iter().enumerate() {
                    if target_idx != reader_idx
                        && cand.kind == ItemKind::Trait
                        && cand.item_name.as_str() == item.impl_trait.as_str()
                    {
                        edges
                            .try_push(alloc, (reader_idx, EdgeKind::TraitBound, target_idx))
                            .map_err(|_| CodeDbError::AllocFailure)?;
                    }
                }
            }
        }

        tok_buf.clear();
        let src = item.raw_full_text.as_str();
        let mut off = 0usize;
        for tok in tokenize(src, FrontmatterAllowed::No, Cpu::BASELINE) {
            let len = tok.len as usize;
            let start = off;
            let end = off.saturating_add(len);
            off = end;
            if matches!(
                tok.kind,
                TokenKind::Whitespace
                    | TokenKind::LineComment { .. }
                    | TokenKind::BlockComment { .. }
                    | TokenKind::Eof
            ) {
                continue;
            }
            tok_buf.try_push(alloc, (tok.kind, start, end)).map_err(|_| CodeDbError::AllocFailure)?;
        }

        let toks = tok_buf.as_slice();
        for i in 0..toks.len() {
            let (kind, start, end) = toks[i];
            if kind != TokenKind::Ident {
                continue;
            }
            let ident = src.get(start..end).unwrap_or("");
            // Skip the item's own declaration keyword/name pair (`fn <name>`, `struct <name>`).
            if i > 0 {
                let prev = toks[i - 1];
                let prev_txt = src.get(prev.1..prev.2).unwrap_or("");
                if matches!(prev_txt, "fn" | "struct" | "enum" | "trait" | "const" | "static" | "type" | "mod")
                    && ident == item.item_name.as_str()
                {
                    continue;
                }
            }
            let next_kind = toks.get(i + 1).map(|t| t.0);
            for (target_idx, cand) in items.iter().enumerate() {
                if target_idx == reader_idx || cand.item_name.as_str() != ident {
                    continue;
                }
                let edge_kind = match cand.kind {
                    ItemKind::Fn => {
                        if next_kind == Some(TokenKind::OpenParen)
                            || (next_kind == Some(TokenKind::Colon)
                                && toks.get(i + 2).map(|t| t.0) == Some(TokenKind::Colon))
                        {
                            Some(EdgeKind::Call)
                        } else {
                            None
                        }
                    }
                    ItemKind::Struct | ItemKind::Enum | ItemKind::TypeAlias => Some(EdgeKind::TypeRef),
                    ItemKind::Trait => Some(EdgeKind::TraitBound),
                    ItemKind::Const | ItemKind::Static => Some(EdgeKind::ConstRef),
                    ItemKind::Macro if next_kind == Some(TokenKind::Bang) => Some(EdgeKind::MacroUse),
                    _ => None,
                };
                if let Some(ek) = edge_kind {
                    edges
                        .try_push(alloc, (reader_idx, ek, target_idx))
                        .map_err(|_| CodeDbError::AllocFailure)?;
                }
            }
        }
    }

    edges.sort_unstable();
    // Deduplicate sorted edges.
    let mut write = 0usize;
    for read in 0..edges.len() {
        let cur = edges[read];
        if write == 0 || edges[write - 1] != cur {
            edges[write] = cur;
            write += 1;
        }
    }
    edges.truncate(write);
    Ok(LinearGuard::dismiss(edges))
}

/// Computes an iterative Kahn topological encoding order (callees/targets before callers/users)
/// so every non-cyclic `MerkleEdge.target` carries the exact final [`NodeDigest`] of its target.
fn topological_encode_order<'id, A: Allocator>(
    item_count: usize,
    sym_edges: &[(usize, EdgeKind, usize)],
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UnmanagedVec<'id, usize>, CodeDbError> {
    // Dependency edge: `reader` depends on `target` (`target` must be encoded before `reader`).
    let mut in_deg = LinearGuard::new(
        alloc_vec(alloc, item_count)?,
        move |v: UnmanagedVec<'id, u32>| v.free(alloc),
    );
    in_deg.try_resize(alloc, item_count, 0).map_err(|_| CodeDbError::AllocFailure)?;

    let mut target_to_readers = LinearGuard::new(
        alloc_vec(alloc, sym_edges.len())?,
        move |v: UnmanagedVec<'id, (usize, usize)>| v.free(alloc),
    );
    for &(reader, _, target) in sym_edges {
        target_to_readers
            .try_push(alloc, (target, reader))
            .map_err(|_| CodeDbError::AllocFailure)?;
    }
    target_to_readers.sort_unstable();
    let mut w = 0usize;
    for r in 0..target_to_readers.len() {
        let cur = target_to_readers[r];
        if w == 0 || target_to_readers[w - 1] != cur {
            target_to_readers[w] = cur;
            w += 1;
        }
    }
    target_to_readers.truncate(w);

    for &(_, reader) in target_to_readers.as_slice() {
        if let Some(d) = in_deg.as_mut_slice().get_mut(reader) {
            *d = d.saturating_add(1);
        }
    }

    let mut queue = LinearGuard::new(
        alloc_vec(alloc, item_count)?,
        move |v: UnmanagedVec<'id, usize>| v.free(alloc),
    );
    for (idx, &deg) in in_deg.as_slice().iter().enumerate() {
        if deg == 0 {
            queue.try_push(alloc, idx).map_err(|_| CodeDbError::AllocFailure)?;
        }
    }

    let mut order = LinearGuard::new(
        alloc_vec(alloc, item_count)?,
        move |v: UnmanagedVec<'id, usize>| v.free(alloc),
    );
    let mut emitted = LinearGuard::new(
        alloc_vec(alloc, item_count)?,
        move |v: UnmanagedVec<'id, bool>| v.free(alloc),
    );
    emitted.try_resize(alloc, item_count, false).map_err(|_| CodeDbError::AllocFailure)?;

    let mut head = 0usize;
    while order.len() < item_count {
        if head == queue.len() {
            // Break one mutual-recursion cycle deterministically (lowest remaining in-degree,
            // preferring later items so callees are emitted before callers!) and resume Kahn.
            let mut best: Option<(u32, usize)> = None;
            for idx in (0..item_count).rev() {
                if !emitted[idx] {
                    let deg = in_deg[idx];
                    if best.is_none_or(|(bdeg, _)| deg < bdeg) {
                        best = Some((deg, idx));
                    }
                }
            }
            if let Some((_, pick)) = best {
                queue.try_push(alloc, pick).map_err(|_| CodeDbError::AllocFailure)?;
            } else {
                break;
            }
        }
        let u = queue[head];
        head += 1;
        if emitted[u] {
            continue;
        }
        emitted[u] = true;
        order.try_push(alloc, u).map_err(|_| CodeDbError::AllocFailure)?;

        let start = target_to_readers.as_slice().partition_point(|&(t, _)| t < u);
        for &(t, reader) in target_to_readers.as_slice().get(start..).unwrap_or(&[]) {
            if t != u {
                break;
            }
            if let Some(d) = in_deg.as_mut_slice().get_mut(reader) {
                *d = d.saturating_sub(1);
                if *d == 0 && !emitted[reader] {
                    queue.try_push(alloc, reader).map_err(|_| CodeDbError::AllocFailure)?;
                }
            }
        }
    }

    Ok(LinearGuard::dismiss(order))
}

/// Encodes all parsed items & modules in topological order and stages every `BZMN01`, `BZMT01`,
/// and `BZMD01` record into `tx`.
fn stage_parsed_modules<'id, A: Allocator>(
    tx: &mut CodeDbTx<'id>,
    modules: &[ParsedModule<'id>],
    items: &[ParsedItem<'id>],
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UnmanagedVec<'id, (ModuleDigest, TreeDigest)>, CodeDbError> {
    let sym_edges = LinearGuard::new(
        discover_symbolic_edges(items, alloc)?,
        move |v: UnmanagedVec<'id, (usize, EdgeKind, usize)>| v.free(alloc),
    );
    let order = LinearGuard::new(
        topological_encode_order(items.len(), sym_edges.as_slice(), alloc)?,
        move |v: UnmanagedVec<'id, usize>| v.free(alloc),
    );

    let mut encoded_entries = LinearGuard::new(
        alloc_vec(alloc, items.len())?,
        move |v: UnmanagedVec<'id, Option<TreeEntry>>| v.free(alloc),
    );
    encoded_entries.try_resize(alloc, items.len(), None).map_err(|_| CodeDbError::AllocFailure)?;

    let mut edge_scratch = LinearGuard::new(
        UnmanagedVec::new(),
        move |v: UnmanagedVec<'id, MerkleEdge>| v.free(alloc),
    );

    for &idx in order.as_slice() {
        let item = &items[idx];
        edge_scratch.clear();
        let start = sym_edges.as_slice().partition_point(|&(r, _, _)| r < idx);
        for &(reader, ek, target) in sym_edges.as_slice().get(start..).unwrap_or(&[]) {
            if reader != idx {
                break;
            }
            if let Some(target_entry) = encoded_entries.as_slice().get(target).and_then(|o| *o) {
                edge_scratch
                    .try_push(alloc, MerkleEdge { edge_kind: ek, target: target_entry.node_digest })
                    .map_err(|_| CodeDbError::AllocFailure)?;
            }
        }

        let meta = ItemMeta {
            crate_name: item.crate_name.as_str(),
            module_path: item.module_path.as_str(),
            item_name: item.item_name.as_str(),
            visibility: item.visibility.as_str(),
            impl_trait: item.impl_trait.as_str(),
            impl_self_ty: item.impl_self_ty.as_str(),
            disambiguator: item.disambiguator,
        };
        let meta_bytes = LinearGuard::new(
            meta.encode(alloc)?,
            move |v: UnmanagedVec<'id, u8>| v.free(alloc),
        );

        let node_bytes = LinearGuard::new(
            encode_item_node(
                &ItemNodeInput {
                    kind: item.kind,
                    surface_bytes: item.surface_bytes.as_slice(),
                    bindings_bytes: meta_bytes.as_slice(),
                    bzir01_bytes: item.body_bytes.as_slice(),
                    edges: edge_scratch.as_slice(),
                },
                alloc,
            )?,
            move |v: UnmanagedVec<'id, u8>| v.free(alloc),
        );
        let verified = VerifiedItemNode::open(node_bytes.as_slice())?;
        let entry = TreeEntry::from_verified_node(item.key, &verified);
        tx.put_raw_record(RecordKind::ItemNode, entry.node_digest.0, node_bytes.as_slice(), alloc)?;
        encoded_entries[idx] = Some(entry);
    }

    let mut out = LinearGuard::new(
        alloc_vec(alloc, modules.len())?,
        move |v: UnmanagedVec<'id, (ModuleDigest, TreeDigest)>| v.free(alloc),
    );

    let mut mod_entries = LinearGuard::new(
        UnmanagedVec::new(),
        move |v: UnmanagedVec<'id, TreeEntry>| v.free(alloc),
    );
    let mut mod_ordered = LinearGuard::new(
        UnmanagedVec::new(),
        move |v: UnmanagedVec<'id, ItemKey>| v.free(alloc),
    );

    for m in modules {
        mod_entries.clear();
        mod_ordered.clear();
        for &item_idx in m.item_indices.as_slice() {
            if let Some(entry) = encoded_entries[item_idx] {
                mod_entries.try_push(alloc, entry).map_err(|_| CodeDbError::AllocFailure)?;
                mod_ordered.try_push(alloc, entry.key).map_err(|_| CodeDbError::AllocFailure)?;
            }
        }
        let tree_bytes = LinearGuard::new(
            ModuleTreeRecord::encode_in(mod_entries.as_slice(), alloc)?,
            move |v: UnmanagedVec<'id, u8>| v.free(alloc),
        );
        let tv = VerifiedModuleTree::open(tree_bytes.as_slice())?;
        let tree_digest = tv.root_digest();
        tx.put_raw_record(RecordKind::ModuleTree, tree_digest.0, tree_bytes.as_slice(), alloc)?;

        let (mod_digest, mod_bytes) = encode_module_record(
            &ModuleRecordInput {
                edition: m.edition,
                rel_path: m.rel_path.as_str(),
                inner_attrs: m.inner_attrs.as_str(),
                ordered_prelude: m.ordered_prelude.as_str(),
                tree_digest,
                ordered_items: mod_ordered.as_slice(),
            },
            alloc,
        )?;
        let mod_bytes = LinearGuard::new(mod_bytes, move |v| v.free(alloc));
        tx.put_raw_record(RecordKind::Module, mod_digest.0, mod_bytes.as_slice(), alloc)?;
        out.try_push(alloc, (mod_digest, tree_digest)).map_err(|_| CodeDbError::AllocFailure)?;
    }

    Ok(LinearGuard::dismiss(out))
}

/// Imports one Rust source file into `tx`, staging all `BZMN01` nodes, `BZMT01` module tree,
/// and `BZMD01` module record.
pub fn import_rust_file<'id, A: Allocator>(
    tx: &mut CodeDbTx<'id>,
    crate_name: &str,
    rel_path: &str,
    source: &str,
    edition: Edition,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<ImportedModule, CodeDbError> {
    let mut items = LinearGuard::new(
        UnmanagedVec::new(),
        move |v: UnmanagedVec<'id, ParsedItem<'id>>| v.free_elements_with(alloc),
    );
    let parsed_mod = LinearGuard::new(
        parse_rust_file_into(crate_name, rel_path, source, edition, &mut items, alloc)?,
        move |m: ParsedModule<'id>| m.free(alloc),
    );
    let item_count = items.len();
    let mods_slice = core::slice::from_ref(&*parsed_mod);
    let results = LinearGuard::new(
        stage_parsed_modules(tx, mods_slice, items.as_slice(), alloc)?,
        move |v: UnmanagedVec<'id, (ModuleDigest, TreeDigest)>| v.free(alloc),
    );
    let (module_digest, tree_digest) = results.as_slice()[0];
    Ok(ImportedModule { module_digest, tree_digest, item_count })
}

/// Imports an entire workspace (`files`: `.rs` sources + non-Rust assets like `Cargo.toml`) into
/// `tx`, resolving cross-module & cross-crate `MerkleEdge`s in topological order, staging a new
/// `BZSN01` snapshot, and setting `tx.set_head_snapshot(snapshot_digest)`.
pub fn import_workspace<'id, A: Allocator>(
    tx: &mut CodeDbTx<'id>,
    files: &[WorkspaceFile<'_>],
    opts: IngestOpts,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<SnapshotDigest, CodeDbError> {
    let mut items = LinearGuard::new(
        UnmanagedVec::new(),
        move |v: UnmanagedVec<'id, ParsedItem<'id>>| v.free_elements_with(alloc),
    );
    let mut modules = LinearGuard::new(
        UnmanagedVec::new(),
        move |v: UnmanagedVec<'id, ParsedModule<'id>>| v.free_elements_with(alloc),
    );
    let mut assets = LinearGuard::new(
        UnmanagedVec::new(),
        move |v: UnmanagedVec<'id, SnapshotAssetRow<'_>>| v.free(alloc),
    );
    let mut origins = LinearGuard::new(
        UnmanagedVec::new(),
        move |v: UnmanagedVec<'id, SnapshotOriginRow<'_>>| v.free(alloc),
    );

    let mut manifest_digest = ContentId([0u8; 32]);

    for file in files {
        validate_rel_path(file.rel_path)?;
        if opts.preserve_origin_map {
            let orig_id = blob_content_id(file.bytes);
            let (_, blob_rec) = encode_blob_record(file.bytes, alloc)?;
            let blob_rec = LinearGuard::new(blob_rec, move |v| v.free(alloc));
            tx.put_raw_record(RecordKind::Blob, orig_id.0, blob_rec.as_slice(), alloc)?;
            origins
                .try_push(
                    alloc,
                    SnapshotOriginRow { rel_path: file.rel_path, original_bytes_id: orig_id },
                )
                .map_err(|_| CodeDbError::AllocFailure)?;
        }

        if file.rel_path.ends_with(".rs") {
            let source =
                core::str::from_utf8(file.bytes).map_err(|_| CodeDbError::InvalidUtf8)?;
            let pm = parse_rust_file_into(
                file.crate_name,
                file.rel_path,
                source,
                opts.edition,
                &mut items,
                alloc,
            )?;
            if let Err(r) = modules.try_push(alloc, pm) {
                r.value.free(alloc);
                return Err(CodeDbError::AllocFailure);
            }
        } else {
            let (cid, blob_rec) = encode_blob_record(file.bytes, alloc)?;
            let blob_rec = LinearGuard::new(blob_rec, move |v| v.free(alloc));
            tx.put_raw_record(RecordKind::Blob, cid.0, blob_rec.as_slice(), alloc)?;
            if file.rel_path == "Cargo.toml" {
                manifest_digest = cid;
            }
            assets
                .try_push(
                    alloc,
                    SnapshotAssetRow {
                        rel_path: file.rel_path,
                        content_id: cid,
                        byte_len: file.bytes.len() as u64,
                    },
                )
                .map_err(|_| CodeDbError::AllocFailure)?;
        }
    }

    let mod_digests = LinearGuard::new(
        stage_parsed_modules(tx, modules.as_slice(), items.as_slice(), alloc)?,
        move |v: UnmanagedVec<'id, (ModuleDigest, TreeDigest)>| v.free(alloc),
    );

    let mut mod_rows = LinearGuard::new(
        alloc_vec(alloc, modules.len())?,
        move |v: UnmanagedVec<'id, SnapshotModuleRow<'_>>| v.free(alloc),
    );
    for (i, m) in modules.as_slice().iter().enumerate() {
        let (md, td) = mod_digests[i];
        mod_rows
            .try_push(
                alloc,
                SnapshotModuleRow {
                    rel_path: m.rel_path.as_str(),
                    module_digest: md,
                    tree_digest: td,
                },
            )
            .map_err(|_| CodeDbError::AllocFailure)?;
    }

    // Build per-crate summary rows (unique crate names with root tree digest & module count).
    let mut crate_rows = LinearGuard::new(
        UnmanagedVec::new(),
        move |v: UnmanagedVec<'id, SnapshotCrateRow<'_>>| v.free(alloc),
    );
    for (i, m) in modules.as_slice().iter().enumerate() {
        let cname = m.crate_name.as_str();
        if let Some(existing) =
            crate_rows.as_mut_slice().iter_mut().find(|c| c.crate_name == cname)
        {
            existing.module_count = existing.module_count.saturating_add(1);
        } else {
            let (_, td) = mod_digests[i];
            crate_rows
                .try_push(
                    alloc,
                    SnapshotCrateRow { crate_name: cname, root_tree: td, module_count: 1 },
                )
                .map_err(|_| CodeDbError::AllocFailure)?;
        }
    }

    let base = tx.base_snapshot();
    let parents_arr = [base];
    let parents: &[SnapshotDigest] = if base.is_empty() { &[] } else { &parents_arr };

    let (snap_digest, snap_bytes) = encode_snapshot_record(
        &SnapshotInput {
            parents,
            timestamp_ns: opts.timestamp_ns,
            manifest_digest,
            attestation_digest: None,
            crates: crate_rows.as_slice(),
            modules: mod_rows.as_slice(),
            assets: assets.as_slice(),
            origin_map: origins.as_slice(),
        },
        alloc,
    )?;
    let snap_bytes = LinearGuard::new(snap_bytes, move |v| v.free(alloc));
    tx.put_raw_record(RecordKind::Snapshot, snap_digest.0, snap_bytes.as_slice(), alloc)?;
    tx.set_head_snapshot(snap_digest);
    Ok(snap_digest)
}

// ---------------------------------------------------------------------------
// Canonical Rust module renderer (single home shared by CodeDbTree & Git PACK export)
// ---------------------------------------------------------------------------

/// Renders a verified `BZMD01` module record + its `BZMT01` tree + `BZMN01` item nodes back into
/// deterministic, valid Rust source text.
pub fn render_module_source<'id, B: BlockIoExt, P: Planted<CodeDbPlant>, A: Allocator>(
    db: &mut CodeDb<'id, B, P>,
    tx: Option<&CodeDbTx<'id>>,
    module_digest: ModuleDigest,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UnmanagedString<'id>, CodeDbError> {
    let mod_bytes = LinearGuard::new(
        db.read_record_with_tx(tx, RecordKind::Module, module_digest.as_bytes(), alloc)?,
        move |v: UnmanagedVec<'id, u8>| v.free(alloc),
    );
    let mv = VerifiedModuleRecord::open(mod_bytes.as_slice())?;

    let tree_bytes = LinearGuard::new(
        db.read_record_with_tx(tx, RecordKind::ModuleTree, mv.tree_digest().as_bytes(), alloc)?,
        move |v: UnmanagedVec<'id, u8>| v.free(alloc),
    );
    let tv = VerifiedModuleTree::open(tree_bytes.as_slice())?;

    let mut out = LinearGuard::new(
        UnmanagedString::new(),
        move |s: UnmanagedString<'id>| s.free(alloc),
    );

    if !mv.inner_attrs().is_empty() {
        out.try_push_str(alloc, mv.inner_attrs()).map_err(|_| CodeDbError::AllocFailure)?;
        out.try_push(alloc, '\n').map_err(|_| CodeDbError::AllocFailure)?;
    }
    if !mv.ordered_prelude().is_empty() {
        if !out.is_empty() {
            out.try_push(alloc, '\n').map_err(|_| CodeDbError::AllocFailure)?;
        }
        out.try_push_str(alloc, mv.ordered_prelude()).map_err(|_| CodeDbError::AllocFailure)?;
        out.try_push(alloc, '\n').map_err(|_| CodeDbError::AllocFailure)?;
    }

    // Emit items in canonical source order from BZMD01 (and any extra items in BZMT01 sorted).
    let mut emitted = LinearGuard::new(
        alloc_vec(alloc, mv.ordered_item_count())?,
        move |v: UnmanagedVec<'id, ItemKey>| v.free(alloc),
    );

    for i in 0..mv.ordered_item_count() {
        if let Some(key) = mv.ordered_item(i)
            && let Some(entry) = tv.lookup(key)
        {
            render_single_item_into(db, tx, entry.node_digest, &mut out, alloc)?;
            emitted.try_push(alloc, key).map_err(|_| CodeDbError::AllocFailure)?;
        }
    }
    for entry in tv.iter() {
        if !emitted.as_slice().contains(&entry.key) {
            render_single_item_into(db, tx, entry.node_digest, &mut out, alloc)?;
        }
    }

    Ok(LinearGuard::dismiss(out))
}

fn render_single_item_into<'id, B: BlockIoExt, P: Planted<CodeDbPlant>, A: Allocator>(
    db: &mut CodeDb<'id, B, P>,
    tx: Option<&CodeDbTx<'id>>,
    node_digest: NodeDigest,
    out: &mut UnmanagedString<'id>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), CodeDbError> {
    let nbytes = LinearGuard::new(
        db.read_record_with_tx(tx, RecordKind::ItemNode, node_digest.as_bytes(), alloc)?,
        move |v: UnmanagedVec<'id, u8>| v.free(alloc),
    );
    let nv = VerifiedItemNode::open(nbytes.as_slice())?;
    if !out.is_empty() {
        out.try_push(alloc, '\n').map_err(|_| CodeDbError::AllocFailure)?;
    }
    let surf = core::str::from_utf8(nv.surface_bytes()).map_err(|_| CodeDbError::InvalidUtf8)?;
    out.try_push_str(alloc, surf).map_err(|_| CodeDbError::AllocFailure)?;
    if !nv.bzir01_bytes().is_empty() {
        let body =
            core::str::from_utf8(nv.bzir01_bytes()).map_err(|_| CodeDbError::InvalidUtf8)?;
        if !body.starts_with(' ') && !body.starts_with('\n') {
            out.try_push(alloc, ' ').map_err(|_| CodeDbError::AllocFailure)?;
        }
        out.try_push_str(alloc, body).map_err(|_| CodeDbError::AllocFailure)?;
    }
    out.try_push(alloc, '\n').map_err(|_| CodeDbError::AllocFailure)?;
    Ok(())
}

// ---------------------------------------------------------------------------
// Git PACK v2 Export/Import Bridge + Commit Trailer Formatting
// ---------------------------------------------------------------------------

#[inline]
fn hex_char(nibble: u8) -> char {
    match nibble & 0x0f {
        0..=9 => (b'0' + (nibble & 0x0f)) as char,
        v => (b'a' + (v - 10)) as char,
    }
}

/// Formats a 32-byte digest as 64 lowercase hex characters into `out`.
pub fn push_hex32<'id, A: Allocator>(
    out: &mut UnmanagedString<'id>,
    bytes: &[u8; 32],
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), CodeDbError> {
    for &b in bytes {
        out.try_push(alloc, hex_char(b >> 4)).map_err(|_| CodeDbError::AllocFailure)?;
        out.try_push(alloc, hex_char(b)).map_err(|_| CodeDbError::AllocFailure)?;
    }
    Ok(())
}

/// Parses 64 hex characters into a 32-byte digest.
pub fn parse_hex32(hex: &str) -> Option<[u8; 32]> {
    if hex.len() != 64 {
        return None;
    }
    let bytes = hex.as_bytes();
    let mut out = [0u8; 32];
    for (i, slot) in out.iter_mut().enumerate() {
        let hi = hex_nibble_val(*bytes.get(i * 2)?)?;
        let lo = hex_nibble_val(*bytes.get(i * 2 + 1)?)?;
        *slot = (hi << 4) | lo;
    }
    Some(out)
}

#[inline]
fn hex_nibble_val(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

/// Formats canonical Git commit trailers (`Blaze-Snapshot:` and optional `Blaze-Attestation:`).
pub fn format_commit_trailers<'id, A: Allocator>(
    subject: &str,
    snapshot: SnapshotDigest,
    attestation: Option<AttestationDigest>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UnmanagedString<'id>, CodeDbError> {
    let mut out = LinearGuard::new(
        UnmanagedString::new(),
        move |s: UnmanagedString<'id>| s.free(alloc),
    );
    out.try_push_str(alloc, subject).map_err(|_| CodeDbError::AllocFailure)?;
    if !subject.ends_with('\n') {
        out.try_push(alloc, '\n').map_err(|_| CodeDbError::AllocFailure)?;
    }
    out.try_push(alloc, '\n').map_err(|_| CodeDbError::AllocFailure)?;
    out.try_push_str(alloc, "Blaze-Snapshot: ").map_err(|_| CodeDbError::AllocFailure)?;
    push_hex32(&mut out, snapshot.as_bytes(), alloc)?;
    out.try_push(alloc, '\n').map_err(|_| CodeDbError::AllocFailure)?;
    if let Some(att) = attestation
        && !att.is_empty()
    {
        out.try_push_str(alloc, "Blaze-Attestation: ").map_err(|_| CodeDbError::AllocFailure)?;
        push_hex32(&mut out, att.as_bytes(), alloc)?;
        out.try_push(alloc, '\n').map_err(|_| CodeDbError::AllocFailure)?;
    }
    Ok(LinearGuard::dismiss(out))
}

/// Parsed `Blaze-Snapshot:` and `Blaze-Attestation:` commit trailers.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ParsedCommitTrailers {
    pub snapshot: Option<SnapshotDigest>,
    pub attestation: Option<AttestationDigest>,
}

/// Extracts `Blaze-Snapshot:` and `Blaze-Attestation:` trailers from a Git commit message.
pub fn parse_commit_trailers(message: &str) -> ParsedCommitTrailers {
    let mut snapshot = None;
    let mut attestation = None;
    for line in message.lines() {
        if let Some(rest) = line.strip_prefix("Blaze-Snapshot:") {
            snapshot = parse_hex32(rest.trim()).map(SnapshotDigest);
        } else if let Some(rest) = line.strip_prefix("Blaze-Attestation:") {
            attestation = parse_hex32(rest.trim()).map(AttestationDigest);
        }
    }
    ParsedCommitTrailers { snapshot, attestation }
}

/// Result of [`export_snapshot_to_git_pack`].
#[blaze::linear]
#[derive(Debug)]
pub struct ExportedGitPack<'id> {
    pub commit_oid: Oid,
    pub tree_oid: Oid,
    pub pack_bytes: UnmanagedVec<'id, u8>,
}

impl<'id> ExportedGitPack<'id> {
    #[inline]
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.pack_bytes.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for ExportedGitPack<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

#[blaze::linear]
struct OwnedFileBlob<'id> {
    rel_path: UnmanagedString<'id>,
    bytes: UnmanagedVec<'id, u8>,
}

impl<'id> OwnedFileBlob<'id> {
    #[blaze::consumes]
    fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let OwnedFileBlob { rel_path, bytes } = self;
        let _g = LinearGuard::new(bytes, move |v| v.free(alloc));
        rel_path.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for OwnedFileBlob<'id> {
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Exports a committed (or overlay) `BZSN01` snapshot as a valid Git PACK v2 stream via
/// [`blaze_git::pack_write::write_pack_from_store`], embedding `Blaze-Snapshot:` and
/// `Blaze-Attestation:` commit trailers.
pub fn export_snapshot_to_git_pack<'id, B: BlockIoExt, P: Planted<CodeDbPlant>, A: Allocator>(
    db: &mut CodeDb<'id, B, P>,
    tx: Option<&CodeDbTx<'id>>,
    snapshot: SnapshotDigest,
    subject: &str,
    author: Signature<'_>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<ExportedGitPack<'id>, CodeDbError> {
    let snap_bytes = LinearGuard::new(
        db.read_record_with_tx(tx, RecordKind::Snapshot, snapshot.as_bytes(), alloc)?,
        move |v: UnmanagedVec<'id, u8>| v.free(alloc),
    );
    let sv = VerifiedSnapshot::open(snap_bytes.as_slice())?;

    // Collect every workspace file (rendered Rust modules + non-Rust assets).
    let mut files = LinearGuard::new(
        UnmanagedVec::new(),
        move |v: UnmanagedVec<'id, OwnedFileBlob<'id>>| v.free_elements_with(alloc),
    );
    for m in sv.modules() {
        let rendered = LinearGuard::new(
            render_module_source(db, tx, m.module_digest, alloc)?,
            move |s: UnmanagedString<'id>| s.free(alloc),
        );
        let mut bvec = LinearGuard::new(
            alloc_vec(alloc, rendered.len())?,
            move |v: UnmanagedVec<'id, u8>| v.free(alloc),
        );
        bvec.try_extend_from_slice(alloc, rendered.as_bytes())
            .map_err(|_| CodeDbError::AllocFailure)?;
        let rel = UnmanagedString::try_from_str_in(alloc, m.rel_path)
            .map_err(|_| CodeDbError::AllocFailure)?;
        let entry = OwnedFileBlob { rel_path: rel, bytes: LinearGuard::dismiss(bvec) };
        if let Err(r) = files.try_push(alloc, entry) {
            r.value.free(alloc);
            return Err(CodeDbError::AllocFailure);
        }
    }
    for a in sv.assets() {
        let content = read_asset_bytes(db, tx, a.content_id, alloc)?;
        let content = LinearGuard::new(content, move |v| v.free(alloc));
        let rel = UnmanagedString::try_from_str_in(alloc, a.rel_path)
            .map_err(|_| CodeDbError::AllocFailure)?;
        let entry = OwnedFileBlob { rel_path: rel, bytes: LinearGuard::dismiss(content) };
        if let Err(r) = files.try_push(alloc, entry) {
            r.value.free(alloc);
            return Err(CodeDbError::AllocFailure);
        }
    }

    let message = LinearGuard::new(
        format_commit_trailers(subject, snapshot, sv.attestation_digest(), alloc)?,
        move |s: UnmanagedString<'id>| s.free(alloc),
    );

    let erased = Erased::new(alloc.alloc());
    let handle = erased.handle();
    let mut store = MemStore::new(handle);

    // Build nested Git trees bottom-up for every directory prefix.
    let tree_oid = build_git_tree_for_prefix(&mut store, files.as_slice(), "", handle)?;

    let mut commit_body = blaze_own::Vec::new_in(handle);
    encode_commit(tree_oid, &[], author, author, message.as_str(), &mut commit_body);
    let commit_oid = store
        .write_object(ObjectKind::Commit, commit_body.as_slice())
        .map_err(|_| CodeDbError::GitPack { what: "write commit object" })?;

    let mut oids = blaze_own::Vec::new_in(handle);
    store
        .list_oids(&mut oids)
        .map_err(|_| CodeDbError::GitPack { what: "list git oids" })?;

    let mut pack_avec = blaze_own::Vec::new_in(handle);
    let _entries = write_pack_from_store(
        &store,
        oids.as_slice(),
        PackWriteOpts::FAST,
        handle,
        &mut pack_avec,
    )
    .map_err(|_| CodeDbError::GitPack { what: "write_pack_from_store failed" })?;

    let mut pack_bytes = LinearGuard::new(
        alloc_vec(alloc, pack_avec.len())?,
        move |v: UnmanagedVec<'id, u8>| v.free(alloc),
    );
    pack_bytes
        .try_extend_from_slice(alloc, pack_avec.as_slice())
        .map_err(|_| CodeDbError::AllocFailure)?;

    Ok(ExportedGitPack { commit_oid, tree_oid, pack_bytes: LinearGuard::dismiss(pack_bytes) })
}

fn build_git_tree_for_prefix<'a, 'id>(
    store: &mut MemStore<'a>,
    files: &[OwnedFileBlob<'id>],
    dir_prefix: &str,
    alloc: blaze_own::Alloc<'a>,
) -> Result<Oid, CodeDbError> {
    let mut entries = blaze_own::Vec::<TreeBuildEntry<'_>, _>::new_in(alloc);
    let mut child_dirs = blaze_own::Vec::<&str, _>::new_in(alloc);

    for f in files {
        let rest = if dir_prefix.is_empty() {
            f.rel_path.as_str()
        } else if let Some(r) = f.rel_path.as_str().strip_prefix(dir_prefix) {
            r
        } else {
            continue;
        };

        if let Some(slash) = rest.find('/') {
            let sub = &rest[..slash];
            if !child_dirs.as_slice().contains(&sub) {
                child_dirs.push(sub);
            }
        } else {
            let blob_oid = store
                .write_object(ObjectKind::Blob, f.bytes.as_slice())
                .map_err(|_| CodeDbError::GitPack { what: "write blob object" })?;
            entries.push(TreeBuildEntry { mode: 0o100644, name: rest.as_bytes(), oid: blob_oid });
        }
    }

    for sub in child_dirs.as_slice() {
        let mut sub_prefix = blaze_own::String::new_in(alloc);
        sub_prefix.push_str(dir_prefix);
        sub_prefix.push_str(sub);
        sub_prefix.push('/');
        let sub_oid = build_git_tree_for_prefix(store, files, sub_prefix.as_str(), alloc)?;
        entries.push(TreeBuildEntry { mode: 0o040000, name: sub.as_bytes(), oid: sub_oid });
    }

    let mut tree_buf = blaze_own::Vec::new_in(alloc);
    encode_tree(entries.as_slice(), alloc, &mut tree_buf)
        .map_err(|_| CodeDbError::GitPack { what: "encode_tree failed" })?;
    store
        .write_object(ObjectKind::Tree, tree_buf.as_slice())
        .map_err(|_| CodeDbError::GitPack { what: "write tree object" })
}

/// Imports a Git PACK v2 byte stream into `tx` by unpacking via
/// [`blaze_git::pack_write::unpack_pack_into_store`], walking the root commit's tree, and running
/// [`import_workspace`].
pub fn import_git_pack_into_tx<'id, A: Allocator>(
    tx: &mut CodeDbTx<'id>,
    pack_bytes: &[u8],
    default_crate_name: &str,
    opts: IngestOpts,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(SnapshotDigest, ParsedCommitTrailers), CodeDbError> {
    let erased = Erased::new(alloc.alloc());
    let handle = erased.handle();
    let mut store = MemStore::new(handle);
    let _stats = unpack_pack_into_store(pack_bytes, &mut store, PackLimits::SHIPPED, handle)
        .map_err(|_| CodeDbError::GitPack { what: "unpack_pack_into_store failed" })?;

    let mut oids = blaze_own::Vec::new_in(handle);
    store
        .list_oids(&mut oids)
        .map_err(|_| CodeDbError::GitPack { what: "list unpacked oids" })?;

    // Find the commit object inside the pack.
    let mut scratch = blaze_own::Vec::new_in(handle);
    let mut root_tree_oid: Option<Oid> = None;
    let mut trailers = ParsedCommitTrailers { snapshot: None, attestation: None };

    for &oid in oids.as_slice() {
        let Some(kind) = store
            .read_object(&oid, &mut scratch)
            .map_err(|_| CodeDbError::GitPack { what: "read unpacked object" })?
        else {
            continue;
        };
        if kind == ObjectKind::Commit {
            let text =
                core::str::from_utf8(scratch.as_slice()).map_err(|_| CodeDbError::InvalidUtf8)?;
            for line in text.lines() {
                if let Some(hex) = line.strip_prefix("tree ") {
                    root_tree_oid = Oid::parse_hex(hex.trim().as_bytes());
                    break;
                }
            }
            trailers = parse_commit_trailers(text);
            break;
        }
    }

    let tree_oid =
        root_tree_oid.ok_or(CodeDbError::GitPack { what: "no commit/tree object found in pack" })?;

    // Iterative stack-based walk over the Git tree hierarchy (zero recursion).
    let mut collected = LinearGuard::new(
        UnmanagedVec::new(),
        move |v: UnmanagedVec<'id, OwnedFileBlob<'id>>| v.free_elements_with(alloc),
    );
    let mut stack = LinearGuard::new(
        UnmanagedVec::new(),
        move |v: UnmanagedVec<'id, (Oid, UnmanagedString<'id>)>| {
            let mut s = v;
            while let Some((_, p)) = s.pop() {
                p.free(alloc);
            }
            s.free(alloc);
        },
    );
    let root_prefix = UnmanagedString::new();
    if let Err(r) = stack.try_push(alloc, (tree_oid, root_prefix)) {
        r.value.1.free(alloc);
        return Err(CodeDbError::AllocFailure);
    }

    let mut steps = 0usize;
    while let Some((cur_tree, prefix)) = stack.pop() {
        let prefix = LinearGuard::new(prefix, move |p: UnmanagedString<'id>| p.free(alloc));
        steps += 1;
        if steps > 100_000 {
            return Err(CodeDbError::GitPack { what: "git tree walk step budget exceeded" });
        }
        let Some(ObjectKind::Tree) = store
            .read_object(&cur_tree, &mut scratch)
            .map_err(|_| CodeDbError::GitPack { what: "read git tree object" })?
        else {
            return Err(CodeDbError::GitPack { what: "expected git tree object" });
        };
        // Copy tree bytes out so `scratch` can be reused for blobs.
        let mut tree_copy = LinearGuard::new(
            alloc_vec(alloc, scratch.len())?,
            move |v: UnmanagedVec<'id, u8>| v.free(alloc),
        );
        tree_copy
            .try_extend_from_slice(alloc, scratch.as_slice())
            .map_err(|_| CodeDbError::AllocFailure)?;

        let mut iter = TreeIter::new(cur_tree, tree_copy.as_slice());
        while let Some(entry) = iter
            .next_entry()
            .map_err(|_| CodeDbError::GitPack { what: "malformed git tree entry" })?
        {
            let name =
                core::str::from_utf8(entry.name).map_err(|_| CodeDbError::InvalidUtf8)?;
            let mut full = LinearGuard::new(
                UnmanagedString::new(),
                move |s: UnmanagedString<'id>| s.free(alloc),
            );
            if !prefix.is_empty() {
                full.try_push_str(alloc, prefix.as_str()).map_err(|_| CodeDbError::AllocFailure)?;
                full.try_push(alloc, '/').map_err(|_| CodeDbError::AllocFailure)?;
            }
            full.try_push_str(alloc, name).map_err(|_| CodeDbError::AllocFailure)?;

            if entry.is_dir() {
                let dir_path = LinearGuard::dismiss(full);
                if let Err(r) = stack.try_push(alloc, (entry.oid, dir_path)) {
                    r.value.1.free(alloc);
                    return Err(CodeDbError::AllocFailure);
                }
            } else {
                let Some(ObjectKind::Blob) = store
                    .read_object(&entry.oid, &mut scratch)
                    .map_err(|_| CodeDbError::GitPack { what: "read git blob object" })?
                else {
                    return Err(CodeDbError::GitPack { what: "expected git blob object" });
                };
                let mut bvec = LinearGuard::new(
                    alloc_vec(alloc, scratch.len())?,
                    move |v: UnmanagedVec<'id, u8>| v.free(alloc),
                );
                bvec.try_extend_from_slice(alloc, scratch.as_slice())
                    .map_err(|_| CodeDbError::AllocFailure)?;
                let item = OwnedFileBlob {
                    rel_path: LinearGuard::dismiss(full),
                    bytes: LinearGuard::dismiss(bvec),
                };
                if let Err(r) = collected.try_push(alloc, item) {
                    r.value.free(alloc);
                    return Err(CodeDbError::AllocFailure);
                }
            }
        }
    }

    let mut ws_files = LinearGuard::new(
        alloc_vec(alloc, collected.len())?,
        move |v: UnmanagedVec<'id, WorkspaceFile<'_>>| v.free(alloc),
    );
    for f in collected.as_slice() {
        let cname = infer_crate_name(f.rel_path.as_str(), default_crate_name);
        ws_files
            .try_push(
                alloc,
                WorkspaceFile {
                    crate_name: cname,
                    rel_path: f.rel_path.as_str(),
                    bytes: f.bytes.as_slice(),
                },
            )
            .map_err(|_| CodeDbError::AllocFailure)?;
    }

    let snap = import_workspace(tx, ws_files.as_slice(), opts, alloc)?;
    Ok((snap, trailers))
}

fn infer_crate_name<'a>(rel_path: &'a str, fallback: &'a str) -> &'a str {
    if let Some(rest) = rel_path.strip_prefix("crates/")
        && let Some(slash) = rest.find('/')
        && slash > 0
    {
        return &rest[..slash];
    }
    fallback
}
