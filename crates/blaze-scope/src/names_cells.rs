//! A crate's names read BY CELL (end-state.md D158, READS ARE PER CELL;
//! lane CELL, 2026-11-17). Until the module-grain kinds replace it (point 7), a body or head
//! reads its crate's `CrateScope` record, and read WHOLE it is dirtied by every change of the
//! crate's names: one private fn added made every `Signature` and `BodyCheck` of the crate again
//! (blaze-cli signature_grain_tests.rs `a_private_item_added_makes_itself_alone`: (7, 7) where
//! the floor is (1, 1)). Read by cell, a reader is dirtied only when a cell its walks consulted
//! holds another digest today.
//!
//! THE CELLS ([`NameCell`]), each a 16-byte key ([`NameCell::key`]) in its own domain:
//! - `Binding(module, ns, name)`: the module's own binding of the name ([`cell_key`]), or
//!   absent: what [`ScopeRead::get`] answered;
//! - `Module(module)`: everything else the walk reads of the module but its textual macros: its
//!   chain and flags (`#[no_implicit_prelude]`, a block's module), its glob edges, its first
//!   refused call, and the traits it binds (named and `as _`); absent for a module the record
//!   does not hold;
//! - `Textual(module)`: the module's `macro_rules!` sequence and the marks of its `mod` lines
//!   in it: what a textual macro lookup reads ([`LoggedScope`]'s `textual` and `marked`), and
//!   nothing else does. Apart from `Module` so a `macro_rules!` added moves no path walk
//!   through the module (blaze-cli engine_scope_reads_tests.rs, g203837: a `#[macro_use]`
//!   macro added entered its module's 7 bodies and 11 heads, all identical);
//! - `Root(crate)`: the crate root record (the extern prelude, the `#[macro_use]` prelude, the
//!   `#[macro_export]` macros, the head) but the root file's content, which moves with every
//!   edit of that file and which [`Logged`] does not hand out ([`walked_head`]);
//! - `Variants(owner)`: an enum's variants, absent for no enum.
//! - From the items record (lane ND): `MemberOf(member)`, `VariantOf(variant)` and
//!   `Beginning(first 16 bytes)`, the three by-key searches whose "not found" was a read of the
//!   whole items section: each a row only where the search finds something, so "not found" is
//!   the cell absent, and the name added defines it. `Beginning` holds every key beginning so,
//!   in full: the found answer depends on no OTHER key beginning alike, so a second key added
//!   with the prefix moves it (before, the found path read only the key's own `Item` cell,
//!   which that edit does not move: rule 21).
//!
//! A private fn added moves exactly one cell, its own `Binding`, which a walk consulted only if
//! it looked that name up in that module.
//!
//! WHO WRITES AND WHO READS. [`table`] writes a crate's cell table from its names record:
//! sorted (key, digest) rows, [`TABLE_ROW`] bytes each, every cell a walk can name that holds
//! something. [`seen_in`] checks the table before searching. [`VerifiedFlatTable::seen`] reuses
//! that check for repeated searches. [`Logged`] is the walk's world wrapped at the one seam
//! (rule 78, names/seam.rs): every `scope`, `get`, `chain`, flag, root and variant read logs its
//! cell, so what a walk consulted is complete by construction (rule 21): a read the seam does
//! not see cannot reach the walk. The reader never logs a digest: its digest is decided from
//! the same table it would be checked against, so the two cannot disagree.

use core::cell::RefCell;

use blaze_hash::cap::{Map, Set as CapSet};
use blaze_hash::{FixedState, Set, SetOpts};
use blaze_id::{ContentId, CrateItemKey, ItemKey};
use blaze_ids::{Domain, Hasher};
use blaze_own::blaze_int::idx;
use blaze_own::cap::Vec;
use blaze_own::{Alloc, Bump, Int};
use blaze_surface::{Binding, CrateRootHead, CrateRootView, DefKind, Globs, ItemKind, MacroShapes, Namespace, RefusedWhy, ScopeView};

use crate::cell_key::{BindingKey, BindingKeys, cell_key};
use crate::expansion_records::{Directory, ExpansionRecordsError};
use crate::facts::Name;
use crate::guarded::{GuardedVec, guard};
use crate::items_record::{ExpansionRow, ItemRow, ItemsRecord, ItemsRecordError, Members, ModuleRow, TextOf, TextSpan};
use crate::names::{RootRead, ScopeRead, TraitEntry, VariantHit, World};
use crate::names_record::{NamesRecord, NamesRecordError, Verified};
use crate::resolve::{CrateNames, aligned_ref};

pub use crate::cell_key::{KEY_DOMAIN, NameCell, Section};
use crate::cell_key::{KEYS, tagged_digest};
/// The default domain of a cell's digest. "1": a `Module` cell that held the module's textual macros
/// and marks, now the `Textual` cell's. "4": 128-bit cell digests in `TABLE_ROW` (32 B rows).
/// "5": `ModExports` covers `chain`, `refused`, and `macro_exports`; adds `ModImplRows` (tag 25).
/// `ModExports` now has its own domain for anonymous traits and private glob shadows.
pub const DIGEST_DOMAIN: &str = "blaze v2 crate names cell digest 5";

static DIGESTS: Domain = Domain::new(DIGEST_DOMAIN);

/// One row of a cell table: the cell's 16-byte key, then its 16-byte BLAKE3 digest prefix.
pub const TABLE_ROW: usize = 16 + 16;

/// Truncates a cell's 256-bit BLAKE3 digest to the 128-bit digest stored in a cell table row.
#[inline]
pub fn cell_digest(id: ContentId) -> [u8; 16] {
    let mut out = [0u8; 16];
    out.copy_from_slice(&id.0[..16]);
    out
}

/// Widens a 128-bit cell-table digest back into the canonical 32-byte [`ContentId`] form
/// (`[digest[0..16], 0..0]`) that [`seen_in`], [`seen_by_record`], and the engine compare.
#[inline]
pub fn expand_digest(digest: [u8; 16]) -> ContentId {
    let mut out = [0u8; 32];
    out[..16].copy_from_slice(&digest);
    ContentId(out)
}

#[inline]
fn norm_digest(id: ContentId) -> ContentId {
    expand_digest(cell_digest(id))
}

/// How an items cell's digest reads a row's text: the crate's file or expansion, as the record
/// proves it ([`ItemsRecord::slice`]).
pub type ReadText<'t, 'a> = &'t dyn Fn(TextOf<'_>) -> Option<&'a str>;

/// A span's TEXT into `h`, never its place (rule 71): an item moved in its file, its text the
/// same, holds the same cell.
fn span_text<'a>(h: &mut Hasher, items: &ItemsRecord<'a>, span: Option<TextSpan>, read: ReadText<'_, 'a>) -> Result<(), ItemsRecordError> {
    match span {
        None => {
            h.update(&[0]);
        }
        Some(span) => {
            let text = items.slice(span, read)?;
            h.update(&[1]).std(&span.at).part(text.as_bytes());
        }
    }
    Ok(())
}

/// What `Item(key)` holds: the item row of `key` (its meaning and its text; its place in the
/// file and its outline index left out) and its module row, `None` when both are absent. A
/// row that does not read is the record's error.
fn item_digest<'a>(items: &ItemsRecord<'a>, key: ItemKey, read: ReadText<'_, 'a>) -> Result<Option<ContentId>, ItemsRecordError> {
    item_rows_digest(items, items.item(key)?, items.module(key)?, read)
}

fn item_rows_digest<'a>(items: &ItemsRecord<'a>, item: Option<ItemRow<'a>>, module: Option<ModuleRow<'a>>, read: ReadText<'_, 'a>) -> Result<Option<ContentId>, ItemsRecordError> {
    if item.is_none() && module.is_none() {
        return Ok(None);
    }
    let mut h = Hasher::of(&DIGESTS);
    h.update(&[5]);
    match item {
        None => {
            h.update(&[0]);
        }
        Some(row) => {
            h.update(&[1]).id(&row.key.0).std(&row.kind).id(&row.module.0).std(&row.name);
            h.update(&[u8::from(row.body_holds_items), u8::from(row.ctor), u8::from(row.impl_row.is_some()), u8::from(row.sans_io), u8::from(row.wasm_import)]);
            // The block ABI of a foreign fn or static (`ItemRow::foreign`): what
            // `NamesSource::extern_abi` answers through this cell alone, so an edit of the
            // block's string moves it.
            h.std(&row.foreign);
            // The lifetimes its generics declare (D155, `ItemIdentity::lifetimes`): what
            // `NamesSource::declared_lifetimes` answers through this cell alone (the text is
            // hashed here by its place only), so an edit of the generics moves it.
            h.std(&row.lifetimes);
            // Its `link_name`/`export_name` values written as macro calls, as the solve
            // expanded them (the record's value table, `NamesSource::attr_value`): what a body
            // naming the item's symbol reads through this cell alone, so a value that moves
            // while the item's text stays (ring's `prefix!()` reads `CARGO_PKG_VERSION`, a
            // macro defined elsewhere is edited) moves it (rule 21). An item with no such row
            // hashes nothing here: its digest is the one it had before the table existed.
            for (byte, attr) in crate::attr_values::ATTRS.iter().enumerate() {
                if let Some(answer) = items.attr_value(row.key, attr)? {
                    let (state, text) = match answer {
                        Ok(value) => (0u8, value),
                        Err(crate::attr_values::RowRefusal::Recorded(words)) => (1u8, words),
                        Err(crate::attr_values::RowRefusal::Typed(_)) => {
                            return Err(ItemsRecordError::Byte { what: "a value row's state", byte: 2 });
                        }
                    };
                    let tag = u8::try_from(byte).map_err(|_| ItemsRecordError::TooBig { what: "attribute tags" })?;
                    h.update(&[6, tag, state]).part(text.as_bytes());
                }
            }
            if row.kind == ItemKind::Module {
                // A module's row holds its HEAD only (attributes, visibility, name): what it
                // holds is its own cells', so an item added inside an inline module moves that
                // module's cells and never the cell of its row in the parent.
                match row.text {
                    None => {
                        h.update(&[0]);
                    }
                    Some(span) => {
                        let head = module_head(items.slice(span, read)?);
                        h.update(&[2]).std(&span.at).part(head.as_bytes());
                    }
                }
            } else {
                h.std(&row.text.map(|span| span.at));
            }
            span_text(&mut h, items, row.impl_header, read)?;
        }
    }
    h.std(&module);
    Ok(Some(h.finish()))
}

/// The head of a `mod` item's text: up to its body's `{` or its `;`, past its attributes and
/// comments (whose brackets, strings and braces are skipped as the lexer would).
pub fn module_head(text: &str) -> &str {
    let b = text.as_bytes();
    let mut i = 0;
    // Depth of `[` inside an attribute: a `{` or `;` there is the attribute's, not the head's.
    let mut depth = 0usize;
    while i < b.len() {
        match b[i] {
            b'/' if b.get(i + 1) == Some(&b'/') => {
                while i < b.len() && b[i] != b'\n' {
                    i += 1;
                }
            }
            b'/' if b.get(i + 1) == Some(&b'*') => {
                let mut nest = 1usize;
                i += 2;
                while i < b.len() && nest > 0 {
                    if b[i] == b'/' && b.get(i + 1) == Some(&b'*') {
                        nest += 1;
                        i += 1;
                    } else if b[i] == b'*' && b.get(i + 1) == Some(&b'/') {
                        nest -= 1;
                        i += 1;
                    }
                    i += 1;
                }
                continue;
            }
            // A raw string, `r"..."` or `r#"..."#`: ends at a quote and as many `#`.
            b'r' if matches!(b.get(i + 1), Some(b'"' | b'#')) && (i == 0 || !(b[i - 1].is_ascii_alphanumeric() || b[i - 1] == b'_')) => {
                let mut j = i + 1;
                let mut hashes = 0;
                while b.get(j) == Some(&b'#') {
                    hashes += 1;
                    j += 1;
                }
                if b.get(j) == Some(&b'"') {
                    j += 1;
                    while j < b.len() && !(b[j] == b'"' && b.len() - j > hashes && b[j + 1..=j + hashes].iter().all(|c| *c == b'#')) {
                        j += 1;
                    }
                    if j == b.len() {
                        return text;
                    }
                    i = j + hashes;
                }
            }
            // A char literal (`'{'`, `'\''`); a lifetime has no closing quote and is skipped as
            // its letters are.
            b'\'' if b.get(i + 2) == Some(&b'\'') && b.get(i + 1) != Some(&b'\\') => i += 2,
            b'\'' if b.get(i + 1) == Some(&b'\\') => {
                i += 2;
                while i < b.len() && b[i] != b'\'' {
                    i += 1;
                }
            }
            b'"' => {
                i += 1;
                while i < b.len() && b[i] != b'"' {
                    if b[i] == b'\\' {
                        i += 1;
                    }
                    i += 1;
                }
            }
            b'[' => depth += 1,
            b']' => depth = depth.saturating_sub(1),
            b'{' | b';' if depth == 0 => return &text[..i],
            _ => {}
        }
        i += 1;
    }
    text
}

/// What `Members(owner)` holds: each member's meaning and text, in order.
fn members_digest<'a>(items: &ItemsRecord<'a>, members: Members<'_, 'a>, read: ReadText<'_, 'a>) -> Result<ContentId, ItemsRecordError> {
    let mut h = Hasher::of(&DIGESTS);
    h.update(&[6]).update(&members.len().widen_to::<u64>().to_le_bytes());
    for member in members.iter() {
        let member = member?;
        h.id(&member.key.0).std(&member.name).std(&member.kind).update(&[u8::from(member.body_holds_items)]).std(&member.written_by);
        if member.kind == ItemKind::Function {
            h.std(&member.text.map(|span| span.at));
        } else {
            span_text(&mut h, items, member.text, read)?;
        }
    }
    Ok(h.finish())
}

/// What `Expansion(call)` holds, `None` for no expansion row: the items row, then the record key
/// `directory`'s row for the call names (a 0 byte when no directory is given or it has no row
/// for the call, a 1 and the key when it has).
fn expansion_digest(row: Option<ExpansionRow>, directory: Option<&Directory<'_>>) -> Result<Option<ContentId>, CellsError> {
    let Some(row) = row else { return Ok(None) };
    let record = match directory {
        Some(directory) => directory.entry(row.call).map_err(CellsError::Expansions)?.map(|entry| entry.record),
        None => None,
    };
    let mut h = Hasher::of(&DIGESTS);
    h.update(&[7]).std(&row);
    match record {
        Some(key) => h.update(&[1]).id(&key),
        None => h.update(&[0]),
    };
    Ok(Some(h.finish()))
}

/// The expansions directory among `wholes` (the `Expansions` section's bytes), opened; `None`
/// when it is not given.
fn directory_of<'w>(wholes: &[(Section, &'w [u8])]) -> Result<Option<Directory<'w>>, CellsError> {
    match wholes.iter().find(|(section, _)| *section == Section::Expansions) {
        Some((_, bytes)) => Directory::open(bytes).map(Some).map_err(CellsError::Expansions),
        None => Ok(None),
    }
}

/// What `Lang(krate)` holds: every lang row of the crate in order, each name and key; `None`
/// for a crate that declares no lang item.
fn lang_digest(items: &ItemsRecord<'_>) -> Result<Option<ContentId>, ItemsRecordError> {
    if items.langs() == 0 {
        return Ok(None);
    }
    let mut h = Hasher::of(&DIGESTS);
    h.update(&[12]).update(&items.langs().widen_to::<u64>().to_le_bytes());
    for i in 0..items.langs() {
        let (name, key) = items.lang_at(i)?.ok_or(ItemsRecordError::Short { what: "the lang rows", at: i })?;
        h.part(name.as_bytes()).id(&key.0);
    }
    Ok(Some(h.finish()))
}

/// What `Incoherent(krate)` holds: one fixed digest when the crate may write an inherent impl
/// of a type it does not define, `None` (absent) when it may not. The flag is the whole fact
/// `incoherent_crates` reads of the crate, so the cell moves exactly when it flips.
fn incoherent_digest(items: &ItemsRecord<'_>) -> Option<ContentId> {
    items.may_write_incoherent().then(|| Hasher::of(&DIGESTS).update(&[13]).finish())
}

/// What `InternalSymbols(krate)` holds: `None` (absent) when the crate's root file carries no
/// `panic_runtime` and no function item carries `rustc_std_internal_symbol`; otherwise the digest
/// of that flag and every such function's key, name, and text in key order.
fn internal_symbols_digest<'a>(items: &ItemsRecord<'a>, read: ReadText<'_, 'a>) -> Result<Option<ContentId>, ItemsRecordError> {
    let has_panic_runtime = match items.file_surface(0)? {
        Some(file) => read(TextOf::File { index: 0, path: file.path }).map_or(false, |text| text.contains("panic_runtime")),
        None => false,
    };
    let mut h = Hasher::of(&DIGESTS);
    h.update(&[15, u8::from(has_panic_runtime)]);
    let mut count = 0u64;
    for i in 0..items.items() {
        let Some(row) = items.item_at(i)? else { continue };
        if row.kind != ItemKind::Function {
            continue;
        }
        let Some(span) = row.text else { continue };
        let text = items.slice(span, read)?;
        if text.contains("rustc_std_internal_symbol") {
            h.id(&row.key.0).std(&row.name).part(text.as_bytes());
            count = count.saturating_add(1);
        }
    }
    if !has_panic_runtime && count == 0 {
        return Ok(None);
    }
    h.update(&count.to_le_bytes());
    Ok(Some(h.finish()))
}

/// What `Links(krate)` holds: the crate's `proc_macro` flag, its extern prelude crate roots,
/// and every `Origin::ExternCrate` binding target across its modules (in deterministic module
/// and binding order). Covers everything `front2::source::Records::linked_logged` reads.
fn links_digest(record: &NamesRecord<'_>, items: &ItemsRecord<'_>) -> Result<ContentId, CellsError> {
    let mut h = Hasher::of(&DIGESTS);
    h.update(&[16, u8::from(items.proc_macro())]);
    let root = record.crate_root();
    let extern_count = u64::try_from(root.externs().len()).unwrap_or(u64::MAX);
    h.update(&extern_count.to_le_bytes());
    for (_, dep_root) in root.externs() {
        h.id(&dep_root.0);
    }
    let mut count = 0u64;
    for m in 0..items.modules() {
        let Some(row) = items.module_at(m).map_err(CellsError::Items)? else { break };
        let Some(scope) = record.try_scope(row.key).map_err(CellsError::Names)? else { continue };
        for entry in scope.bindings() {
            if matches!(entry.binding.origin, blaze_surface::Origin::ExternCrate) {
                h.id(&entry.binding.def.key.0);
                count = count.saturating_add(1);
            }
        }
    }
    h.update(&count.to_le_bytes());
    Ok(h.finish())
}

fn feed_impl_row(h: &mut Hasher, row: &crate::items_record::ImplRow<'_>) {
    let crate::items_record::ImplRow {
        key,
        module,
        trait_path,
        has_trait,
        bare,
        flags,
        head,
        self_path,
        header_unread,
        trait_unread,
        refused_call,
        trait_root,
        self_root,
    } = row;
    h.id(&key.0)
        .id(&module.0)
        .std(trait_path)
        .update(&[u8::from(*has_trait), u8::from(*bare), u8::from(*header_unread), u8::from(*trait_unread), u8::from(*refused_call)])
        .std(flags)
        .std(head)
        .std(self_path);
    match trait_root {
        Some(k) => h.update(&[1]).id(&k.0),
        None => h.update(&[0]),
    };
    match self_root {
        Some(k) => h.update(&[1]).id(&k.0),
        None => h.update(&[0]),
    };
}

/// What `ImplRows(krate)` holds: every impl row of the crate in record order (every field of
/// [`crate::items_record::ImplRow`]); `None` for a crate that declares no impls.
fn impl_rows_digest(items: &ItemsRecord<'_>) -> Result<Option<ContentId>, ItemsRecordError> {
    if items.impls() == 0 {
        return Ok(None);
    }
    let mut h = Hasher::of(&DIGESTS);
    h.update(&[17]).update(&u64::try_from(items.impls()).unwrap_or(u64::MAX).to_le_bytes());
    for i in 0..items.impls() {
        let row = items.impl_at(i)?.ok_or(ItemsRecordError::Short { what: "the impl rows", at: i })?;
        feed_impl_row(&mut h, &row);
    }
    Ok(Some(h.finish()))
}

/// What `Files(krate)` holds: every file row's package path and shown path, in file-index order
/// (leaving out each file's `surface` digest, which moves on every surface edit); `None` when the
/// crate holds no files.
fn files_digest(items: &ItemsRecord<'_>) -> Result<Option<ContentId>, ItemsRecordError> {
    if items.files() == 0 {
        return Ok(None);
    }
    let mut h = Hasher::of(&DIGESTS);
    h.update(&[18]).update(&u64::try_from(items.files()).unwrap_or(u64::MAX).to_le_bytes());
    for i in 0..items.files() {
        let row = items
            .file_surface(u32::try_from(i).unwrap_or(u32::MAX))?
            .ok_or(ItemsRecordError::Short { what: "the file rows", at: i })?;
        h.part(row.path.as_str().as_bytes()).part(row.shown.as_bytes());
    }
    Ok(Some(h.finish()))
}

/// What `Extensions(krate)` holds: the Blaze edition and the combined syntax extension bits
/// from the edition defaults and the crate root's `#![blaze::...]` attributes.
fn extensions_digest<'a>(items: &ItemsRecord<'a>, read: ReadText<'_, 'a>) -> Result<Option<ContentId>, ItemsRecordError> {
    let std = items.std_is();
    let edition = std.blaze_edition();
    let (root_is_bl, written) = match items.file_surface(0)? {
        Some(file) => (
            edition::is_bl_file(file.path.as_str()),
            read(TextOf::File { index: 0, path: file.path }).map(blaze_zir::detect_blaze_extensions),
        ),
        None => (false, None),
    };
    let base = if root_is_bl {
        std.default_extensions().with(blaze_zir::Extensions::ALL_BLAZE)
    } else {
        std.default_extensions()
    };
    let bits = base.with(written.unwrap_or(blaze_zir::Extensions::NONE)).bits();
    if bits == 0 && edition.is_none() {
        return Ok(None);
    }
    let mut digest = Hasher::of(&DIGESTS);
    digest.update(&[19, bits]);
    if let Some(edition) = edition {
        digest.part(edition.manifest().as_bytes());
    }
    Ok(Some(digest.finish()))
}

/// What `CfgAtoms(krate)` holds: every `(name, value)` cfg atom of the crate in record order
/// ([`ItemsRecord::cfg_atoms`]); `None` (absent) when empty.
fn cfg_atoms_digest(items: &ItemsRecord<'_>) -> Result<Option<ContentId>, ItemsRecordError> {
    let atoms = items.cfg_atoms()?;
    if atoms.is_empty() {
        return Ok(None);
    }
    let mut h = Hasher::of(&DIGESTS);
    h.update(&[20]).update(&u64::try_from(atoms.len()).unwrap_or(u64::MAX).to_le_bytes());
    for &(name, value) in atoms {
        h.part(name.as_bytes());
        match value {
            Some(v) => h.update(&[1]).part(v.as_bytes()),
            None => h.update(&[0]),
        };
    }
    Ok(Some(h.finish()))
}

/// What `Exports(krate)` holds: `None` (absent) for proc-macro crates and crates with no
/// non-extern function item whose signature head mentions `no_mangle` or `export_name`; otherwise
/// the digest of every such function's key, name, text, `export_name` macro value (when present),
/// and the crate's cfg atoms (covering `#[cfg_attr(..., no_mangle)]`).
fn exports_digest<'a>(items: &ItemsRecord<'a>, read: ReadText<'_, 'a>) -> Result<Option<ContentId>, ItemsRecordError> {
    if items.proc_macro() {
        return Ok(None);
    }
    let mut h = Hasher::of(&DIGESTS);
    h.update(&[21]);
    let mut count = 0u64;
    for i in 0..items.items() {
        let Some(id) = items.identity_at(i)? else { continue };
        if id.kind != ItemKind::Function || id.foreign.is_some() || !(id.export_no_mangle || id.export_name) {
            continue;
        }
        let Some(row) = items.item_at(i)? else { continue };
        let Some(span) = row.text else { continue };
        let text = items.slice(span, read)?;
        h.id(&row.key.0).std(&row.name).part(text.as_bytes());
        if let Some(answer) = items.attr_value(row.key, "export_name")? {
            let (state, val) = match answer {
                Ok(v) => (0u8, v),
                Err(crate::attr_values::RowRefusal::Recorded(w)) => (1u8, w),
                Err(crate::attr_values::RowRefusal::Typed(_)) => {
                    return Err(ItemsRecordError::Byte { what: "a value row's state", byte: 2 });
                }
            };
            h.update(&[1, state]).part(val.as_bytes());
        } else {
            h.update(&[0]);
        }
        count = count.saturating_add(1);
    }
    if count == 0 {
        return Ok(None);
    }
    let atoms = items.cfg_atoms()?;
    h.update(&u64::try_from(atoms.len()).unwrap_or(u64::MAX).to_le_bytes());
    for &(name, value) in atoms {
        h.part(name.as_bytes());
        match value {
            Some(v) => h.update(&[1]).part(v.as_bytes()),
            None => h.update(&[0]),
        };
    }
    h.update(&count.to_le_bytes());
    Ok(Some(h.finish()))
}

/// The first 16 bytes of a key: what [`NameCell::Beginning`] is keyed by (`key_beginning`'s
/// question).
pub fn first_16(key: ItemKey) -> [u8; 16] {
    let mut first = [0u8; 16];
    first.copy_from_slice(&key.0.0[..16]);
    first
}

/// What `MemberOf(member)` holds: the answer of
/// [`ItemsRecord::member_owner`] (the owner's key and the member's name), whole.
fn member_of_digest((owner, name): (ItemKey, &str)) -> ContentId {
    Hasher::of(&DIGESTS).update(&[9]).id(&owner.0).std(name).finish()
}

/// What `VariantOf(variant)` holds for the variant table's rows of one key: `None` for none,
/// the enum and the index for one ([`ItemsRecord::variant_home`]'s answer), and a "refused"
/// digest for two or more (`variant_home` refuses the key by name; the table is still
/// written, and the key's readers move when it stops being refused).
fn variant_of_digest(rows: &[(ItemKey, u32)]) -> Option<ContentId> {
    match rows {
        [] => None,
        [(owner, index)] => Some(Hasher::of(&DIGESTS).update(&[10, 1]).id(&owner.0).update(&index.to_le_bytes()).finish()),
        _ => Some(Hasher::of(&DIGESTS).update(&[10, 0xff]).finish()),
    }
}

/// The variant table's rows of `variant` (at most two: a second is the refusal), by one binary
/// search of the table as [`ItemsRecord::variant_home`] does it.
fn variant_rows_of(items: &ItemsRecord<'_>, variant: ItemKey) -> Result<([(ItemKey, u32); 2], usize), ItemsRecordError> {
    let count = items.variant_rows();
    let row = |i: usize| -> Result<(ItemKey, ItemKey, u32), ItemsRecordError> { items.variant_at(i)?.ok_or(ItemsRecordError::Short { what: "the variant table", at: i }) };
    let (mut lo, mut hi) = (0usize, count);
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if row(mid)?.0 < variant {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    let mut out = [(variant, 0u32); 2];
    let mut n = 0;
    while n < 2 && lo + n < count {
        let (key, owner, index) = row(lo + n)?;
        if key != variant {
            break;
        }
        out[n] = (owner, index);
        n += 1;
    }
    Ok((out, n))
}

/// What `Beginning(first)` holds, `None` when no key of the three lists begins with `first`:
/// each list's run of keys beginning so, in full and in order, with its length. `lists` are the
/// crate's item, module and variant rows' keys, each sorted (as the record holds them, and
/// as `key_beginning` searches them: one key, none, or two refused, a function of these runs).
pub fn beginning_digest(first: [u8; 16], lists: [&[ItemKey]; 3]) -> Option<ContentId> {
    let mut lists = lists;
    for list in &mut lists {
        let from = list.partition_point(|key| first_16(*key) < first);
        *list = &(*list)[from..];
    }
    take_beginning(first, &mut lists)
}

/// Consume just the leading run in each list, including zero lengths and duplicate keys.
fn take_beginning(first: [u8; 16], lists: &mut [&[ItemKey]; 3]) -> Option<ContentId> {
    let mut h = Hasher::of(&DIGESTS);
    h.update(&[11]);
    let mut any = false;
    for list in lists {
        let len = list.iter().take_while(|key| first_16(**key) == first).count();
        let (run, rest) = (*list).split_at(len);
        *list = rest;
        any |= !run.is_empty();
        h.update(&run.len().widen_to::<u64>().to_le_bytes());
        for key in run {
            h.id(&key.0);
        }
    }
    any.then(|| norm_digest(h.finish()))
}

/// Consume the next key's ordinals for the item/module merge.
fn take_ordinals(list: &[ItemKey], cursor: &mut usize, key: ItemKey) -> core::ops::Range<usize> {
    let start = *cursor;
    while list.get(*cursor) == Some(&key) {
        *cursor += 1;
    }
    start..*cursor
}

/// What `Whole(section)` holds: the digest of the section's bytes as the record holds them.
pub fn whole_digest(section: Section, bytes: &[u8]) -> ContentId {
    norm_digest(section_digest(section, bytes))
}

// Observe the shared hash operation independently of PublishStats. Each test
// measures a difference so concurrent tests and nested measurements stay isolated.
#[cfg(test)]
std::thread_local! {
    static SECTION_HASH_CALLS: core::cell::Cell<usize> = const { core::cell::Cell::new(0) };
}

#[cfg(test)]
pub(crate) fn count_section_hashes<T>(run: impl FnOnce() -> T) -> (T, usize) {
    SECTION_HASH_CALLS.with(|calls| {
        let before = calls.get();
        let result = run();
        (result, calls.get() - before)
    })
}

// Keep all 256 bits until projection into a table row.
fn section_digest(section: Section, bytes: &[u8]) -> ContentId {
    #[cfg(test)]
    SECTION_HASH_CALLS.with(|calls| calls.set(calls.get() + 1));
    Hasher::of(&DIGESTS).update(&[8, section.byte()]).part(bytes).finish()
}

fn binding_digest(binding: Binding) -> ContentId {
    Hasher::of(&DIGESTS).update(&[1]).std(&binding).finish()
}

/// The head a walk through [`Logged`] is handed: the root file's content left out. It moves with
/// every edit of the root file, and nothing a walk answers depends on it, so the `Root` cell
/// does not hold it and the seam does not hand it out (what a reader cannot see, it cannot
/// read stale).
pub fn walked_head(head: CrateRootHead) -> CrateRootHead {
    CrateRootHead { root_file: ContentId([0; 32]), ..head }
}

fn root_digest(record: &NamesRecord<'_>) -> ContentId {
    let root = record.crate_root();
    let mut h = Hasher::of(&DIGESTS);
    h.update(&[3]).std(&walked_head(CrateRootView::head(&root)));
    h.update(&root.externs().len().widen_to::<u64>().to_le_bytes());
    for extern_crate in root.externs() {
        h.std(&extern_crate);
    }
    h.update(&root.deps().len().widen_to::<u64>().to_le_bytes());
    for dep in root.deps() {
        h.std(&dep);
    }
    h.update(&root.macro_use_entries().len().widen_to::<u64>().to_le_bytes());
    for (key, only) in root.macro_use_entries() {
        h.id(&key.0);
        match only {
            None => {
                h.update(&[0]);
            }
            Some(list) => {
                h.update(&[1]);
                names(&mut h, list.iter());
            }
        }
    }
    h.update(&root.macro_exports().len().widen_to::<u64>().to_le_bytes());
    for export in root.macro_exports() {
        h.std(&export);
    }
    names(&mut h, root.tools());
    names(&mut h, root.builtin_attrs());
    names(&mut h, root.features());
    h.finish()
}

fn names<'x>(h: &mut Hasher, list: impl ExactSizeIterator<Item = &'x str>) {
    h.update(&list.len().widen_to::<u64>().to_le_bytes());
    for name in list {
        h.std(name);
    }
}

fn variants_digest(record: &NamesRecord<'_>, owner: ItemKey) -> Option<ContentId> {
    let variants = record.variants(owner)?;
    let mut h = Hasher::of(&DIGESTS);
    h.update(&[4]);
    for variant in variants.iter() {
        h.std(&variant);
    }
    Some(h.finish())
}

#[derive(Clone, Copy)]
struct Ancestry {
    digest: ContentId,
    excluded: bool,
}

impl Ancestry {
    const EMPTY: Self = Self { digest: ContentId([0; 32]), excluded: false };

    fn child(self, key: ItemKey, excluded: bool) -> Self {
        static CHAIN: Domain = Domain::new("blaze v2 module ancestry 1");
        let digest = Hasher::of(&CHAIN).id(&self.digest).id(&key.0).finish();
        Self { digest, excluded: self.excluded || excluded }
    }

    fn read(record: &NamesRecord<'_>, module: ItemKey) -> Option<Self> {
        Some(record.chain(module)?.iter().rev().fold(Self::EMPTY, |parent, &key| {
            parent.child(key, record.no_implicit_prelude_here(key))
        }))
    }
}

/// The writer shares ancestor slices. Memoize by exact record range so even a
/// separately encoded chain with a conflicting suffix hashes as it was read.
/// Only module rows need cache entries, regardless of how many keys a branch repeats.
fn each_ancestry<'m>(
    record: &NamesRecord<'m>,
    alloc: Alloc<'_>,
    mut visit: impl FnMut(ItemKey, bool, Option<Ancestry>, Option<ScopeView<'m>>),
) -> Result<(), NamesRecordError> {
    let mut excluded = guard(CapSet::<ItemKey>::new(), alloc);
    let mut memo = with alloc = alloc { guard(Map::<(usize, usize), Option<Ancestry>>::with_capacity(record.modules().len()), alloc) };
    record.index_chains(|module, local, range| {
        with alloc = alloc {
            if local {
                excluded.0.insert(module);
            }
            if let Some(range) = range {
                memo.0.insert(range, None);
            }
        }
    });
    record.each_module(|module, anonymous, chain, scope| {
        let ancestry = chain.map(|(first, keys)| {
            let mut parent = Ancestry::EMPTY;
            let mut missing = 0;
            while missing < keys.len() {
                if let Some(&Some(found)) = memo.0.get(&(first + missing, keys.len() - missing)) {
                    parent = found;
                    break;
                }
                missing += 1;
            }
            for i in (0..missing).rev() {
                parent = parent.child(keys[i], excluded.0.contains(&keys[i]));
                if let Some(slot) = memo.0.get_mut(&(first + i, keys.len() - i)) {
                    *slot = Some(parent);
                }
            }
            parent
        });
        visit(module, anonymous, ancestry, scope);
    })
}

/// What `Module(module)` holds, `None` for a module the record has no row of.
fn module_digest(chain: Option<Ancestry>, anonymous: bool, scope: Option<ScopeView<'_>>) -> Option<ContentId> {
    if chain.is_none() && scope.is_none() {
        return None;
    }
    static MODULE: Domain = Domain::new("blaze v2 module cell digest 1");
    let mut h = Hasher::of(&MODULE);
    match chain {
        Some(chain) => {
            h.update(&[1]).id(&chain.digest).update(&[u8::from(chain.excluded)]);
        }
        None => {
            h.update(&[0xff]);
        }
    }
    h.update(&[u8::from(anonymous)]);
    match scope {
        None => {
            h.update(&[0]);
        }
        Some(view) => {
            h.update(&[1]);
            // The inherent reads, named: [`ScopeRead`]'s by-value methods of the same names
            // would be picked first.
            for edge in ScopeView::globs(&view) {
                h.std(&edge);
            }
            // The textual macros and the marks are the `Textual` cell's ([`textual_cell_digest`]).
            h.update(&[0xfe]).std(&ScopeView::refused(&view));
            h.update(&[0xfc]);
            for anon in view.traits() {
                h.std(&anon);
            }
            h.update(&[0xfb]);
            // A private type can shadow a glob trait. A trait's bound name
            // matters even in a leaf, since an importer may shadow that alias.
            let imports = !view.edges().is_empty();
            for entry in view.bindings().take_while(|entry| entry.ns == Namespace::Types) {
                if entry.binding.def.kind == DefKind::Trait {
                    h.update(&[1]).part(entry.name.as_bytes()).id(&entry.binding.def.key.0).std(&entry.binding.vis);
                } else if imports {
                    h.update(&[0]).part(entry.name.as_bytes());
                }
            }
        }
    }
    Some(h.finish())
}

/// What `Textual(module)` holds for a module with a scope: its
/// `macro_rules!` sequence in order and each `mod` line's mark in it, what
/// [`ScopeRead::textual`] and [`ScopeRead::marked`] answer from.
fn textual_cell_digest(view: ScopeView<'_>) -> ContentId {
    let mut h = Hasher::of(&DIGESTS);
    h.update(&[14]);
    // The inherent reads, named, as in [`module_digest`].
    let defs = ScopeView::textual(&view);
    h.update(&defs.len().widen_to::<u64>().to_le_bytes());
    for def in defs {
        h.std(&def);
    }
    let marks = view.marks();
    h.update(&marks.len().widen_to::<u64>().to_le_bytes());
    for mark in marks {
        h.std(&mark);
    }
    h.finish()
}

/// Why a cell table was not written or a lookup refused.
#[derive(Debug)]
pub enum CellsError {
    MissingExpansionDirectory,
    /// The root indexes another directory's node and child pools.
    ForeignRoot,
    /// The base was not published from the supplied previous records.
    SnapshotMismatch,
    /// The proof names another section or the destination has the wrong length.
    WholeMismatch,
    /// Section alignment is unsupported or the padded range exceeds a slice.
    InvalidSectionLayout { align: usize, offset: usize, len: usize },
    /// All process-local directory identities have been issued.
    DirectoryIdsExhausted,
    /// Two cells of one crate under one key (rule 21): a collision of 128 bits, refused.
    TwoUnderOneKey { key: [u8; 16] },
    /// A table's bytes are not whole rows in increasing key order.
    NotATable { at: usize },
    /// A row of the items record did not read.
    Items(ItemsRecordError),
    /// An items cell asked of a crate whose items record was not given.
    NoItemsRecord,
    /// The names record just written does not check.
    Names(NamesRecordError),
    /// A list of the items record every search of assumes sorted is not (a writer's bug).
    Unsorted { what: &'static str },
    /// A crate's cell table past [`MAX_ROWS`] (rule 18).
    TooManyRows { rows: usize },
    /// The expansions directory given as a whole section does not open, or its row of a call
    /// does not read (expansion_records.rs).
    Expansions(ExpansionRecordsError),
}

/// The most rows one crate's cell table holds: four of each item, module, variant and member
/// row of a crate several times `core`'s size (rule 18: every table has a cap).
pub const MAX_ROWS: usize = 1 << 24;

type NodeId = u32;

#[derive(Clone, Copy)]
enum CellNode {
    Leaf { key: [u8; 16], digest: [u8; 16] },
    Branch { mask: u16, depth: u8, prefix: [u8; 16], children_start: u32 },
}

/// A snapshot in its originating directory. Appends never invalidate older roots.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DirectoryRoot {
    directory_id: usize,
    node: Option<NodeId>,
    rows: u32,
    generation: u64,
    snapshot_fingerprint: Option<ContentId>,
}

impl DirectoryRoot {
    pub fn rows(self) -> u32 {
        self.rows
    }

    pub fn generation(self) -> u64 {
        self.generation
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CellOp {
    Set([u8; 16]),
    Remove,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CellDelta {
    pub key: [u8; 16],
    pub op: CellOp,
}

impl From<([u8; 16], [u8; 16])> for CellDelta {
    fn from((key, digest): ([u8; 16], [u8; 16])) -> Self {
        Self { key, op: CellOp::Set(digest) }
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct PublishStats {
    pub nodes_written: usize,
    pub leaves_written: usize,
    pub branches_written: usize,
    /// Full section byte walks performed during this publication, excluding carried digests.
    pub sections_hashed: usize,
    pub cells_set: usize,
    pub cells_removed: usize,
    pub unchanged_skips: usize,
    pub total_rows: usize,
}

static NEXT_DIRECTORY_ID: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(1);

/// Nodes and their packed, ascending child lists are immutable after publication.
pub struct CellDirectory<'a> {
    id: usize,
    nodes: GuardedVec<'a, CellNode>,
    children: GuardedVec<'a, NodeId>,
    current_root: DirectoryRoot,
    last_generation: u64,
}

fn nibble(key: [u8; 16], depth: u8) -> u8 {
    let byte = key[usize::from(depth / 2)];
    if depth % 2 == 0 { byte >> 4 } else { byte & 15 }
}

fn prefix_at(key: [u8; 16], depth: u8) -> [u8; 16] {
    let mut prefix = [0; 16];
    let end = usize::from(depth / 2);
    prefix[..end].copy_from_slice(&key[..end]);
    if depth % 2 != 0 {
        prefix[end] = key[end] & 0xf0;
    }
    prefix
}

fn pool_index(len: usize) -> Result<u32, CellsError> {
    u32::try_from(len).map_err(|_| CellsError::TooManyRows { rows: len })
}

// Each swap finalizes one slot in its destination bucket. Only 16 endpoints
// live across recursion, independent of batch size.
fn distribute<T: Copy + Into<CellDelta>>(batch: &mut [T], depth: u8) -> [usize; 16] {
    let bucket = |entry: T| {
        let delta: CellDelta = entry.into();
        usize::from(nibble(delta.key, depth))
    };
    let mut ends = [0usize; 16];
    for &entry in batch.iter() {
        ends[bucket(entry)] += 1;
    }
    let mut next = [0usize; 16];
    for i in 1..16 {
        next[i] = ends[i - 1];
        ends[i] += next[i];
    }
    for i in 0..16 {
        while next[i] < ends[i] {
            let destination = bucket(batch[next[i]]);
            batch.swap(next[i], next[destination]);
            next[destination] += 1;
        }
    }
    ends
}

impl<'a> CellDirectory<'a> {
    pub fn new(alloc: Alloc<'a>) -> Result<Self, CellsError> {
        use core::sync::atomic::Ordering::Relaxed;

        // A root can outlive its pool. Never recycle an ID, even on 32-bit targets.
        let id = NEXT_DIRECTORY_ID.fetch_update(Relaxed, Relaxed, |next| next.checked_add(1))
            .map_err(|_| CellsError::DirectoryIdsExhausted)?;
        Ok(Self {
            id,
            nodes: GuardedVec::new_in(alloc),
            children: GuardedVec::new_in(alloc),
            last_generation: 0,
            current_root: DirectoryRoot { directory_id: id, node: None, rows: 0, generation: 0, snapshot_fingerprint: None },
        })
    }

    fn check_root(&self, root: DirectoryRoot) -> Result<(), CellsError> {
        if root.directory_id != self.id {
            return Err(CellsError::ForeignRoot);
        }
        Ok(())
    }

    pub fn current_root(&self) -> DirectoryRoot {
        self.current_root
    }

    pub fn pool_lengths(&self) -> (usize, usize) {
        (self.nodes.len(), self.children.len())
    }

    pub fn build_from_rows(rows: &[CellRow], alloc: Alloc<'a>) -> Result<Self, CellsError> {
        if rows.len() > MAX_ROWS {
            return Err(CellsError::TooManyRows { rows: rows.len() });
        }
        let mut copy = GuardedVec::from_slice_in(rows, alloc);
        Self::build_from_mut_rows(&mut copy, alloc)
    }

    fn build_from_mut_rows(rows: &mut [CellRow], alloc: Alloc<'a>) -> Result<Self, CellsError> {
        Self::seed(rows, alloc).map(|(directory, _)| directory)
    }

    fn seed(rows: &mut [CellRow], alloc: Alloc<'a>) -> Result<(Self, PublishStats), CellsError> {
        if rows.len() > MAX_ROWS {
            return Err(CellsError::TooManyRows { rows: rows.len() });
        }
        let mut directory = Self::new(alloc)?;
        directory.nodes.reserve(rows.len());
        directory.children.reserve(rows.len());
        let (root, stats) = directory.publish_batch(directory.current_root, rows)?;
        directory.current_root = root;
        Ok((directory, stats))
    }

    fn node(&self, id: NodeId) -> Result<CellNode, CellsError> {
        self.nodes.get(idx(id)).copied().ok_or(CellsError::NotATable { at: idx(id) })
    }

    fn child_slice(&self, children_start: u32, mask: u16) -> Result<&[NodeId], CellsError> {
        let start = idx(children_start);
        self.children.get(start..start.saturating_add(idx(mask.count_ones())))
            .ok_or(CellsError::NotATable { at: start })
    }

    pub fn get(&self, key: [u8; 16]) -> Option<ContentId> {
        self.lookup(self.current_root.node?, key)
    }

    pub fn get_at(&self, root: DirectoryRoot, key: [u8; 16]) -> Result<Option<ContentId>, CellsError> {
        self.check_root(root)?;
        Ok(root.node.and_then(|id| self.lookup(id, key)))
    }

    fn lookup(&self, mut id: NodeId, key: [u8; 16]) -> Option<ContentId> {
        loop {
            match *self.nodes.get(idx(id))? {
                CellNode::Leaf { key: found, digest } => return (found == key).then(|| expand_digest(digest)),
                CellNode::Branch { mask, depth, prefix, children_start } => {
                    let bit = 1u16 << nibble(key, depth);
                    if mask & bit == 0 || prefix_at(key, depth) != prefix {
                        return None;
                    }
                    id = *self.children.get(idx(children_start) + idx((mask & (bit - 1)).count_ones()))?;
                }
            }
        }
    }

    pub fn publish_deltas(&mut self, deltas: &[CellDelta]) -> Result<PublishStats, CellsError> {
        let (root, stats) = self.publish_deltas_from(self.current_root, deltas)?;
        self.current_root = root;
        Ok(stats)
    }

    /// Create an unstamped branch, leaving the current root untouched.
    pub fn publish_deltas_from(&mut self, base: DirectoryRoot, deltas: &[CellDelta]) -> Result<(DirectoryRoot, PublishStats), CellsError> {
        self.check_root(base)?;
        if let [delta] = deltas {
            return self.publish_batch(base, &mut [*delta]);
        }
        let mut batch = GuardedVec::from_slice_in(deltas, self.nodes.allocator());
        self.publish_batch(base, batch.as_mut_slice())
    }

    fn publish_batch<T: Copy + Into<CellDelta>>(&mut self, base: DirectoryRoot, batch: &mut [T]) -> Result<(DirectoryRoot, PublishStats), CellsError> {
        self.check_root(base)?;
        let (nodes, children) = self.pool_lengths();
        let mut stats = PublishStats { total_rows: idx(base.rows), ..PublishStats::default() };
        let result = self.edit(base.node, batch, &mut stats).and_then(|node| {
            if stats.total_rows > MAX_ROWS {
                return Err(CellsError::TooManyRows { rows: stats.total_rows });
            }
            let generation = self.last_generation.checked_add(1)
                .ok_or(CellsError::NotATable { at: nodes })?;
            Ok(DirectoryRoot { directory_id: self.id, node, rows: pool_index(stats.total_rows)?, generation, snapshot_fingerprint: None })
        });
        match result {
            Ok(root) => {
                stats.nodes_written = self.nodes.len() - nodes;
                stats.branches_written = stats.nodes_written - stats.leaves_written;
                self.last_generation = root.generation;
                Ok((root, stats))
            }
            Err(error) => {
                self.nodes.truncate(nodes);
                self.children.truncate(children);
                Err(error)
            }
        }
    }

    fn append_node(&mut self, node: CellNode) -> Result<Option<NodeId>, CellsError> {
        let id = pool_index(self.nodes.len())?;
        self.nodes.push(node);
        Ok(Some(id))
    }

    // Split the union of one old subtree and the edits at their first
    // differing nibble. A split above the old branch keeps it in one bucket.
    fn edit<T: Copy + Into<CellDelta>>(
        &mut self, old: Option<NodeId>, batch: &mut [T], stats: &mut PublishStats,
    ) -> Result<Option<NodeId>, CellsError> {
        let Some(&first) = batch.first() else { return Ok(old) };
        let first: CellDelta = first.into();
        let node = old.map(|id| self.node(id)).transpose()?;
        let (key, limit) = match node {
            None => (first.key, LEAF_DEPTH),
            Some(CellNode::Leaf { key, .. }) => (key, LEAF_DEPTH),
            Some(CellNode::Branch { prefix, depth, .. }) => (prefix, depth),
        };
        let mut differences = 0u128;
        for &entry in batch.iter() {
            let delta: CellDelta = entry.into();
            differences |= u128::from_be_bytes(key) ^ u128::from_be_bytes(delta.key);
        }
        let common = u8::try_from(differences.leading_zeros() / 4)
            .map_err(|_| CellsError::NotATable { at: 0 })?;
        let depth = limit.min(common);
        if depth == LEAF_DEPTH {
            if batch.len() != 1 {
                return Err(CellsError::TwoUnderOneKey { key });
            }
            match first.op {
                CellOp::Remove => {
                    if old.is_some() {
                        stats.cells_removed += 1;
                        stats.total_rows = stats.total_rows.checked_sub(1).ok_or(CellsError::NotATable { at: 0 })?;
                    } else {
                        stats.unchanged_skips += 1;
                    }
                    return Ok(None);
                }
                CellOp::Set(digest) => {
                    if matches!(node, Some(CellNode::Leaf { digest: prior, .. }) if prior == digest) {
                        stats.unchanged_skips += 1;
                        return Ok(old);
                    }
                    if old.is_none() {
                        stats.total_rows += 1;
                    }
                    stats.cells_set += 1;
                    stats.leaves_written += 1;
                    return self.append_node(CellNode::Leaf { key, digest });
                }
            }
        }

        let mut prior = [None; 16];
        if depth < limit {
            prior[usize::from(nibble(key, depth))] = old;
        } else if let Some(CellNode::Branch { mut mask, children_start, .. }) = node {
            for &id in self.child_slice(children_start, mask)? {
                prior[idx(mask.trailing_zeros())] = Some(id);
                mask &= mask - 1;
            }
        }
        let ends = distribute(batch, depth);
        let mut start = 0;
        let mut packed = [0u32; 16];
        let mut mask = 0u16;
        let mut changed = false;
        for (edge, &end) in ends.iter().enumerate() {
            let child = if start == end {
                prior[edge]
            } else {
                self.edit(prior[edge], &mut batch[start..end], stats)?
            };
            changed |= child != prior[edge];
            if let Some(id) = child {
                packed[idx(mask.count_ones())] = id;
                mask |= 1u16 << edge;
            }
            start = end;
        }
        if !changed {
            return Ok(old);
        }
        let count = idx(mask.count_ones());
        if count == 0 {
            return Ok(None);
        }
        if count == 1 {
            return Ok(Some(packed[0]));
        }
        let children_start = pool_index(self.children.len())?;
        pool_index(self.children.len().saturating_add(count))?;
        self.children.extend_from_slice(&packed[..count]);
        self.append_node(CellNode::Branch { mask, depth, prefix: prefix_at(key, depth), children_start })
    }

    pub fn write_flat_rows<'b>(&self, root: DirectoryRoot, alloc: Alloc<'b>) -> Result<GuardedVec<'b, u8>, CellsError> {
        self.check_root(root)?;
        let mut out = GuardedVec::with_capacity_in(idx(root.rows) * TABLE_ROW, alloc);
        if let Some(id) = root.node {
            self.write_subtree(id, &mut out)?;
        }
        Ok(out)
    }

    fn write_subtree(&self, id: NodeId, out: &mut GuardedVec<'_, u8>) -> Result<(), CellsError> {
        match self.node(id)? {
            CellNode::Leaf { key, digest } => {
                out.extend_from_slice(&key);
                out.extend_from_slice(&digest);
            }
            CellNode::Branch { mask, children_start, .. } => {
                for &child in self.child_slice(children_start, mask)? {
                    self.write_subtree(child, out)?;
                }
            }
        }
        Ok(())
    }
}

/// A full section digest and the immutable bytes it authenticates.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct VerifiedWhole<'a> {
    section: Section,
    digest: ContentId,
    bytes: &'a [u8],
}

impl<'a> VerifiedWhole<'a> {
    pub fn compute(section: Section, bytes: &'a [u8]) -> Self {
        Self { section, digest: section_digest(section, bytes), bytes }
    }

    pub fn section(self) -> Section {
        self.section
    }

    pub fn digest(self) -> ContentId {
        self.digest
    }

    pub fn cell_digest(self) -> [u8; 16] {
        cell_digest(self.digest)
    }

    pub fn bytes(self) -> &'a [u8] {
        self.bytes
    }
}

// AsRef alone permits a different slice on every call. Only these buffers can
// transfer their digest without rehashing. The private module seals the trait.
mod stable {
    pub trait Bytes: AsRef<[u8]> {}

    impl<A: core::alloc::Allocator> Bytes for blaze_own::Vec<u8, A> {}
    impl<A: core::alloc::Allocator> Bytes for blaze_own::Box<[u8], A> {}
    impl<const N: usize> Bytes for [u8; N] {}
    impl<const N: usize> Bytes for &[u8; N] {}
    impl Bytes for &[u8] {}
}

/// A worker's owned section. Construction requires a sealed stable buffer so
/// `digest()` and `as_bytes()` always describe the exact same bytes.
pub struct VerifiedOwned<B> {
    section: Section,
    digest: ContentId,
    buf: B,
}

impl<B: stable::Bytes> VerifiedOwned<B> {
    pub fn compute(section: Section, buf: B) -> Self {
        Self { section, digest: section_digest(section, buf.as_ref()), buf }
    }

    pub fn section(&self) -> Section {
        self.section
    }

    pub fn digest(&self) -> ContentId {
        self.digest
    }

    pub fn as_bytes(&self) -> &[u8] {
        self.buf.as_ref()
    }

    pub fn len(&self) -> usize {
        self.as_bytes().len()
    }

    pub fn is_empty(&self) -> bool {
        self.as_bytes().is_empty()
    }

    pub fn into_inner(self) -> B {
        self.buf
    }

    pub fn copy_into<'d>(self, dst: &'d mut [u8]) -> Result<VerifiedWhole<'d>, CellsError> {
        let src = self.buf.as_ref();
        if dst.len() != src.len() {
            return Err(CellsError::WholeMismatch);
        }
        dst.copy_from_slice(src);
        drop(self.buf);
        Ok(VerifiedWhole { section: self.section, digest: self.digest, bytes: &*dst })
    }
}

/// A selector, never a source of digest or offset authority.
#[derive(Clone, Copy)]
pub struct VerifiedSlot(Section);

impl VerifiedSlot {
    fn index(self) -> usize {
        match self.0 {
            Section::Names => 0,
            Section::Items => 1,
            Section::Expansions => 2,
        }
    }
}

#[derive(Clone, Copy)]
struct Appended {
    digest: ContentId,
    start: usize,
    len: usize,
}

/// Keep offsets across reallocations. Only finishing can lend the copied bytes.
pub struct VerifiedAppend<'p, A: core::alloc::Allocator> {
    dst: &'p mut blaze_own::Vec<u8, A>,
    slots: [Option<Appended>; 3],
}

impl<'p, A: core::alloc::Allocator> VerifiedAppend<'p, A> {
    pub fn new(dst: &'p mut blaze_own::Vec<u8, A>) -> Self {
        Self { dst, slots: [None; 3] }
    }

    pub fn push_aligned(&mut self, align: usize, slice: &[u8]) -> Result<(usize, usize), CellsError> {
        let offset = self.dst.len();
        let len = slice.len();
        let invalid = CellsError::InvalidSectionLayout { align, offset, len };
        if !align.is_power_of_two() || align > 16 {
            return Err(invalid);
        }
        let mask = align - 1;
        // Both offset and len are slice lengths, at most isize::MAX.
        let start = (offset + mask) & !mask;
        if start > (usize::MAX >> 1) - len {
            return Err(invalid);
        }
        self.dst.resize(start, 0);
        self.dst.extend_from_slice(slice);
        Ok((start, len))
    }

    pub fn push_verified<B: stable::Bytes>(
        &mut self,
        align: usize,
        owned: VerifiedOwned<B>,
    ) -> Result<(usize, usize, VerifiedSlot), CellsError> {
        let slot = VerifiedSlot(owned.section());
        let digest = owned.digest();
        if !matches!(self.slots.get(slot.index()), Some(None)) {
            return Err(CellsError::WholeMismatch);
        }
        let (start, len) = self.push_aligned(align, owned.as_bytes())?;
        drop(owned);
        *self.slots.get_mut(slot.index()).ok_or(CellsError::WholeMismatch)? = Some(Appended { digest, start, len });
        Ok((start, len, slot))
    }

    pub fn finish(self) -> VerifiedSections<'p> {
        VerifiedSections { bytes: self.dst.as_slice(), slots: self.slots }
    }
}

/// Immutable payload and the ranges copied from stable, authenticated inputs.
pub struct VerifiedSections<'p> {
    bytes: &'p [u8],
    slots: [Option<Appended>; 3],
}

impl<'p> VerifiedSections<'p> {
    pub fn get(&self, slot: VerifiedSlot) -> Option<VerifiedWhole<'p>> {
        let &Appended { digest, start, len } = self.slots.get(slot.index())?.as_ref()?;
        let bytes = self.bytes.get(start..start.checked_add(len)?)?;
        Some(VerifiedWhole { section: slot.0, digest, bytes })
    }
}

/// Record and whole cell opened together from one immutable input.
pub struct VerifiedNames<'m> {
    record: NamesRecord<'m>,
    whole: VerifiedWhole<'m>,
}

impl<'m> VerifiedNames<'m> {
    pub fn from_whole<'b, 'r>(whole: VerifiedWhole<'m>, bump: Bump<'b>) -> Result<VerifiedNames<'r>, CellsError>
    where
        'm: 'r,
        'b: 'r,
    {
        if whole.section() != Section::Names {
            return Err(CellsError::WholeMismatch);
        }
        let bytes = aligned_ref(whole.bytes(), bump);
        let record = NamesRecord::open(Verified::check(bytes).map_err(CellsError::Names)?);
        Ok(VerifiedNames { record, whole })
    }

    pub fn open(bytes: &'m [u8]) -> Result<Self, CellsError> {
        let record = NamesRecord::open(Verified::check(bytes).map_err(CellsError::Names)?);
        Ok(Self { record, whole: VerifiedWhole::compute(Section::Names, bytes) })
    }

    pub fn record(&self) -> &NamesRecord<'m> {
        &self.record
    }
}

pub struct VerifiedItems<'a> {
    record: ItemsRecord<'a>,
    whole: VerifiedWhole<'a>,
}

impl<'a> VerifiedItems<'a> {
    pub fn from_whole(whole: VerifiedWhole<'a>, bump: Bump<'a>) -> Result<Self, CellsError> {
        if whole.section() != Section::Items {
            return Err(CellsError::WholeMismatch);
        }
        let record = ItemsRecord::open(aligned_ref(whole.bytes(), bump), bump.alloc()).map_err(CellsError::Items)?;
        Ok(Self { record, whole })
    }

    pub fn from_whole_solved<'n: 'a>(whole: VerifiedWhole<'a>, names: &CrateNames<'n>, bump: Bump<'a>) -> Result<Self, CellsError> {
        let mut items = Self::from_whole(whole, bump)?;
        items.record.use_solved_texts(names, bump);
        Ok(items)
    }

    pub fn open(bytes: &'a [u8], alloc: Alloc<'a>) -> Result<Self, CellsError> {
        let record = ItemsRecord::open(bytes, alloc).map_err(CellsError::Items)?;
        Ok(Self { record, whole: VerifiedWhole::compute(Section::Items, bytes) })
    }

    pub fn open_with_files(
        bytes: &'a [u8],
        alloc: Alloc<'a>,
        source: impl Fn(u32, crate::package_path::PackagePath<'a>, ContentId, blaze_surface::Edition, Option<edition::BlazeEdition>)
            -> Result<Option<crate::items_record::CurrentFile<'a>>, ItemsRecordError> + 'a,
    ) -> Result<Self, CellsError> {
        let record = ItemsRecord::open_with_files(bytes, alloc, source).map_err(CellsError::Items)?;
        Ok(Self { record, whole: VerifiedWhole::compute(Section::Items, bytes) })
    }

    pub fn record(&self) -> &ItemsRecord<'a> {
        &self.record
    }
}

#[derive(Clone, Copy)]
pub struct VerifiedExpansions<'a> {
    directory: Directory<'a>,
    whole: VerifiedWhole<'a>,
}

impl<'a> VerifiedExpansions<'a> {
    pub fn open(bytes: &'a [u8]) -> Result<Self, CellsError> {
        Self::from_whole(VerifiedWhole::compute(Section::Expansions, bytes))
    }

    pub fn from_whole(whole: VerifiedWhole<'a>) -> Result<Self, CellsError> {
        if whole.section() != Section::Expansions {
            return Err(CellsError::WholeMismatch);
        }
        let directory = Directory::open(whole.bytes()).map_err(CellsError::Expansions)?;
        Ok(Self { directory, whole })
    }
}

#[derive(Clone, Copy, Default)]
struct SectionHashes<'a> {
    names: Option<VerifiedWhole<'a>>,
    items: Option<VerifiedWhole<'a>>,
    expansions: Option<VerifiedExpansions<'a>>,
}

type CellRow = ([u8; 16], [u8; 16]);

impl<'a> SectionHashes<'a> {
    fn collect(krate: [u8; 8], sources: &[(Section, &'a [u8])]) -> Result<(Self, usize), CellsError> {
        let mut out = Self::default();
        let mut hashed = 0;
        for &(section, bytes) in sources {
            let whole = VerifiedWhole::compute(section, bytes);
            hashed += 1;
            let duplicated = match section {
                Section::Names => out.names.replace(whole).is_some(),
                Section::Items => out.items.replace(whole).is_some(),
                Section::Expansions => out.expansions.replace(VerifiedExpansions::from_whole(whole)?).is_some(),
            };
            if duplicated {
                return Err(CellsError::TwoUnderOneKey { key: NameCell::Whole { krate, section }.key() });
            }
        }
        Ok((out, hashed))
    }

    fn expansion_whole(&self) -> Option<VerifiedWhole<'a>> {
        self.expansions.map(|proof| proof.whole)
    }

    fn rows(&self, krate: [u8; 8], rows: &mut GuardedVec<'_, CellRow>) {
        for whole in [self.names, self.items, self.expansion_whole()].into_iter().flatten() {
            rows.push((NameCell::Whole { krate, section: whole.section() }.key(), whole.cell_digest()));
        }
    }
}

/// The cell table of a crate just solved, from the two records written of it: what the crate's
/// `CrateScope` record files beside them (blaze-cli names.rs). Item texts are read from the
/// solve's own files and expansions; each of `wholes` is a [`NameCell::Whole`].
pub fn crate_table<'n, 'i, 'b>(names: &CrateNames<'n>, names_record: &[u8], items_record: &'i [u8], wholes: &[(Section, &[u8])], bump: Bump<'b>) -> Result<GuardedVec<'b, u8>, CellsError>
where
    'n: 'i,
    'b: 'i,
{
    let alloc = bump.alloc();
    let record = NamesRecord::open(Verified::check(aligned_ref(names_record, bump)).map_err(CellsError::Names)?);
    let mut items = ItemsRecord::open(aligned_ref(items_record, bump), alloc).map_err(CellsError::Items)?;
    items.use_solved_texts(names, bump);
    let read = |of: TextOf<'_>| -> Option<&'i str> { solved_text(names, of) };
    table(&record, Some((&items, &read)), wholes, alloc)
}

fn solved_text<'n>(names: &CrateNames<'n>, of: TextOf<'_>) -> Option<&'n str> {
    match of {
        TextOf::File { index, .. } => names.files.get(idx(index)).map(|file| file.text),
        TextOf::Expansion { call } => names.expansions.get(&call).and_then(|expansion| expansion.made).map(|made| made.text),
    }
}

/// Open records exclusively from the bytes carried by the worker proofs.
pub fn crate_table_with_wholes<'n, 'i, 'b>(
    names: &CrateNames<'n>,
    names_whole: VerifiedWhole<'_>,
    items_whole: VerifiedWhole<'i>,
    expansions_whole: Option<VerifiedWhole<'_>>,
    bump: Bump<'b>,
) -> Result<GuardedVec<'b, u8>, CellsError>
where
    'n: 'i,
    'b: 'i,
{
    let record = VerifiedNames::from_whole(names_whole, bump)?;
    let items = VerifiedItems::from_whole_solved(items_whole, names, bump)?;
    let expansions = expansions_whole.map(VerifiedExpansions::from_whole).transpose()?;
    let read = |of: TextOf<'_>| -> Option<&'i str> { solved_text(names, of) };
    table_with_wholes(&record, Some((&items, &read)), expansions.as_ref(), bump.alloc())
}

/// The cell table of `record`'s crate: every cell with something in it, sorted by key, as
/// [`TABLE_ROW`]-byte rows. With `items`, its rows' cells too (every item and module key,
/// every owner's members, every expansion); each of `wholes` is a [`NameCell::Whole`] over
/// those bytes.
pub fn table<'a, 'b>(record: &NamesRecord<'_>, items: Option<(&ItemsRecord<'a>, ReadText<'_, 'a>)>, wholes: &[(Section, &[u8])], alloc: Alloc<'b>) -> Result<GuardedVec<'b, u8>, CellsError> {
    let (directory, _) = CellDirectory::from_raw_table(record, items, wholes, alloc)?;
    directory.write_flat_rows(directory.current_root(), alloc)
}

pub fn table_with_wholes<'i, 'b>(
    names: &VerifiedNames<'_>,
    items: Option<(&VerifiedItems<'i>, ReadText<'_, 'i>)>,
    expansions: Option<&VerifiedExpansions<'_>>,
    alloc: Alloc<'b>,
) -> Result<GuardedVec<'b, u8>, CellsError> {
    let directory = table_directory_with_wholes(names, items, expansions, alloc)?;
    directory.write_flat_rows(directory.current_root(), alloc)
}

pub fn table_directory_with_wholes<'i, 'b>(
    names: &VerifiedNames<'_>,
    items: Option<(&VerifiedItems<'i>, ReadText<'_, 'i>)>,
    expansions: Option<&VerifiedExpansions<'_>>,
    alloc: Alloc<'b>,
) -> Result<CellDirectory<'b>, CellsError> {
    let snapshot = DirtySnapshot::verified(names, items, expansions)?;
    CellDirectory::from_snapshot(&snapshot, alloc).map(|(directory, _)| directory)
}

impl<'b> CellDirectory<'b> {
    /// Raw whole cells are hashed here. The resulting root has no verified snapshot.
    pub fn from_raw_table<'i>(
        record: &NamesRecord<'_>,
        items: Option<(&ItemsRecord<'i>, ReadText<'_, 'i>)>,
        wholes: &[(Section, &[u8])],
        alloc: Alloc<'b>,
    ) -> Result<(Self, PublishStats), CellsError> {
        let (hashes, count) = SectionHashes::collect(record.key().prefix(), wholes)?;
        let items = items.map(|(record, read)| (record, TableText::Raw(read)));
        let (directory, mut stats) = TableRecords { record, items, hashes }.build(alloc)?;
        stats.sections_hashed = count;
        Ok((directory, stats))
    }

    /// Seed a directory using only previously verified section digests.
    pub fn from_snapshot(snapshot: &DirtySnapshot<'_, '_, '_>, alloc: Alloc<'b>) -> Result<(Self, PublishStats), CellsError> {
        let (mut directory, stats) = snapshot.records.build(alloc)?;
        directory.current_root.snapshot_fingerprint = Some(snapshot.fingerprint());
        Ok((directory, stats))
    }
}

impl TableRecords<'_, '_, '_> {
    fn build<'b>(&self, alloc: Alloc<'b>) -> Result<(CellDirectory<'b>, PublishStats), CellsError> {
        let Self { record, items, hashes } = *self;
        let krate = record.key().prefix();
        // The estimate can overcount shared keys. Bound the reservation, leaving
        // the actual row count to the directory builder.
        let est = 3usize
            .saturating_add(record.modules().len().saturating_mul(4))
            .saturating_add(record.enums().len())
            .saturating_add(1)
            .saturating_add(items.map_or(0, |(it, _)| {
                it.items().saturating_mul(3)
                    .saturating_add(it.modules().saturating_mul(2))
                    .saturating_add(it.expansions())
                    .saturating_add(it.owned_members())
                    .saturating_add(it.variant_rows())
            }))
            .min(MAX_ROWS);
        let mut rows = GuardedVec::with_capacity_in(est, alloc);
        hashes.rows(krate, &mut rows);
        if let Some((items, read)) = items {
            item_rows(krate, items, &|of| read.get(of), &mut rows, alloc)?;
            expansion_rows(items, &hashes, &mut rows)?;
            rows.push((NameCell::Links { krate }.key(), cell_digest(links_digest(record, items)?)));
        }
        each_ancestry(record, alloc, |module, anonymous, chain, scope| {
            if let Some(digest) = module_digest(chain, anonymous, scope) {
                rows.push((NameCell::Module { module }.key(), cell_digest(digest)));
            }
            if let Some(view) = scope {
                rows.push((NameCell::Textual { module }.key(), cell_digest(textual_cell_digest(view))));
                for entry in view.bindings() {
                    let cell = NameCell::Binding { module, name: cell_key(entry.ns, entry.name) };
                    rows.push((cell.key(), cell_digest(binding_digest(entry.binding))));
                }
            }
        }).map_err(CellsError::Names)?;
        for owner in record.enums() {
            if let Some(digest) = variants_digest(record, owner) {
                rows.push((NameCell::Variants { owner }.key(), cell_digest(digest)));
            }
        }
        rows.push((NameCell::Root { krate: record.key().prefix() }.key(), cell_digest(root_digest(record))));
        CellDirectory::seed(&mut rows, alloc)
    }
}

fn encode_rows<'b>(rows: &mut [CellRow]) -> Result<GuardedVec<'b, u8>, CellsError> using alloc: Alloc<'b> {
    let directory = CellDirectory::build_from_mut_rows(rows, alloc)?;
    directory.write_flat_rows(directory.current_root(), alloc)
}

fn expansion_rows(items: &ItemsRecord<'_>, hashes: &SectionHashes<'_>, rows: &mut GuardedVec<'_, CellRow>) -> Result<(), CellsError> {
    for i in 0..items.expansions() {
        if let Some(row) = items.expansion_at(i) {
            if let Some(digest) = expansion_digest(Some(row), hashes.expansions.as_ref().map(|proof| &proof.directory))? {
                rows.push((NameCell::Expansion { call: row.call }.key(), cell_digest(digest)));
            }
        }
    }
    Ok(())
}

fn item_rows<'a>(
    krate: [u8; 8],
    items: &ItemsRecord<'a>,
    read: ReadText<'_, 'a>,
    rows: &mut GuardedVec<'_, CellRow>,
    alloc: Alloc<'_>,
) -> Result<(), CellsError> {
    // Keep each table's keys once, in order, for both the item join and Beginning.
    let mut item_keys = GuardedVec::with_capacity_in(items.items(), alloc);
    let mut module_keys = GuardedVec::with_capacity_in(items.modules(), alloc);
    let mut variant_keys = GuardedVec::with_capacity_in(items.variant_rows(), alloc);
    let mut owner = 0;
    for i in 0..items.items() {
        if let Some(row) = items.item_at(i).map_err(CellsError::Items)? {
            item_keys.push(row.key);
            if let Some(members) = items.members_for_item(&mut owner, row.key).map_err(CellsError::Items)? {
                let digest = members_digest(items, members, read).map_err(CellsError::Items)?;
                rows.push((NameCell::Members { owner: row.key }.key(), cell_digest(digest)));
            }
        }
    }
    for i in 0..items.modules() {
        if let Some(row) = items.module_at(i).map_err(CellsError::Items)? {
            module_keys.push(row.key);
        }
    }
    // Exactly one Item for each key in the union. On duplicate rows preserve the
    // record reader's choice of ordinal, while Beginning still sees every copy.
    let (mut i, mut m) = (0, 0);
    while let Some(&key) = item_keys.get(i).into_iter().chain(module_keys.get(m)).min() {
        let ii = take_ordinals(&item_keys, &mut i, key);
        let mm = take_ordinals(&module_keys, &mut m, key);
        let item = match ii.len() {
            0 => None,
            1 => items.item_at(ii.start).map_err(CellsError::Items)?,
            2.. => items.item(key).map_err(CellsError::Items)?,
        };
        let module = match mm.len() {
            0 => None,
            1 => items.module_at(mm.start).map_err(CellsError::Items)?,
            2.. => items.module(key).map_err(CellsError::Items)?,
        };
        if let Some(digest) = item_rows_digest(items, item, module, read).map_err(CellsError::Items)? {
            rows.push((NameCell::Item { key }.key(), cell_digest(digest)));
        }
    }
    // MemberOf takes the last row of each run, exactly as member_owner does.
    let mut i = 0;
    let mut next = if items.owned_members() == 0 { None } else { items.owned_key_at(0).map_err(CellsError::Items)? };
    while let Some(member) = next {
        while next == Some(member) {
            i += 1;
            next = items.owned_key_at(i).map_err(CellsError::Items)?;
        }
        if let Some(answer) = items.member_owner_at(i - 1, member).map_err(CellsError::Items)? {
            rows.push((NameCell::MemberOf { member }.key(), cell_digest(member_of_digest(answer))));
        }
    }
    // VariantOf needs only the first two homes (two means refused). Beginning
    // includes the entire run, even when more than two homes were present.
    let mut next = items.variant_at(0).map_err(CellsError::Items)?;
    while let Some((variant, owner, index)) = next {
        let mut run = [(owner, index); 2];
        let mut n = 0;
        while let Some((key, owner, index)) = next {
            if key != variant {
                break;
            }
            variant_keys.push(key);
            if n < 2 {
                run[n] = (owner, index);
                n += 1;
            }
            next = items.variant_at(variant_keys.len()).map_err(CellsError::Items)?;
        }
        if let Some(digest) = variant_of_digest(&run[..n]) {
            rows.push((NameCell::VariantOf { variant }.key(), cell_digest(digest)));
        }
    }
    let mut lists = [&item_keys[..], &module_keys[..], &variant_keys[..]];
    for (list, what) in lists.iter().zip(["the item rows", "the module rows", "the variant rows"]) {
        if list.windows(2).any(|pair| pair[0] > pair[1]) {
            return Err(CellsError::Unsorted { what });
        }
    }
    while let Some(first) = lists.iter().filter_map(|list| list.first()).min().copied().map(first_16) {
        if let Some(digest) = take_beginning(first, &mut lists) {
            rows.push((NameCell::Beginning { first }.key(), cell_digest(digest)));
        }
    }
    if let Some(digest) = lang_digest(items).map_err(CellsError::Items)? {
        rows.push((NameCell::Lang { krate }.key(), cell_digest(digest)));
    }
    if let Some(digest) = incoherent_digest(items) {
        rows.push((NameCell::Incoherent { krate }.key(), cell_digest(digest)));
    }
    if let Some(digest) = internal_symbols_digest(items, read).map_err(CellsError::Items)? {
        rows.push((NameCell::InternalSymbols { krate }.key(), cell_digest(digest)));
    }
    if let Some(digest) = impl_rows_digest(items).map_err(CellsError::Items)? {
        rows.push((NameCell::ImplRows { krate }.key(), cell_digest(digest)));
    }
    if let Some(digest) = files_digest(items).map_err(CellsError::Items)? {
        rows.push((NameCell::Files { krate }.key(), cell_digest(digest)));
    }
    if let Some(digest) = extensions_digest(items, read).map_err(CellsError::Items)? {
        rows.push((NameCell::Extensions { krate }.key(), cell_digest(digest)));
    }
    if let Some(digest) = cfg_atoms_digest(items).map_err(CellsError::Items)? {
        rows.push((NameCell::CfgAtoms { krate }.key(), cell_digest(digest)));
    }
    if let Some(digest) = exports_digest(items, read).map_err(CellsError::Items)? {
        rows.push((NameCell::Exports { krate }.key(), cell_digest(digest)));
    }
    Ok(())
}

fn delta(rows: &mut GuardedVec<'_, CellDelta>, key: [u8; 16], before: Option<[u8; 16]>, after: Option<[u8; 16]>) {
    if before != after {
        rows.push(CellDelta { key, op: after.map_or(CellOp::Remove, CellOp::Set) });
    }
}

type ModuleCells<'m> = (bool, Option<Ancestry>, Option<ScopeView<'m>>);

fn module_cells<'m, 'b>(record: &NamesRecord<'m>, alloc: Alloc<'b>) -> Result<GuardedVec<'b, (ItemKey, ModuleCells<'m>)>, CellsError> {
    let mut rows = GuardedVec::with_capacity_in(record.modules().len(), alloc);
    each_ancestry(record, alloc, |module, anonymous, chain, scope| {
        rows.push((module, (anonymous, chain, scope)));
    }).map_err(CellsError::Names)?;
    Ok(rows)
}

fn diff_names(old: &NamesRecord<'_>, new: &NamesRecord<'_>, out: &mut GuardedVec<'_, CellDelta>, alloc: Alloc<'_>) -> Result<(), CellsError> {
    let left = module_cells(old, alloc)?;
    let right = module_cells(new, alloc)?;
    merge_rows(left.iter().copied(), right.iter().copied(), |module, before, after| {
        let structural = |(anonymous, chain, scope)| module_digest(chain, anonymous, scope).map(cell_digest);
        delta(out, NameCell::Module { module }.key(), before.and_then(structural), after.and_then(structural));
        let a = before.and_then(|row| row.2);
        let b = after.and_then(|row| row.2);
        let textual = |view| cell_digest(textual_cell_digest(view));
        delta(out, NameCell::Textual { module }.key(), a.map(textual), b.map(textual));
        merge_rows(
            a.iter().flat_map(|scope| bindings(scope, None)),
            b.iter().flat_map(|scope| bindings(scope, None)),
            |(ns, name), prior, next| {
                if prior != next {
                    let key = NameCell::Binding { module, name: cell_key(ns, name) }.key();
                    let digest = |binding| cell_digest(binding_digest(binding));
                    delta(out, key, prior.map(digest), next.map(digest));
                }
            },
        );
    });
    merge_rows(old.enums().map(|key| (key, ())), new.enums().map(|key| (key, ())), |owner, a, b| {
        delta(out, NameCell::Variants { owner }.key(),
            a.and_then(|()| variants_digest(old, owner)).map(cell_digest),
            b.and_then(|()| variants_digest(new, owner)).map(cell_digest));
    });
    Ok(())
}

// The item reader joins several differently ordered streams. Match their emitted
// cells by key, retaining stream order for both updates and tombstones.
fn diff_rows(old: &[CellRow], new: &[CellRow], out: &mut GuardedVec<'_, CellDelta>, alloc: Alloc<'_>) -> Result<(), CellsError> {
    if old == new {
        return Ok(());
    }
    let mut index = with alloc = alloc { guard(Map::<[u8; 16], Option<[u8; 16]>>::with_capacity(old.len()), alloc) };
    for &(key, digest) in old {
        let prior = with alloc = alloc { index.0.insert(key, Some(digest)) };
        if prior.is_some() {
            return Err(CellsError::TwoUnderOneKey { key });
        }
    }
    for &(key, digest) in new {
        let prior = with alloc = alloc { index.0.insert(key, None) };
        if prior == Some(None) {
            return Err(CellsError::TwoUnderOneKey { key });
        }
        delta(out, key, prior.flatten(), Some(digest));
    }
    for &(key, _) in old {
        if let Some(Some(_)) = index.0.get(&key) {
            out.push(CellDelta { key, op: CellOp::Remove });
        }
    }
    Ok(())
}

/// Only records opened with their own proofs can skip a semantic walk.
#[derive(Clone, Copy)]
pub struct DirtySnapshot<'r, 'm, 'i> {
    records: TableRecords<'r, 'm, 'i>,
    texts_digest: Option<ContentId>,
    snapshot_fingerprint: ContentId,
}

// Span reads use the record's cached file snapshots and checked expansions.
// Only the root file is also queried directly for crate-level attributes.
#[derive(Clone, Copy)]
enum TableText<'r, 'i> {
    Raw(ReadText<'r, 'i>),
    Bound { root: Option<&'i str> },
}

impl<'r, 'i> TableText<'r, 'i> {
    fn get(self, of: TextOf<'_>) -> Option<&'i str> {
        match self {
            Self::Raw(read) => read(of),
            Self::Bound { root } => match of {
                TextOf::File { index, .. } => root.filter(|_| index == 0),
                TextOf::Expansion { .. } => None,
            },
        }
    }

    fn bind(items: &ItemsRecord<'i>, read: ReadText<'r, 'i>) -> Result<(Self, ContentId), CellsError> {
        static TEXTS: Domain = Domain::new("blaze v2 names dirty texts 1");
        let mut h = Hasher::of(&TEXTS);
        let mut root = None;
        let add_text = |h: &mut Hasher, text: Option<&str>| {
            h.update(&[u8::from(text.is_some())]);
            if let Some(text) = text {
                h.part(text.as_bytes());
            }
        };
        for i in 0..items.files() {
            let index = pool_index(i)?;
            let file = items.file(index).map_err(CellsError::Items)?
                .ok_or(CellsError::Items(ItemsRecordError::Short { what: "a file row", at: i }))?;
            let text = read(TextOf::File { index, path: file.path });
            if index == 0 {
                root = text;
            }
            h.update(&[0]).update(&index.to_le_bytes()).part(file.path.as_str().as_bytes()).id(&file.id);
            add_text(&mut h, text);
        }
        for i in 0..items.expansions() {
            let row = items.expansion_at(i)
                .ok_or(CellsError::Items(ItemsRecordError::Short { what: "an expansion row", at: i }))?;
            let text = read(TextOf::Expansion { call: row.call });
            // A previous bind may have pinned this expansion without consulting this reader.
            let pinned = items.whole(crate::resolve::At::Expansion(row.call), &|_| text)
                .map_err(CellsError::Items)?;
            if text != Some(pinned) {
                return Err(CellsError::SnapshotMismatch);
            }
            h.update(&[1]).id(&row.call.0);
            add_text(&mut h, Some(pinned));
        }
        Ok((Self::Bound { root }, h.finish()))
    }
}

#[derive(Clone, Copy)]
struct TableRecords<'r, 'm, 'i> {
    record: &'r NamesRecord<'m>,
    items: Option<(&'r ItemsRecord<'i>, TableText<'r, 'i>)>,
    hashes: SectionHashes<'r>,
}

impl<'r, 'm, 'i> DirtySnapshot<'r, 'm, 'i> {
    pub fn fingerprint(&self) -> ContentId {
        self.snapshot_fingerprint
    }

    pub fn verified(
        names: &'r VerifiedNames<'m>,
        items: Option<(&'r VerifiedItems<'i>, ReadText<'r, 'i>)>,
        expansions: Option<&VerifiedExpansions<'r>>,
    ) -> Result<Self, CellsError> {
        static SNAPSHOTS: Domain = Domain::new("blaze v2 names dirty snapshot 2");
        let hashes = SectionHashes {
            names: Some(names.whole),
            items: items.map(|(proof, _)| proof.whole),
            expansions: expansions.copied(),
        };
        let mut fingerprint = Hasher::of(&SNAPSHOTS);
        fingerprint.id(&names.whole.digest());
        for optional in [hashes.items, hashes.expansion_whole()] {
            match optional {
                Some(whole) => {
                    fingerprint.update(&[1]).id(&whole.digest());
                }
                None => {
                    fingerprint.update(&[0]);
                }
            }
        }
        let (items, texts_digest) = match items {
            Some((proof, read)) => {
                let (bound, digest) = TableText::bind(proof.record(), read)?;
                fingerprint.id(&digest);
                (Some((proof.record(), bound)), Some(digest))
            }
            None => (None, None),
        };
        Ok(Self {
            records: TableRecords { record: names.record(), items, hashes },
            texts_digest,
            snapshot_fingerprint: fingerprint.finish(),
        })
    }
}

impl TableRecords<'_, '_, '_> {
    fn changed_rows(
        &self,
        changes: &SectionChanges,
        rows: &mut GuardedVec<'_, CellRow>,
        alloc: Alloc<'_>,
    ) -> Result<(), CellsError> {
        let krate = self.record.key().prefix();
        self.hashes.rows(krate, rows);
        if changes.names {
            rows.push((NameCell::Root { krate }.key(), cell_digest(root_digest(self.record))));
        }
        if let Some((items, read)) = self.items {
            if changes.items {
                item_rows(krate, items, &|of| read.get(of), rows, alloc)?;
            }
            if changes.items || changes.expansions {
                expansion_rows(items, &self.hashes, rows)?;
            }
            if changes.items || changes.names {
                rows.push((NameCell::Links { krate }.key(), cell_digest(links_digest(self.record, items)?)));
            }
        }
        Ok(())
    }
}

struct SectionChanges {
    names: bool,
    items: bool,
    expansions: bool,
}

/// Compare generations even when their records live in different arenas.
pub fn diff_dirty_cells<'b>(
    prev: DirtySnapshot<'_, '_, '_>,
    next: DirtySnapshot<'_, '_, '_>,
    alloc: Alloc<'b>,
) -> Result<GuardedVec<'b, CellDelta>, CellsError> {
    let texts_changed = prev.texts_digest != next.texts_digest;
    let (prev, next) = (prev.records, next.records);
    let different_crate = prev.record.key() != next.record.key();
    // Comparing VerifiedWhole directly would walk the section bytes on a digest hit.
    let changes = SectionChanges {
        names: different_crate || prev.hashes.names.map(VerifiedWhole::digest) != next.hashes.names.map(VerifiedWhole::digest),
        items: different_crate || texts_changed
            || prev.hashes.items.map(VerifiedWhole::digest) != next.hashes.items.map(VerifiedWhole::digest),
        expansions: prev.hashes.expansion_whole().map(VerifiedWhole::digest) != next.hashes.expansion_whole().map(VerifiedWhole::digest),
    };
    let mut out = GuardedVec::new_in(alloc);
    if !changes.names && !changes.items && !changes.expansions {
        return Ok(out);
    }
    if changes.names {
        diff_names(prev.record, next.record, &mut out, alloc)?;
    }
    let mut before = GuardedVec::new_in(alloc);
    let mut after = GuardedVec::new_in(alloc);
    prev.changed_rows(&changes, &mut before, alloc)?;
    next.changed_rows(&changes, &mut after, alloc)?;
    diff_rows(&before, &after, &mut out, alloc)?;
    Ok(out)
}

impl CellDirectory<'_> {
    /// Branch from a verified generation without moving the current root.
    pub fn publish_dirty_records_from(
        &mut self,
        base: DirectoryRoot,
        prev: &DirtySnapshot<'_, '_, '_>,
        next: &DirtySnapshot<'_, '_, '_>,
    ) -> Result<(DirectoryRoot, PublishStats), CellsError> {
        self.check_root(base)?;
        if base.snapshot_fingerprint != Some(prev.fingerprint()) {
            return Err(CellsError::SnapshotMismatch);
        }
        let mut deltas = diff_dirty_cells(*prev, *next, self.nodes.allocator())?;
        let (mut root, stats) = self.publish_batch(base, deltas.as_mut_slice())?;
        root.snapshot_fingerprint = Some(next.fingerprint());
        Ok((root, stats))
    }

    pub fn publish_dirty_records(
        &mut self,
        prev: &DirtySnapshot<'_, '_, '_>,
        next: &DirtySnapshot<'_, '_, '_>,
    ) -> Result<PublishStats, CellsError> {
        let (root, stats) = self.publish_dirty_records_from(self.current_root, prev, next)?;
        self.current_root = root;
        Ok(stats)
    }
}

/// Check all rows before binary search can establish absence.
pub fn verify_flat_table(table: &[u8]) -> Result<usize, CellsError> {
    if table.len() % TABLE_ROW != 0 {
        return Err(CellsError::NotATable { at: table.len() });
    }
    let rows = table.len() / TABLE_ROW;
    if rows > MAX_ROWS {
        return Err(CellsError::TooManyRows { rows });
    }
    let mut previous = None;
    for (index, row) in table.chunks_exact(TABLE_ROW).enumerate() {
        let (key, _) = row.split_at(16);
        if previous.is_some_and(|prev| prev >= key) {
            return Err(CellsError::NotATable { at: index * TABLE_ROW });
        }
        previous = Some(key);
    }
    Ok(rows)
}

/// Complete, bounded rows with strictly increasing keys.
#[derive(Clone, Copy, Debug)]
pub struct VerifiedFlatTable<'a>(&'a [u8], usize);

impl<'a> VerifiedFlatTable<'a> {
    pub fn check(table: &'a [u8]) -> Result<Self, CellsError> {
        Ok(Self(table, verify_flat_table(table)?))
    }

    pub fn rows(self) -> usize {
        self.1
    }

    pub fn bytes(self) -> &'a [u8] {
        self.0
    }

    /// One binary search, without rechecking sibling rows.
    pub fn seen(self, key: [u8; 16]) -> Result<Option<ContentId>, CellsError> {
        let (mut lo, mut hi) = (0usize, self.rows());
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let at = mid * TABLE_ROW;
            let row = self.bytes().get(at..at + TABLE_ROW).ok_or(CellsError::NotATable { at })?;
            let (candidate, bytes) = row.split_at(16);
            match candidate.cmp(&key) {
                core::cmp::Ordering::Less => lo = mid + 1,
                core::cmp::Ordering::Greater => hi = mid,
                core::cmp::Ordering::Equal => {
                    let digest = bytes.try_into().map_err(|_| CellsError::NotATable { at })?;
                    return Ok(Some(expand_digest(digest)));
                }
            }
        }
        Ok(None)
    }
}

/// For repeated queries retain the proof returned by [`VerifiedFlatTable::check`].
pub fn seen_in(table: &[u8], key: [u8; 16]) -> Result<Option<ContentId>, CellsError> {
    VerifiedFlatTable::check(table)?.seen(key)
}

/// Where a walk through [`Logged`] puts each cell it consults: the names half of a task's
/// recorder (end-state.md D157: one per-task recorder of every read, names, heads and impls, over
/// read-only tables). [`Log`] is the plain one. A recorder over shared tables is per task and
/// the tables hold no per-task cache, so what it is handed is a function of the task's questions
/// alone, never of which task asked first (reads.rs's "what is not listed").
pub trait CellSink {
    fn put(&self, cell: NameCell);

    /// The read of `module`'s own binding of `(ns, name)`, a hit or a miss (a miss is a read
    /// too: the name added later moves it): what [`LoggedScope::get`] logs, as the module, the
    /// namespace and the name, so a lookup derives no key itself. The cell is
    /// `NameCell::Binding { module, name: cell_key(ns, name) }`, byte-equal however it is
    /// derived (rule 21). This default derives the key now, per read; a sink that keeps each
    /// read once overrides it to derive the key once per DISTINCT read ([`BindingKeys`], as
    /// [`Log`] does).
    fn put_binding(&self, module: ItemKey, ns: Namespace, name: &str) {
        self.put(NameCell::Binding { module, name: cell_key(ns, name) });
    }
}

impl CellSink for Log<'_> {
    fn put(&self, cell: NameCell) {
        Log::put(self, cell)
    }

    fn put_binding(&self, module: ItemKey, ns: Namespace, name: &str) {
        let BindingKey { key, fresh } = self.keys.borrow_mut().key(module, ns, name);
        if fresh {
            Log::put(self, NameCell::Binding { module, name: key });
        }
    }
}

/// The cells a walk consulted, each once, with the cell it is; keyed ([`NameCell::key`]) once
/// per distinct cell, when they are listed ([`Log::cells`]), never per read.
pub struct Log<'a> {
    cells: RefCell<Set<NameCell, FixedState, Alloc<'a>>>,
    /// The binding reads' cell keys, each derived once ([`CellSink::put_binding`]).
    keys: RefCell<BindingKeys<'a>>,
}

impl<'a> Log<'a> {
    pub fn new(alloc: Alloc<'a>) -> Log<'a> {
        Log {
            cells: RefCell::new(Set::new(SetOpts { hasher: FixedState, alloc: alloc, capacity: None })),
            keys: RefCell::new(BindingKeys::new_in(alloc)),
        }
    }

    /// Logs `cell`: what a reader outside the walk (an items record question) consulted.
    pub fn put(&self, cell: NameCell) {
        self.cells.borrow_mut().insert(cell);
    }

    /// Every cell logged so far, by key order, into `alloc`: each distinct cell's key derived
    /// here, once.
    pub fn cells<'b>(&self, alloc: Alloc<'b>) -> GuardedVec<'b, ([u8; 16], NameCell)> {
        let mut all = GuardedVec::with_capacity_in(self.len(), alloc);
        for cell in self.cells.borrow().iter() {
            all.push((cell.key(), *cell));
        }
        all.sort_unstable();
        all
    }

    /// How many binding cell keys ([`cell_key`]) this log derived: one per distinct binding
    /// read, whatever the number of lookups (the floor's counter).
    pub fn binding_keys_derived(&self) -> u64 {
        self.keys.borrow().derived()
    }

    /// How many binding reads were logged, repeats too.
    pub fn binding_reads(&self) -> u64 {
        self.keys.borrow().asked()
    }

    pub fn len(&self) -> usize {
        self.cells.borrow().len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

/// A walk's world whose every read is put in `log`: the seam a reader by cell walks through.
pub struct Logged<'l, W> {
    pub world: &'l W,
    pub log: &'l dyn CellSink,
}

/// A module's scope as [`Logged`] hands it out: each `get` logs only its per-symbol `Binding`
/// cell, each `textual` and `marked` logs `Textual`, and `globs`, `refused`, and `each_trait`
/// log `Module` lazily (so an explicit path hit in a dependency module never records a coarse
/// module-wide read or poisons a `ModBloom` filter to `ALL`).
#[derive(Clone, Copy)]
pub struct LoggedScope<'w, S> {
    scope: S,
    module: ItemKey,
    log: &'w dyn CellSink,
}

impl<'w, N: Name, S: ScopeRead<'w, N>> ScopeRead<'w, N> for LoggedScope<'w, S> {
    fn get(self, ns: Namespace, name: N) -> Result<Option<Binding>, crate::names::Why> {
        // Logged as the read itself: no key is derived per lookup ([`CellSink::put_binding`]).
        self.log.put_binding(self.module, ns, name.as_ref());
        self.scope.get(ns, name)
    }

    fn globs(self) -> Globs<'w> {
        self.log.put(NameCell::Module { module: self.module });
        self.scope.globs()
    }

    fn refused(self) -> Option<(ItemKey, RefusedWhy)> {
        self.log.put(NameCell::Module { module: self.module });
        self.scope.refused()
    }

    fn textual(self, child: Option<ItemKey>, name: N) -> Option<(ItemKey, MacroShapes)> {
        self.log.put(NameCell::Textual { module: self.module });
        self.scope.textual(child, name)
    }

    fn textual_prefix(self, len: u32, name: N) -> Option<Option<(ItemKey, MacroShapes)>> {
        self.log.put(NameCell::Textual { module: self.module });
        self.scope.textual_prefix(len, name)
    }

    /// The marks are the scope's `Textual` cell's ([`textual_cell_digest`]).
    fn marked(self, child: ItemKey) -> bool {
        self.log.put(NameCell::Textual { module: self.module });
        self.scope.marked(child)
    }

    fn each_trait(self, each: &mut dyn FnMut(TraitEntry<'w>)) {
        self.log.put(NameCell::Module { module: self.module });
        self.scope.each_trait(each)
    }
}

/// A crate root as [`Logged`] hands it out: its `Root` cell was logged when it was, and its
/// head is [`walked_head`].
#[derive(Clone, Copy)]
pub struct LoggedRoot<R>(R);

impl<N, R: RootRead<N>> RootRead<N> for LoggedRoot<R> {
    fn head(self) -> CrateRootHead {
        walked_head(self.0.head())
    }

    fn extern_crate(self, name: N) -> Option<ItemKey> {
        self.0.extern_crate(name)
    }

    fn macro_use_len(self) -> usize {
        self.0.macro_use_len()
    }

    fn macro_use(self, i: usize, name: N) -> Option<(ItemKey, bool)> {
        self.0.macro_use(i, name)
    }

    fn macro_export(self, name: N) -> Option<(ItemKey, MacroShapes)> {
        self.0.macro_export(name)
    }
}

impl<'l, N: Name, W: World<N>> World<N> for Logged<'l, W> {
    type Scope<'w>
        = LoggedScope<'w, W::Scope<'w>>
    where
        Self: 'w;
    type Root<'w>
        = LoggedRoot<W::Root<'w>>
    where
        Self: 'w;

    fn scope(&self, module: ItemKey) -> Option<Self::Scope<'_>> {
        match self.world.scope(module) {
            Some(scope) => Some(LoggedScope { scope, module, log: self.log }),
            None => {
                // Absence of a module scope must still wake the reader if the module is later created.
                self.log.put(NameCell::Module { module });
                None
            }
        }
    }

    fn chain(&self, module: ItemKey) -> Option<&[ItemKey]> {
        self.log.put(NameCell::Module { module });
        self.world.chain(module)
    }

    fn root_of(&self, key: ItemKey) -> Option<Self::Root<'_>> {
        self.log.put(NameCell::Root { krate: key.crate_prefix() });
        self.world.root_of(key).map(LoggedRoot)
    }

    fn root(&self, krate: CrateItemKey) -> Option<Self::Root<'_>> {
        self.log.put(NameCell::Root { krate: krate.prefix() });
        self.world.root(krate).map(LoggedRoot)
    }

    fn variant(&self, owner: ItemKey, name: N) -> Option<Option<VariantHit>> {
        self.log.put(NameCell::Variants { owner });
        self.world.variant(owner, name)
    }

    fn no_implicit_prelude(&self, module: ItemKey) -> bool {
        self.log.put(NameCell::Module { module });
        self.world.no_implicit_prelude(module)
    }

    fn anonymous(&self, module: ItemKey) -> bool {
        self.log.put(NameCell::Module { module });
        self.world.anonymous(module)
    }

    fn body_cut(&self, child: ItemKey) -> Option<u32> {
        self.world.body_cut(child)
    }
}

/// The digest `key` holds in a crate's names, read from the record itself rather than its
/// table: the second home a test holds the table to ([`table`] over the same record).
pub fn seen_by_record<'a>(record: &NamesRecord<'_>, items: Option<(&ItemsRecord<'a>, ReadText<'_, 'a>)>, wholes: &[(Section, &[u8])], cell: NameCell) -> Result<Option<ContentId>, CellsError> {
    let items_of = || items.map(|(items, _)| items).ok_or(CellsError::NoItemsRecord);
    let read_of = || items.map(|(_, read)| read).ok_or(CellsError::NoItemsRecord);
    let out = match cell {
        NameCell::Binding { module, name } => {
            let Some(view) = record.try_scope(module).map_err(CellsError::Names)? else { return Ok(None) };
            view.bindings().find(|entry| cell_key(entry.ns, entry.name) == name).map(|entry| binding_digest(entry.binding))
        }
        NameCell::Module { module } => module_digest(Ancestry::read(record, module), record.anonymous(module), record.try_scope(module).map_err(CellsError::Names)?),
        NameCell::Textual { module } => record.try_scope(module).map_err(CellsError::Names)?.map(textual_cell_digest),
        NameCell::Root { krate } => (krate == record.key().prefix()).then(|| root_digest(record)),
        NameCell::Variants { owner } => variants_digest(record, owner),
        NameCell::Item { key } => item_digest(items_of()?, key, read_of()?).map_err(CellsError::Items)?,
        NameCell::Members { owner } => {
            let items = items_of()?;
            let read = read_of()?;
            match items.members(owner).map_err(CellsError::Items)? {
                Some(members) => Some(members_digest(items, members, read).map_err(CellsError::Items)?),
                None => None,
            }
        }
        NameCell::Expansion { call } => expansion_digest(items_of()?.expansion(call), directory_of(wholes)?.as_ref())?,
        NameCell::Whole { section, .. } => wholes.iter().find(|(s, _)| *s == section).map(|(s, bytes)| whole_digest(*s, bytes)),
        NameCell::MemberOf { member } => items_of()?.member_owner(member).map_err(CellsError::Items)?.map(member_of_digest),
        NameCell::VariantOf { variant } => {
            let items = items_of()?;
            let (run, n) = variant_rows_of(items, variant).map_err(CellsError::Items)?;
            // One row: the record's own search answers it (the second home of the cell).
            if n == 1 {
                let home = items.variant_home(variant).map_err(CellsError::Items)?;
                variant_of_digest(home.as_slice())
            } else {
                variant_of_digest(&run[..n])
            }
        }
        NameCell::Beginning { first } => beginning_by_record(items_of()?, first)?,
        NameCell::Lang { krate } if krate == record.key().prefix() => lang_digest(items_of()?).map_err(CellsError::Items)?,
        NameCell::Lang { .. } => None,
        NameCell::Incoherent { krate } if krate == record.key().prefix() => incoherent_digest(items_of()?),
        NameCell::Incoherent { .. } => None,
        NameCell::InternalSymbols { krate } if krate == record.key().prefix() => internal_symbols_digest(items_of()?, read_of()?).map_err(CellsError::Items)?,
        NameCell::InternalSymbols { .. } => None,
        NameCell::Links { krate } if krate == record.key().prefix() => Some(links_digest(record, items_of()?)?),
        NameCell::Links { .. } => None,
        NameCell::ImplRows { krate } if krate == record.key().prefix() => impl_rows_digest(items_of()?).map_err(CellsError::Items)?,
        NameCell::ImplRows { .. } => None,
        NameCell::Files { krate } if krate == record.key().prefix() => files_digest(items_of()?).map_err(CellsError::Items)?,
        NameCell::Files { .. } => None,
        NameCell::Extensions { krate } if krate == record.key().prefix() => extensions_digest(items_of()?, read_of()?).map_err(CellsError::Items)?,
        NameCell::Extensions { .. } => None,
        NameCell::CfgAtoms { krate } if krate == record.key().prefix() => cfg_atoms_digest(items_of()?).map_err(CellsError::Items)?,
        NameCell::CfgAtoms { .. } => None,
        NameCell::Exports { krate } if krate == record.key().prefix() => exports_digest(items_of()?, read_of()?).map_err(CellsError::Items)?,
        NameCell::Exports { .. } => None,
    };
    Ok(out.map(norm_digest))
}

/// `Beginning(first)` read from the record by three binary searches, nothing allocated: the
/// second home of [`beginning_digest`] (equal by construction of the same runs).
fn beginning_by_record(items: &ItemsRecord<'_>, first: [u8; 16]) -> Result<Option<ContentId>, CellsError> {
    let item = |i: usize| -> Result<ItemKey, CellsError> { items.item_at(i).map_err(CellsError::Items)?.map(|row| row.key).ok_or(CellsError::Items(ItemsRecordError::Short { what: "the item rows", at: i })) };
    let module = |i: usize| -> Result<ItemKey, CellsError> { items.module_at(i).map_err(CellsError::Items)?.map(|row| row.key).ok_or(CellsError::Items(ItemsRecordError::Short { what: "the module rows", at: i })) };
    let variant = |i: usize| -> Result<ItemKey, CellsError> { items.variant_at(i).map_err(CellsError::Items)?.map(|row| row.0).ok_or(CellsError::Items(ItemsRecordError::Short { what: "the variant rows", at: i })) };
    let lists: [(usize, &dyn Fn(usize) -> Result<ItemKey, CellsError>); 3] = [(items.items(), &item), (items.modules(), &module), (items.variant_rows(), &variant)];
    let mut h = Hasher::of(&DIGESTS);
    h.update(&[11]);
    let mut any = false;
    for (count, key_at) in lists {
        let (mut lo, mut hi) = (0usize, count);
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            if first_16(key_at(mid)?) < first {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        let mut end = lo;
        while end < count && first_16(key_at(end)?) == first {
            end += 1;
        }
        any |= end > lo;
        h.update(&(end - lo).widen_to::<u64>().to_le_bytes());
        for i in lo..end {
            h.id(&key_at(i)?.0);
        }
    }
    Ok(any.then(|| h.finish()))
}

// ---------------------------------------------------------------------------------------------
// Pillar #4: interface-grain cell primitives (`ModNames`, `ModExports`, `CrateMeta`) and
// 128-bit Bloom-mask module binding diffing.

pub use crate::scope_record::{BLOOM_DOMAIN, bloom_may_contain, mod_export_bloom, name_bloom_bits};
use crate::scope_record::{is_exported_vis, ns_bloom_tag};
/// Interface-grain cell kinds (Pillar #4): module-level name/export/impl-row digests and
/// crate-level metadata digest. Kept alongside [`NameCell`] with disjoint key tags (`22..=25`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum InterfaceCell {
    /// Full resolved scope of `module` (chain, flags, globs, traits, refused call, textual macros
    /// and marks, and every binding) as a single module-grain cell.
    ModNames { module: ItemKey },
    /// Public / exported surface of `module` (chain, refused call, exported globs, exported
    /// bindings, exported anonymous traits, and `#[macro_export]` defs) as a single module-grain cell.
    ModExports { module: ItemKey },
    /// Crate-level metadata (`Root`, and when `ItemsRecord` is provided: `Lang`, `Incoherent`,
    /// `InternalSymbols`, `Links`, `Files`, `Extensions`, `CfgAtoms`, `Exports`) as one
    /// crate-grain cell.
    CrateMeta { krate: [u8; 8] },
    /// All impl rows declared in `module` (tag `25`): enables per-module change detection for
    /// O(delta) `ImplBucket` rebuilds.
    ModImplRows { module: ItemKey },
}

impl InterfaceCell {
    /// The cell's 16-byte key in [`KEY_DOMAIN`], using tags `22..=25` (disjoint from [`NameCell`]).
    pub fn key(self) -> [u8; 16] {
        let digest = match self {
            InterfaceCell::ModNames { module } => tagged_digest(&KEYS, 22, &[], &module.0.0),
            InterfaceCell::ModExports { module } => tagged_digest(&KEYS, 23, &[], &module.0.0),
            InterfaceCell::CrateMeta { krate } => tagged_digest(&KEYS, 24, &[], &krate),
            InterfaceCell::ModImplRows { module } => tagged_digest(&KEYS, 25, &[], &module.0.0),
        };
        let mut key = [0u8; 16];
        key.copy_from_slice(&digest.0[..16]);
        key
    }

    /// The first 8 bytes of every key of the crate this cell belongs to.
    pub fn crate_prefix(self) -> [u8; 8] {
        match self {
            InterfaceCell::ModNames { module }
            | InterfaceCell::ModExports { module }
            | InterfaceCell::ModImplRows { module } => module.crate_prefix(),
            InterfaceCell::CrateMeta { krate } => krate,
        }
    }
}

/// Like [`try_mod_names_digest`], treating scope errors as cache misses.
pub fn mod_names_digest(record: &NamesRecord<'_>, module: ItemKey) -> Option<ContentId> {
    match try_mod_names_digest(record, module) {
        Ok(digest) => digest,
        Err(_) => None,
    }
}

/// Digest of [`InterfaceCell::ModNames`] for `module`, or `Ok(None)` when `record` holds neither a
/// chain nor a scope for `module`.
pub fn try_mod_names_digest(record: &NamesRecord<'_>, module: ItemKey) -> Result<Option<ContentId>, NamesRecordError> {
    let scope = record.try_scope(module)?;
    Ok(interface_digests(module, record.anonymous(module), Ancestry::read(record, module), scope, InterfacePart::Names).0)
}

/// Like [`try_mod_exports_digest`], treating scope errors as cache misses.
pub fn mod_exports_digest(record: &NamesRecord<'_>, module: ItemKey) -> Option<ContentId> {
    match try_mod_exports_digest(record, module) {
        Ok(digest) => digest,
        Err(_) => None,
    }
}

/// Digest of [`InterfaceCell::ModExports`] for `module`: covers `record.chain(module)`,
/// `ScopeView::refused(&view)`, exported globs, anonymous traits, bindings and possible glob shadows,
/// and `view.macro_exports()`. Returns `Ok(None)` when `record` holds neither a chain nor a scope for
/// `module`.
pub fn try_mod_exports_digest(record: &NamesRecord<'_>, module: ItemKey) -> Result<Option<ContentId>, NamesRecordError> {
    let scope = record.try_scope(module)?;
    Ok(interface_digests(module, record.anonymous(module), Ancestry::read(record, module), scope, InterfacePart::Exports).1)
}

enum InterfacePart {
    Names,
    Exports,
    Both,
}

fn exported_globs<'a>(view: &ScopeView<'a>, module: ItemKey) -> impl Iterator<Item = blaze_surface::GlobEdge> + 'a {
    ScopeView::globs(view).filter(move |edge| is_exported_vis(module, edge.vis))
}

// A local binding takes precedence over a glob even when it is inaccessible to
// the importer. The names record need not hold the glob's source, so track all
// potential blockers by name. The Bloom mask still limits wakes to readers.
fn binding_filter(view: &ScopeView<'_>, module: ItemKey) -> Option<ItemKey> {
    exported_globs(view, module).next().is_none().then_some(module)
}

fn included_binding(filter: Option<ItemKey>, binding: Binding) -> bool {
    filter.map_or(true, |module| is_exported_vis(module, binding.vis))
}

// The local use ordinal is not observable by importers.
fn exported_traits<'a>(view: &ScopeView<'a>, module: ItemKey) -> impl Iterator<Item = (blaze_surface::Def, blaze_surface::Visibility)> + 'a {
    view.traits().filter(move |anon| is_exported_vis(module, anon.vis)).map(|anon| (anon.def, anon.vis))
}

fn feed_binding(h: &mut Hasher, entry: blaze_surface::ScopeEntry<&str>) {
    h.update(&[ns_bloom_tag(entry.ns)]).part(entry.name.as_bytes()).std(&entry.binding);
}

// The table needs both cells. Decode each binding once for their shared name stream.
fn interface_digests(
    module: ItemKey,
    anonymous: bool,
    chain: Option<Ancestry>,
    scope: Option<ScopeView<'_>>,
    part: InterfacePart,
) -> (Option<ContentId>, Option<ContentId>) {
    if chain.is_none() && scope.is_none() {
        return (None, None);
    }
    let mut names = if matches!(part, InterfacePart::Exports) {
        None
    } else {
        module_digest(chain, anonymous, scope).map(|mod_part| {
            let mut h = Hasher::of(&DIGESTS);
            h.update(&[22]).id(&mod_part);
            match scope.map(textual_cell_digest) {
                Some(t) => h.update(&[1]).id(&t),
                None => h.update(&[0]),
            };
            h.update(&[u8::from(scope.is_some())]);
            h
        })
    };
    let mut exports = if matches!(part, InterfacePart::Names) {
        None
    } else {
        // Version this cell independently. An older digest omitted anonymous
        // traits and shadows and could otherwise match after their removal.
        static MOD_EXPORTS: Domain = Domain::new("blaze v2 module exports digest 3");
        let mut h = Hasher::of(&MOD_EXPORTS);
        if let Some(chain) = chain {
            h.update(&[1]).id(&chain.digest);
        } else {
            h.update(&[0]);
        }
        h.update(&[u8::from(scope.is_some())]);
        if let Some(view) = scope {
            h.std(&ScopeView::refused(&view));
            for edge in exported_globs(&view, module) {
                h.update(&[0xfb]).std(&edge);
            }
            for anon in exported_traits(&view, module) {
                h.update(&[0xfc]).std(&anon);
            }
            h.update(&[0xfe]);
        }
        Some(h)
    };
    if let Some(view) = scope {
        let filter = exports.as_ref().and_then(|_| binding_filter(&view, module));
        for entry in view.bindings() {
            if let Some(h) = &mut names {
                feed_binding(h, entry);
            }
            if let Some(h) = &mut exports {
                if included_binding(filter, entry.binding) {
                    feed_binding(h, entry);
                }
            }
        }
        if let Some(h) = &mut exports {
            h.update(&[0xfd]);
            for def in view.macro_exports() {
                h.std(&def);
            }
        }
    }
    (names.map(|h| norm_digest(h.finish())), exports.map(|h| norm_digest(h.finish())))
}

/// Computes per-module impl-row digests ([`InterfaceCell::ModImplRows`], tag `25`) for every
/// module that declares at least one impl in `items`, sorted by module [`ItemKey`].
pub fn mod_impl_rows_all<'b>(
    items: &ItemsRecord<'_>,
    alloc: Alloc<'b>,
) -> Result<GuardedVec<'b, (ItemKey, ContentId)>, ItemsRecordError> {
    with alloc = alloc {
        mod_impl_rows_all_in(items)
    }
}

fn mod_impl_rows_all_in<'b>(items: &ItemsRecord<'_>) -> Result<GuardedVec<'b, (ItemKey, ContentId)>, ItemsRecordError> using alloc: Alloc<'b> {
    let n = items.impls();
    if n == 0 {
        return Ok(GuardedVec::new_in(alloc));
    }
    let mut order = guard(Vec::with_capacity(n), alloc);
    for i in 0..n {
        let row = items.impl_at(i)?.ok_or(ItemsRecordError::Short { what: "the impl rows", at: i })?;
        order.0.push((row.module, i));
    }
    order.0.sort_unstable();
    let order = order.0.as_slice();
    let mut out = GuardedVec::new_in(alloc);
    let mut start = 0usize;
    while start < order.len() {
        let module = order[start].0;
        let mut end = start + 1;
        while end < order.len() && order[end].0 == module {
            end += 1;
        }
        let mut h = Hasher::of(&DIGESTS);
        h.update(&[25]).id(&module.0).update(&u64::try_from(end - start).unwrap_or(u64::MAX).to_le_bytes());
        for &(_, idx) in &order[start..end] {
            let row = items.impl_at(idx)?.ok_or(ItemsRecordError::Short { what: "the impl rows", at: idx })?;
            feed_impl_row(&mut h, &row);
        }
        out.push((module, norm_digest(h.finish())));
        start = end;
    }
    Ok(out)
}

/// Digest of [`InterfaceCell::CrateMeta`] for `record`'s crate: combines `Root` and, when `items`
/// is supplied, every crate-level metadata cell (`Lang`, `Incoherent`, `InternalSymbols`, `Links`,
/// `Files`, `Extensions`, `CfgAtoms`, `Exports`). When `read` is `None` and `cell_table` is
/// supplied, text-dependent digests (`InternalSymbols`, `Extensions`, `Exports`) are read directly
/// from `cell_table` after one validation pass without re-reading source texts.
pub fn crate_meta_digest<'a>(
    record: &NamesRecord<'_>,
    items: Option<(&ItemsRecord<'a>, ReadText<'_, 'a>)>,
) -> Result<ContentId, CellsError> {
    crate_meta_digest_inner(record, items.map(|(it, r)| (it, Some(r))), None)
}

fn crate_meta_digest_inner<'a>(
    record: &NamesRecord<'_>,
    items: Option<(&ItemsRecord<'a>, Option<ReadText<'_, 'a>>)>,
    cell_table: Option<&[u8]>,
) -> Result<ContentId, CellsError> {
    let krate = record.key().prefix();
    let mut h = Hasher::of(&DIGESTS);
    h.update(&[24]).id(&norm_digest(root_digest(record)));
    if let Some((items, read_opt)) = items {
        let cell_table = cell_table.map(VerifiedFlatTable::check).transpose()?;
        h.update(&[1]);
        let mut hash_opt = |tag: u8, opt: Option<ContentId>| match opt {
            Some(id) => {
                h.update(&[tag, 1]).id(&norm_digest(id));
            }
            None => {
                h.update(&[tag, 0]);
            }
        };
        hash_opt(12, lang_digest(items).map_err(CellsError::Items)?);
        hash_opt(13, incoherent_digest(items));
        let internal_syms = match (read_opt, cell_table) {
            (Some(read), _) => internal_symbols_digest(items, read).map_err(CellsError::Items)?,
            (None, Some(tbl)) => tbl.seen(NameCell::InternalSymbols { krate }.key())?,
            (None, None) => None,
        };
        hash_opt(15, internal_syms);
        hash_opt(16, Some(links_digest(record, items)?));
        hash_opt(18, files_digest(items).map_err(CellsError::Items)?);
        let exts = match (read_opt, cell_table) {
            (Some(read), _) => extensions_digest(items, read).map_err(CellsError::Items)?,
            (None, Some(tbl)) => tbl.seen(NameCell::Extensions { krate }.key())?,
            (None, None) => None,
        };
        hash_opt(19, exts);
        hash_opt(20, cfg_atoms_digest(items).map_err(CellsError::Items)?);
        let exps = match (read_opt, cell_table) {
            (Some(read), _) => exports_digest(items, read).map_err(CellsError::Items)?,
            (None, Some(tbl)) => tbl.seen(NameCell::Exports { krate }.key())?,
            (None, None) => None,
        };
        hash_opt(21, exps);
    } else {
        h.update(&[0]);
    }
    Ok(norm_digest(h.finish()))
}

/// Builds a sorted 32-byte-row interface-grain cell table ([`InterfaceCell::ModNames`],
/// [`InterfaceCell::ModExports`], [`InterfaceCell::CrateMeta`], and [`InterfaceCell::ModImplRows`]
/// when `items` is supplied), searchable via [`seen_in`].
pub fn interface_table<'a, 'b>(
    record: &NamesRecord<'_>,
    items: Option<(&ItemsRecord<'a>, ReadText<'_, 'a>)>,
    alloc: Alloc<'b>,
) -> Result<GuardedVec<'b, u8>, CellsError> {
    with alloc = alloc { interface_table_inner(record, items.map(|(it, r)| (it, Some(r))), None) }
}

/// Builds a sorted 32-byte-row interface-grain cell table using an opened [`ItemsRecord`] and a
/// precomputed [`NameCell`] cell table (for text-dependent crate metadata cells `InternalSymbols`,
/// `Extensions`, `Exports`), emitting complete `CrateMeta` and per-module `ModImplRows` without
/// re-reading file texts.
pub fn interface_table_with_cells<'a, 'b>(
    record: &NamesRecord<'_>,
    items: Option<&ItemsRecord<'a>>,
    cell_table: &[u8],
    alloc: Alloc<'b>,
) -> Result<GuardedVec<'b, u8>, CellsError> {
    with alloc = alloc { interface_table_inner(record, items.map(|it| (it, None)), Some(cell_table)) }
}

fn interface_table_inner<'a, 'b>(
    record: &NamesRecord<'_>,
    items: Option<(&ItemsRecord<'a>, Option<ReadText<'_, 'a>>)>,
    cell_table: Option<&[u8]>,
) -> Result<GuardedVec<'b, u8>, CellsError> using alloc: Alloc<'b> {
    let krate = record.key().prefix();
    let est = record.modules().len().saturating_mul(3).saturating_add(1).min(MAX_ROWS);
    let mut rows = GuardedVec::with_capacity_in(est, alloc);
    let meta = crate_meta_digest_inner(record, items, cell_table)?;
    rows.push((InterfaceCell::CrateMeta { krate }.key(), cell_digest(meta)));
    each_ancestry(record, alloc, |module, anonymous, chain, scope| {
        let (names, exports) = interface_digests(module, anonymous, chain, scope, InterfacePart::Both);
        if let Some(d) = names {
            rows.push((InterfaceCell::ModNames { module }.key(), cell_digest(d)));
        }
        if let Some(d) = exports {
            rows.push((InterfaceCell::ModExports { module }.key(), cell_digest(d)));
        }
    }).map_err(CellsError::Names)?;
    if let Some((items_rec, _)) = items {
        let impl_mods = mod_impl_rows_all(items_rec, alloc).map_err(CellsError::Items)?;
        for (module, d) in impl_mods.iter() {
            rows.push((InterfaceCell::ModImplRows { module: *module }.key(), cell_digest(*d)));
        }
    }
    encode_rows(&mut rows)
}

// Both the module table and each scope's bindings have unique, ordered keys.
// Merge their streams once, without a binary search per row in the opposite table.
fn merge_rows<K: Ord + Copy, V: Copy>(
    mut old: impl Iterator<Item = (K, V)>,
    mut new: impl Iterator<Item = (K, V)>,
    mut visit: impl FnMut(K, Option<V>, Option<V>),
) {
    let mut left = old.next();
    let mut right = new.next();
    while let (Some((a, x)), Some((b, y))) = (left, right) {
        let order = a.cmp(&b);
        match order {
            core::cmp::Ordering::Equal => visit(a, Some(x), Some(y)),
            core::cmp::Ordering::Less => visit(a, Some(x), None),
            core::cmp::Ordering::Greater => visit(b, None, Some(y)),
        }
        if !order.is_gt() {
            left = old.next();
        }
        if !order.is_lt() {
            right = new.next();
        }
    }
    for (key, x) in left.into_iter().chain(old) {
        visit(key, Some(x), None);
    }
    for (key, y) in right.into_iter().chain(new) {
        visit(key, None, Some(y));
    }
}

fn bindings<'a>(view: &ScopeView<'a>, exported_from: Option<ItemKey>) -> impl Iterator<Item = ((Namespace, &'a str), Binding)> + 'a {
    let filter = exported_from.and_then(|module| binding_filter(view, module));
    view.bindings()
        .filter(move |entry| included_binding(filter, entry.binding))
        .map(|entry| ((entry.ns, entry.name), entry.binding))
}

fn diff_bindings<'a>(a: &ScopeView<'a>, b: &ScopeView<'a>, exported_from: Option<ItemKey>) -> (bool, u128) {
    let mut traits = false;
    let mut bits = 0;
    let imports = match exported_from {
        Some(module) => binding_filter(a, module).is_none() || binding_filter(b, module).is_none(),
        None => !a.edges().is_empty() || !b.edges().is_empty(),
    };
    merge_rows(bindings(a, exported_from), bindings(b, exported_from), |(ns, name), old, new| {
        if old != new {
            bits |= name_bloom_bits(ns, name);
            traits |= ns == Namespace::Types && (old.map_or(false, |v| v.def.kind == DefKind::Trait)
                || new.map_or(false, |v| v.def.kind == DefKind::Trait)
                || (imports && old.is_some() != new.is_some()));
        }
    });
    (traits, bits)
}

/// Diffs one module's old and new [`ScopeView`]s into `(globs_or_traits_changed, changed_name_bits)`.
///
/// - `globs_or_traits_changed`: `true` if the module was added/removed, any glob edge changed,
///   any anonymous trait import (`use Tr as _`) changed, a glob's type blocker or trait binding changed, or the
///   module's first refused call changed.
/// - `changed_name_bits`: 128-bit Bloom mask over `(ns, ident)` for every binding added, removed,
///   or altered between `old` and `new` (zero false negatives).
pub fn diff_module_scope(old: Option<&ScopeView<'_>>, new: Option<&ScopeView<'_>>) -> (bool, u128) {
    match (old, new) {
        (None, None) => (false, 0),
        (Some(v), None) | (None, Some(v)) => {
            let mut bits = 0u128;
            for entry in v.bindings() {
                bits |= name_bloom_bits(entry.ns, entry.name);
            }
            (true, bits)
        }
        (Some(a), Some(b)) => {
            let (traits, bits) = diff_bindings(a, b, None);
            let globs_or_traits = traits
                || ScopeView::refused(a) != ScopeView::refused(b)
                || !ScopeView::globs(a).eq(ScopeView::globs(b))
                || !a.traits().eq(b.traits())
                || !ScopeView::textual(a).eq(ScopeView::textual(b))
                || !a.marks().eq(b.marks());
            (globs_or_traits, bits)
        }
    }
}

/// Diffs one module's exported surface (`chain`, `refused`, exported globs, anonymous traits, bindings,
/// and `#[macro_export]` defs) into `(structural_changed, changed_export_bits)`.
///
/// - `structural_changed`: `true` if `chain` changed, module scope was added/removed, `refused`
///   changed, any exported glob or anonymous trait changed, or any exported `Types` `DefKind::Trait` binding
///   changed.
/// - `changed_export_bits`: 128-bit Bloom mask over `(ns, ident)` for every exported binding or
///   `#[macro_export]` added, removed, or altered (zero false negatives).
pub fn diff_module_exports(
    module: ItemKey,
    old_chain: Option<&[ItemKey]>,
    new_chain: Option<&[ItemKey]>,
    old: Option<&ScopeView<'_>>,
    new: Option<&ScopeView<'_>>,
) -> (bool, u128) {
    let chain_changed = old_chain != new_chain;
    match (old, new) {
        (None, None) => (chain_changed, 0),
        (Some(v), None) | (None, Some(v)) => (true, mod_export_bloom(v, module)),
        (Some(a), Some(b)) => {
            let (traits, mut bits) = diff_bindings(a, b, Some(module));
            let structural = traits || chain_changed
                || ScopeView::refused(a) != ScopeView::refused(b)
                || !exported_globs(a, module).eq(exported_globs(b, module))
                || !exported_traits(a, module).eq(exported_traits(b, module));
            // Expansion exports follow tree order. A shifted suffix can contribute extra
            // Bloom bits, but every added, removed or changed macro is covered in one pass.
            let mut left = a.macro_exports();
            let mut right = b.macro_exports();
            loop {
                match (left.next(), right.next()) {
                    (None, None) => break,
                    (x, y) if x == y => continue,
                    (x, y) => {
                        for def in x.into_iter().chain(y) {
                            bits |= name_bloom_bits(Namespace::Macros, def.name);
                        }
                    }
                }
            }
            (structural, bits)
        }
    }
}

/// Diffs all module bindings between `old` and `new` [`NamesRecord`]s, returning a deterministic,
/// module-key-sorted list of `(module_key, globs_or_traits_changed, changed_name_bits: u128)`
/// tuples for every module whose bindings, globs, traits, chain, or flags changed. Unchanged
/// modules are omitted.
pub fn diff_module_bindings<'b>(
    old: &NamesRecord<'_>,
    new: &NamesRecord<'_>,
    alloc: Alloc<'b>,
) -> GuardedVec<'b, (ItemKey, bool, u128)> {
    diff_modules(old, new, alloc, |module| {
        let (traits, bits) = diff_module_scope(old.scope(module).as_ref(), new.scope(module).as_ref());
        let structural = traits
            || old.chain(module) != new.chain(module)
            || old.no_implicit_prelude(module) != new.no_implicit_prelude(module)
            || old.anonymous(module) != new.anonymous(module);
        (structural, bits)
    })
}

/// Diffs all module export surfaces between `old` and `new` [`NamesRecord`]s, returning a
/// deterministic, module-key-sorted list of `(module_key, structural_changed, changed_export_bits)`
/// for every module whose exported surface changed. Unchanged modules (including modules with only
/// private binding changes) are omitted.
pub fn diff_crate_exports<'b>(
    old: &NamesRecord<'_>,
    new: &NamesRecord<'_>,
    alloc: Alloc<'b>,
) -> GuardedVec<'b, (ItemKey, bool, u128)> {
    diff_modules(old, new, alloc, |module| {
        diff_module_exports(module, old.chain(module), new.chain(module), old.scope(module).as_ref(), new.scope(module).as_ref())
    })
}

fn diff_modules<'b>(
    old: &NamesRecord<'_>,
    new: &NamesRecord<'_>,
    alloc: Alloc<'b>,
    diff: impl Fn(ItemKey) -> (bool, u128),
) -> GuardedVec<'b, (ItemKey, bool, u128)> {
    let mut out = GuardedVec::new_in(alloc);
    merge_rows(old.modules().map(|k| (k, ())), new.modules().map(|k| (k, ())), |module, _, _| {
        let (structural, bits) = diff(module);
        if structural || bits != 0 {
            out.push((module, structural, bits));
        }
    });
    out
}

#[cfg(test)]
mod interface_tests {
    use super::{InterfaceCell, NameCell, bloom_may_contain, diff_module_exports, diff_module_scope, mod_export_bloom, name_bloom_bits};
    use crate::guarded::guard;
    use crate::names_record::NamesRecordError;
    use crate::resolve::aligned;
    use blaze_id::{ContentId, ItemKey};
    use blaze_own::{Alloc, Bump};
    use blaze_own::testing::{TestArena, TestArenaOpts};
    use blaze_surface::{Binding, BindingState, Def, DefKind, Namespace, Origin, RefusedWhy, ScopeBuilder, ScopeEntry, ScopeView, Visibility};

    fn key(tag: &str) -> ItemKey {
        ItemKey(ContentId::of("interface cell test key", tag.as_bytes()))
    }

    fn read_scope<'a>(module: ItemKey, bytes: &[u8], bump: Bump<'a>) -> Result<ScopeView<'a>, NamesRecordError> {
        ScopeView::read(aligned(bytes, bump)).map_err(|error| NamesRecordError::Scope { module, error })
    }

    fn make_scope<'a>(
        module: ItemKey,
        bindings: &[(Namespace, &'a str, Def, Visibility)],
        globs: &[blaze_surface::GlobEdge],
        alloc: Alloc<'a>,
    ) -> Result<blaze_surface::RecordBytes<'a>, NamesRecordError> {
        let mut storage = guard(ScopeBuilder::new(module), alloc);
        let sb = &mut storage.0;
        with alloc = alloc {
            sb.bindings.extend_from_iter(bindings.iter().map(|&(ns, name, def, vis)| ScopeEntry {
                ns,
                name,
                binding: Binding { def, vis, origin: Origin::Declared, expansion: 0, state: BindingState::Determined },
            }));
            sb.globs.extend_from_slice(globs);
        }
        sb.bindings.sort_unstable_by(|a, b| (a.ns, a.name).cmp(&(b.ns, b.name)));
        sb.globs.sort_unstable();
        sb.write(alloc).map_err(NamesRecordError::Write)
    }

    #[test]
    fn interface_cell_keys_are_disjoint_from_name_cells() {
        let m = key("mod_a");
        let k = m.crate_prefix();
        let mod_names = InterfaceCell::ModNames { module: m }.key();
        let mod_exports = InterfaceCell::ModExports { module: m }.key();
        let crate_meta = InterfaceCell::CrateMeta { krate: k }.key();
        let mod_impls = InterfaceCell::ModImplRows { module: m }.key();
        assert_ne!(mod_names, mod_exports);
        assert_ne!(mod_names, crate_meta);
        assert_ne!(mod_exports, crate_meta);
        assert_ne!(mod_impls, mod_names);
        assert_ne!(mod_impls, mod_exports);
        assert_ne!(mod_impls, crate_meta);
        assert_ne!(mod_impls, NameCell::ImplRows { krate: k }.key());
        assert_ne!(mod_names, NameCell::Module { module: m }.key());
        assert_ne!(mod_exports, NameCell::Module { module: m }.key());
        assert_ne!(crate_meta, NameCell::Root { krate: k }.key());
        assert_eq!(InterfaceCell::ModNames { module: m }.crate_prefix(), k);
        assert_eq!(InterfaceCell::ModExports { module: m }.crate_prefix(), k);
        assert_eq!(InterfaceCell::CrateMeta { krate: k }.crate_prefix(), k);
        assert_eq!(InterfaceCell::ModImplRows { module: m }.crate_prefix(), k);
    }

    #[test]
    fn diff_module_scope_detects_bindings_traits_and_globs() -> Result<(), NamesRecordError> {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let arena = TestArena::new(TestArenaOpts { chunk: 16 << 10 });
        let bump = arena.arena().bump();
        let m = key("mod_x");
        let fn_a = Def { key: key("fn_a"), kind: DefKind::Other };
        let fn_b = Def { key: key("fn_b"), kind: DefKind::Other };
        let tr_t = Def { key: key("trait_t"), kind: DefKind::Trait };
        let src_g = key("glob_src");

        let s1_bytes = make_scope(m, &[(Namespace::Values, "alpha", fn_a, Visibility::Public)], &[], alloc)?;
        let s2_bytes = make_scope(
            m,
            &[
                (Namespace::Values, "alpha", fn_a, Visibility::Public),
                (Namespace::Values, "beta", fn_b, Visibility::Restricted(m)),
            ],
            &[],
            alloc,
        )?;
        let s3_bytes = make_scope(
            m,
            &[
                (Namespace::Values, "alpha", fn_a, Visibility::Public),
                (Namespace::Types, "MyTrait", tr_t, Visibility::Public),
            ],
            &[],
            alloc,
        )?;
        let s4_bytes = make_scope(
            m,
            &[(Namespace::Values, "alpha", fn_a, Visibility::Public)],
            &[blaze_surface::GlobEdge { source: Def::module(src_g), vis: Visibility::Public, expansion: 0 }],
            alloc,
        )?;

        let v1 = read_scope(m, &s1_bytes, bump)?;
        let v2 = read_scope(m, &s2_bytes, bump)?;
        let v3 = read_scope(m, &s3_bytes, bump)?;
        let v4 = read_scope(m, &s4_bytes, bump)?;

        // Identical scopes: zero diff.
        assert_eq!(diff_module_scope(Some(&v1), Some(&v1)), (false, 0));

        // Adding a non-trait value `beta`: globs_or_traits == false, Bloom contains (Values, "beta").
        let (gt, bits) = diff_module_scope(Some(&v1), Some(&v2));
        assert!(!gt, "adding a value must not flip globs_or_traits");
        assert!(bloom_may_contain(bits, Namespace::Values, "beta"));
        assert_eq!(bits, name_bloom_bits(Namespace::Values, "beta"));

        // Adding a trait binding sets both globs_or_traits and its Bloom bits.
        let (gt_t, bits_t) = diff_module_scope(Some(&v1), Some(&v3));
        assert!(gt_t, "adding a trait binding must set globs_or_traits");
        assert!(bloom_may_contain(bits_t, Namespace::Types, "MyTrait"));

        // Adding a glob edge sets globs_or_traits with zero binding bits changed.
        let (gt_g, bits_g) = diff_module_scope(Some(&v1), Some(&v4));
        assert!(gt_g, "adding a glob edge must set globs_or_traits");
        assert_eq!(bits_g, 0);
        Ok(())
    }

    #[test]
    fn export_diff_includes_parent_visibility_and_anonymous_traits() -> Result<(), NamesRecordError> {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let arena = TestArena::new(TestArenaOpts { chunk: 16 << 10 });
        let bump = arena.arena().bump();
        let module = key("child");
        let parent = Visibility::Restricted(key("parent"));
        let def = Def { key: key("trait"), kind: DefKind::Trait };
        let local = make_scope(module, &[(Namespace::Types, "T", def, Visibility::Restricted(module))], &[], alloc)?;
        let shared = make_scope(module, &[(Namespace::Types, "T", def, parent)], &[], alloc)?;
        let a = read_scope(module, &local, bump)?;
        let b = read_scope(module, &shared, bump)?;
        let bits = name_bloom_bits(Namespace::Types, "T");
        assert_eq!(diff_module_exports(module, None, None, Some(&a), Some(&b)), (true, bits));
        assert_eq!(diff_module_exports(module, None, None, Some(&b), Some(&a)), (true, bits));

        let mut anon = guard(ScopeBuilder::<&str>::new(module), alloc);
        with alloc = alloc {
            anon.0.traits.push(blaze_surface::AnonImport {
                site: blaze_surface::UseSite { expansion: None, index: 0 },
                def,
                vis: parent,
            });
        }
        let bytes = anon.0.write(alloc).map_err(NamesRecordError::Write)?;
        let c = read_scope(module, &bytes, bump)?;
        assert_eq!(diff_module_exports(module, None, None, Some(&a), Some(&c)), (true, 0));
        Ok(())
    }

    #[test]
    fn mod_exports_soundness_covers_chain_refused_and_export_bloom() -> Result<(), NamesRecordError> {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let arena = TestArena::new(TestArenaOpts { chunk: 16 << 10 });
        let bump = arena.arena().bump();
        let root = key("mod_root");
        let m = key("mod_sub");
        let fn_a = Def { key: key("fn_a"), kind: DefKind::Other };
        let fn_priv = Def { key: key("fn_priv"), kind: DefKind::Other };
        let fn_pub2 = Def { key: key("fn_pub2"), kind: DefKind::Other };
        let src_g = key("glob_src");

        let s_base = make_scope(m, &[(Namespace::Values, "alpha", fn_a, Visibility::Public)], &[], alloc)?;
        let s_priv = make_scope(
            m,
            &[
                (Namespace::Values, "alpha", fn_a, Visibility::Public),
                (Namespace::Values, "secret", fn_priv, Visibility::Restricted(m)),
            ],
            &[],
            alloc,
        )?;
        let s_pub2 = make_scope(
            m,
            &[
                (Namespace::Values, "alpha", fn_a, Visibility::Public),
                (Namespace::Values, "gamma", fn_pub2, Visibility::Public),
            ],
            &[],
            alloc,
        )?;
        let s_glob = make_scope(
            m,
            &[(Namespace::Values, "alpha", fn_a, Visibility::Public)],
            &[blaze_surface::GlobEdge { source: Def::module(src_g), vis: Visibility::Public, expansion: 0 }],
            alloc,
        )?;
        let mut sb_refused = guard(ScopeBuilder::new(m), alloc);
        with alloc = alloc {
            sb_refused.0.bindings.push(ScopeEntry {
                ns: Namespace::Values,
                name: "alpha",
                binding: Binding { def: fn_a, vis: Visibility::Public, origin: Origin::Declared, expansion: 0, state: BindingState::Determined },
            });
            sb_refused.0.errors.push(blaze_surface::ScopeError::Refused {
                call: key("mac_call"),
                name: "my_mac",
                why: RefusedWhy::Expansion,
            });
        }
        let s_refused = sb_refused.0.write(alloc).map_err(NamesRecordError::Write)?;

        let v_base = read_scope(m, &s_base, bump)?;
        let v_priv = read_scope(m, &s_priv, bump)?;
        let v_pub2 = read_scope(m, &s_pub2, bump)?;
        let v_glob = read_scope(m, &s_glob, bump)?;
        let v_refused = read_scope(m, &s_refused, bump)?;

        let chain1 = [m, root];
        let chain2 = [m, key("other_parent"), root];

        // Private binding change produces zero export diff!
        assert_eq!(diff_module_exports(m, Some(&chain1), Some(&chain1), Some(&v_base), Some(&v_priv)), (false, 0));
        // Public binding addition produces non-structural export Bloom diff for `gamma`.
        let (st, bits) = diff_module_exports(m, Some(&chain1), Some(&chain1), Some(&v_base), Some(&v_pub2));
        assert!(!st, "adding non-trait public fn is non-structural");
        assert_eq!(bits, name_bloom_bits(Namespace::Values, "gamma"));
        // Chain change marks structural.
        let (st_c, _) = diff_module_exports(m, Some(&chain1), Some(&chain2), Some(&v_base), Some(&v_base));
        assert!(st_c, "chain change must mark structural");
        // Refused call change marks structural and export bloom becomes u128::MAX.
        let (st_r, _) = diff_module_exports(m, Some(&chain1), Some(&chain1), Some(&v_base), Some(&v_refused));
        assert!(st_r, "refused call change must mark structural");
        assert_eq!(mod_export_bloom(&v_refused, m), u128::MAX);
        // Public glob sets export bloom to u128::MAX and marks structural.
        let (st_g, _) = diff_module_exports(m, Some(&chain1), Some(&chain1), Some(&v_base), Some(&v_glob));
        assert!(st_g, "exported glob change must mark structural");
        assert_eq!(mod_export_bloom(&v_glob, m), u128::MAX);
        let shadow = make_scope(
            m,
            &[
                (Namespace::Values, "alpha", fn_a, Visibility::Public),
                (Namespace::Values, "secret", fn_priv, Visibility::Restricted(m)),
            ],
            &[blaze_surface::GlobEdge { source: Def::module(src_g), vis: Visibility::Public, expansion: 0 }],
            alloc,
        )?;
        let v_shadow = read_scope(m, &shadow, bump)?;
        let changed = (false, name_bloom_bits(Namespace::Values, "secret"));
        assert_eq!(diff_module_exports(m, None, None, Some(&v_glob), Some(&v_shadow)), changed);
        assert_eq!(diff_module_exports(m, None, None, Some(&v_shadow), Some(&v_glob)), changed);
        let type_shadow = make_scope(
            m,
            &[
                (Namespace::Values, "alpha", fn_a, Visibility::Public),
                (Namespace::Types, "T", Def::module(key("T")), Visibility::Restricted(m)),
            ],
            &[blaze_surface::GlobEdge { source: Def::module(src_g), vis: Visibility::Public, expansion: 0 }],
            alloc,
        )?;
        let v_type = read_scope(m, &type_shadow, bump)?;
        let shadowed = (true, name_bloom_bits(Namespace::Types, "T"));
        assert_eq!(diff_module_scope(Some(&v_glob), Some(&v_type)), shadowed);
        assert_eq!(diff_module_exports(m, None, None, Some(&v_type), Some(&v_glob)), shadowed);
        // Base export bloom contains `alpha` and not private `secret`.
        let b = mod_export_bloom(&v_priv, m);
        assert!(bloom_may_contain(b, Namespace::Values, "alpha"));
        assert_eq!(b, name_bloom_bits(Namespace::Values, "alpha"));
        Ok(())
    }
}

/// BZCD v1 is independent of the flat CrateScope section. All integers are
/// little endian. The header carries magic, version, leaf count and byte length.
/// A leaf is depth 32, key and digest. A branch is depth, mask, zero-padded
/// prefix and one exclusive end offset per set bit, relative to the branch.
/// Children immediately follow in bit order. Each offset therefore bounds a
/// disjoint DFS subtree, with no pointers into another generation or arena.
pub const DIRECTORY_MAGIC: [u8; 4] = *b"BZCD";
pub const DIRECTORY_VERSION: u32 = 1;
const DIRECTORY_HEADER: usize = 16;
const LEAF_DEPTH: u8 = 32;
const LEAF_SIZE: usize = 1 + TABLE_ROW;
const BRANCH_HEAD: usize = 1 + 2 + 16;

impl CellDirectory<'_> {
    pub fn encode_at<'b>(&self, root: DirectoryRoot, alloc: Alloc<'b>) -> Result<GuardedVec<'b, u8>, CellsError> {
        self.check_root(root)?;
        let mut out = GuardedVec::with_capacity_in(DIRECTORY_HEADER + idx(root.rows) * LEAF_SIZE, alloc);
        out.extend_from_slice(&DIRECTORY_MAGIC);
        out.extend_from_slice(&DIRECTORY_VERSION.to_le_bytes());
        out.extend_from_slice(&root.rows.to_le_bytes());
        out.extend_from_slice(&0u32.to_le_bytes());
        if let Some(id) = root.node {
            self.encode_subtree(id, &mut out)?;
        }
        let len = out.len();
        write_directory_offset(&mut out, 12, len)?;
        Ok(out)
    }

    fn encode_subtree(&self, id: NodeId, out: &mut GuardedVec<'_, u8>) -> Result<(), CellsError> {
        match self.node(id)? {
            CellNode::Leaf { key, digest } => {
                out.push(LEAF_DEPTH);
                out.extend_from_slice(&key);
                out.extend_from_slice(&digest);
            }
            CellNode::Branch { mask, depth, prefix, children_start } => {
                let start = out.len();
                out.push(depth);
                out.extend_from_slice(&mask.to_le_bytes());
                out.extend_from_slice(&prefix);
                let children = self.child_slice(children_start, mask)?;
                let offsets = out.len();
                out.resize(offsets + 4 * children.len(), 0);
                for (rank, &child) in children.iter().enumerate() {
                    self.encode_subtree(child, out)?;
                    let end = out.len() - start;
                    write_directory_offset(out, offsets + 4 * rank, end)?;
                }
            }
        }
        Ok(())
    }
}

fn write_directory_offset(bytes: &mut [u8], at: usize, value: usize) -> Result<(), CellsError> {
    let word = u32::try_from(value).map_err(|_| CellsError::NotATable { at })?;
    bytes.get_mut(at..at + 4).ok_or(CellsError::NotATable { at })?.copy_from_slice(&word.to_le_bytes());
    Ok(())
}

fn directory_field<const N: usize>(bytes: &[u8], pos: usize, base: usize) -> Result<[u8; N], CellsError> {
    let field = bytes.get(pos..pos + N).ok_or(CellsError::NotATable { at: base + pos })?;
    field.try_into().map_err(|_| CellsError::NotATable { at: base + pos })
}

fn directory_rows(bytes: &[u8]) -> Result<u32, CellsError> {
    if directory_field::<4>(bytes, 0, 0)? != DIRECTORY_MAGIC || u32::from_le_bytes(directory_field(bytes, 4, 0)?) != DIRECTORY_VERSION {
        return Err(CellsError::NotATable { at: 0 });
    }
    let rows = u32::from_le_bytes(directory_field(bytes, 8, 0)?);
    let n = idx(rows);
    if n > MAX_ROWS {
        return Err(CellsError::TooManyRows { rows: n });
    }
    if idx(u32::from_le_bytes(directory_field(bytes, 12, 0)?)) != bytes.len() {
        return Err(CellsError::NotATable { at: 12 });
    }
    // Every non-root node has exactly one incoming four-byte offset.
    // Each branch contributes between one and fifteen extra leaves.
    if n == 0 {
        if bytes.len() != DIRECTORY_HEADER {
            return Err(CellsError::NotATable { at: DIRECTORY_HEADER });
        }
    } else {
        let branch_bytes = bytes.len().checked_sub(DIRECTORY_HEADER + n * LEAF_SIZE + (n - 1) * 4)
            .ok_or(CellsError::NotATable { at: 8 })?;
        let branches = branch_bytes / (BRANCH_HEAD + 4);
        if branch_bytes % (BRANCH_HEAD + 4) != 0 || branches >= n || branches * 15 < n - 1 {
            return Err(CellsError::NotATable { at: 8 });
        }
    }
    Ok(rows)
}

/// A missing query requests a complete verification walk. Verified lookups
/// use the bitmap rank to jump directly to the selected child.
/// Strictly increasing depth bounds both walks to 33 stack frames.
fn visit_directory(
    bytes: &[u8],
    base: usize,
    query: Option<[u8; 16]>,
    leaves: &mut u32,
) -> Result<Option<ContentId>, CellsError> {
    let invalid = || CellsError::NotATable { at: base };
    let depth = *bytes.first().ok_or_else(invalid)?;
    if depth > LEAF_DEPTH {
        return Err(invalid());
    }
    let prefix = directory_field::<16>(bytes, if depth == LEAF_DEPTH { 1 } else { 3 }, base)?;
    if depth == LEAF_DEPTH {
        if bytes.len() != LEAF_SIZE {
            return Err(invalid());
        }
        *leaves += 1;
        return if query == Some(prefix) {
            Ok(Some(expand_digest(directory_field(bytes, 17, base)?)))
        } else {
            Ok(None)
        };
    }
    let mut mask = u16::from_le_bytes(directory_field(bytes, 1, base)?);
    if mask.count_ones() < 2 || prefix_at(prefix, depth) != prefix {
        return Err(invalid());
    }
    let mut offset = BRANCH_HEAD;
    let mut start = offset + 4 * idx(mask.count_ones());
    if let Some(key) = query {
        let bit = 1u16 << nibble(key, depth);
        if mask & bit == 0 || prefix_at(key, depth) != prefix {
            return Ok(None);
        }
        let rank = idx((mask & (bit - 1)).count_ones());
        let at = offset + 4 * rank;
        if rank != 0 {
            start = idx(u32::from_le_bytes(directory_field(bytes, at - 4, base)?));
        }
        let end = idx(u32::from_le_bytes(directory_field(bytes, at, base)?));
        let child = bytes.get(start..end).ok_or_else(invalid)?;
        return visit_directory(child, base + start, query, leaves);
    }
    while mask != 0 {
        let edge = u8::try_from(mask.trailing_zeros()).map_err(|_| invalid())?;
        mask &= mask - 1;
        let end = idx(u32::from_le_bytes(directory_field(bytes, offset, base)?));
        let child = bytes.get(start..end).ok_or(CellsError::NotATable { at: base + offset })?;
        let child_depth = *child.first().ok_or(CellsError::NotATable { at: base + offset })?;
        if child_depth <= depth || child_depth > LEAF_DEPTH
            || (child_depth == LEAF_DEPTH && child.len() != LEAF_SIZE)
            || (child_depth < LEAF_DEPTH && child.len() < BRANCH_HEAD + 8 + 2 * LEAF_SIZE)
        {
            return Err(CellsError::NotATable { at: base + offset });
        }
        // Even an absent edge must be justified by the actual child keys.
        // A damaged mask could otherwise redirect a present key to a miss.
        let child_key = directory_field::<16>(child, if child_depth == LEAF_DEPTH { 1 } else { 3 }, base + start)?;
        if prefix_at(child_key, depth) != prefix || nibble(child_key, depth) != edge {
            return Err(CellsError::NotATable { at: base + start });
        }
        visit_directory(child, base + start, None, leaves)?;
        start = end;
        offset += 4;
    }
    if start != bytes.len() {
        return Err(CellsError::NotATable { at: base + start });
    }
    Ok(None)
}

/// Validate the entire directory, including the compressed prefixes of every
/// child. Two or more distinct edges prove the branch depth is minimal.
pub fn verify_directory(bytes: &[u8]) -> Result<u32, CellsError> {
    let rows = directory_rows(bytes)?;
    let mut leaves = 0;
    if rows != 0 {
        let body = bytes.get(DIRECTORY_HEADER..).ok_or(CellsError::NotATable { at: DIRECTORY_HEADER })?;
        visit_directory(body, DIRECTORY_HEADER, None, &mut leaves)?;
    }
    if leaves != rows {
        return Err(CellsError::NotATable { at: 8 });
    }
    Ok(rows)
}

/// Proof that every branch, including siblings outside a lookup path, checked.
#[derive(Clone, Copy, Debug)]
pub struct VerifiedDirectory<'a>(&'a [u8], u32);

impl<'a> VerifiedDirectory<'a> {
    pub fn check(bytes: &'a [u8]) -> Result<Self, CellsError> {
        Ok(Self(bytes, verify_directory(bytes)?))
    }

    pub fn rows(self) -> u32 {
        self.1
    }

    pub fn bytes(self) -> &'a [u8] {
        self.0
    }

    /// Follow just the selected child at each depth.
    pub fn seen(self, key: [u8; 16]) -> Result<Option<ContentId>, CellsError> {
        if self.rows() == 0 {
            return Ok(None);
        }
        let body = self.bytes().get(DIRECTORY_HEADER..).ok_or(CellsError::NotATable { at: DIRECTORY_HEADER })?;
        visit_directory(body, DIRECTORY_HEADER, Some(key), &mut 0)
    }
}

/// For repeated queries retain the proof returned by [`VerifiedDirectory::check`].
pub fn seen_in_directory(bytes: &[u8], key: [u8; 16]) -> Result<Option<ContentId>, CellsError> {
    VerifiedDirectory::check(bytes)?.seen(key)
}
