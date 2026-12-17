//! A crate's full names as a record of their own (per-crate-entry.md, "Runner twenty"): every
//! module's solved scope, chain and `#[no_implicit_prelude]`, every enum's variants and the crate
//! root, so a path written ANYWHERE in the crate resolves through it ([`crate::names::path`])
//! with the answers of a fresh solve. Written when the crate is solved, beside its exports
//! record, inner record and read list; read back per crate, on demand.
//!
//! The record (integers little-endian, every section 16-aligned): a 128-byte header (`BZNM`,
//! version, then u32 counts and offsets of each section, the crate key, the root module key);
//! module rows, sorted by key, FIXED 48 bytes (key, scope at u32 and length u32 into the blob,
//! `u32::MAX` for a module whose task failed; first chain key u32 (`u32::MAX`: none), chain
//! length u16, flags u16: bit 0 `#[no_implicit_prelude]`, bit 1 a block's module, anonymous to
//! a written `self`/`super`: `crate::names::written_up`); the chain keys (32 bytes each);
//! enum rows, sorted by owner, 40 bytes (owner, first variant u32, count u32); variant rows,
//! 48 bytes (key, name at u32 and length u32 into the strings, record u8, pad); the strings; the
//! crate's `CrateRoot` record; the blob, each module's blaze-surface `ModuleScope` record; the
//! refused calls (version 5; failed ones only from version 2): per call of the crate the solve
//! stored refused, sorted by call key, its macro path as written, its shape, whether it is
//! D104's implicit `::std::main`, its file in its package, a derive's item name (version 6),
//! and its reason's kind
//! ([`crate::call_refusal::RefusalKind`]) with the reason: blaze-expand's record of
//! [`blaze_expand::Failed`] for a failed expansion, else the words naming what refused it
//! ([`NamesRecord::failed`]).
//!
//! A RECORD IS ITS OWN INDEX (D114 rule 1). The bytes are checked once in a process, whole:
//! [`Verified::check`] reads every module's scope and the crate root with their own checks,
//! and every row's ranges, and is the one way to a [`Verified`], the proof every reader takes
//! (rule 74). [`NamesRecord::open`] of a proof is a copy of its header (O(1), no allocation);
//! every answer after it is a binary search of the mapped bytes: a module's row, then its scope
//! viewed in place ([`ScopeView::trusted`]) and searched in place, its chain a slice of the
//! bytes, an enum's variants a run of rows, the crate root a view. Nothing is decoded, kept or
//! counted per module: a fresh process answers its first lookup in the time of the searches.

use core::alloc::Allocator;
use core::cell::OnceCell;
use core::marker::PhantomData;
use core::sync::atomic::{AtomicU64, Ordering};

use blaze_format::FormatError;
use blaze_hash::cap::Map;
use blaze_id::{ContentId, CrateItemKey, ItemKey};
use blaze_own::blaze_int::idx as wide;
use blaze_own::cap::Vec;
use blaze_own::{Alloc, Arena, Bump, Erased};
use blaze_surface::{BuildError, CrateRootView, RecordBytes, ScopeView};
#[cfg(test)]
use blaze_surface::ScopeBuilder;

use crate::facts::Name;
use crate::guarded::{Guarded, dedup_sorted, guard};
use crate::names::{VariantHit, World};
use blaze_surface::CallShape;

use crate::call_refusal::{CallRefusal, RefusalKind};
use crate::resolve::{CrateNames, ExpandNote};
use crate::task::Variant;

const MAGIC: [u8; 4] = *b"BZNM";
/// 2: the failed-calls section (implicit-main-reason, 2026-11-16). A version-1 record is
/// [`NamesRecordError::NotThisRecord`]: an old home's names are made again (rule 26).
/// 3: row flag bit 1, a block's module (super-in-block-1, 2026-11-16); an older record has it
/// clear everywhere and would read `super` in a block wrong.
/// Reading in place (D114 rule 1) changes no byte: the writer is the same, so the version stays.
/// 4: the crate root it holds is form 4 (blaze-surface `CrateRootRoot`: the root's
/// `#![feature(..)]` names); a version-3 record is not read, and its names are made again.
/// 5: a row for EVERY refused call, not only a failed expansion: the flags gain the call's
/// shape and the reason's kind, the row its file ([`crate::call_refusal`], MR 2026-11-17); a
/// version-4 record is not read, and its names are made again.
/// 6: a refused derive's row names the item it is on (+60, its length; its text after the
/// file's: [`FailedRow::on`], D193 point 5); a version-5 record is not read, and its names are
/// made again.
/// 7: `MacroShapes` bit 3 marks Macros 2.0 (`pub macro`) definitions (excluded from the
/// `#[macro_use]` prelude); a version-6 record is not read, and its names are made again.
/// 8: the crate root it holds is form 5 (blaze-surface `CrateRootRoot`: the crate's effective
/// `#![recursion_limit = "N"]`); a version-7 record is not read, and its names are made again.
/// 9: anonymous flags come from rendered module origins. Textual marks include body boundaries.
pub const VERSION: u32 = 9;
/// A refused call's row: call key, path at and length, record at and length, flags (bit 0
/// implicit, byte 1 shape, byte 2 kind), file at and length, then the length of the name of the
/// item a derive is on (0: none; its text follows the file's in the texts).
const FAILED_ROW: usize = 64;
const ALIGN: usize = blaze_format::ALIGN;
const HEADER: usize = 128;
const ROW: usize = 48;
const ENUM_ROW: usize = 40;
const VARIANT_ROW: usize = 48;
const KEY: usize = 32;
const NONE: u32 = u32::MAX;
const NO_IMPLICIT_PRELUDE: u16 = 1;
const ANONYMOUS: u16 = 2;

/// Why a names record was not written or not read.
#[derive(Debug)]
pub enum NamesRecordError {
    /// A section's size does not fit its u32 field.
    TooBig { what: &'static str },
    /// A module's scope or the crate root did not write.
    Write(BuildError),
    /// The bytes do not start on a 16-byte boundary: map or copy them to one.
    Unaligned,
    /// Not `BZNM` and this version.
    NotThisRecord,
    /// A section or a row's range runs past the end of its section.
    Short { what: &'static str, at: usize },
    /// A table's rows are not in strictly increasing key order, which its search relies on.
    OutOfOrder { what: &'static str, at: usize },
    /// A module's `ModuleScope` record did not read.
    Scope { module: ItemKey, error: FormatError },
    /// A module row's scope is the scope of another module.
    NotItsScope { module: ItemKey, found: ItemKey },
    /// The `CrateRoot` record did not read.
    Root(FormatError),
    /// Enum row index where the variant runs cease to partition the table (enum count for a trailing gap).
    VariantPartition { row: usize },
    /// A variant's record flag is neither zero nor one.
    VariantFlag { owner: ItemKey, at: usize },
    /// A variant's name is not UTF-8.
    Name { owner: ItemKey, error: core::str::Utf8Error },
    /// A failed call's macro path is not UTF-8.
    FailedPath { call: ItemKey, error: core::str::Utf8Error },
    /// A failed call's reason did not read as blaze-expand's record of a failure.
    FailedRecord { call: ItemKey, error: blaze_expand::RecordError },
    /// A refused call's words are not UTF-8.
    FailedWords { call: ItemKey, error: core::str::Utf8Error },
    /// A refused call's flags name no call shape or no refusal kind.
    FailedFlags { call: ItemKey },
}

/// A REFUSED macro call of the crate, read from its names record ([`crate::call_refusal`]):
/// the call, the macro's path as written (`::std::main` for D104's implicit call over the root
/// `fn main`), the call's shape, the file it is written in (its path in its package, as
/// `file!()` shows it), and why it was refused, typed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FailedRow<'a> {
    pub call: ItemKey,
    pub path: &'a str,
    pub shape: CallShape,
    pub implicit: bool,
    /// The file the call is written in, past its package's directory (`src/lib.rs`); empty for
    /// a call the lowering does not know.
    pub file: &'a str,
    /// A derive's: the name of the item it is on ([`crate::task::CallSrc::on`]), the self type
    /// of the impls it would have written; empty for any other call.
    pub on: &'a str,
    pub why: CallRefusal<'a>,
}

/// One refused call of `names` as its row holds it, from the solve's own values: the call's
/// lowering ([`CrateNames::tables`]) for its path, shape and file, and the note that refused it
/// ([`crate::resolve::Expansion::refused_by`]) for why. `None`: `call` is no refused call of it.
/// The one join of the writer ([`failed_section`]) and of a reader of the solve's values (blaze-
/// ladder's `NamesSource` over `Names`), so the two read alike (rule 30).
pub fn refused_row<'n, 'b>(names: &CrateNames<'n>, call: ItemKey, alloc: Bump<'b>) -> Option<FailedRow<'b>>
where
    'n: 'b,
{
    let expansion = names.expansions.get(&call)?;
    expansion.refused()?;
    let src = names.tables.calls.get(&call);
    let (path, shape, implicit) = src.map_or(("", CallShape::FnLike, false), |s| (s.name, s.kind, s.implicit));
    let file = src.and_then(|s| usize::try_from(s.loc.file).ok()).and_then(|idx| names.files.get(idx)).map_or("", |f| f.shown);
    let on = src.and_then(|s| s.on).unwrap_or("");
    let why = match expansion.refused_by() {
        Some((ExpandNote::Failed { failed, .. }, _)) => CallRefusal::Failed(failed),
        Some((note, env)) => {
            let (kind, words) = crate::call_refusal::words_of(&note, env, alloc.alloc());
            CallRefusal::Refused { kind, words: alloc.alloc_str(&words) }
        }
        None => CallRefusal::Refused { kind: RefusalKind::Unnoted, words: "" },
    };
    Some(FailedRow { call, path, shape, implicit, file, on, why })
}

/// The refused-calls section of `names` (the module doc says its form): a row per call the
/// solve stored refused, whatever refused it. A function of the solve's values alone, sorted by
/// call key at this boundary (rule 25).
fn failed_section<'b>(arena: Arena<'b>, names: &CrateNames<'_>) -> Result<RecordBytes<'b>, NamesRecordError> using alloc: Alloc<'_> {
    let mut keys = guard(Vec::new(), alloc);
    keys.0.extend_from_iter(names.expansions.iter().filter(|(_, e)| e.refused().is_some()).map(|(call, _)| *call));
    keys.0.sort_unstable();
    let mut calls = guard(Vec::with_capacity(keys.0.len()), alloc);
    for call in keys.0.iter() {
        let Some(expansion) = names.expansions.get(call) else { continue };
        if expansion.refused().is_none() {
            continue;
        }
        let src = names.tables.calls.get(call);
        let (path, shape, implicit) = src.map_or(("", CallShape::FnLike, false), |s| (s.name, s.kind, s.implicit));
        let file = src.and_then(|s| usize::try_from(s.loc.file).ok()).and_then(|idx| names.files.get(idx)).map_or("", |f| f.shown);
        let on = src.and_then(|s| s.on).unwrap_or("");
        let (kind, reason) = match expansion.refused_by() {
            Some((ExpandNote::Failed { failed, .. }, _)) => (RefusalKind::Failed, failed.write_record(arena)),
            Some((note, env)) => {
                let (kind, words) = crate::call_refusal::words_of(&note, env, arena.alloc());
                let mut bytes = RecordBytes::new_in(arena.alloc());
                bytes.extend_from_slice(words.as_bytes());
                (kind, bytes)
            }
            None => (RefusalKind::Unnoted, RecordBytes::new_in(arena.alloc())),
        };
        calls.0.push((*call, path, shape, implicit, file, on, kind, reason));
    }
    let calls = calls.0.as_slice();
    // The section's bytes stay a `RecordBytes` (blaze-surface's record buffer, on the arena's
    // `Alloc`): `pad` and the record writers take that type (unmanaged-conversion.md step 9).
    let too_big = || NamesRecordError::TooBig { what: "failed calls" };
    let texts_at = record_end(ALIGN, calls.len(), FAILED_ROW).ok_or_else(too_big)?;
    let mut texts = RecordBytes::new_in(arena.alloc());
    for &(_, path, _, _, file, on, _, _) in calls.iter() {
        for text in [path, file, on] {
            record_end(texts.len(), text.len(), 1).ok_or_else(too_big)?;
            texts.extend_from_slice(text.as_bytes());
        }
    }
    pad(&mut texts)?;
    let records_at = record_end(texts_at, texts.len(), 1).ok_or_else(too_big)?;
    let mut out = RecordBytes::new_in(arena.alloc());
    out.extend_from_slice(&u32_of(calls.len(), "failed calls")?.to_le_bytes());
    out.resize(ALIGN, 0);
    let (mut text_at, mut record_at) = (0usize, records_at);
    for (call, path, shape, implicit, file, on, kind, record) in calls.iter() {
        let flags = u32::from_le_bytes([u8::from(*implicit), shape.byte(), kind.byte(), 0]);
        out.extend_from_slice(&call.0.0);
        out.extend_from_slice(&u32_of(text_at, "failed call paths")?.to_le_bytes());
        out.extend_from_slice(&u32_of(path.len(), "a failed call's path")?.to_le_bytes());
        out.extend_from_slice(&u32_of(record_at, "failed call records")?.to_le_bytes());
        out.extend_from_slice(&u32_of(record.len(), "a failed call's record")?.to_le_bytes());
        out.extend_from_slice(&flags.to_le_bytes());
        out.extend_from_slice(&u32_of(text_at + path.len(), "failed call files")?.to_le_bytes());
        out.extend_from_slice(&u32_of(file.len(), "a failed call's file")?.to_le_bytes());
        out.extend_from_slice(&u32_of(on.len(), "a failed derive's item name")?.to_le_bytes());
        text_at += path.len() + file.len() + on.len();
        record_at = aligned_end(record_at, record.len(), 1)?;
    }
    out.extend_from_slice(&texts);
    for (_, _, _, _, _, _, _, record) in calls.iter() {
        out.extend_from_slice(record);
        pad(&mut out)?;
    }
    Ok(out)
}

/// A failed-call row's flags: bit 0 D104's implicit call, byte 1 the shape, byte 2 the kind.
fn row_flags(flags: u32) -> (bool, Option<CallShape>, Option<RefusalKind>) {
    let [low, shape, kind, _] = flags.to_le_bytes();
    (low & 1 == 1, CallShape::from_byte(shape), RefusalKind::from_byte(kind))
}

fn u32_of(n: usize, what: &'static str) -> Result<u32, NamesRecordError> {
    u32::try_from(n).map_err(|_| NamesRecordError::TooBig { what })
}

/// A section end must fit both the encoded offset and a byte allocation.
pub(crate) fn record_end(at: usize, count: usize, width: usize) -> Option<usize> {
    let end = at.checked_add(count.checked_mul(width)?)?;
    (u32::try_from(end).is_ok() && isize::try_from(end).is_ok()).then_some(end)
}

/// All scope records use the format's power-of-two alignment. An overflow
/// means no representable section end, just as for checked row arithmetic.
pub(crate) fn padded_end(end: usize) -> Option<usize> {
    const _: () = assert!(ALIGN.is_power_of_two());
    end.checked_add(ALIGN - 1).map(|n| n & !(ALIGN - 1))
}

fn aligned_end(at: usize, count: usize, width: usize) -> Result<usize, NamesRecordError> {
    record_end(at, count, width)
        .and_then(padded_end)
        .and_then(|end| record_end(end, 0, 1))
        .ok_or(NamesRecordError::TooBig { what: "names offsets" })
}

fn pad(out: &mut RecordBytes<'_>) -> Result<(), NamesRecordError> {
    out.resize(aligned_end(0, out.len(), 1)?, 0);
    Ok(())
}

/// The planted bugs of the record's oracle (tests/names_record.rs), applied by the encoder to
/// the first module (by key) whose scope binds anything. Set on the test's thread.
#[cfg(test)]
pub(crate) mod plant {
    use core::cell::Cell;

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub(crate) enum Plant {
        None,
        /// The scope's first binding is left out.
        DropEntry,
        /// The scope's first binding's visibility is flipped (public to private, else public).
        FlipVis,
    }

    std::thread_local! {
        pub(crate) static PLANT: Cell<Plant> = const { Cell::new(Plant::None) };
    }
}

#[cfg(test)]
fn write_planted<'a>(
    module: ItemKey,
    scope: &ScopeBuilder<'_, &str>,
    done: &mut bool,
    scratch: &mut RecordBytes<'a>,
    out: &mut RecordBytes<'_>,
) -> Result<usize, BuildError> using alloc: Alloc<'a> {
    use blaze_surface::Visibility;
    use core::cell::Cell;
    use plant::{PLANT, Plant};
    let plant = PLANT.with(Cell::get);
    if plant == Plant::None || *done || scope.bindings.is_empty() {
        return scope.write_into(scratch, out, alloc);
    }
    *done = true;
    let bytes = scope.write(alloc)?;
    let view = ScopeView::read(&bytes).expect("freshly encoded scope");
    let mut changed = guard(ScopeBuilder::from(&view), alloc);
    match plant {
        Plant::DropEntry => {
            changed.0.bindings.remove_shift(0);
        }
        Plant::FlipVis => {
            let vis = &mut changed.0.bindings[0].binding.vis;
            *vis = if *vis == Visibility::Public { Visibility::Restricted(module) } else { Visibility::Public };
        }
        Plant::None => {}
    }
    changed.0.write_into(scratch, out, alloc)
}

/// The names record of a solved crate. Its bytes are a function of the solve's answers: every
/// table is sorted by key, so any worker in any order writes the same bytes.
pub fn encode<'b>(arena: Arena<'b>, names: &CrateNames<'_>) -> Result<RecordBytes<'b>, NamesRecordError> {
    with alloc = arena.alloc() {
        encode_in(arena, names)
    }
}

fn encode_in<'b>(arena: Arena<'b>, names: &CrateNames<'_>) -> Result<RecordBytes<'b>, NamesRecordError> using alloc: Alloc<'_> {
    let too_big = || NamesRecordError::TooBig { what: "names offsets" };
    let capacity = names.chains.len().checked_add(names.done.len()).ok_or_else(too_big)?;
    let mut modules = guard(Vec::with_capacity(capacity), alloc);
    modules.0.extend_from_iter(names.chains.keys().copied());
    modules.0.extend_from_iter(names.done.keys().copied());
    modules.0.sort_unstable();
    dedup_sorted(&mut modules.0);
    let modules = modules.0.as_slice();
    let chains_at = record_end(HEADER, modules.len(), ROW).ok_or_else(too_big)?;

    // Longest first, tie-broken by module key. Chains run from self to root, so an
    // ancestor's chain is a suffix, uniquely identified by its first module. A proper
    // prefix still starts at self and cannot be another module's chain.
    let mut chain_order = guard(Vec::with_capacity(modules.len()), alloc);
    for (idx, m) in modules.iter().enumerate() {
        if let Some(chain) = names.chains.get(m) {
            chain_order.0.push((idx, chain.as_slice()));
        }
    }
    chain_order.0.sort_unstable_by(|a, b| b.1.len().cmp(&a.1.len()).then_with(|| a.0.cmp(&b.0)));
    // ModuleChains assigns a single parent to every key. Once a suffix is
    // placed, all its ancestors are placed too, even in a partial solve.
    let chain_order = chain_order.0.as_slice();
    let mut emitted = guard(Vec::with_capacity(chain_order.len()), alloc);
    let mut module_chain_at = guard(Vec::from_elem(NONE, modules.len()), alloc);
    // Only looked up, never iterated: its hash order reaches no byte of the record.
    let mut chain_places = guard(Map::with_capacity(chain_order.len()), alloc);
    for &(idx, _) in chain_order.iter() {
        chain_places.0.insert(modules[idx], idx);
    }
    let mut chain_keys = 0usize;
    for &(idx, slice) in chain_order.iter() {
        if module_chain_at.0[idx] == NONE {
            let next = chain_keys.checked_add(slice.len()).ok_or_else(too_big)?;
            record_end(chains_at, next, KEY).ok_or_else(too_big)?;
            module_chain_at.0[idx] = u32_of(chain_keys, "names chains")?;
            emitted.0.push(slice);
            for (off, ancestor) in slice.iter().enumerate().skip(1) {
                if let Some(&parent) = chain_places.0.get(ancestor) {
                    if module_chain_at.0[parent] != NONE {
                        break;
                    }
                    module_chain_at.0[parent] = u32_of(chain_keys + off, "names chains")?;
                }
            }
            chain_keys = next;
        }
    }
    // The record's sections are `RecordBytes` on the arena's `Alloc` (`pad`, `write_into` and
    // the crate root's writer take that type: unmanaged-conversion.md step 9).
    let enums_at = record_end(chains_at, chain_keys, KEY).ok_or_else(too_big)?;
    let mut chains = RecordBytes::with_capacity_in(enums_at - chains_at, arena.alloc());
    for slice in emitted.0.iter() {
        for k in slice.iter() {
            chains.extend_from_slice(&k.0.0);
        }
    }

    let mut owners = guard(Vec::with_capacity(names.tables.enums.len()), alloc);
    owners.0.extend_from_iter(names.tables.enums.keys().copied());
    owners.0.sort_unstable();
    let owners = owners.0.as_slice();
    let mut total_variants = 0usize;
    let mut total_variant_name_bytes = 0usize;
    for list in names.tables.enums.values() {
        total_variants = total_variants.saturating_add(list.len());
        for v in list.iter() {
            total_variant_name_bytes = total_variant_name_bytes.saturating_add(v.name.len());
        }
    }
    let variants_at = aligned_end(enums_at, owners.len(), ENUM_ROW)?;
    let strings_at = record_end(variants_at, total_variants, VARIANT_ROW).ok_or_else(too_big)?;
    let root_at = aligned_end(strings_at, total_variant_name_bytes, 1)?;
    let mut enum_rows = RecordBytes::with_capacity_in(variants_at - enums_at, arena.alloc());
    let mut variant_rows = RecordBytes::with_capacity_in(strings_at - variants_at, arena.alloc());
    let mut strings = RecordBytes::with_capacity_in(root_at - strings_at, arena.alloc());
    let mut variants = 0usize;
    for owner in owners.iter() {
        let list = &names.tables.enums[owner];
        enum_rows.extend_from_slice(&owner.0.0);
        enum_rows.extend_from_slice(&u32_of(variants, "names variants")?.to_le_bytes());
        enum_rows.extend_from_slice(&u32_of(list.len(), "an enum's variants")?.to_le_bytes());
        for v in list.iter() {
            variant_rows.extend_from_slice(&v.key.0.0);
            variant_rows.extend_from_slice(&u32_of(strings.len(), "names strings")?.to_le_bytes());
            variant_rows.extend_from_slice(&u32_of(v.name.len(), "a variant name")?.to_le_bytes());
            variant_rows.extend_from_slice(&[u8::from(v.record), 0, 0, 0, 0, 0, 0, 0]);
            strings.extend_from_slice(v.name.as_bytes());
        }
        variants += list.len();
    }
    pad(&mut enum_rows)?;
    pad(&mut strings)?;
    let root = names.crate_root.0.write(arena.alloc()).map_err(NamesRecordError::Write)?;
    let failed = failed_section(arena, names)?;

    // Compute exact section offsets and total blob capacity via zero-allocation
    // `ScopeBuilder::encoded_len()`, then stream every module scope directly into `out` reusing a
    // single `scope_buf` (1× peak memory instead of retaining all scopes + separate `blob` + `out`).
    let rows_at = HEADER;
    let blob_at = aligned_end(root_at, root.len(), 1)?;

    let mut failed_start = blob_at;
    let mut max_scope_len = 0usize;
    for m in modules.iter() {
        if let Some(done) = names.done.get(m) {
            let scope_len = done.scope.0.encoded_len();
            // In tests, `Plant::FlipVis` may turn a public binding restricted (+1 vis_key = 32 B).
            #[cfg(test)]
            let scope_len = scope_len.saturating_add(32);
            max_scope_len = max_scope_len.max(scope_len);
            failed_start = aligned_end(failed_start, scope_len, 1)?;
        }
    }

    let out_cap = failed_start.checked_add(failed.len()).filter(|&n| isize::try_from(n).is_ok()).ok_or_else(too_big)?;
    let mut out = RecordBytes::with_capacity_in(out_cap, arena.alloc());
    out.resize(chains_at, 0);
    out.extend_from_slice(&chains);
    out.extend_from_slice(&enum_rows);
    out.extend_from_slice(&variant_rows);
    out.extend_from_slice(&strings);
    out.extend_from_slice(&root);
    pad(&mut out)?;
    if out.len() != blob_at {
        return Err(NamesRecordError::Write(BuildError::Disagrees { table: "names", what: "scope blob offset" }));
    }

    let mut scope_buf = RecordBytes::with_capacity_in(max_scope_len, arena.alloc());
    #[cfg(test)]
    let mut planted_once = false;
    for (idx, m) in modules.iter().enumerate() {
        let (scope_off, scope_len) = match names.done.get(m) {
            Some(done) => {
                let off = out.len().saturating_sub(blob_at);
                #[cfg(test)]
                let written = with alloc = arena.alloc() {
                    write_planted(*m, &done.scope.0, &mut planted_once, &mut scope_buf, &mut out)
                };
                #[cfg(not(test))]
                let written = done.scope.0.write_into(&mut scope_buf, &mut out, arena.alloc());
                let written = written.map_err(NamesRecordError::Write)?;
                pad(&mut out)?;
                (u32_of(off, "names blob")?, u32_of(written, "a module scope")?)
            }
            None => (NONE, 0u32),
        };
        let (chain_first, chain_len) = match names.chains.get(m) {
            Some(chain) => {
                let first = module_chain_at.0[idx];
                let len = u16::try_from(chain.len()).map_err(|_| NamesRecordError::TooBig { what: "a module chain" })?;
                (first, len)
            }
            None => (NONE, 0u16),
        };
        let mut flags = 0u16;
        if names.info(*m).map_or(false, |i| i.no_implicit_prelude) {
            flags |= NO_IMPLICIT_PRELUDE;
        }
        if names.anonymous(*m) {
            flags |= ANONYMOUS;
        }
        let mut row = [0u8; ROW];
        row[0..32].copy_from_slice(&m.0.0);
        row[32..36].copy_from_slice(&scope_off.to_le_bytes());
        row[36..40].copy_from_slice(&scope_len.to_le_bytes());
        row[40..44].copy_from_slice(&chain_first.to_le_bytes());
        row[44..46].copy_from_slice(&chain_len.to_le_bytes());
        row[46..48].copy_from_slice(&flags.to_le_bytes());
        let row_start = rows_at.saturating_add(idx.saturating_mul(ROW));
        if let Some(dst) = out.get_mut(row_start..row_start.saturating_add(ROW)) {
            dst.copy_from_slice(&row);
        }
    }
    let blob_len = out.len().saturating_sub(blob_at);
    pad(&mut out)?;
    let failed_at = out.len();
    out.extend_from_slice(&failed);

    let mut head = [0u8; HEADER];
    head[0..4].copy_from_slice(&MAGIC);
    let fields = [
        (wide(VERSION), "version"),
        (modules.len(), "names modules"),
        (chain_keys, "names chains"),
        (owners.len(), "names enums"),
        (variants, "names variants"),
        (chains_at, "names offsets"),
        (enums_at, "names offsets"),
        (variants_at, "names offsets"),
        (strings_at, "names offsets"),
        (root_at, "names offsets"),
        (root.len(), "the crate root"),
        (blob_at, "names offsets"),
        (blob_len, "names blob"),
        (failed_at, "names offsets"),
        (failed.len(), "names failed calls"),
    ];
    for (i, (n, what)) in fields.into_iter().enumerate() {
        let pos = 4usize.saturating_add(i.saturating_mul(4));
        if let Some(dst) = head.get_mut(pos..pos.saturating_add(4)) {
            dst.copy_from_slice(&u32_of(n, what)?.to_le_bytes());
        }
    }
    if let Some(dst) = head.get_mut(HEADER - 64..HEADER - 32) {
        dst.copy_from_slice(&names.key.0.0);
    }
    if let Some(dst) = head.get_mut(HEADER - 32..HEADER) {
        dst.copy_from_slice(&names.root.0.0);
    }
    if let Some(dst) = out.get_mut(..HEADER) {
        dst.copy_from_slice(&head);
    }
    Ok(out)
}

// The row helpers of a record read in place: this record's and the `CrateScope` exports
// record's (crate::scope_record), one home for both (rule 30).

pub(crate) fn le32(bytes: &[u8], at: usize) -> u32 {
    let mut b = [0u8; 4];
    b.copy_from_slice(&bytes[at..at + 4]);
    u32::from_le_bytes(b)
}

fn le16(bytes: &[u8], at: usize) -> u16 {
    u16::from_le_bytes([bytes[at], bytes[at + 1]])
}

pub(crate) fn key_at(bytes: &[u8], at: usize) -> ItemKey {
    let mut k = [0u8; KEY];
    k.copy_from_slice(&bytes[at..at + KEY]);
    ItemKey(ContentId(k))
}

/// First row whose 32-byte key invalidates binary search in a bounded fixed-width table.
pub(crate) fn unordered_key(rows: &[u8], width: usize) -> Option<usize> {
    (1..rows.len() / width).find(|&i| {
        let at = i * width;
        rows[at - width..at - width + KEY] >= rows[at..at + KEY]
    })
}

/// Binary search of `count` fixed-width rows of `width` bytes at `at` of `bytes`, keyed by their
/// first 32 bytes in strictly increasing order (each reader's `Verified` checked it): the row's
/// index.
pub(crate) fn find_row(bytes: &[u8], at: usize, width: usize, count: usize, key: ItemKey) -> Option<usize> {
    let (mut lo, mut hi) = (0usize, count);
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let row = at + mid * width;
        match bytes[row..row + KEY].cmp(&key.0.0[..]) {
            core::cmp::Ordering::Less => lo = mid + 1,
            core::cmp::Ordering::Greater => hi = mid,
            core::cmp::Ordering::Equal => return Some(mid),
        }
    }
    None
}

/// A variant row's width: key, name at u32 and length u32 into the strings, record u8, pad. The
/// `CrateScope` exports record holds the same rows ([`Variants::from_rows`]).
pub(crate) const VARIANT_ROW_WIDTH: usize = VARIANT_ROW;

/// What a record's header says: the sections' places and counts, checked to lie inside it.
#[derive(Clone, Copy, Debug)]
struct Head {
    key: CrateItemKey,
    root_module: ItemKey,
    modules: usize,
    chain_keys: usize,
    enums: usize,
    variants: usize,
    chains_at: usize,
    enums_at: usize,
    variants_at: usize,
    strings_at: usize,
    root_at: usize,
    root_len: usize,
    blob_at: usize,
    blob_len: usize,
    /// The failed-calls section (version 2).
    failed_at: usize,
    failed_len: usize,
}

impl Head {
    /// Check section bounds and the order of every index used by lazy and full readers.
    fn read(bytes: &[u8]) -> Result<Head, NamesRecordError> {
        if bytes.as_ptr().align_offset(ALIGN) != 0 {
            return Err(NamesRecordError::Unaligned);
        }
        if bytes.len() < HEADER || bytes[..4] != MAGIC || le32(bytes, 4) != VERSION {
            return Err(NamesRecordError::NotThisRecord);
        }
        let f = |i: usize| wide(le32(bytes, 8 + 4 * i));
        let head = Head {
            key: CrateItemKey(key_at(bytes, HEADER - 64).0),
            root_module: key_at(bytes, HEADER - 32),
            modules: f(0),
            chain_keys: f(1),
            enums: f(2),
            variants: f(3),
            chains_at: f(4),
            enums_at: f(5),
            variants_at: f(6),
            strings_at: f(7),
            root_at: f(8),
            root_len: f(9),
            blob_at: f(10),
            blob_len: f(11),
            failed_at: f(12),
            failed_len: f(13),
        };
        let within = |what: &'static str, at: usize, count: usize, width: usize| match count.checked_mul(width).and_then(|len| at.checked_add(len)) {
            Some(end) if end <= bytes.len() => Ok(()),
            Some(_) | None => Err(NamesRecordError::Short { what, at }),
        };
        within("module rows", HEADER, head.modules, ROW)?;
        within("chain keys", head.chains_at, head.chain_keys, KEY)?;
        within("enum rows", head.enums_at, head.enums, ENUM_ROW)?;
        within("variant rows", head.variants_at, head.variants, VARIANT_ROW)?;
        if head.strings_at > head.root_at {
            return Err(NamesRecordError::Short { what: "strings", at: head.strings_at });
        }
        within("strings", head.strings_at, head.root_at - head.strings_at, 1)?;
        within("crate root", head.root_at, head.root_len, 1)?;
        within("blob", head.blob_at, head.blob_len, 1)?;
        within("failed calls", head.failed_at, head.failed_len, 1)?;
        if head.failed_len < ALIGN
            || head.failed_at + head.failed_len != bytes.len()
            || head.failed_at % ALIGN != 0
            || wide(le32(bytes, head.failed_at)).checked_mul(FAILED_ROW).map_or(true, |rows| head.failed_len - ALIGN < rows)
        {
            return Err(NamesRecordError::Short { what: "failed call rows", at: head.failed_at });
        }
        let failed = wide(le32(bytes, head.failed_at));
        for (what, at, count, width) in [
            ("module rows", HEADER, head.modules, ROW),
            ("enum rows", head.enums_at, head.enums, ENUM_ROW),
            ("failed call rows", head.failed_at + ALIGN, failed, FAILED_ROW),
        ] {
            if let Some(row) = unordered_key(&bytes[at..at + count * width], width) {
                return Err(NamesRecordError::OutOfOrder { what, at: at + row * width });
            }
        }
        Ok(head)
    }

    /// Both verification modes check the same rows before handing them to `Variants`.
    fn check_variant(&self, bytes: &[u8], owner: ItemKey, k: usize) -> Result<(), NamesRecordError> {
        // Head::read checked both sections, and the caller bounded k by self.variants.
        let v = self.variants_at + k * VARIANT_ROW;
        if bytes[v + 40] > 1 {
            return Err(NamesRecordError::VariantFlag { owner, at: v + 40 });
        }
        let (at, len) = (wide(le32(bytes, v + 32)), wide(le32(bytes, v + 36)));
        if at.checked_add(len).map_or(true, |end| end > self.root_at - self.strings_at) {
            return Err(NamesRecordError::Short { what: "a variant name", at: v });
        }
        let start = self.strings_at + at;
        core::str::from_utf8(&bytes[start..start + len]).map_err(|error| NamesRecordError::Name { owner, error })?;
        Ok(())
    }
}

/// How a names record's body sections are verified (rule 74).
///
/// - [`CheckMode::Full`]: [`Verified::check`] verified every module scope, enum variant, crate
///   root, and failed call eagerly.
/// - [`CheckMode::Lazy`]: [`Verified::check_header`] verified the header, all section bounds, and
///   the index keys and single `CrateRoot`. Module scopes are verified on first access via
///   [`ScopeView::read`] and recorded in the optional bitmap, and enum variants / failed
///   calls are verified on access.
#[derive(Clone, Copy, Debug)]
enum CheckMode<'m> {
    Full,
    Lazy(&'m [AtomicU64]),
}

/// One bit per row of an immutable record. Only cold misses take a lock. Striping the
/// first reads keeps the bitmap small and free of destructors in bump storage.
pub(crate) fn verify_module<T, E>(
    words: &[AtomicU64],
    index: usize,
    check: impl FnOnce() -> Result<T, E>,
    reopen: impl FnOnce() -> T,
) -> Result<T, E> {
    let Some(word) = words.get(index / 64) else { return check() };
    let bit = 1u64 << (index % 64);
    if word.load(Ordering::Acquire) & bit != 0 {
        return Ok(reopen());
    }
    #[cfg(feature = "parallel")]
    let _guard = {
        use crate::sync_shim::Lock;
        static GATES: [Lock<()>; 128] = [const { Lock::new("scope module validation", ()) }; 128];
        let slot = (core::ptr::from_ref(word).addr() / core::mem::size_of::<AtomicU64>()) ^ index;
        GATES[slot % GATES.len()].lock()
    };
    #[cfg(feature = "parallel")]
    if word.load(Ordering::Acquire) & bit != 0 {
        return Ok(reopen());
    }
    let view = check()?;
    word.fetch_or(bit, Ordering::Release);
    Ok(view)
}

/// Per-module verification bitmap for a lazy names or exports record. Each record
/// has a distinct header magic, so an exact immutable borrow also fixes the row layout
/// and whether the stricter exports-only checks apply.
#[derive(Debug)]
pub struct VerifiedModules<'m, A: Allocator> {
    words: VerificationWords<A>,
    bytes_addr: usize,
    bytes_len: usize,
    key: CrateItemKey,
    _borrow: PhantomData<&'m [u8]>,
}

// Teardown depends on A alone. Keep the record borrow out of the destructor.
struct VerificationWords<A: Allocator> {
    bits: Vec<AtomicU64>,
    alloc: A,
}

impl<A: Allocator> core::fmt::Debug for VerificationWords<A> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Debug::fmt(self.bits.as_slice(), f)
    }
}

impl<A: Allocator> Drop for VerificationWords<A> {
    fn drop(&mut self) {
        // Borrow the original allocator only for this operation. The cache can
        // move between construction and drop, so never retain a handle into it.
        let owner = Erased::new(&self.alloc);
        with alloc = owner.handle() { self.bits.clear_and_free(); }
    }
}

impl<'m, A: Allocator> VerifiedModules<'m, A> {
    pub(crate) fn new(bytes: &'m [u8], key: CrateItemKey, modules: usize, alloc: A) -> Self {
        let count = blaze_ids::bits::words_for(modules);
        let mut words = VerificationWords { bits: Vec::new(), alloc };
        {
            let owner = Erased::new(&words.alloc);
            with alloc = owner.handle() {
                words.bits.reserve_exact(count);
                words.bits.extend_from_iter((0..count).map(|_| AtomicU64::new(0)));
            }
        }
        Self { words, bytes_addr: bytes.as_ptr().addr(), bytes_len: bytes.len(), key, _borrow: PhantomData }
    }

    /// # Safety
    /// Keep these writable words private to the matching record. Only publish a
    /// bit after validating that row's exact scope, module and exports policy.
    pub(crate) unsafe fn for_record(&self, bytes: &[u8], key: CrateItemKey) -> Option<&[AtomicU64]> {
        (self.bytes_addr == bytes.as_ptr().addr() && self.bytes_len == bytes.len() && self.key == key)
            .then_some(self.words.bits.as_slice())
    }
}

/// A names record checked whole ([`Verified::check`]) or header-checked for on-demand verification
/// ([`Verified::check_header`]): the proof every reader takes (rule 74). A `Copy` of a pointer,
/// the header, and its verification mode.
#[derive(Clone, Copy, Debug)]
pub struct Verified<'m> {
    bytes: &'m [u8],
    head: Head,
    mode: CheckMode<'m>,
}

impl<'m> Verified<'m> {
    /// Checks the header, alignment, section bounds, sorted index keys, and crate root,
    /// deferring per-module `ScopeView::read`, enum variant name and flag checks, and failed-call checks until
    /// each accessed entry is read through [`NamesRecord`].
    pub fn check_header(bytes: &'m [u8]) -> Result<Verified<'m>, NamesRecordError> {
        let head = Head::read(bytes)?;
        let root_bytes = head
            .root_at
            .checked_add(head.root_len)
            .and_then(|end| bytes.get(head.root_at..end))
            .ok_or(NamesRecordError::Short { what: "crate root", at: head.root_at })?;
        CrateRootView::read(root_bytes).map_err(NamesRecordError::Root)?;
        Ok(Verified { bytes, head, mode: CheckMode::Lazy(&[]) })
    }

    /// Allocates a zeroed per-module verification bitmap for this proof (empty for a
    /// `Full` proof). Bind it with [`Verified::bind_cache`] so each lazily verified module runs
    /// [`ScopeView::read`] at most once across all workers.
    pub fn new_module_cache<A: Allocator>(self, alloc: A) -> VerifiedModules<'m, A> {
        let modules = match self.mode {
            CheckMode::Full => 0,
            CheckMode::Lazy(_) => self.head.modules,
        };
        VerifiedModules::new(self.bytes, self.head.key, modules, alloc)
    }

    /// Attaches `cache` (made by [`Verified::new_module_cache`] for this same record) to a lazy
    /// proof. Returns `self` unchanged if `self` is already `Full` or if `cache` is for another
    /// record.
    pub fn bind_cache<'s, A: Allocator>(self, cache: &'s VerifiedModules<'m, A>) -> Verified<'s>
    where
        'm: 's,
    {
        let CheckMode::Lazy(_) = self.mode else { return self };
        // SAFETY: for_record checks the still-borrowed allocation, length and key.
        // BZNM's distinct magic fixes the layout. Only try_scope_at publishes these
        // private bits after checking the exact module row and its textual marks.
        let words = unsafe { cache.for_record(self.bytes, self.head.key) };
        let Some(words) = words else { return self };
        Verified { bytes: self.bytes, head: self.head, mode: CheckMode::Lazy(words) }
    }

    /// Allocates and attaches a zeroed per-module verification bitmap in `bump` when `self` is a
    /// lazy proof without a cache yet (reclaimed in bulk when `bump` drops).
    pub fn bind_bump_cache(self, bump: Bump<'m>) -> Verified<'m> {
        match self.mode {
            CheckMode::Lazy([]) if self.head.modules > 0 => {
                let count = blaze_ids::bits::words_for(self.head.modules);
                let slice: &'m [AtomicU64] = Arena::of(bump).put_iter((0..count).map(|_| AtomicU64::new(0)));
                Verified { bytes: self.bytes, head: self.head, mode: CheckMode::Lazy(slice) }
            }
            CheckMode::Full | CheckMode::Lazy(_) => self,
        }
    }

    /// Whether this proof is lazy and has no per-module verification bitmap attached yet.
    pub fn needs_module_cache(self) -> bool {
        matches!(self.mode, CheckMode::Lazy([])) && self.head.modules > 0
    }

    /// `bytes` checked whole as a names record.
    pub fn check(bytes: &'m [u8]) -> Result<Verified<'m>, NamesRecordError> {
        let record = NamesRecord::open(Self::check_header(bytes)?);
        let head = record.head;
        for (i, module) in record.modules().enumerate() {
            let row = HEADER + i * ROW;
            let _ = record.try_scope_at(module, i)?;
            let first = le32(bytes, row + 40);
            if first != NONE {
                let len = usize::from(le16(bytes, row + 44));
                if wide(first).checked_add(len).map_or(true, |end| end > head.chain_keys) {
                    return Err(NamesRecordError::Short { what: "a module's chain", at: row });
                }
            }
        }
        let mut variant_end: usize = 0;
        for i in 0..head.enums {
            let row = head.enums_at + i * ENUM_ROW;
            let owner = key_at(bytes, row);
            let (first, count) = (wide(le32(bytes, row + 32)), wide(le32(bytes, row + 36)));
            if first != variant_end {
                return Err(NamesRecordError::VariantPartition { row: i });
            }
            variant_end = first
                .checked_add(count)
                .filter(|&end| end <= head.variants)
                .ok_or(NamesRecordError::Short { what: "an enum's variant rows", at: row })?;
            for k in first..variant_end {
                head.check_variant(bytes, owner, k)?;
            }
        }
        if variant_end != head.variants {
            return Err(NamesRecordError::VariantPartition { row: head.enums });
        }
        // The refused calls: rows by increasing call key, each path and file a UTF-8 range of
        // the texts, its shape and kind known bytes, and each reason a range of the section:
        // words in UTF-8, or a failure's record, read when asked ([`NamesRecord::failed`],
        // blaze-expand's check of its record).
        let s = &bytes[head.failed_at..head.failed_at + head.failed_len];
        let count = wide(le32(s, 0));
        let texts_at = ALIGN + count * FAILED_ROW;
        let text = |at: usize, len: usize| texts_at.checked_add(at).and_then(|start| Some(start..start.checked_add(len)?)).and_then(|r| s.get(r));
        for i in 0..count {
            let row = ALIGN + i * FAILED_ROW;
            let call = key_at(s, row);
            let path = text(wide(le32(s, row + 32)), wide(le32(s, row + 36)));
            let path = path.ok_or(NamesRecordError::Short { what: "a failed call's path", at: head.failed_at + row })?;
            core::str::from_utf8(path).map_err(|error| NamesRecordError::FailedPath { call, error })?;
            let file = text(wide(le32(s, row + 52)), wide(le32(s, row + 56)));
            let file = file.ok_or(NamesRecordError::Short { what: "a failed call's file", at: head.failed_at + row })?;
            core::str::from_utf8(file).map_err(|error| NamesRecordError::FailedPath { call, error })?;
            // A derive's item name: right after the file's text.
            let on = wide(le32(s, row + 52)).checked_add(wide(le32(s, row + 56))).and_then(|at| text(at, wide(le32(s, row + 60))));
            let on = on.ok_or(NamesRecordError::Short { what: "a failed derive's item name", at: head.failed_at + row })?;
            core::str::from_utf8(on).map_err(|error| NamesRecordError::FailedPath { call, error })?;
            let (record_at, record_len) = (wide(le32(s, row + 40)), wide(le32(s, row + 44)));
            let Some(record) = record_at.checked_add(record_len).and_then(|end| s.get(record_at..end)) else {
                return Err(NamesRecordError::Short { what: "a failed call's record", at: head.failed_at + row });
            };
            match row_flags(le32(s, row + 48)) {
                (_, Some(_), Some(RefusalKind::Failed)) => {}
                (_, Some(_), Some(_)) => {
                    core::str::from_utf8(record).map_err(|error| NamesRecordError::FailedWords { call, error })?;
                }
                (_, None, _) | (_, Some(_), None) => return Err(NamesRecordError::FailedFlags { call }),
            }
        }
        Ok(Verified { bytes, head, mode: CheckMode::Full })
    }

    /// The crate the record is of.
    pub fn key(&self) -> CrateItemKey {
        self.head.key
    }

    /// How many bytes the record is.
    pub fn byte_len(&self) -> usize {
        self.bytes.len()
    }
}

/// One crate's names record, read in place: a `Copy` of the proof's pointer, header, and
/// verification mode. Every answer is a binary search of the bytes; nothing is decoded or kept.
#[derive(Clone, Copy, Debug)]
pub struct NamesRecord<'m> {
    bytes: &'m [u8],
    head: Head,
    mode: CheckMode<'m>,
}

const _: () = assert!(core::mem::size_of::<Option<&NamesRecord<'static>>>() <= 16);

impl<'m> NamesRecord<'m> {
    /// The record the proof is of: O(1), no allocation, nothing read.
    pub fn open(proof: Verified<'m>) -> NamesRecord<'m> {
        NamesRecord { bytes: proof.bytes, head: proof.head, mode: proof.mode }
    }

    pub fn key(&self) -> CrateItemKey {
        self.head.key
    }

    pub fn root_module(&self) -> ItemKey {
        self.head.root_module
    }

    /// Binary search of fixed-width rows of `width` bytes at `at`, keyed by their first 32.
    fn find(&self, at: usize, width: usize, count: usize, key: ItemKey) -> Option<usize> {
        find_row(self.bytes, at, width, count, key)
    }

    /// Every module of the crate by key, in key order: what the cell table
    /// ([`crate::names_cells::table`]) writes a row of each for.
    pub fn modules(&self) -> impl ExactSizeIterator<Item = ItemKey> + 'm {
        let (bytes, count) = (self.bytes, self.head.modules);
        (0..count).map(move |i| key_at(bytes, HEADER + i * ROW))
    }

    /// Index just the chain ranges and local exclusions before folding the module tree.
    #[cfg(feature = "records")]
    pub(crate) fn index_chains(&self, mut visit: impl FnMut(ItemKey, bool, Option<(usize, usize)>)) {
        for (i, module) in self.modules().enumerate() {
            let row = HEADER + i * ROW;
            let excluded = le16(self.bytes, row + 46) & NO_IMPLICIT_PRELUDE != 0;
            visit(module, excluded, self.chain_at(row).map(|(first, chain)| (first, chain.len())));
        }
    }

    /// Walk fixed-width rows directly for the cell tables. The chain's first key
    /// offset identifies shared suffixes within this record only.
    #[cfg(feature = "records")]
    pub(crate) fn each_module(
        &self,
        mut visit: impl FnMut(ItemKey, bool, Option<(usize, &'m [ItemKey])>, Option<ScopeView<'m>>),
    ) -> Result<(), NamesRecordError> {
        for (idx, module) in self.modules().enumerate() {
            let row = HEADER + idx * ROW;
            let anonymous = le16(self.bytes, row + 46) & ANONYMOUS != 0;
            visit(module, anonymous, self.chain_at(row), self.try_scope_at(module, idx)?);
        }
        Ok(())
    }

    /// Every enum of the crate by key, in key order.
    pub fn enums(&self) -> impl ExactSizeIterator<Item = ItemKey> + 'm {
        let (bytes, at, count) = (self.bytes, self.head.enums_at, self.head.enums);
        (0..count).map(move |i| key_at(bytes, at + i * ENUM_ROW))
    }

    /// The module's row: where it starts in the bytes.
    fn row(&self, module: ItemKey) -> Option<usize> {
        self.find(HEADER, ROW, self.head.modules, module).map(|i| HEADER + i * ROW)
    }

    /// The optional scope for [`World`] callers. Use [`Self::try_scope`] to distinguish corruption.
    pub fn scope(&self, module: ItemKey) -> Option<ScopeView<'m>> {
        self.try_scope(module).unwrap_or(None)
    }

    /// Returns `Ok(None)` for an absent module or one recorded without a solved scope.
    pub fn try_scope(&self, module: ItemKey) -> Result<Option<ScopeView<'m>>, NamesRecordError> {
        let Some(idx) = self.find(HEADER, ROW, self.head.modules, module) else { return Ok(None) };
        self.try_scope_at(module, idx)
    }

    fn try_scope_at(&self, module: ItemKey, idx: usize) -> Result<Option<ScopeView<'m>>, NamesRecordError> {
        let bytes: &'m [u8] = self.bytes;
        let row = HEADER + idx * ROW;
        let at = le32(bytes, row + 32);
        let len = wide(le32(bytes, row + 36));
        if at == NONE {
            if len != 0 {
                return Err(NamesRecordError::Short { what: "an absent module scope", at: row + 36 });
            }
            return Ok(None);
        }
        let rel = wide(at);
        if rel.checked_add(len).map_or(true, |end| end > self.head.blob_len) {
            return Err(NamesRecordError::Short { what: "a module scope", at: self.head.blob_at.saturating_add(rel) });
        }
        // Head::read bounded the entire blob within bytes.
        let start = self.head.blob_at + rel;
        let part = bytes.get(start..start + len).ok_or(NamesRecordError::Short { what: "a module scope", at: start })?;
        // SAFETY: Full verified this exact immutable row. Lazy only invokes reopen
        // after acquiring the bit published by a successful read of the same row.
        let reopen = || unsafe { ScopeView::trusted(part) };
        match self.mode {
            CheckMode::Full => Ok(Some(reopen())),
            CheckMode::Lazy(words) => verify_module(words, idx, || {
                let view = ScopeView::read(part).map_err(|error| NamesRecordError::Scope { module, error })?;
                if view.module() != module {
                    return Err(NamesRecordError::NotItsScope { module, found: view.module() });
                }
                let len = view.textual().len();
                if view.marks().any(|mark| wide(mark.len) > len) {
                    return Err(NamesRecordError::Short { what: "a textual prefix", at: start });
                }
                Ok(view)
            }, reopen).map(Some),
        }
    }

    /// The module's chain up to the root, itself first: a slice of the bytes.
    pub fn chain(&self, module: ItemKey) -> Option<&'m [ItemKey]> {
        self.chain_at(self.row(module)?).map(|(_, chain)| chain)
    }

    fn chain_at(&self, row: usize) -> Option<(usize, &'m [ItemKey])> {
        let bytes: &'m [u8] = self.bytes;
        let first = le32(bytes, row + 40);
        if first == NONE {
            return None;
        }
        let first = usize::try_from(first).ok()?;
        let len = usize::from(le16(bytes, row + 44));
        if first.checked_add(len).map_or(true, |end| end > self.head.chain_keys) {
            return None;
        }
        let start = self.head.chains_at.checked_add(first.checked_mul(KEY)?)?;
        let slice = bytes.get(start..start.checked_add(len.checked_mul(KEY)?)?)?;
        let words = blaze_own::pod::must_cast_slice::<u8, [u8; KEY]>(slice);
        Some((first, ItemKey::slice_of(words)))
    }

    pub(crate) fn no_implicit_prelude_here(&self, module: ItemKey) -> bool {
        self.row(module).map_or(false, |row| le16(self.bytes, row + 46) & NO_IMPLICIT_PRELUDE != 0)
    }

    /// Whether `module` or an ancestor is `#[no_implicit_prelude]`.
    pub fn no_implicit_prelude(&self, module: ItemKey) -> bool {
        self.chain(module).map_or(false, |c| c.iter().any(|m| self.no_implicit_prelude_here(*m)))
    }

    /// Whether `module` is a block's module (row flag bit 1).
    pub fn anonymous(&self, module: ItemKey) -> bool {
        self.row(module).map_or(false, |row| le16(self.bytes, row + 46) & ANONYMOUS != 0)
    }

    /// The refused call of this crate under `call` (a [`crate::names::Why::Refused`]'s `call`):
    /// its path, shape, file, whether it is D104's implicit `::std::main`, and why it was
    /// refused, read back equal to the solve's ([`refused_row`]). `None`: no call of this crate
    /// was refused under that key. Found by binary search in place; the path, file and words
    /// are slices of the bytes, and a failure's reason, the one part with a working form, is
    /// decoded into `alloc` (the caller's: the record holds no allocator).
    pub fn failed<'b>(&self, call: ItemKey, alloc: Bump<'b>) -> Result<Option<FailedRow<'b>>, NamesRecordError>
    where
        'm: 'b,
    {
        let bytes: &'m [u8] = self.bytes;
        let s = self
            .head
            .failed_at
            .checked_add(self.head.failed_len)
            .and_then(|end| bytes.get(self.head.failed_at..end))
            .ok_or(NamesRecordError::Short { what: "failed calls", at: self.head.failed_at })?;
        let count = usize::try_from(le32(s, 0)).unwrap_or(usize::MAX);
        let Some(i) = self.find(self.head.failed_at + ALIGN, FAILED_ROW, count, call) else { return Ok(None) };
        let row = ALIGN + i * FAILED_ROW;
        let texts_at = ALIGN + count * FAILED_ROW;
        let text = |what: &'static str, at: usize, len: usize| -> Result<&'m str, NamesRecordError> {
            let slice = texts_at
                .checked_add(at)
                .and_then(|start| Some(start..start.checked_add(len)?))
                .and_then(|r| s.get(r))
                .ok_or(NamesRecordError::Short { what, at: self.head.failed_at + row })?;
            core::str::from_utf8(slice).map_err(|error| NamesRecordError::FailedPath { call, error })
        };
        let path_at = usize::try_from(le32(s, row + 32)).unwrap_or(usize::MAX);
        let path_len = usize::try_from(le32(s, row + 36)).unwrap_or(usize::MAX);
        let file_at = usize::try_from(le32(s, row + 52)).unwrap_or(usize::MAX);
        let file_len = usize::try_from(le32(s, row + 56)).unwrap_or(usize::MAX);
        let on_len = usize::try_from(le32(s, row + 60)).unwrap_or(usize::MAX);
        let on_at = file_at.checked_add(file_len).ok_or(NamesRecordError::Short { what: "a failed derive's item name", at: self.head.failed_at + row })?;
        let path = text("a failed call's path", path_at, path_len)?;
        let file = text("a failed call's file", file_at, file_len)?;
        let on = text("a failed derive's item name", on_at, on_len)?;
        let record_at = usize::try_from(le32(s, row + 40)).unwrap_or(usize::MAX);
        let record_len = usize::try_from(le32(s, row + 44)).unwrap_or(usize::MAX);
        let record = record_at
            .checked_add(record_len)
            .and_then(|end| s.get(record_at..end))
            .ok_or(NamesRecordError::Short { what: "a failed call's record", at: self.head.failed_at + row })?;
        let (implicit, shape, kind) = row_flags(le32(s, row + 48));
        let (Some(shape), Some(kind)) = (shape, kind) else { return Err(NamesRecordError::FailedFlags { call }) };
        let why = match kind {
            RefusalKind::Failed => CallRefusal::Failed(blaze_expand::Failed::read_record(record, alloc).map_err(|error| NamesRecordError::FailedRecord { call, error })?),
            RefusalKind::UnknownCall
            | RefusalKind::NoDefinition
            | RefusalKind::ProcModule
            | RefusalKind::HostRead
            | RefusalKind::ItemAttrs
            | RefusalKind::AttrNotFound
            | RefusalKind::Lex
            | RefusalKind::Builtin
            | RefusalKind::Eager
            | RefusalKind::Expander
            | RefusalKind::NotItems
            | RefusalKind::ForeignDollarCrate
            | RefusalKind::RootsLost
            | RefusalKind::NestedInput
            | RefusalKind::Unnoted => {
                let words: &'m str = core::str::from_utf8(record).map_err(|error| NamesRecordError::FailedWords { call, error })?;
                CallRefusal::Refused { kind, words }
            }
        };
        Ok(Some(FailedRow { call, path, shape, implicit, file, on, why }))
    }

    /// The crate root, viewed in place.
    pub fn crate_root(&self) -> CrateRootView<'m> {
        let bytes: &'m [u8] = self.bytes;
        let part = &bytes[self.head.root_at..self.head.root_at + self.head.root_len];
        // SAFETY: Both `Verified::check` and `Verified::check_header` ran `CrateRootView::read`
        // on exactly these bytes of the same immutable `'m` record, and it returned `Ok`.
        unsafe { CrateRootView::trusted(part) }
    }

    /// An enum's variants, or `None` when `owner` is no enum of this crate.
    pub fn variants(&self, owner: ItemKey) -> Option<Variants<'m>> {
        let i = self.find(self.head.enums_at, ENUM_ROW, self.head.enums, owner)?;
        let row = self.head.enums_at + i * ENUM_ROW;
        let first = usize::try_from(le32(self.bytes, row + 32)).ok()?;
        let count = usize::try_from(le32(self.bytes, row + 36)).ok()?;
        let end_variants = first.checked_add(count)?;
        if end_variants > self.head.variants {
            return None;
        }
        if matches!(self.mode, CheckMode::Lazy(_)) {
            let expected_first = match i.checked_sub(1) {
                None => 0usize,
                Some(prev) => {
                    let prev_row = self.head.enums_at + prev * ENUM_ROW;
                    let prev_first = usize::try_from(le32(self.bytes, prev_row + 32)).ok()?;
                    let prev_count = usize::try_from(le32(self.bytes, prev_row + 36)).ok()?;
                    prev_first.checked_add(prev_count)?
                }
            };
            if first != expected_first {
                return None;
            }
            let expected_end = if i + 1 < self.head.enums {
                let next_row = self.head.enums_at + (i + 1) * ENUM_ROW;
                usize::try_from(le32(self.bytes, next_row + 32)).ok()?
            } else {
                self.head.variants
            };
            if end_variants != expected_end {
                return None;
            }
            for k in first..end_variants {
                if self.head.check_variant(self.bytes, owner, k).is_err() {
                    return None;
                }
            }
        }
        Some(Variants {
            bytes: self.bytes,
            strings_at: self.head.strings_at,
            rows_at: self.head.variants_at.checked_add(first.checked_mul(VARIANT_ROW)?)?,
            count,
        })
    }
}

/// An enum's variants as rows of the record, in declaration order.
#[derive(Clone, Copy, Debug)]
pub struct Variants<'m> {
    bytes: &'m [u8],
    strings_at: usize,
    rows_at: usize,
    count: usize,
}

impl<'m> Variants<'m> {
    /// `count` variant rows ([`VARIANT_ROW_WIDTH`] each) at `rows_at` of `bytes`, their names
    /// ranges of the strings at `strings_at`: another record's run of the same rows (the
    /// `CrateScope` exports record, crate::scope_record). O(1), nothing read.
    pub(crate) fn from_rows(bytes: &'m [u8], strings_at: usize, rows_at: usize, count: usize) -> Variants<'m> {
        Variants { bytes, strings_at, rows_at, count }
    }

    pub fn len(&self) -> usize {
        self.count
    }

    pub fn is_empty(&self) -> bool {
        self.count == 0
    }

    fn rows(&self) -> &'m [[u8; VARIANT_ROW]] {
        let bytes: &'m [u8] = self.bytes;
        blaze_own::pod::must_cast_slice(&bytes[self.rows_at..self.rows_at + self.count * VARIANT_ROW])
    }

    fn name_bytes(&self, row: &[u8; VARIANT_ROW]) -> &'m [u8] {
        let bytes: &'m [u8] = self.bytes;
        let start = self.strings_at + wide(le32(row, 32));
        &bytes[start..start + wide(le32(row, 36))]
    }

    /// Variant `i`.
    pub fn get(&self, i: usize) -> Option<Variant<&'m str>> {
        let row = self.rows().get(i)?;
        let name = core::str::from_utf8(self.name_bytes(row)).ok()?;
        Some(Variant { name, key: key_at(row, 0), record: row[40] != 0 })
    }

    /// Every variant, in declaration order.
    pub fn iter(&self) -> impl ExactSizeIterator<Item = Variant<&'m str>> + 'm {
        crate::scope_record::VariantsOf::Rows(*self).iter()
    }

    /// The variant named `name`, comparing the bytes in place.
    pub fn find(&self, name: &str) -> Option<VariantHit> {
        self.rows().iter().find(|row| self.name_bytes(row) == name.as_bytes()).map(|row| VariantHit {
            key: key_at(row, 0),
            record: row[40] != 0,
        })
    }
}

/// Where a reader gets a crate's names record: through the caller's effect layer (a kept file,
/// the store), 16-aligned, the first time the crate is asked about.
pub trait LoadNames<'a> {
    /// The names record of the crate at `krate` (an index of the keys the reader was given), or
    /// `None` when none is kept.
    fn load(&self, krate: usize) -> Option<&'a [u8]>;

    /// An already-verified [`Verified`] proof for `krate` (rule 74), avoiding redundant
    /// `Verified::check` scans when the caller verified the record once at load time.
    fn load_verified(&self, _krate: usize) -> Option<Verified<'a>> {
        None
    }
}

/// What a reader opened so far: crates and their records' bytes. Nothing else is counted, as
/// nothing is decoded.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct Decoded {
    /// Records opened (crates asked about), each checked once.
    pub crates: usize,
    /// Their bytes.
    pub bytes: usize,
}

/// Names and items both route item keys by eight bytes. A prefix shared by
/// distinct crates cannot identify either, even if a key is listed again later.
pub(crate) struct RecordCrates<'a> {
    keys: Guarded<'a, Vec<CrateItemKey>>,
    by_prefix: Guarded<'a, Map<[u8; 8], Option<usize>>>,
}

impl<'a> RecordCrates<'a> {
    pub(crate) fn new(keys: &[CrateItemKey]) -> Self using alloc: Alloc<'a> {
        let mut by_prefix = guard(Map::with_capacity(keys.len()), alloc);
        for (i, k) in keys.iter().enumerate() {
            let slot = by_prefix.0.entry(k.prefix()).or_insert(Some(i));
            if let Some(prev) = *slot {
                *slot = (keys[prev] == *k).then_some(i);
            }
        }
        Self { keys: guard(Vec::from_slice(keys), alloc), by_prefix }
    }

    pub(crate) fn crate_of(&self, key: ItemKey) -> Option<usize> {
        self.by_prefix.0.get(&key.crate_prefix()).copied().flatten()
    }

    pub(crate) fn key(&self, index: usize) -> CrateItemKey {
        self.keys.0[index]
    }
}

/// The full names of a set of crates, through their names records, each crate's record checked
/// the first time something asks about it (its [`NamesRecord`] kept: one pointer and a header a
/// crate, the only state); every answer after is read in place. The `World` the path walk
/// ([`crate::names::path`]) takes, with the answers of the solved crates' own
/// [`crate::resolve::Names`], for any name type.
pub struct RecordNames<'a, L> {
    crates: RecordCrates<'a>,
    records: Guarded<'a, Vec<OnceCell<Option<NamesRecord<'a>>>>>,
    load: L,
}

impl<'a, L: LoadNames<'a>> RecordNames<'a, L> {
    /// `keys`: each crate by index, as `load` knows them. Nothing is read here; the tables are
    /// sized by the crates, never by their modules.
    pub fn new(keys: &[CrateItemKey], load: L, alloc: Alloc<'a>) -> RecordNames<'a, L> {
        with alloc = alloc {
            Self::build(keys, load)
        }
    }

    fn build(keys: &[CrateItemKey], load: L) -> Self using alloc: Alloc<'a> {
        let crates = RecordCrates::new(keys);
        let mut records = guard(Vec::with_capacity(keys.len()), alloc);
        records.0.extend_from_iter((0..keys.len()).map(|_| OnceCell::new()));
        RecordNames { crates, records, load }
    }

    /// The unique crate whose key `key` (any item of it) begins with.
    pub fn crate_of(&self, key: ItemKey) -> Option<usize> {
        self.crates.crate_of(key)
    }

    /// The crate's record, or None when missing or keyed to another crate.
    /// A failed validation aborts lookup. Use [`Self::try_record`] to handle it.
    pub fn record(&self, krate: usize) -> Option<NamesRecord<'a>> {
        self.cached(krate).copied()
    }

    /// A failed validation leaves the slot empty so a corrected load can succeed.
    pub fn try_record(&self, krate: usize) -> Result<Option<NamesRecord<'a>>, NamesRecordError> {
        Ok(self.try_cached(krate)?.copied())
    }

    fn cached(&self, krate: usize) -> Option<&NamesRecord<'a>> {
        match self.try_cached(krate) {
            Ok(record) => record,
            Err(error) => panic!("the names record of crate {:?} does not check: {error:?}", self.crates.key(krate)),
        }
    }

    fn try_cached(&self, krate: usize) -> Result<Option<&NamesRecord<'a>>, NamesRecordError> {
        let Some(slot) = self.records.0.get(krate) else { return Ok(None) };
        if let Some(record) = slot.get() {
            return Ok(record.as_ref());
        }
        let proof = match self.load.load_verified(krate) {
            Some(proof) => proof,
            None => {
                let Some(bytes) = self.load.load(krate) else { return Ok(slot.get_or_init(|| None).as_ref()) };
                Verified::check(bytes)?
            }
        };
        if proof.key() != self.crates.key(krate) {
            return Ok(None);
        }
        Ok(slot.get_or_init(|| Some(NamesRecord::open(proof))).as_ref())
    }

    /// What was opened so far, summed over the crates.
    pub fn decoded(&self) -> Decoded {
        let mut sum = Decoded::default();
        for record in self.records.0.iter().filter_map(|c| c.get()).flatten() {
            sum.crates += 1;
            sum.bytes = sum.bytes.saturating_add(record.bytes.len());
        }
        sum
    }

    fn of(&self, key: ItemKey) -> Option<&NamesRecord<'a>> {
        self.cached(self.crate_of(key)?)
    }
}

impl<'a, N: Name, L: LoadNames<'a>> World<N> for RecordNames<'a, L> {
    type Scope<'w>
        = ScopeView<'w>
    where
        Self: 'w;
    type Root<'w>
        = CrateRootView<'w>
    where
        Self: 'w;

    fn scope(&self, module: ItemKey) -> Option<ScopeView<'_>> {
        self.of(module)?.scope(module)
    }

    fn chain(&self, module: ItemKey) -> Option<&[ItemKey]> {
        self.of(module)?.chain(module)
    }

    fn root_of(&self, key: ItemKey) -> Option<CrateRootView<'_>> {
        Some(self.of(key)?.crate_root())
    }

    fn root(&self, krate: CrateItemKey) -> Option<CrateRootView<'_>> {
        let index = self.crate_of(ItemKey(krate.0))?;
        if self.crates.key(index) != krate {
            return None;
        }
        Some(self.cached(index)?.crate_root())
    }

    fn variant(&self, owner: ItemKey, name: N) -> Option<Option<VariantHit>> {
        Some(self.of(owner)?.variants(owner)?.find(name.as_ref()))
    }

    fn no_implicit_prelude(&self, module: ItemKey) -> bool {
        self.of(module).map_or(false, |r| r.no_implicit_prelude(module))
    }

    fn anonymous(&self, module: ItemKey) -> bool {
        self.of(module).map_or(false, |r| r.anonymous(module))
    }
}

/// One crate's record alone as a world: a walk through another crate's module stops with
/// `Why::NotRead`. What a job that holds one crate's proof reads (body_types.rs), and the test.
impl<'m, N: Name> World<N> for NamesRecord<'m> {
    type Scope<'w>
        = ScopeView<'w>
    where
        Self: 'w;
    type Root<'w>
        = CrateRootView<'w>
    where
        Self: 'w;

    fn scope(&self, module: ItemKey) -> Option<ScopeView<'_>> {
        NamesRecord::scope(self, module)
    }

    fn chain(&self, module: ItemKey) -> Option<&[ItemKey]> {
        NamesRecord::chain(self, module)
    }

    fn root_of(&self, key: ItemKey) -> Option<CrateRootView<'_>> {
        (key.crate_prefix() == self.head.key.prefix()).then(|| self.crate_root())
    }

    fn root(&self, krate: CrateItemKey) -> Option<CrateRootView<'_>> {
        (krate == self.head.key).then(|| self.crate_root())
    }

    fn variant(&self, owner: ItemKey, name: N) -> Option<Option<VariantHit>> {
        Some(self.variants(owner)?.find(name.as_ref()))
    }

    fn no_implicit_prelude(&self, module: ItemKey) -> bool {
        NamesRecord::no_implicit_prelude(self, module)
    }

    fn anonymous(&self, module: ItemKey) -> bool {
        NamesRecord::anonymous(self, module)
    }
}

#[cfg(test)]
mod sizing_tests {
    use core::fmt::Write as _;

    use blaze_id::{ContentId, CrateItemKey};
    use blaze_surface::Edition;
    use blaze_unit_graph::{Implicit, Prelude, StdIs};

    use super::*;
    use crate::crate_scope::{Ready, resolve_by_records};
    use crate::graph::Sysroot;
    use crate::resolve::{CrateInput, SourceTexts, aligned};
    use crate::task::Serial;

    #[test]
    fn section_sizes_reject_overflow_before_allocation() {
        assert_eq!(record_end(HEADER, 2, ROW), Some(HEADER + 2 * ROW));
        assert_eq!(record_end(1, usize::MAX, 1), None);
        assert_eq!(record_end(0, usize::MAX, ROW), None);
        assert_eq!(aligned_end(HEADER, 1, ENUM_ROW).unwrap(), HEADER + 48);
        assert!(aligned_end(0, wide(u32::MAX), 1).is_err());
    }

    #[test]
    fn module_proofs_are_single_flight_and_local_to_the_record_and_row() {
        let words = [AtomicU64::new(0), AtomicU64::new(0)];
        assert_eq!(verify_module(&words, 0, || Ok::<_, ()>(1), || 2), Ok(1));
        assert_eq!(verify_module(&words, 0, || Ok::<_, ()>(1), || 2), Ok(2));
        assert_eq!(verify_module(&[], 0, || Ok::<_, ()>(1), || 2), Ok(1));
        let checks = AtomicU64::new(0);
        let read = || {
            let check = || {
                checks.fetch_add(1, Ordering::Relaxed);
                Ok::<_, ()>(())
            };
            assert_eq!(verify_module(&words, 63, check, || ()), Ok(()));
        };
        #[cfg(feature = "parallel")]
        std::thread::scope(|workers| {
            for _ in 0..8 {
                workers.spawn(&read);
            }
        });
        read();
        read();
        assert_eq!(checks.load(Ordering::Relaxed), 1);
        assert!(verify_module(&words, 64, || Err(()), || ()).is_err());
        assert!(verify_module(&words, 64, || Err(()), || ()).is_err());
        assert!(verify_module(&[AtomicU64::new(0)], 63, || Err(()), || ()).is_err());
    }

    struct OneFile<'a>(&'a str, &'a str);
    impl<'a> SourceTexts<'a> for OneFile<'a> {
        fn read(&self, krate: usize, path: &str) -> Option<&'a str> {
            (krate == 0 && path == self.0).then_some(self.1)
        }
    }

    fn two_enums<'a>(bump: Bump<'a>) -> (RecordBytes<'a>, Head) {
        let texts = OneFile("/enums/lib.rs", "#![no_core]\npub enum A { X } pub enum B { Y }");
        let input = CrateInput {
            name: "enums",
            key: CrateItemKey(ContentId::of("blaze-scope variant rows test", b"enums")),
            edition: Edition::E2021,
            implicit: Implicit { std: StdIs::Rust, prelude: Prelude::Rust(edition::Edition::Edition2021), proc_macro: false, entry: false },
            root: texts.0,
            shown_from: "/",
            features: &[],
            deps: &[],
            cfg: &[],
            #[cfg(feature = "build-script")]
            script: None,
        };
        let (solved, _) = resolve_by_records(&[input], Sysroot::default(), &texts, &Serial, &Ready::serial(core::time::Duration::from_secs(60)), bump)
            .expect("solve enums");
        let bytes = encode(Arena::of(bump), solved.first().expect("solved crate").names).expect("encode enums");
        let head = Verified::check(aligned(&bytes, bump)).expect("valid enum runs").head;
        assert_eq!((head.enums, head.variants), (2, 2));
        (bytes, head)
    }

    #[test]
    fn record_lookup_never_substitutes_a_crate_with_the_same_prefix() {
        struct OneRecord<'a>(&'a [u8]);
        impl<'a> LoadNames<'a> for OneRecord<'a> {
            fn load(&self, _: usize) -> Option<&'a [u8]> {
                Some(self.0)
            }
        }
        let frame = blaze_mem::Frame::new(blaze_mem::Tag::Nameres).expect("frame");
        let erased = blaze_own::Erased::new(&frame);
        let bump = erased.bump();
        let (bytes, head) = two_enums(bump);
        let record = aligned(&bytes, bump);
        let mut other = head.key;
        other.0.0[31] ^= 1;
        let world = RecordNames::new(&[head.key], OneRecord(record), bump.alloc());
        assert!(World::<&str>::root(&world, head.key).is_some());
        assert!(World::<&str>::root(&world, other).is_none());
        let wrong = RecordNames::new(&[other], OneRecord(record), bump.alloc());
        assert!(matches!(wrong.try_record(0), Ok(None)));
        let corrupt = RecordNames::new(&[head.key], OneRecord(&record[..4]), bump.alloc());
        assert!(matches!(corrupt.try_record(0), Err(NamesRecordError::NotThisRecord)));
        assert_eq!(corrupt.decoded(), Decoded::default());
        let ambiguous = RecordNames::new(&[head.key, other, head.key], OneRecord(record), bump.alloc());
        assert_eq!(ambiguous.crate_of(head.root_module), None);
    }

    #[test]
    fn lazy_scope_distinguishes_corruption_from_absence() -> Result<(), NamesRecordError> {
        let bump = crate::tests::SyncFrame::leaked();
        let (bytes, head) = two_enums(bump);
        let mut corrupt = bytes.to_vec();
        let root = find_row(&bytes, HEADER, ROW, head.modules, head.root_module)
            .ok_or(NamesRecordError::Short { what: "root module row", at: HEADER })?;
        let start = head.blob_at + wide(le32(&bytes, HEADER + root * ROW + 32));
        let magic = corrupt.get_mut(start).ok_or(NamesRecordError::Short { what: "a module scope", at: start })?;
        *magic ^= 1;
        let corrupt = aligned(&corrupt, bump);
        let lazy = NamesRecord::open(Verified::check_header(corrupt)?.bind_bump_cache(bump));
        let absent = ItemKey(ContentId::of("blaze-scope missing module", b"absent"));
        assert!(matches!(lazy.try_scope(absent), Ok(None)));
        for _ in 0..2 {
            assert!(matches!(lazy.try_scope(head.root_module), Err(NamesRecordError::Scope { module, .. }) if module == head.root_module));
        }
        assert!(matches!(Verified::check(corrupt), Err(NamesRecordError::Scope { module, .. }) if module == head.root_module));
        #[cfg(feature = "records")]
        {
            use crate::names_cells::{CellsError, NameCell, seen_by_record};
            let cell = NameCell::Module { module: head.root_module };
            assert!(matches!(seen_by_record(&lazy, None, &[], cell), Err(CellsError::Names(NamesRecordError::Scope { .. }))));
        }
        Ok(())
    }

    #[test]
    fn absent_scope_requires_zero_length() -> Result<(), NamesRecordError> {
        let bump = crate::tests::SyncFrame::leaked();
        let (mut bytes, head) = two_enums(bump);
        let root = find_row(&bytes, HEADER, ROW, head.modules, head.root_module)
            .ok_or(NamesRecordError::Short { what: "root module row", at: HEADER })?;
        let offset = HEADER + root * ROW + 32;
        let length = offset + 4;
        assert_ne!(le32(&bytes, length), 0);
        bytes
            .get_mut(offset..length)
            .ok_or(NamesRecordError::Short { what: "scope offset", at: offset })?
            .copy_from_slice(&NONE.to_le_bytes());
        let corrupt = aligned(&bytes, bump);
        let lazy = NamesRecord::open(Verified::check_header(corrupt)?);
        assert!(matches!(lazy.try_scope(head.root_module), Err(NamesRecordError::Short { at, .. }) if at == length));
        assert!(matches!(Verified::check(corrupt), Err(NamesRecordError::Short { at, .. }) if at == length));
        #[cfg(feature = "records")]
        {
            use crate::names_cells::{try_mod_exports_digest, try_mod_names_digest};
            assert!(matches!(try_mod_names_digest(&lazy, head.root_module), Err(NamesRecordError::Short { at, .. }) if at == length));
            assert!(matches!(try_mod_exports_digest(&lazy, head.root_module), Err(NamesRecordError::Short { at, .. }) if at == length));
        }

        bytes.get_mut(length..length + 4).ok_or(NamesRecordError::Short { what: "scope length", at: length })?.fill(0);
        let absent = NamesRecord::open(Verified::check(aligned(&bytes, bump))?);
        assert!(matches!(absent.try_scope(head.root_module), Ok(None)));
        Ok(())
    }

    #[test]
    fn lazy_and_full_readers_reject_duplicate_index_keys() {
        let frame = blaze_mem::Frame::new(blaze_mem::Tag::Nameres).expect("frame");
        let erased = blaze_own::Erased::new(&frame);
        let bump = erased.bump();
        let (bytes, head) = two_enums(bump);
        let mut corrupt = bytes.to_vec();
        let second = head.enums_at + ENUM_ROW;
        corrupt.copy_within(head.enums_at..head.enums_at + KEY, second);
        let corrupt = aligned(&corrupt, bump);
        assert!(matches!(Verified::check_header(corrupt), Err(NamesRecordError::OutOfOrder { at, .. }) if at == second));
        assert!(matches!(Verified::check(corrupt), Err(NamesRecordError::OutOfOrder { at, .. }) if at == second));
    }

    #[test]
    fn enum_runs_cannot_overlap_or_leave_gaps() {
        let frame = blaze_mem::Frame::new(blaze_mem::Tag::Nameres).expect("frame");
        let erased = blaze_own::Erased::new(&frame);
        let bump = erased.bump();
        let (mut bytes, head) = two_enums(bump);
        let first_owner = key_at(&bytes, head.enums_at);
        let second_owner = key_at(&bytes, head.enums_at + ENUM_ROW);
        let second = head.enums_at + ENUM_ROW;
        // The encoder orders owners by key. Both runs have one row.
        for (field, row, rejected_owner) in [
            (second + 32, 1, second_owner),
            (head.enums_at + 36, 1, first_owner),
            (second + 36, 2, second_owner),
        ] {
            let original = le32(&bytes, field);
            bytes[field..field + 4].copy_from_slice(&0u32.to_le_bytes());
            let corrupt = aligned(&bytes, bump);
            assert!(matches!(Verified::check(corrupt), Err(NamesRecordError::VariantPartition { row: at }) if at == row));
            let lazy = NamesRecord::open(Verified::check_header(corrupt).expect("valid header"));
            assert!(lazy.variants(rejected_owner).is_none());
            bytes[field..field + 4].copy_from_slice(&original.to_le_bytes());
        }
    }

    #[test]
    fn full_and_lazy_reads_reject_non_boolean_variant_flags() {
        let frame = blaze_mem::Frame::new(blaze_mem::Tag::Nameres).expect("frame");
        let erased = blaze_own::Erased::new(&frame);
        let bump = erased.bump();
        let (mut bytes, head) = two_enums(bump);
        let owner = key_at(&bytes, head.enums_at);
        let flag = head.variants_at + 40;
        bytes[flag] = 2;
        let corrupt = aligned(&bytes, bump);
        assert!(matches!(Verified::check(corrupt), Err(NamesRecordError::VariantFlag { owner: key, at }) if key == owner && at == flag));
        let lazy = NamesRecord::open(Verified::check_header(corrupt).expect("valid header"));
        assert!(lazy.variants(owner).is_none());
        let unaffected = lazy.variants(key_at(corrupt, head.enums_at + ENUM_ROW)).expect("unaffected enum");
        let mut variants = unaffected.iter();
        assert_eq!(variants.len(), 1);
        assert_eq!(variants.next().map(|v| v.key), unaffected.get(0).map(|v| v.key));
        assert_eq!(variants.len(), 0);
        assert!(variants.next().is_none());
        assert!(unaffected.get(usize::MAX).is_none());
    }

    /// Deep nested module chains deduplicate via suffix sharing: `chains` and `chain_places`
    /// must size from the deduplicated chain output rather than the quadratic pre-dedup sum
    /// `D * (D + 1) / 2`.
    #[test]
    fn deep_module_chains_size_by_deduplicated_output() {
        const DEPTH: usize = 48;
        let mut src = std::string::String::with_capacity(4096);
        src.push_str("#![no_core]\n");
        for i in 0..DEPTH {
            if i == DEPTH / 2 {
                src.push_str("#[no_implicit_prelude]\n");
            }
            let _ = writeln!(src, "pub mod m{i} {{");
        }
        src.push_str("pub struct Leaf;\n");
        for _ in 0..DEPTH {
            src.push_str("}\n");
        }
        let texts = OneFile("/deep/lib.rs", src.as_str());
        let implicit = Implicit { std: StdIs::Rust, prelude: Prelude::Rust(edition::Edition::Edition2021), proc_macro: false, entry: false };
        let input = CrateInput {
            name: "deep_chains",
            key: CrateItemKey(ContentId::of("blaze-scope deep chains test", b"deep_chains")),
            edition: Edition::E2021,
            implicit,
            root: "/deep/lib.rs",
            shown_from: "/",
            features: &[],
            deps: &[],
            cfg: &[],
            #[cfg(feature = "build-script")]
            script: None,
        };
        let solve_frame = blaze_mem::Frame::new(blaze_mem::Tag::Nameres).expect("solve frame");
        let solve_erased = blaze_own::Erased::new(&solve_frame);
        let (solved, _) = resolve_by_records(&[input], Sysroot::default(), &texts, &Serial, &Ready::serial(core::time::Duration::from_secs(60)), solve_erased.bump())
            .expect("solve deep chain crate");
        let krate = solved.first().expect("solved crate").names;

        let pre_dedup_keys: usize = krate.chains.values().map(|c| c.len()).sum();
        assert!(pre_dedup_keys > DEPTH * DEPTH / 2, "pre-dedup sum should be quadratic (got {pre_dedup_keys})");
        let deepest = krate.chains.values().max_by_key(|c| c.len()).expect("leaf").as_slice();
        assert_eq!(deepest.len(), DEPTH + 1);
        for (i, key) in deepest.iter().enumerate() {
            let chain = krate.chains.get(key).expect("ancestor").as_slice();
            assert!(core::ptr::eq(chain, &deepest[i..]), "solve copied an ancestor suffix at {i}");
        }

        let enc_frame = blaze_mem::Frame::with_reserve(2 << 20, blaze_mem::Tag::Nameres).expect("encode frame");
        let enc_erased = blaze_own::Erased::new(&enc_frame);
        let enc_bump = enc_erased.bump();
        let bytes = encode(blaze_own::Arena::of(enc_bump), krate).expect("encode deep chains names record");
        let proof = Verified::check(aligned(&bytes, enc_bump)).expect("verify deep chains names record");
        assert_eq!(proof.head.chain_keys, DEPTH + 1, "chains must deduplicate to the single longest chain");
        assert!(
            proof.head.chain_keys * 10 < pre_dedup_keys,
            "deduplicated chain keys ({}) must be far smaller than pre-dedup sum ({pre_dedup_keys})",
            proof.head.chain_keys
        );
        // Pre-dedup reservation would have reserved `pre_dedup_keys * 2` HashMap slots (~64 KiB+)
        // plus `pre_dedup_keys * 32` chain bytes (~40 KiB) on top of everything else; verify
        // peak stayed tight and abandonment stayed small.
        assert!(
            enc_frame.abandoned().bytes < u64::try_from(bytes.len()).unwrap_or(u64::MAX),
            "deep chain encode abandoned {} bytes for a {}-byte record (peak {})",
            enc_frame.abandoned().bytes,
            bytes.len(),
            enc_frame.peak()
        );
        #[cfg(feature = "records")]
        {
            use crate::names_cells::{InterfaceCell, NameCell, interface_table, mod_exports_digest, mod_names_digest, seen_by_record, seen_in, table};
            let record = NamesRecord::open(proof);
            let cells = table(&record, None, &[], enc_bump.alloc()).expect("cells");
            let interface = interface_table(&record, None, enc_bump.alloc()).expect("interface");
            for module in record.modules() {
                let cell = NameCell::Module { module };
                assert_eq!(seen_in(&cells, cell.key()).expect("cell"), seen_by_record(&record, None, &[], cell).expect("record"));
                assert_eq!(seen_in(&interface, InterfaceCell::ModNames { module }.key()).expect("names"), mod_names_digest(&record, module));
                assert_eq!(seen_in(&interface, InterfaceCell::ModExports { module }.key()).expect("exports"), mod_exports_digest(&record, module));
            }
        }
    }

    /// Modules with many macro-generated `#[macro_export]` definitions and long (>200-byte)
    /// binding/error names must size `blob` from exact serialized scope lengths without
    /// reallocating `blob` on the bump allocator.
    #[test]
    fn macro_exports_and_long_names_do_not_reallocate_blob() {
        let long_prefix = "very_long_module_scope_identifier_prefix_".repeat(6);
        assert!(long_prefix.len() > 240);
        let mut src = std::string::String::with_capacity(64 << 10);
        src.push_str("#![no_core]\n#[macro_export]\nmacro_rules! emit_exported { ($name:ident) => { #[macro_export] macro_rules! $name { () => {} } }; }\n");
        for m in 0..8usize {
            let _ = writeln!(src, "pub mod sub_{m} {{");
            for i in 0..16usize {
                let _ = writeln!(src, "    crate::emit_exported!({long_prefix}mac_{m}_{i});");
                let _ = writeln!(src, "    pub struct {long_prefix}Ty_{m}_{i};");
            }
            let _ = writeln!(src, "    use nonexistent::{long_prefix}Missing_{m};");
            src.push_str("}\n");
        }
        let texts = OneFile("/long_blob/lib.rs", src.as_str());
        let implicit = Implicit { std: StdIs::Rust, prelude: Prelude::Rust(edition::Edition::Edition2021), proc_macro: false, entry: false };
        let input = CrateInput {
            name: "long_blob_crate",
            key: CrateItemKey(ContentId::of("blaze-scope long blob test", b"long_blob_crate")),
            edition: Edition::E2021,
            implicit,
            root: "/long_blob/lib.rs",
            shown_from: "/",
            features: &[],
            deps: &[],
            cfg: &[],
            #[cfg(feature = "build-script")]
            script: None,
        };
        let solve_frame = blaze_mem::Frame::new(blaze_mem::Tag::Nameres).expect("solve frame");
        let solve_erased = blaze_own::Erased::new(&solve_frame);
        let (solved, _) = resolve_by_records(&[input], Sysroot::default(), &texts, &Serial, &Ready::serial(core::time::Duration::from_secs(60)), solve_erased.bump())
            .expect("solve long blob crate");
        let krate = solved.first().expect("solved crate").names;

        let total_macro_exports: usize = krate.done.values().map(|d| d.scope.0.macro_exports.len()).sum();
        assert_eq!(total_macro_exports, 8 * 16, "all macro-generated #[macro_export] entries must populate scope.macro_exports");

        let enc_frame = blaze_mem::Frame::with_reserve(16 << 20, blaze_mem::Tag::Nameres).expect("encode frame");
        let enc_erased = blaze_own::Erased::new(&enc_frame);
        let enc_bump = enc_erased.bump();
        let bytes = encode(blaze_own::Arena::of(enc_bump), krate).expect("encode long blob names record");
        let proof = Verified::check(aligned(&bytes, enc_bump)).expect("verify long blob names record");
        assert!(proof.head.blob_len > 60_000, "blob must be substantial with long names and macro_exports (got {})", proof.head.blob_len);
        // `blob` itself never reallocates (exact sum of written scope lengths); only internal
        // `ScopeBuilder::write` small temporaries may grow inside `write()`.
        assert!(
            enc_frame.abandoned().bytes < u64::try_from(proof.head.blob_len).unwrap_or(u64::MAX),
            "encode abandoned {} bytes for a {}-byte blob (peak {})",
            enc_frame.abandoned().bytes,
            proof.head.blob_len,
            enc_frame.peak()
        );
    }

    /// A broom-shaped module tree (long shared trunk + many leaf modules) previously inserted
    /// `O(leaves * depth)` prefix/suffix slices into `chain_places` and rehashed on the bump
    /// frame. Pre-populating `chain_places` with only the `chain_order.len()` queryable module
    /// chains keeps `chain_places` O(modules) with zero rehashes while decoding every module's
    /// chain identically.
    #[test]
    fn broom_tree_trunk_and_many_leaves_do_not_rehash_chain_places() {
        const TRUNK: usize = 48;
        const LEAVES: usize = 200;
        let mut src = std::string::String::with_capacity(16 << 10);
        src.push_str("#![no_core]\n");
        for i in 0..TRUNK {
            let _ = writeln!(src, "pub mod t{i} {{");
        }
        for l in 0..LEAVES {
            let _ = writeln!(src, "pub mod leaf_{l} {{ pub struct L; }}");
        }
        for _ in 0..TRUNK {
            src.push_str("}\n");
        }
        let texts = OneFile("/broom/lib.rs", src.as_str());
        let implicit = Implicit { std: StdIs::Rust, prelude: Prelude::Rust(edition::Edition::Edition2021), proc_macro: false, entry: false };
        let input = CrateInput {
            name: "broom_tree",
            key: CrateItemKey(ContentId::of("blaze-scope broom tree test", b"broom_tree")),
            edition: Edition::E2021,
            implicit,
            root: "/broom/lib.rs",
            shown_from: "/",
            features: &[],
            deps: &[],
            cfg: &[],
            #[cfg(feature = "build-script")]
            script: None,
        };
        let solve_frame = blaze_mem::Frame::new(blaze_mem::Tag::Nameres).expect("solve frame");
        let solve_erased = blaze_own::Erased::new(&solve_frame);
        let (solved, _) = resolve_by_records(&[input], Sysroot::default(), &texts, &Serial, &Ready::serial(core::time::Duration::from_secs(60)), solve_erased.bump())
            .expect("solve broom tree crate");
        let krate = solved.first().expect("solved crate").names;
        assert_eq!(krate.chains.len(), 1 + TRUNK + LEAVES);

        let enc_frame = blaze_mem::Frame::with_reserve(8 << 20, blaze_mem::Tag::Nameres).expect("encode frame");
        let enc_erased = blaze_own::Erased::new(&enc_frame);
        let enc_bump = enc_erased.bump();
        let bytes = encode(blaze_own::Arena::of(enc_bump), krate).expect("encode broom tree names record");
        // Without filtering `chain_places` to queryable module chains, ~200 * 48 = 9,600+ entries
        // would force multiple rehashes abandoning hundreds of KiB on the bump frame.
        assert!(
            enc_frame.abandoned().bytes < u64::try_from(bytes.len() / 2).unwrap_or(u64::MAX),
            "broom tree encode abandoned {} bytes for a {}-byte record (peak {})",
            enc_frame.abandoned().bytes,
            bytes.len(),
            enc_frame.peak()
        );
        let proof = Verified::check(aligned(&bytes, enc_bump)).expect("verify broom tree names record");
        let record = NamesRecord::open(proof);
        for (module, expected) in krate.chains.iter() {
            assert_eq!(record.chain(*module), Some(expected.as_slice()), "decoded chain must match solve");
        }
    }
}
