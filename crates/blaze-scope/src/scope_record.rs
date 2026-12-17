//! A crate's `CrateScope` record, read in place (bottom.md section 6, "Per-crate entry"; D114
//! rule 1, a record is its own index; rule 74, verify once).
//!
//! A dependent reads of a dependency exactly what [`crate::resolve`]'s `Built` serves: its key,
//! root module, edition and proc-macro key; a module's finished scope and chain; an enum's
//! variants; a macro's source; and `reaches`, every other crate its scopes name an item of. The
//! record is laid out so that each of those is a binary search of fixed-width rows of the
//! mapped bytes: nothing is decoded, copied or allocated to open it or to answer from it.
//!
//! The bytes (integers little-endian; every section starts at a multiple of 16 after the one
//! before it, the gap zero):
//! - a 192-byte header: `BZCS`, version u32, crate key, root key, edition u8, has-proc u8,
//!   errored u8 ([`ERRORED`]), inner u8, the proc key (zeros without), the crate's name (at
//!   u32 and length u32 into the strings), then for each of the nine sections below its count
//!   u32 (bytes for strings, blob and declarations) and its offset u32; zeros to 192;
//! - reaches: crate keys, strictly increasing;
//! - module rows, 64 bytes, strictly increasing by key: key, scope at u32 into the blob (each
//!   scope where the one before ends, rounded up to 16) and length u32, first chain key u32
//!   (`u32::MAX`: no chain), chain length u32 and export Bloom mask u128;
//! - chain keys, 32 bytes each: each module's run right after the one before it;
//! - enum rows, 40 bytes, strictly increasing by owner: owner, first variant u32, count u32;
//! - variant rows, 48 bytes, the names record's form (one reader for both,
//!   [`crate::names_record::Variants`]): key, name at u32 and length u32, record u8, 7 zeros;
//! - macro rows, 128 bytes, strictly increasing by definition: definition, module, name at u32
//!   and length u32, the body's first and second texts (at u32, length u32; (0, 0) unused),
//!   export u8, local-inner u8, body tag u8 (0 `macro_rules!`, 1 a 2.0 `macro`, 2 a builtin
//!   function, 3 a builtin attribute, 4 a proc macro, 5 a builtin derive), extra u8 (a 2.0
//!   macro's has-params, a call shape, a proc-macro kind; else 0), has-dollar-crate u8 (0 or 1),
//!   macro effect u8, 2 zeros, dollar-crate 32 bytes (zeros without);
//! - the strings: the name, variant names and macro texts, each range checked UTF-8 once;
//! - the blob: each module's blaze-surface `ModuleScope` record;
//! - public declarations ([`crate::public_api`]), empty in an inner or error record.
//!
//! Sorted rows and a binary search, not a hash table: no seed and no machine in the bytes (rule
//! 25: the bytes are a function of the content alone, so two builders of one key write equal
//! bytes), no hash an attacker can collide in a record another builder wrote, and a lookup is
//! log2(rows) compares of 32 bytes on the pages the search touches (11 for a crate of 2,000
//! modules), against which a hash's one probe saves nothing a solve can see. Every byte has the
//! one writer's value, and [`Verified::check`] refuses any other arrangement (a pad not zero, a
//! section not where the one before ends, a row out of order, a range a byte long too many).
//!
//! [`Verified::check`] checks the entire record without allocation. [`Verified::check_header`]
//! checks the header, crate name and module index up front. [`DepRecord::open`] of either proof is
//! O(1). An exports record's scopes carry no textual scope and no marks (another crate reads a
//! module's names, never its `macro_rules!` order: crate_scope.rs `write_records_in`), and the check
//! refuses one that does, so [`ExportsScope`] answers those reads empty exactly as the scope does.

#![blaze::sans_io]

use core::marker::PhantomData;
use core::sync::atomic::AtomicU64;

use blaze_id::{ContentId, CrateItemKey, ItemKey};
use blaze_own::blaze_int::idx;
use blaze_own::{Alloc, Arena, Bump};
use blaze_own::cap::Vec;
use blaze_surface::{
    Binding, BuildError, CallShape, Edition, GlobEdge, Globs, Namespace, ProcKind, RecordBytes, ScopeBuilder, ScopeEntry, ScopeError, ScopeView, TextualDef,
};

use crate::crate_scope::RecordRead;
use crate::facts::Name;
use crate::guarded::{GuardedVec, dedup_sorted, guard};
use crate::names::{VariantHit, variant_in};
use crate::names_record::{VARIANT_ROW_WIDTH, Variants, VerifiedModules, find_row, key_at, le32, record_end, verify_module};
use crate::resolve::ResolveOpts;
use crate::task::{MacroBody, MacroSrc, Par, Scratch, Variant};

pub const MAGIC: [u8; 4] = *b"BZCS";
// 2: a body block holding a statement-position macro call is a block module
// (macro-block-modules-1, 2026-11-16): block ordinals and made modules change.
// 3: a built-in derive is its own macro body (tag 5) with its `attributes(..)` text
// (names-attr-4); a version-2 record is refused (`NotThisRecord`) and the crate solved again.
// 4: a written `self`/`super` and `pub(self)`/`pub(super)`/private in a block's module count
// from the module around the body (super-in-block-1, 2026-11-16): block modules' scopes change.
// 5: read in place (2026-11-21): a fixed header of section offsets, fixed-width sorted rows and
// one strings section in place of the length-prefixed stream; a version-4 record is refused
// (`NotThisRecord`), so every home solves each crate once more and writes this form.
// 6: macro rows keep `dollar_crate` (token-mark-3: `has_dollar_crate` u8 + 32-byte `CrateItemKey`,
// `MACRO_ROW` = 128 bytes); a version-5 record is refused (`NotThisRecord`).
// 7: `MacroShapes` bit 3 marks Macros 2.0 (`pub macro`) definitions (excluded from the
// `#[macro_use]` prelude); a version-6 record is refused (`NotThisRecord`).
// 8: crate-level `#![recursion_limit = "N"]` raises macro expansion depth past 128; a version-7
// record is refused (`NotThisRecord`).
// 9: expansion `OriginColumn`s retain innermost `Transparency::Transparent` `TextMark`s for
// edition tracking (e.g. edition-2021 proc-macros invoked from edition-2024 crates); a version-8
// record is refused (`NotThisRecord`).
// 10: expansion `OriginColumn` `TextMark`s widen from 76 to 84 bytes (`hygiene: u64` for
// recursive `macro_rules!` local hygiene) and `expansion_records::RECORD_FORM` bumps 2 -> 3; a
// version-9 record is refused (`NotThisRecord`).
// 11: D189 persists each macro row's `MacroEffect` (`0..=3`: bit 0 = `emits_surface`, bit 1 =
// `binds_at_top`) in byte 93 of `MACRO_ROW` (zero row growth); a version-10 record is refused
// (`NotThisRecord`).
// 12: Goldilocks 3-grain widens `MODULE_ROW` from 48 to 64 bytes to store each module's canonical
// 128-bit `export_bloom: u128` at bytes `48..64`, verified in `check()`, for O(1) zero-fault
// `DepRecord::may_export` / `module_export_bloom`; a version-11 record is refused (`NotThisRecord`).
// 13: public declarations follow the aligned module blob. The last section descriptor fits
// in the old header padding. Byte 75 distinguishes inner records even without textual scopes.
// 14: generated block modules are anonymous by origin and never bind a name in their parent.
// Textual marks also retain body boundaries.
pub const VERSION: u32 = 14;
pub(crate) const ALIGN: usize = blaze_format::ALIGN;
/// The errored flag of an error crate's record (crate_scope.rs `error_record`); 0 in any other.
pub(crate) const ERRORED: u8 = 1;
/// Where the errored flag sits: magic, version, crate key, root key, edition, has-proc.
pub(crate) const ERRORED_AT: usize = 4 + 4 + 32 + 32 + 1 + 1;

const HEADER: usize = 192;
const KEY: usize = 32;
const NONE: u32 = u32::MAX;
const EDITION_AT: usize = 72;
const HAS_PROC_AT: usize = 73;
const INNER_AT: usize = 75;
const PROC_AT: usize = 76;
const NAME_AT: usize = 108;
const SECTIONS_AT: usize = 116;
const MODULE_ROW: usize = 64;
const ENUM_ROW: usize = 40;
const VARIANT_ROW: usize = VARIANT_ROW_WIDTH;
const MACRO_ROW: usize = 128;

const REACHES: usize = 0;
const MODULES: usize = 1;
const CHAINS: usize = 2;
const ENUMS: usize = 3;
const VARIANTS: usize = 4;
const MACROS: usize = 5;
const STRINGS: usize = 6;
const BLOB: usize = 7;
const DECLARATIONS: usize = 8;
const SECTION_COUNT: usize = 9;
/// The sections after the header, in their order in the bytes: what a refusal names each, and
/// its row's width (1: bytes).
const SECTIONS: [(&str, usize); SECTION_COUNT] = [
    ("reaches", KEY),
    ("module rows", MODULE_ROW),
    ("chain keys", KEY),
    ("enum rows", ENUM_ROW),
    ("variant rows", VARIANT_ROW),
    ("macro rows", MACRO_ROW),
    ("strings", 1),
    ("blob", 1),
    ("declarations", 1),
];

/// The field of section `i`'s count; its offset is the next four bytes.
const fn field_of(section: usize) -> usize {
    SECTIONS_AT + 8 * section
}

// ---------------------------------------------------------------------------------------------
// Writing.

pub(crate) struct Encoded<'b> {
    pub(crate) bytes: RecordBytes<'b>,
    pub(crate) bloom: u128,
}

type Halves<'b> = (Option<Encoded<'b>>, Option<Encoded<'b>>);
type Builder<'s> = &'s ScopeBuilder<'s, &'s str>;

pub(crate) fn parallel_encoding<'b>(opts: &ResolveOpts<'b>, modules: usize) -> Option<Bump<'b>> {
    opts.parallel_bump.filter(|_| cfg!(feature = "parallel") && opts.par_workers > 1 && modules >= 16)
}

/// Sorting bindings and globs changes neither membership nor their bitwise OR. The three
/// refused tags read by ScopeView::refused are precisely the encodings of ScopeError::Refused.
fn encoded<'b>(key: ItemKey, scope: Builder<'_>, bytes: RecordBytes<'b>) -> Encoded<'b> {
    let bloom = export_bloom(
        key,
        scope.errors.iter().any(|e| matches!(e, ScopeError::Refused { .. })),
        scope.globs.iter().copied(),
        scope.bindings.iter().copied(),
        scope.macro_exports.iter().copied(),
    );
    Encoded { bytes, bloom }
}

/// Inputs and results are in module-key order, exports first in each pair. As in the serial
/// writer, report an inner error before an exports error from the same module.
pub(crate) fn encode_modules<'b, P: Par>(
    inputs: &[(ItemKey, Option<Builder<'_>>, Option<Builder<'_>>)],
    par: &P,
    opts: &ResolveOpts<'b>,
    alloc: Alloc<'b>,
) -> Result<GuardedVec<'b, Halves<'b>>, BuildError> {
    let mut out = GuardedVec::with_capacity_in(inputs.len(), alloc);
    if let Some(shared) = parallel_encoding(opts, inputs.len()) {
        // Capture only the frozen input slice, par and the shared capability. write_into reads
        // the builders' slices without using their backing allocators. The coordinator alone
        // grows the result vectors, and only finished bytes survive each worker's scratch.
        let mut results = GuardedVec::with_capacity_in(inputs.len(), alloc);
        par.map(inputs.len(), |i| {
            let (key, exports, inner) = inputs[i];
            Scratch::run(&|work| par.call_scratch(work), Arena::of(shared), |arena| {
                let mut buf = RecordBytes::new_in(arena.alloc());
                let mut encode = |scope: Builder<'_>| -> Result<_, BuildError> {
                    let mut bytes = RecordBytes::new_in(shared.alloc());
                    scope.write_into(&mut buf, &mut bytes, arena.alloc())?;
                    Ok(encoded(key, scope, bytes))
                };
                let inner = inner.map(&mut encode).transpose()?;
                Ok::<_, BuildError>((exports.map(encode).transpose()?, inner))
            })
        }, &mut results);
        for result in results {
            out.push(result?);
        }
    } else {
        for &(key, exports, inner) in inputs {
            let encode = |scope: Builder<'_>| scope.write(alloc).map(|bytes| encoded(key, scope, bytes));
            let inner = inner.map(encode).transpose()?;
            out.push((exports.map(encode).transpose()?, inner));
        }
    }
    Ok(out)
}

/// One module of a record: its key, its `ModuleScope` record's bytes, and its chain up to the
/// crate's root (itself first) when it has one.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Module<'p> {
    pub(crate) key: ItemKey,
    pub(crate) scope: &'p [u8],
    pub(crate) chain: Option<&'p [ItemKey]>,
}

/// What one `CrateScope` record holds. The tables in any order: [`write`] sorts them, so the
/// bytes are a function of the content alone (rule 25).
#[derive(Clone, Copy, Debug)]
pub(crate) struct Parts<'p> {
    pub(crate) key: CrateItemKey,
    pub(crate) root: ItemKey,
    pub(crate) edition: Edition,
    pub(crate) proc_key: Option<CrateItemKey>,
    pub(crate) errored: bool,
    pub(crate) name: &'p str,
    /// A set: written sorted, once each.
    pub(crate) reaches: &'p [CrateItemKey],
    pub(crate) modules: &'p [Module<'p>],
    /// Each enum's variants, in declaration order (the order is the enum's).
    pub(crate) enums: &'p [(ItemKey, &'p [Variant<&'p str>])],
    pub(crate) macros: &'p [(ItemKey, MacroSrc<'p>)],
    /// Precomputed [`blaze_zir::nested::MacroEffect`]s sorted by definition key (D189).
    /// When `None` or a key is absent, the row records [`blaze_zir::nested::MacroEffect::ANY`] (conservative).
    pub(crate) macro_effects: Option<&'p [(ItemKey, blaze_zir::nested::MacroEffect)]>,
}

fn u32_of(n: usize, table: &'static str) -> Result<u32, BuildError> {
    u32::try_from(n).map_err(|_| BuildError::TooLarge { table })
}

fn word(out: &mut RecordBytes<'_>, n: usize, table: &'static str) -> Result<(), BuildError> {
    out.extend_from_slice(&u32_of(n, table)?.to_le_bytes());
    Ok(())
}

/// `s` appended to the strings: its (at, length).
fn put(strings: &mut RecordBytes<'_>, s: &str) -> Result<(u32, u32), BuildError> {
    record_end(strings.len(), s.len(), 1).ok_or(BuildError::TooLarge { table: "CrateScope strings" })?;
    let at = u32_of(strings.len(), "CrateScope strings")?;
    let len = u32_of(s.len(), "a CrateScope string")?;
    strings.extend_from_slice(s.as_bytes());
    Ok((at, len))
}

/// Computes the canonical 128-bit export Bloom mask for `module`'s encoded `ModuleScope` bytes,
/// copying into `scratch` if `scope` is not 16-byte aligned.
fn scope_export_bloom(module: ItemKey, scope: &[u8], scratch: &mut Vec<u128>) -> u128 using alloc: Alloc<'_> {
    let view = if scope.as_ptr().align_offset(ALIGN) == 0 {
        ScopeView::read(scope)
    } else {
        let words = scope.chunks(16).len();
        scratch.clear();
        scratch.resize(words, 0u128);
        let buf = blaze_own::pod::as_bytes_slice_mut(scratch.as_mut_slice());
        buf[..scope.len()].copy_from_slice(scope);
        ScopeView::read(&buf[..scope.len()])
    };
    match view {
        Ok(v) => mod_export_bloom(&v, module),
        Err(_) => u128::MAX,
    }
}

/// The indices `0..n` in increasing order of `key`; two equal keys are [`BuildError::Twice`].
fn order<'b>(n: usize, key: impl Fn(usize) -> ItemKey, table: &'static str) -> Result<GuardedVec<'b, usize>, BuildError> using alloc: Alloc<'b> {
    let mut order = GuardedVec::from_iter_in(0..n, alloc);
    order.sort_unstable_by_key(|&i| key(i));
    if let Some(w) = order.windows(2).find(|w| key(w[0]) == key(w[1])) {
        return Err(BuildError::Twice { table, key: key(w[1]).0 });
    }
    Ok(order)
}

/// The record of `parts`, its working buffers and its bytes in `alloc`.
pub(crate) fn write<'b>(parts: &Parts<'_>, alloc: Alloc<'b>) -> Result<RecordBytes<'b>, BuildError> {
    let mut scratch = guard(Vec::new(), alloc);
    with alloc = alloc {
        assemble(parts, |i| {
            let m = &parts.modules[i];
            scope_export_bloom(m.key, m.scope, &mut scratch.0)
        }, Some(&[]))
    }
}

/// Each mask belongs to the module at the same input index, before any reordering.
/// Only an inner record has no declaration section payload (`None` versus `Some(&[])`).
pub(crate) fn write_with_blooms<'b>(parts: &Parts<'_>, blooms: &[u128], declarations: Option<&[u8]>, alloc: Alloc<'b>) -> Result<RecordBytes<'b>, BuildError> {
    if parts.modules.len() != blooms.len() {
        return Err(BuildError::Disagrees { table: "CrateScope modules", what: "export bloom count" });
    }
    with alloc = alloc { assemble(parts, |i| blooms[i], declarations) }
}

fn assemble<'b>(parts: &Parts<'_>, mut bloom: impl FnMut(usize) -> u128, declarations: Option<&[u8]>) -> Result<RecordBytes<'b>, BuildError> using alloc: Alloc<'b> {
    let inner = declarations.is_none();
    let declarations = declarations.unwrap_or(&[]);
    let mut reaches = guard(Vec::from_slice(parts.reaches), alloc);
    reaches.0.sort_unstable();
    dedup_sorted(&mut reaches.0);
    let reaches = reaches.0.as_slice();
    let modules = parts.modules;
    let permutation = if modules.windows(2).all(|w| w[0].key < w[1].key) {
        None
    } else {
        Some(order(modules.len(), |i| modules[i].key, "CrateScope modules")?)
    };
    let module_at = |i: usize| permutation.as_ref().map_or(i, |p| p[i]);
    let enums = order(parts.enums.len(), |i| parts.enums[i].0, "CrateScope enums")?;
    let macros = order(parts.macros.len(), |i| parts.macros[i].0, "CrateScope macros")?;

    let mut strings = RecordBytes::new_in(alloc);
    let name = put(&mut strings, parts.name)?;

    let offsets = BuildError::TooLarge { table: "CrateScope offsets" };
    let mut reach_keys = RecordBytes::with_capacity_in(record_end(0, reaches.len(), KEY).ok_or(offsets)?, alloc);
    for k in reaches.iter() {
        reach_keys.extend_from_slice(&k.0.0);
    }

    let mut module_rows = RecordBytes::with_capacity_in(record_end(0, modules.len(), MODULE_ROW).ok_or(offsets)?, alloc);
    let mut chain_keys = RecordBytes::new_in(alloc);
    let mut blob_len = 0usize;
    let mut chains = 0usize;
    for ordinal in 0..modules.len() {
        let i = module_at(ordinal);
        let m = &modules[i];
        module_rows.extend_from_slice(&m.key.0.0);
        word(&mut module_rows, blob_len, "CrateScope blob")?;
        word(&mut module_rows, m.scope.len(), "a module scope")?;
        blob_len = blob_len.checked_add(m.scope.len()).and_then(crate::names_record::padded_end)
            .ok_or(BuildError::TooLarge { table: "CrateScope blob" })?;
        match m.chain {
            Some(chain) => {
                record_end(chain_keys.len(), chain.len(), KEY).ok_or(offsets)?;
                word(&mut module_rows, chains, "CrateScope chain keys")?;
                word(&mut module_rows, chain.len(), "a module's chain")?;
                for k in chain {
                    chain_keys.extend_from_slice(&k.0.0);
                }
                chains += chain.len();
            }
            None => {
                module_rows.extend_from_slice(&NONE.to_le_bytes());
                module_rows.extend_from_slice(&0u32.to_le_bytes());
            }
        }
        module_rows.extend_from_slice(&bloom(i).to_le_bytes());
    }

    let mut enum_rows = RecordBytes::with_capacity_in(record_end(0, enums.len(), ENUM_ROW).ok_or(offsets)?, alloc);
    let mut variant_rows = RecordBytes::new_in(alloc);
    let mut variants = 0usize;
    for &i in enums.iter() {
        let (owner, list) = parts.enums[i];
        record_end(variant_rows.len(), list.len(), VARIANT_ROW).ok_or(offsets)?;
        enum_rows.extend_from_slice(&owner.0.0);
        word(&mut enum_rows, variants, "CrateScope variants")?;
        word(&mut enum_rows, list.len(), "an enum's variants")?;
        for v in list {
            variant_rows.extend_from_slice(&v.key.0.0);
            let (at, len) = put(&mut strings, v.name)?;
            variant_rows.extend_from_slice(&at.to_le_bytes());
            variant_rows.extend_from_slice(&len.to_le_bytes());
            variant_rows.extend_from_slice(&[u8::from(v.record), 0, 0, 0, 0, 0, 0, 0]);
        }
        variants += list.len();
    }

    let mut macro_rows = RecordBytes::with_capacity_in(record_end(0, macros.len(), MACRO_ROW).ok_or(offsets)?, alloc);
    for &i in macros.iter() {
        let (def, m) = parts.macros[i];
        let name = put(&mut strings, m.name)?;
        let none = (0u32, 0u32);
        let (tag, extra, a, b) = match m.body {
            MacroBody::Rules(text) => (0u8, 0u8, put(&mut strings, text)?, none),
            MacroBody::Macro2 { params, body } => {
                let a = match params {
                    Some(p) => put(&mut strings, p)?,
                    None => none,
                };
                (1, u8::from(params.is_some()), a, put(&mut strings, body)?)
            }
            MacroBody::BuiltinFn(text) => (2, 0, put(&mut strings, text)?, none),
            MacroBody::BuiltinOther(shape) => (3, shape.byte(), none, none),
            MacroBody::Proc { kind, helpers } => (4, kind.byte(), put(&mut strings, helpers)?, none),
            MacroBody::BuiltinDerive { helpers } => (5, 0, put(&mut strings, helpers)?, none),
        };
        macro_rows.extend_from_slice(&def.0.0);
        macro_rows.extend_from_slice(&m.module.0.0);
        for w in [name.0, name.1, a.0, a.1, b.0, b.1] {
            macro_rows.extend_from_slice(&w.to_le_bytes());
        }
        let effect = parts
            .macro_effects
            .and_then(|list| list.binary_search_by_key(&def, |e| e.0).ok().map(|ix| list[ix].1))
            .unwrap_or(blaze_zir::nested::MacroEffect::ANY);
        let effect_byte = crate::macro_effect::encode_effect(effect);
        macro_rows.extend_from_slice(&[
            u8::from(m.export),
            u8::from(m.local_inner),
            tag,
            extra,
            u8::from(m.dollar_crate.is_some()),
            effect_byte,
            0,
            0,
        ]);
        macro_rows.extend_from_slice(&m.dollar_crate.map_or([0; KEY], |k| k.0.0));
    }

    // The module blob and declarations go straight into the final buffer.
    let sections: [(&[u8], usize); 7] = [
        (&reach_keys, reaches.len()),
        (&module_rows, modules.len()),
        (&chain_keys, chains),
        (&enum_rows, enums.len()),
        (&variant_rows, variants),
        (&macro_rows, macros.len()),
        (&strings, strings.len()),
    ];
    let mut at = [0usize; SECTION_COUNT];
    let mut end = HEADER;
    for (i, (bytes, _)) in sections.iter().enumerate() {
        at[i] = crate::names_record::padded_end(end).ok_or(offsets)?;
        end = at[i].checked_add(bytes.len()).ok_or(offsets)?;
    }
    at[BLOB] = crate::names_record::padded_end(end).ok_or(offsets)?;
    let blob_count = u32_of(blob_len, SECTIONS[BLOB].0)?;
    at[DECLARATIONS] = at[BLOB].checked_add(blob_len).ok_or(offsets)?;
    end = record_end(at[DECLARATIONS], declarations.len(), 1).ok_or(offsets)?;
    let mut out = RecordBytes::with_capacity_in(end, alloc);
    out.extend_from_slice(&MAGIC);
    out.extend_from_slice(&VERSION.to_le_bytes());
    out.extend_from_slice(&parts.key.0.0);
    out.extend_from_slice(&parts.root.0.0);
    out.extend_from_slice(&[parts.edition.byte(), u8::from(parts.proc_key.is_some()), if parts.errored { ERRORED } else { 0 }, u8::from(inner)]);
    out.extend_from_slice(&parts.proc_key.map_or([0; KEY], |k| k.0.0));
    out.extend_from_slice(&name.0.to_le_bytes());
    out.extend_from_slice(&name.1.to_le_bytes());
    for (i, (_, count)) in sections.iter().enumerate() {
        word(&mut out, *count, SECTIONS[i].0)?;
        word(&mut out, at[i], "CrateScope offsets")?;
    }
    out.extend_from_slice(&blob_count.to_le_bytes());
    word(&mut out, at[BLOB], "CrateScope offsets")?;
    word(&mut out, declarations.len(), SECTIONS[DECLARATIONS].0)?;
    word(&mut out, at[DECLARATIONS], "CrateScope offsets")?;
    out.resize(HEADER, 0);
    for (i, (bytes, _)) in sections.iter().enumerate() {
        out.resize(at[i], 0);
        out.extend_from_slice(bytes);
    }
    out.resize(at[BLOB], 0);
    for ordinal in 0..modules.len() {
        out.extend_from_slice(modules[module_at(ordinal)].scope);
        out.resize(crate::names_record::padded_end(out.len()).ok_or(offsets)?, 0);
    }
    if out.len() != at[DECLARATIONS] {
        return Err(BuildError::Disagrees { table: "CrateScope", what: "declarations offset" });
    }
    out.extend_from_slice(declarations);
    if out.len() != end {
        return Err(BuildError::Disagrees { table: "CrateScope", what: "record length" });
    }
    Ok(out)
}

// ---------------------------------------------------------------------------------------------
// The head, read in place before any check.

/// Whether `bytes` start as a record of this form and version.
fn is_this(bytes: &[u8]) -> bool {
    bytes.len() >= HEADER && bytes[..4] == MAGIC && le32(bytes, 4) == VERSION
}

/// Whether `bytes`, a record of this version, is an error crate's: one byte of its head.
pub(crate) fn is_errored(bytes: &[u8]) -> bool {
    is_this(bytes) && bytes[INNER_AT] == 0 && bytes[ERRORED_AT] == ERRORED
}

/// A record's crate key and reach list (32 bytes each, as held), read from its head in place
/// and bounds-checked, nothing else: what a caller asks for before it hands the records
/// (crate_scope.rs `unmet_reaches`). The bytes need no alignment.
pub(crate) fn peek_reaches(bytes: &[u8]) -> Result<(CrateItemKey, &[[u8; KEY]]), RecordRead> {
    if !is_this(bytes) || bytes[INNER_AT] != 0 {
        return Err(RecordRead::NotThisRecord);
    }
    let field = field_of(REACHES);
    let (count, at) = (idx(le32(bytes, field)), idx(le32(bytes, field + 4)));
    let keys = count.checked_mul(KEY).and_then(|len| bytes.get(at..at.checked_add(len)?)).ok_or(RecordRead::Past { table: "reaches", at: field })?;
    Ok((CrateItemKey(key_at(bytes, 8).0), blaze_own::pod::must_cast_slice(keys)))
}

/// A record's crate key and name, read from its head in place and bounds-checked (the name's
/// bytes checked UTF-8): `None` for bytes too short or not of this form. No alignment needed.
pub(crate) fn peek_name(bytes: &[u8]) -> Option<(CrateItemKey, &str)> {
    if !is_this(bytes) {
        return None;
    }
    let strings = idx(le32(bytes, field_of(STRINGS) + 4));
    let (at, len) = (idx(le32(bytes, NAME_AT)), idx(le32(bytes, NAME_AT + 4)));
    let start = strings.checked_add(at)?;
    let name = core::str::from_utf8(bytes.get(start..start.checked_add(len)?)?).ok()?;
    Some((CrateItemKey(key_at(bytes, 8).0), name))
}

/// What a record's header says, each section checked to start where the one before it ends
/// (rounded up to 16) and to end inside the bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Head {
    key: CrateItemKey,
    root: ItemKey,
    edition: Edition,
    proc_key: Option<CrateItemKey>,
    errored: bool,
    /// The crate's name: (at, length) in the strings.
    name: (usize, usize),
    /// Each section's (count, offset).
    sections: [(usize, usize); SECTION_COUNT],
}

/// The bytes of `range` all zero, or the first that is not, named `what`.
fn zeros(bytes: &[u8], range: core::ops::Range<usize>, what: &'static str) -> Result<(), RecordRead> {
    match bytes[range.start..range.end].iter().position(|b| *b != 0) {
        Some(i) => Err(RecordRead::BadByte { at: range.start + i, what }),
        None => Ok(()),
    }
}

/// The byte at `at` as a flag: 0 or 1, nothing else.
fn flag(bytes: &[u8], at: usize, what: &'static str) -> Result<bool, RecordRead> {
    match bytes[at] {
        0 => Ok(false),
        1 => Ok(true),
        _ => Err(RecordRead::BadByte { at, what }),
    }
}

impl Head {
    /// The header of `bytes` (16-aligned), every section's place checked: O(1).
    fn read(bytes: &[u8], holds: Holds) -> Result<Head, RecordRead> {
        if bytes.as_ptr().align_offset(ALIGN) != 0 {
            return Err(RecordRead::Unaligned);
        }
        Self::layout(bytes, holds)
    }

    fn layout(bytes: &[u8], holds: Holds) -> Result<Head, RecordRead> {
        if !is_this(bytes) || bytes[INNER_AT] != u8::from(holds == Holds::Inner) {
            return Err(RecordRead::NotThisRecord);
        }
        let edition = Edition::from_byte(bytes[EDITION_AT]).ok_or(RecordRead::BadByte { at: EDITION_AT, what: "edition" })?;
        let has_proc = flag(bytes, HAS_PROC_AT, "has-proc flag")?;
        let errored = match bytes[ERRORED_AT] {
            0 => false,
            ERRORED => true,
            _ => return Err(RecordRead::BadByte { at: ERRORED_AT, what: "errored flag" }),
        };
        if errored && holds == Holds::Inner {
            return Err(RecordRead::BadByte { at: ERRORED_AT, what: "errored inner record" });
        }
        if !has_proc {
            zeros(bytes, PROC_AT..PROC_AT + KEY, "proc key of a crate with none")?;
        }
        zeros(bytes, field_of(SECTIONS.len())..HEADER, "header pad")?;
        let mut sections = [(0usize, 0usize); SECTION_COUNT];
        let mut end = HEADER;
        for (i, &(table, width)) in SECTIONS.iter().enumerate() {
            let field = field_of(i);
            let (count, at) = (idx(le32(bytes, field)), idx(le32(bytes, field + 4)));
            if crate::names_record::padded_end(end) != Some(at) {
                // The section before ends elsewhere: its count (or this offset) is not the
                // writer's. Named by the section whose rows end there, at its count's field.
                return Err(match i {
                    0 => RecordRead::Layout { table: "header", next: table, at: field + 4 },
                    _ => RecordRead::Layout { table: SECTIONS[i - 1].0, next: table, at: field_of(i - 1) },
                });
            }
            let next = count.checked_mul(width).and_then(|len| at.checked_add(len)).filter(|e| *e <= bytes.len()).ok_or(RecordRead::Past { table, at: field })?;
            zeros(bytes, end..at, "section pad")?;
            end = next;
            sections[i] = (count, at);
        }
        if end != bytes.len() || u32::try_from(end).is_err() {
            return Err(RecordRead::Layout { table: SECTIONS[DECLARATIONS].0, next: "the record's end", at: field_of(DECLARATIONS) });
        }
        if errored && sections[DECLARATIONS].0 != 0 {
            return Err(RecordRead::BadByte { at: field_of(DECLARATIONS), what: "declarations in an error record" });
        }
        let name = (idx(le32(bytes, NAME_AT)), idx(le32(bytes, NAME_AT + 4)));
        if name.0.checked_add(name.1).map_or(true, |e| e > sections[STRINGS].0) {
            return Err(RecordRead::Past { table: "crate name", at: NAME_AT });
        }
        let proc = CrateItemKey(key_at(bytes, PROC_AT).0);
        Ok(Head { key: CrateItemKey(key_at(bytes, 8).0), root: key_at(bytes, 40), edition, proc_key: has_proc.then_some(proc), errored, name, sections })
    }
}

/// The bounded declaration bytes, including for an unaligned writer buffer. The caller
/// validates their contents before interpreting them. No module pages are read.
pub(crate) fn declarations(bytes: &[u8]) -> Result<&[u8], RecordRead> {
    let head = Head::layout(bytes, Holds::Exports)?;
    Ok(&bytes[head.sections[DECLARATIONS].1..])
}

// ---------------------------------------------------------------------------------------------
// The check, once.

/// Which record a check is of: a crate's exports (what a dependent reads: its scopes hold no
/// textual scope and no marks) or its inner record (the rest: they may).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Holds {
    Exports,
    Inner,
}

/// Each row of `section` keyed above the one before it, which its search relies on.
fn increasing(bytes: &[u8], head: &Head, section: usize) -> Result<(), RecordRead> {
    let (table, width) = SECTIONS[section];
    let (count, at) = head.sections[section];
    for i in 1..count {
        let (a, b) = (at + (i - 1) * width, at + i * width);
        if bytes[a..a + KEY] >= bytes[b..b + KEY] {
            return Err(RecordRead::OutOfOrder { table, at: b });
        }
    }
    Ok(())
}

/// The same module checks guard full verification and lazy bitmap publication.
fn read_module(part: &[u8], module: ItemKey, holds: Holds) -> Result<ScopeView<'_>, RecordRead> {
    let view = ScopeView::read(part).map_err(|error| RecordRead::Scope { module, error })?;
    if view.module() != module {
        return Err(RecordRead::NotItsScope { module, found: view.module() });
    }
    if holds == Holds::Exports && (view.textual().next().is_some() || view.marks().next().is_some()) {
        return Err(RecordRead::NotExports { module });
    }
    Ok(view)
}

/// `bytes` checked whole: O(the record), no allocation. Every range a row or the header names
/// lies inside what holds it and every text range is UTF-8; every keyed table is strictly
/// increasing; every module's `ModuleScope` record reads by its own check ([`ScopeView::read`])
/// and is that module's; each run (scopes, chains, variants) starts where the one before ends;
/// every flag, tag and pad byte is the writer's.
fn check<'a>(bytes: &'a [u8], holds: Holds) -> Result<Verified<'a>, RecordRead> {
    let head = Head::read(bytes, holds)?;
    if holds == Holds::Inner && head.sections[DECLARATIONS].0 != 0 {
        return Err(RecordRead::BadByte { at: field_of(DECLARATIONS), what: "declarations in an inner record" });
    }
    let (strings_len, strings_at) = head.sections[STRINGS];
    // The texts in the writer's order (the name, each enum's variants, each macro's name and
    // texts), each where the one before ends, so the strings are covered exactly once: a
    // strings count a byte long too many is refused, not read as a zero nothing names.
    let strings = core::str::from_utf8(&bytes[strings_at..strings_at + strings_len])
        .map_err(|error| RecordRead::Utf8 { table: "strings", at: strings_at + error.valid_up_to() })?;
    let strings_end = core::cell::Cell::new(0usize);
    let text = |table: &'static str, field: usize, at: usize, len: usize| -> Result<&'a str, RecordRead> {
        if at != strings_end.get() {
            return Err(RecordRead::Misplaced { table, at: field });
        }
        let end = at.checked_add(len).filter(|e| *e <= strings_len).ok_or(RecordRead::Past { table, at: field + 4 })?;
        strings_end.set(end);
        strings.get(at..end).ok_or(RecordRead::Utf8 { table, at: field })
    };
    let name = text("crate name", NAME_AT, head.name.0, head.name.1)?;
    for section in [REACHES, MODULES, ENUMS, MACROS] {
        increasing(bytes, &head, section)?;
    }

    let (blob_len, blob_at) = head.sections[BLOB];
    let (modules, modules_at) = head.sections[MODULES];
    let chain_keys = head.sections[CHAINS].0;
    let (mut scope_end, mut chain_end) = (0usize, 0usize);
    for i in 0..modules {
        let row = modules_at + i * MODULE_ROW;
        let module = key_at(bytes, row);
        let (at, len) = (idx(le32(bytes, row + 32)), idx(le32(bytes, row + 36)));
        if at != scope_end {
            return Err(RecordRead::Misplaced { table: "module scope", at: row + 32 });
        }
        let end = at.checked_add(len).filter(|e| *e <= blob_len).ok_or(RecordRead::Past { table: "module scope", at: row + 36 })?;
        scope_end = crate::names_record::padded_end(end).ok_or(RecordRead::Past { table: "module scope", at: row + 36 })?;
        if scope_end > blob_len {
            return Err(RecordRead::Past { table: "module scope", at: row + 36 });
        }
        zeros(bytes, blob_at + end..blob_at + scope_end, "module scope pad")?;
        let view = read_module(&bytes[blob_at + at..blob_at + end], module, holds)?;
        let mut bloom_bytes = [0u8; 16];
        bloom_bytes.copy_from_slice(&bytes[row + 48..row + 64]);
        let stored_bloom = u128::from_le_bytes(bloom_bytes);
        let want_bloom = mod_export_bloom(&view, module);
        if stored_bloom != want_bloom {
            return Err(RecordRead::BadByte { at: row + 48, what: "module export bloom" });
        }
        let (first, n) = (le32(bytes, row + 40), idx(le32(bytes, row + 44)));
        if first == NONE {
            if n != 0 {
                return Err(RecordRead::BadByte { at: row + 44, what: "chain length of a module with no chain" });
            }
        } else {
            if idx(first) != chain_end {
                return Err(RecordRead::Misplaced { table: "chain keys", at: row + 40 });
            }
            chain_end = chain_end.checked_add(n).filter(|e| *e <= chain_keys).ok_or(RecordRead::Past { table: "chain keys", at: row + 44 })?;
        }
    }
    if scope_end != blob_len {
        return Err(RecordRead::Layout { table: "module rows", next: "blob", at: field_of(BLOB) });
    }
    if chain_end != chain_keys {
        return Err(RecordRead::Layout { table: "module rows", next: "chain keys", at: field_of(CHAINS) });
    }

    let (enums, enums_at) = head.sections[ENUMS];
    let (variants, variants_at) = head.sections[VARIANTS];
    let mut variant_end = 0usize;
    for i in 0..enums {
        let row = enums_at + i * ENUM_ROW;
        let (first, count) = (idx(le32(bytes, row + 32)), idx(le32(bytes, row + 36)));
        if first != variant_end {
            return Err(RecordRead::Misplaced { table: "variant rows", at: row + 32 });
        }
        variant_end = first.checked_add(count).filter(|e| *e <= variants).ok_or(RecordRead::Past { table: "variant rows", at: row + 36 })?;
        for k in first..variant_end {
            let v = variants_at + k * VARIANT_ROW;
            text("variant name", v + 32, idx(le32(bytes, v + 32)), idx(le32(bytes, v + 36)))?;
            flag(bytes, v + 40, "variant record flag")?;
            zeros(bytes, v + 41..v + VARIANT_ROW, "variant row pad")?;
        }
    }
    if variant_end != variants {
        return Err(RecordRead::Layout { table: "enum rows", next: "variant rows", at: field_of(VARIANTS) });
    }

    let (macros, macros_at) = head.sections[MACROS];
    for i in 0..macros {
        let row = macros_at + i * MACRO_ROW;
        text("macro name", row + 64, idx(le32(bytes, row + 64)), idx(le32(bytes, row + 68)))?;
        flag(bytes, row + 88, "macro export flag")?;
        flag(bytes, row + 89, "macro local-inner flag")?;
        let extra = bytes[row + 91];
        let none_extra = || match extra {
            0 => Ok(()),
            _ => Err(RecordRead::BadByte { at: row + 91, what: "macro extra byte" }),
        };
        let (uses_a, uses_b) = match bytes[row + 90] {
            0 | 2 | 5 => {
                none_extra()?;
                (true, false)
            }
            1 => (flag(bytes, row + 91, "2.0 macro has-params flag")?, true),
            3 => {
                CallShape::from_byte(extra).ok_or(RecordRead::BadByte { at: row + 91, what: "call shape" })?;
                (false, false)
            }
            4 => {
                ProcKind::from_byte(extra).ok_or(RecordRead::BadByte { at: row + 91, what: "proc-macro kind" })?;
                (true, false)
            }
            _ => return Err(RecordRead::BadByte { at: row + 90, what: "macro body tag" }),
        };
        for (used, field) in [(uses_a, row + 72), (uses_b, row + 80)] {
            let (at, len) = (idx(le32(bytes, field)), idx(le32(bytes, field + 4)));
            if used {
                text("macro text", field, at, len)?;
            } else if (at, len) != (0, 0) {
                return Err(RecordRead::BadByte { at: field, what: "unused macro text range" });
            }
        }
        let has_dollar_crate = flag(bytes, row + 92, "macro has-dollar-crate flag")?;
        if crate::macro_effect::decode_effect(bytes[row + 93]).is_none() {
            return Err(RecordRead::BadByte { at: row + 93, what: "macro effect byte" });
        }
        zeros(bytes, row + 94..row + 96, "macro row pad")?;
        if !has_dollar_crate {
            zeros(bytes, row + 96..row + MACRO_ROW, "unused macro dollar-crate")?;
        }
    }
    if strings_end.get() != strings_len {
        return Err(RecordRead::Layout { table: "strings", next: "blob", at: field_of(STRINGS) });
    }
    let base = head.sections[DECLARATIONS].1;
    crate::public_api::validate(&bytes[base..], base)?;
    Ok(Verified { bytes, head, name, mode: CheckMode::Full(strings) })
}

/// Check the module index once per proof so binary search can establish absence
/// without reading any module's scope.
fn check_header_only(bytes: &[u8]) -> Result<Verified<'_>, RecordRead> {
    let head = Head::read(bytes, Holds::Exports)?;
    increasing(bytes, &head, MODULES)?;
    lazy_with_ordered_modules(bytes, head)
}

/// The module index was checked on this immutable mapping. Validate the crate
/// name on the current borrow before exposing it as a string.
fn lazy_with_ordered_modules(bytes: &[u8], head: Head) -> Result<Verified<'_>, RecordRead> {
    let (strings_len, strings_at) = head.sections[STRINGS];
    let name_end = head.name.0.checked_add(head.name.1).filter(|e| *e <= strings_len).ok_or(RecordRead::Past { table: "crate name", at: NAME_AT })?;
    let name_slice = bytes.get(strings_at + head.name.0..strings_at + name_end).ok_or(RecordRead::Past { table: "crate name", at: NAME_AT })?;
    let name = core::str::from_utf8(name_slice)
        .map_err(|error| RecordRead::Utf8 { table: "crate name", at: strings_at + head.name.0 + error.valid_up_to() })?;
    Ok(Verified { bytes, head, name, mode: CheckMode::Lazy(&[]) })
}

/// `Full` carries all verified strings from [`Verified::check`]. `Lazy` carries the optional
/// scope verification bitmap after [`Verified::check_header`] checks the module index.
#[derive(Clone, Copy, Debug)]
enum CheckMode<'a> {
    Full(&'a str),
    Lazy(&'a [AtomicU64]),
}

/// Zero-initialized per-module verification bitmap branded to one immutable exports
/// record slice (`'a`), covering up to `WORDS * 64` (default 2,048) modules in 256 bytes with
/// zero heap allocation and no destructor required when placed in a `Frame`.
pub struct ModuleBitmap<'a, const WORDS: usize = 32> {
    addr: usize,
    len: usize,
    words: [AtomicU64; WORDS],
    _bytes: PhantomData<&'a [u8]>,
}

impl<'a, const WORDS: usize> ModuleBitmap<'a, WORDS> {
    /// Creates a fresh zeroed verification bitmap bound to `bytes` (touches 0 bytes of `bytes`).
    pub fn for_bytes(bytes: &'a [u8]) -> Self {
        Self {
            addr: bytes.as_ptr().addr(),
            len: bytes.len(),
            words: [const { AtomicU64::new(0) }; WORDS],
            _bytes: PhantomData,
        }
    }

    fn slice_for(&self, bytes: &[u8]) -> &[AtomicU64] {
        if bytes.as_ptr().addr() == self.addr && bytes.len() == self.len {
            &self.words
        } else {
            &[]
        }
    }
}

/// A crate's exports record checked once in this process: the proof every reader takes (rule 74).
/// Made only by [`Verified::check`], [`Verified::check_header`], or
/// [`Verified::check_header_with_bitmap`]; a `Copy` of a pointer, header, and verification mode.
///
/// The command makes it where the bytes enter the process (a wave's mapped record, a store
/// fetch whose digest was checked) and hands it to every dependent of the request, which
/// opens it in O(1) ([`DepRecord::open`]): never once per reader.
#[derive(Clone, Copy, Debug)]
pub struct Verified<'a> {
    bytes: &'a [u8],
    head: Head,
    name: &'a str,
    mode: CheckMode<'a>,
}

impl<'a> Verified<'a> {
    /// `bytes` (16-aligned) checked whole as a crate's exports record: O(the record), with no
    /// allocation. A refusal names the table and the byte offset that broke it.
    pub fn check(bytes: &'a [u8]) -> Result<Verified<'a>, RecordRead> {
        check(bytes, Holds::Exports)
    }

    /// Checks the header, alignment, section bounds, crate name UTF-8 and strict module key
    /// order in time linear in the crate name length and module count.
    /// Accessed module scopes, enum variants, and macro rows are validated lazily on demand.
    pub fn check_header(bytes: &'a [u8]) -> Result<Verified<'a>, RecordRead> {
        check_header_only(bytes)
    }

    /// As [`Verified::check_header`], attaching a branded zero-initialized per-module
    /// verification bitmap so each accessed module's `ScopeView::read` runs at most once across
    /// concurrent readers.
    pub fn check_header_with_bitmap<const WORDS: usize>(bytes: &'a [u8], bitmap: &'a ModuleBitmap<'a, WORDS>) -> Result<Verified<'a>, RecordRead> {
        let mut proof = check_header_only(bytes)?;
        proof.mode = CheckMode::Lazy(bitmap.slice_for(bytes));
        Ok(proof)
    }

    /// Cover every module of the immutable exports record, including rows beyond
    /// the fixed-size bitmap used by stack readers.
    pub fn new_module_cache<A: core::alloc::Allocator>(self, alloc: A) -> VerifiedModules<'a, A> {
        let modules = match self.mode {
            CheckMode::Full(_) => 0,
            CheckMode::Lazy(_) => self.head.sections[MODULES].0,
        };
        VerifiedModules::new(self.bytes, self.head.key, modules, alloc)
    }

    /// Share checked exports scopes only across readers of this exact borrow.
    pub fn bind_cache<'s, A: core::alloc::Allocator>(self, cache: &'s VerifiedModules<'a, A>) -> Verified<'s>
    where
        'a: 's,
    {
        let CheckMode::Lazy(_) = self.mode else { return self };
        // SAFETY: for_record checks the still-borrowed allocation, length and key.
        // The distinct BZCS magic fixes the format. Only DepRecord::try_view publishes
        // these private bits, after checking the corresponding exports scope.
        let words = unsafe { cache.for_record(self.bytes, self.head.key) };
        let Some(words) = words else { return self };
        Verified { bytes: self.bytes, head: self.head, name: self.name, mode: CheckMode::Lazy(words) }
    }

    /// The crate the record is of.
    pub fn key(&self) -> CrateItemKey {
        self.head.key
    }

    /// How many bytes the record is.
    pub fn byte_len(&self) -> usize {
        self.bytes.len()
    }

    /// The checked bytes, for a reader of the head alone (crate_scope.rs `unmet_reaches`,
    /// `error_record_crate`) or one that takes bytes and checks them itself.
    pub fn bytes(self) -> &'a [u8] {
        self.bytes
    }
}

/// A checked exports record header tied to the immutable address and length of the bytes that
/// passed [`CheckedHead::check`] or [`CheckedHead::check_header`] (such as a record inside a
/// shared `AppendVec` store arena). This token has no borrow of the original allocation.
/// Discard the token if the mapping is replaced or its module keys can change.
#[derive(Clone, Copy, Debug)]
pub struct CheckedHead {
    head: Head,
    addr: usize,
    len: usize,
    full: bool,
}

/// The slice identity matched but its contents no longer match the proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RebindError {
    Read(RecordRead),
    HeaderMismatch,
}

impl core::fmt::Display for RebindError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Read(error) => write!(f, "invalid exports record during rebind: {error:?}"),
            Self::HeaderMismatch => f.write_str("exports record header changed during rebind"),
        }
    }
}

impl CheckedHead {
    /// Checks `bytes` whole once as a crate's exports record and records its checked header and
    /// slice identity `(addr, len)`.
    pub fn check(bytes: &[u8]) -> Result<CheckedHead, RecordRead> {
        let head = check(bytes, Holds::Exports)?.head;
        Ok(CheckedHead { head, addr: bytes.as_ptr().addr(), len: bytes.len(), full: true })
    }

    /// Performs the same checks as [`Verified::check_header`], including module key order.
    pub fn check_header(bytes: &[u8]) -> Result<CheckedHead, RecordRead> {
        let head = check_header_only(bytes)?.head;
        Ok(CheckedHead { head, addr: bytes.as_ptr().addr(), len: bytes.len(), full: false })
    }

    /// A different address or length is a cache miss. Header proofs reuse the immutable
    /// mapping's checked module order in O(1) with respect to module count. Only the
    /// header and crate name are read again. Full proofs revalidate the entire record
    /// because they authorize unchecked reads from the current borrow.
    pub fn try_rebind<'a>(self, bytes: &'a [u8]) -> Result<Option<Verified<'a>>, RebindError> {
        if bytes.as_ptr().addr() != self.addr || bytes.len() != self.len {
            return Ok(None);
        }
        if !self.full {
            let head = Head::read(bytes, Holds::Exports).map_err(RebindError::Read)?;
            if head != self.head {
                return Err(RebindError::HeaderMismatch);
            }
            return lazy_with_ordered_modules(bytes, head).map(Some).map_err(RebindError::Read);
        }
        let proof = Verified::check(bytes).map_err(RebindError::Read)?;
        if proof.head != self.head {
            return Err(RebindError::HeaderMismatch);
        }
        Ok(Some(proof))
    }

    /// Like [`Self::try_rebind`], treating validation errors as cache misses.
    pub fn rebind<'a>(self, bytes: &'a [u8]) -> Option<Verified<'a>> {
        match self.try_rebind(bytes) {
            Ok(proof) => proof,
            Err(_) => None,
        }
    }

    /// Attach the branded per-module verification bitmap to a lazy proof.
    pub fn try_rebind_with_bitmap<'a, const WORDS: usize>(
        self,
        bytes: &'a [u8],
        bitmap: &'a ModuleBitmap<'a, WORDS>,
    ) -> Result<Option<Verified<'a>>, RebindError> {
        let Some(mut proof) = self.try_rebind(bytes)? else { return Ok(None) };
        if !self.full {
            proof.mode = CheckMode::Lazy(bitmap.slice_for(bytes));
        }
        Ok(Some(proof))
    }

    /// Like [`Self::try_rebind_with_bitmap`], treating validation errors as cache misses.
    pub fn rebind_with_bitmap<'a, const WORDS: usize>(self, bytes: &'a [u8], bitmap: &'a ModuleBitmap<'a, WORDS>) -> Option<Verified<'a>> {
        match self.try_rebind_with_bitmap(bytes, bitmap) {
            Ok(proof) => proof,
            Err(_) => None,
        }
    }
}

/// Whether `module`, in the crate whose INNER record is `inner` (16-aligned), binds `name` in
/// any namespace: the record checked whole (an inner record's scopes may hold textual scopes),
/// then one module row found and its scope searched in place. No allocation.
pub(crate) fn inner_binds(inner: &[u8], module: ItemKey, name: &str) -> Result<bool, RecordRead> {
    let record = DepRecord::open(check(inner, Holds::Inner)?);
    Ok(record.try_view(module)?.map_or(false, |v| v.bindings().any(|e| e.name == name)))
}

// ---------------------------------------------------------------------------------------------
// Reading in place.

/// A crate's exports record, read in place: a `Copy` of the proof's pointer, header, and
/// verification mode. Every answer is a binary search of the bytes; nothing is decoded, kept or
/// allocated.
#[derive(Clone, Copy, Debug)]
pub struct DepRecord<'a> {
    bytes: &'a [u8],
    head: Head,
    name: &'a str,
    mode: CheckMode<'a>,
}

impl<'a> DepRecord<'a> {
    /// The record the proof is of: O(1), no allocation, nothing read.
    pub fn open(proof: Verified<'a>) -> DepRecord<'a> {
        DepRecord { bytes: proof.bytes, head: proof.head, name: proof.name, mode: proof.mode }
    }

    pub fn key(&self) -> CrateItemKey {
        self.head.key
    }

    pub fn root(&self) -> ItemKey {
        self.head.root
    }

    pub fn edition(&self) -> Edition {
        self.head.edition
    }

    pub fn proc_key(&self) -> Option<CrateItemKey> {
        self.head.proc_key
    }

    /// Whether this is an error crate's record (crate_scope.rs `error_record`).
    pub fn errored(&self) -> bool {
        self.head.errored
    }

    /// A range of the strings, bounds- and UTF-8-checked when opened lazily.
    fn checked_text(&self, at: usize, len: usize) -> Option<&'a str> {
        if let CheckMode::Full(strings) = self.mode {
            return strings.get(at..at.checked_add(len)?);
        }
        let (strings_len, strings_at) = self.head.sections[STRINGS];
        if at.checked_add(len).map_or(true, |end| end > strings_len) {
            return None;
        }
        let start = strings_at.checked_add(at)?;
        let slice = self.bytes.get(start..start.checked_add(len)?)?;
        core::str::from_utf8(slice).ok()
    }

    /// The crate's own name.
    pub fn name(&self) -> &'a str {
        self.name
    }

    /// Every other crate its scopes name an item of, sorted: a slice of the bytes.
    pub fn reaches(&self) -> Reaches<'a> {
        let bytes: &'a [u8] = self.bytes;
        let (count, at) = self.head.sections[REACHES];
        Reaches::Words(blaze_own::pod::must_cast_slice(&bytes[at..at + count * KEY]))
    }

    /// The row of `key` in `section`: where it starts in the bytes.
    fn row(&self, section: usize, key: ItemKey) -> Option<usize> {
        let (count, at) = self.head.sections[section];
        let width = SECTIONS[section].1;
        find_row(self.bytes, at, width, count, key).map(|i| at + i * width)
    }

    /// The module's scope in place, whatever record the check was of.
    fn try_view(&self, module: ItemKey) -> Result<Option<ScopeView<'a>>, RecordRead> {
        let bytes: &'a [u8] = self.bytes;
        let (count, at) = self.head.sections[MODULES];
        let Some(index) = find_row(bytes, at, MODULE_ROW, count, module) else { return Ok(None) };
        let row = at + index * MODULE_ROW;
        let rel = idx(le32(bytes, row + 32));
        let len = idx(le32(bytes, row + 36));
        let (blob_len, blob_at) = self.head.sections[BLOB];
        let past = || RecordRead::Past { table: "module scope", at: row + 36 };
        let end = rel.checked_add(len).filter(|e| *e <= blob_len).ok_or_else(past)?;
        // Head::read validated the entire blob range.
        let part = bytes.get(blob_at + rel..blob_at + end).ok_or_else(past)?;
        // SAFETY: Full verified this exact immutable row. Lazy only invokes reopen
        // after acquiring the bit published by a successful exports check of this row.
        let reopen = || unsafe { ScopeView::trusted(part) };
        let view = match self.mode {
            CheckMode::Full(_) => reopen(),
            CheckMode::Lazy(words) => verify_module(words, index, || read_module(part, module, Holds::Exports), reopen)?,
        };
        Ok(Some(view))
    }

    /// Read a finished exports scope. Only a missing row returns `Ok(None)`.
    pub fn try_scope(&self, module: ItemKey) -> Result<Option<ExportsScope<'a>>, RecordRead> {
        Ok(self.try_view(module)?.map(ExportsScope))
    }

    /// Like [`Self::try_scope`], treating unreadable scopes as absent.
    pub fn scope(&self, module: ItemKey) -> Option<ExportsScope<'a>> {
        match self.try_scope(module) {
            Ok(scope) => scope,
            Err(_) => None,
        }
    }

    /// Reads the canonical 128-bit export Bloom mask for `module` directly from its fixed-width
    /// `MODULE_ROW` in O(log M) without faulting the `BLOB` section (`None` if `module` is absent).
    pub fn module_export_bloom(&self, module: ItemKey) -> Option<u128> {
        let row = self.row(MODULES, module)?;
        let slice = self.bytes.get(row + 48..row + 64)?;
        let mut raw = [0u8; 16];
        raw.copy_from_slice(slice);
        Some(u128::from_le_bytes(raw))
    }

    /// O(log M) zero-fault negative filter: returns `false` when `module` is absent or definitely
    /// exports no `(ns, name)` binding/macro (zero false negatives; modules with exported globs or
    /// refused macro calls store `u128::MAX` and always return `true`).
    pub fn may_export(&self, module: ItemKey, ns: Namespace, name: &str) -> bool {
        let Some(bloom) = self.module_export_bloom(module) else {
            return false;
        };
        bloom_may_contain(bloom, ns, name)
    }

    /// The module's chain up to the crate's root, itself first: a slice of the bytes.
    pub fn chain(&self, module: ItemKey) -> Option<&'a [ItemKey]> {
        let bytes: &'a [u8] = self.bytes;
        let row = self.row(MODULES, module)?;
        let first = le32(bytes, row + 40);
        if first == NONE {
            return None;
        }
        let first = usize::try_from(first).ok()?;
        let len = usize::try_from(le32(bytes, row + 44)).ok()?;
        if first.checked_add(len).map_or(true, |end| end > self.head.sections[CHAINS].0) {
            return None;
        }
        let start = self.head.sections[CHAINS].1.checked_add(first.checked_mul(KEY)?)?;
        let slice = bytes.get(start..start.checked_add(len.checked_mul(KEY)?)?)?;
        Some(ItemKey::slice_of(blaze_own::pod::must_cast_slice(slice)))
    }

    /// An enum's variants as rows of the record, or `None` when `owner` is no enum it holds.
    pub fn variants(&self, owner: ItemKey) -> Option<Variants<'a>> {
        let bytes: &'a [u8] = self.bytes;
        let row = self.row(ENUMS, owner)?;
        let (first, count) = (idx(le32(bytes, row + 32)), idx(le32(bytes, row + 36)));
        let end_variants = first.checked_add(count)?;
        if end_variants > self.head.sections[VARIANTS].0 {
            return None;
        }
        let rows_at = self.head.sections[VARIANTS].1.checked_add(first.checked_mul(VARIANT_ROW)?)?;
        let (strings_len, strings_at) = self.head.sections[STRINGS];
        if matches!(self.mode, CheckMode::Lazy(_)) {
            for k in 0..count {
                let v = rows_at.checked_add(k.checked_mul(VARIANT_ROW)?)?;
                flag(bytes, v + 40, "variant record flag").ok()?;
                let at = idx(le32(bytes, v + 32));
                let len = idx(le32(bytes, v + 36));
                if at.checked_add(len).map_or(true, |end| end > strings_len) {
                    return None;
                }
                let start = strings_at.checked_add(at)?;
                let name_slice = bytes.get(start..start.checked_add(len)?)?;
                core::str::from_utf8(name_slice).ok()?;
            }
        }
        Some(Variants::from_rows(bytes, strings_at, rows_at, count))
    }

    /// A macro's source, made from its row: its texts slices of the bytes.
    pub fn macro_of(&self, def: ItemKey) -> Option<MacroSrc<'a>> {
        let row = self.row(MACROS, def)?;
        self.macro_at(row)
    }

    /// A macro's persisted [`blaze_zir::nested::MacroEffect`] (D189, `ScopeRecord` v11),
    /// read in O(log M) without re-lexing its definition text.
    pub fn macro_effect(&self, def: ItemKey) -> Option<blaze_zir::nested::MacroEffect> {
        let row = self.row(MACROS, def)?;
        crate::macro_effect::decode_effect(self.bytes[row + 93])
    }

    fn macro_at(&self, row: usize) -> Option<MacroSrc<'a>> {
        let bytes: &'a [u8] = self.bytes;
        let range = |field: usize| self.checked_text(idx(le32(bytes, field)), idx(le32(bytes, field + 4)));
        let extra = bytes[row + 91];
        let body = match bytes[row + 90] {
            0 => MacroBody::Rules(range(row + 72)?),
            1 => MacroBody::Macro2 { params: if extra != 0 { Some(range(row + 72)?) } else { None }, body: range(row + 80)? },
            2 => MacroBody::BuiltinFn(range(row + 72)?),
            3 => MacroBody::BuiltinOther(CallShape::from_byte(extra)?),
            4 => MacroBody::Proc { kind: ProcKind::from_byte(extra)?, helpers: range(row + 72)? },
            5 => MacroBody::BuiltinDerive { helpers: range(row + 72)? },
            _ => return None,
        };
        let dollar_crate = match bytes[row + 92] {
            0 => None,
            1 => Some(CrateItemKey(key_at(bytes, row + 96).0)),
            _ => return None,
        };
        Some(MacroSrc {
            name: range(row + 64)?,
            body,
            module: key_at(bytes, row + 32),
            export: bytes[row + 88] != 0,
            local_inner: bytes[row + 89] != 0,
            dollar_crate,
        })
    }

    /// Every module the record holds, by key, in the stored (key) order.
    pub fn modules(&self) -> impl ExactSizeIterator<Item = ItemKey> + 'a {
        let (bytes, (count, at)) = (self.bytes, self.head.sections[MODULES]);
        (0..count).map(move |i| key_at(bytes, at + i * MODULE_ROW))
    }

    /// Every enum the record holds, by owner, in the stored (key) order.
    pub fn enums(&self) -> impl ExactSizeIterator<Item = ItemKey> + 'a {
        let (bytes, (count, at)) = (self.bytes, self.head.sections[ENUMS]);
        (0..count).map(move |i| key_at(bytes, at + i * ENUM_ROW))
    }

    /// Every macro the record holds, by definition, in the stored (key) order.
    pub fn macros(&self) -> impl ExactSizeIterator<Item = ItemKey> + 'a {
        let (bytes, (count, at)) = (self.bytes, self.head.sections[MACROS]);
        (0..count).map(move |i| key_at(bytes, at + i * MACRO_ROW))
    }

    /// How many bytes the record is.
    pub fn byte_len(&self) -> usize {
        self.bytes.len()
    }
}

// ---------------------------------------------------------------------------------------------
// What a read of a dependency answers, in either form (rule 78: the working form's values or
// the record's rows behind one type each).

/// A module's scope in a crate's exports record, viewed in place: one whose check found no
/// textual scope and no marks ([`Verified::check`]).
#[derive(Clone, Copy, Debug)]
pub struct ExportsScope<'a>(ScopeView<'a>);

const _: () = assert!(core::mem::size_of::<ExportsScope<'static>>() <= 32);
const _: () = assert!(core::mem::size_of::<Option<ScopeOf<'static, &'static str>>>() <= 48);

impl<'a> ExportsScope<'a> {
    pub fn view(self) -> ScopeView<'a> {
        self.0
    }
}

/// A finished scope as a read finds it: a working form's (a module of this fill, a crate held
/// whole, the decoded control form) or a dependency's exports record's, read in place.
pub enum ScopeOf<'h, N> {
    Built(&'h ScopeBuilder<'h, N>),
    Exports(ExportsScope<'h>),
}

impl<N> Clone for ScopeOf<'_, N> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<N> Copy for ScopeOf<'_, N> {}

impl<'h, N: Name> ScopeOf<'h, N> {
    /// The module's own binding of `name` in `ns`.
    pub fn get(self, ns: Namespace, name: N) -> Option<Binding> {
        match self {
            ScopeOf::Built(s) => s.get(ns, name).copied(),
            ScopeOf::Exports(s) => s.0.get(ns, name.as_ref()),
        }
    }

    /// Its glob edges, by source.
    pub fn globs(self) -> Globs<'h> {
        match self {
            ScopeOf::Built(s) => Globs::of(&s.globs),
            ScopeOf::Exports(s) => s.0.edges(),
        }
    }

    /// Where its `mod child` line falls in its textual scope (an exports scope has none).
    pub fn mark(self, child: ItemKey) -> Option<u32> {
        match self {
            ScopeOf::Built(s) => s.mark(child),
            ScopeOf::Exports(_) => None,
        }
    }

    /// Its textual scope, in order (an exports scope has none).
    pub fn textual(self) -> &'h [TextualDef<N>] {
        match self {
            ScopeOf::Built(s) => &s.textual,
            ScopeOf::Exports(_) => &[],
        }
    }
}

/// An enum's variants: a working form's slice or a record's rows, in declaration order.
#[derive(Clone, Copy, Debug)]
pub enum VariantsOf<'a> {
    Slice(&'a [Variant<&'a str>]),
    Rows(Variants<'a>),
}

/// Both constructors fix the run length and validate every name before iteration.
struct VariantIter<'a> {
    variants: VariantsOf<'a>,
    indices: core::ops::Range<usize>,
}

impl<'a> Iterator for VariantIter<'a> {
    type Item = Variant<&'a str>;

    fn next(&mut self) -> Option<Self::Item> {
        self.variants.get(self.indices.next()?)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.indices.size_hint()
    }
}

impl ExactSizeIterator for VariantIter<'_> {}

impl<'a> VariantsOf<'a> {
    pub fn len(self) -> usize {
        match self {
            VariantsOf::Slice(v) => v.len(),
            VariantsOf::Rows(v) => v.len(),
        }
    }

    pub fn is_empty(self) -> bool {
        self.len() == 0
    }

    /// Variant `i`.
    pub fn get(self, i: usize) -> Option<Variant<&'a str>> {
        match self {
            VariantsOf::Slice(v) => v.get(i).copied(),
            VariantsOf::Rows(v) => v.get(i),
        }
    }

    /// Every variant, in declaration order.
    pub fn iter(self) -> impl ExactSizeIterator<Item = Variant<&'a str>> + 'a {
        VariantIter { variants: self, indices: 0..self.len() }
    }

    /// The variant named `name` (the record's compared in place).
    pub fn find(self, name: &str) -> Option<VariantHit> {
        match self {
            VariantsOf::Slice(v) => variant_in(v, name),
            VariantsOf::Rows(v) => v.find(name),
        }
    }
}

/// A crate's reach list: a working form's keys or a record's 32-byte words, sorted either way.
#[derive(Clone, Copy, Debug)]
pub enum Reaches<'a> {
    Keys(&'a [CrateItemKey]),
    Words(&'a [[u8; KEY]]),
}

impl<'a> Reaches<'a> {
    pub fn len(self) -> usize {
        match self {
            Reaches::Keys(k) => k.len(),
            Reaches::Words(w) => w.len(),
        }
    }

    pub fn is_empty(self) -> bool {
        self.len() == 0
    }

    /// Key `i`.
    pub fn get(self, i: usize) -> Option<CrateItemKey> {
        match self {
            Reaches::Keys(k) => k.get(i).copied(),
            Reaches::Words(w) => w.get(i).map(|w| CrateItemKey(ContentId(*w))),
        }
    }

    /// Every key, in the held order.
    pub fn iter(self) -> impl ExactSizeIterator<Item = CrateItemKey> + 'a {
        let all = self;
        (0..all.len()).map(move |i| match all {
            Reaches::Keys(k) => k[i],
            Reaches::Words(w) => CrateItemKey(ContentId(w[i])),
        })
    }
}

#[cfg(test)]
mod bzcs_v12_export_bloom_tests {
    use super::*;
    use blaze_own::testing::{TestArena, TestArenaOpts};
    use blaze_sim::{Broke, Config};
    use blaze_surface::{BindingState, Def, DefKind, GlobEdge, Origin, ScopeEntry, Visibility};

    fn key(tag: &str) -> ItemKey {
        ItemKey(ContentId::of("bzcs v12 bloom test", tag.as_bytes()))
    }

    #[test]
    fn builder_bloom_matches_encoded_macros_globs_and_refusals() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let root = key("root");
        let mut builder = guard(ScopeBuilder::new(root), alloc);
        let scope = &mut builder.0;
        let check = |scope: Builder<'_>, expected: u128| {
            let record = encoded(root, scope, scope.write(alloc).expect("encode scope"));
            let mut scratch = guard(Vec::new(), alloc);
            let actual = with alloc = alloc { scope_export_bloom(root, &record.bytes, &mut scratch.0) };
            assert_eq!(record.bloom, actual);
            assert_eq!(record.bloom, expected);
        };
        with alloc = alloc {
            scope.globs.push(GlobEdge { source: Def::module(key("sub")), vis: Visibility::Restricted(root), expansion: 0 });
            scope.macro_exports.push(TextualDef { name: "made", def: key("made"), expansion: 1, shapes: crate::MacroShapes::FN_LIKE });
        }
        check(scope, name_bloom_bits(Namespace::Macros, "made"));
        scope.globs[0].vis = Visibility::Restricted(key("ancestor"));
        check(scope, u128::MAX);
        scope.globs.clear();
        for why in [blaze_surface::RefusedWhy::BuildScriptOutputs, blaze_surface::RefusedWhy::UnknownEnv, blaze_surface::RefusedWhy::Expansion] {
            scope.errors.clear();
            with alloc = alloc {
                scope.errors.push(ScopeError::Refused { call: key("call"), name: "made", why });
            }
            check(scope, u128::MAX);
        }
    }

    #[test]
    fn export_bloom_zero_false_negatives_and_checked_canonical() {
        const NAMES: [&str; 12] = ["alpha", "beta", "gamma", "delta", "eps", "zeta", "eta", "theta", "iota", "kappa", "lambda", "mu"];
        const NSS: [Namespace; 3] = [Namespace::Types, Namespace::Values, Namespace::Macros];

        let heap = blaze_own::testing::heap();
        blaze_sim::check(Config::cases(200), |tape| {
            let alloc = heap.alloc();
            let arena = TestArena::new(TestArenaOpts { chunk: 16 << 10 });
            let bump = arena.arena().bump();
            let krate = CrateItemKey(ContentId::of("bzcs v12 krate", &[u8::try_from(tape.range(0..256, "k")).expect("byte draw")]));
            let root = key("root");
            let sub = key("sub");

            let mut builder = guard(ScopeBuilder::new(root), alloc);
            let sb_root = &mut builder.0;
            let count = tape.index(8, "n_bindings");
            let mut exported = GuardedVec::new_in(alloc);
            for i in 0..count {
                let ns = NSS[tape.index(NSS.len(), "ns")];
                let name = NAMES[tape.index(NAMES.len(), "name")];
                let is_pub = tape.bool("pub");
                let vis = if is_pub { Visibility::Public } else { Visibility::Restricted(root) };
                let def = Def { key: key(NAMES[(i + 1) % NAMES.len()]), kind: DefKind::Other };
                if !sb_root.bindings.iter().any(|e| e.ns == ns && e.name == name) {
                    with alloc = alloc {
                        sb_root.bindings.push(ScopeEntry {
                            ns,
                            name,
                            binding: Binding { def, vis, origin: Origin::Declared, expansion: 0, state: BindingState::Determined },
                        });
                    }
                    if is_pub {
                        exported.push((ns, name));
                    }
                }
            }
            sb_root.bindings.sort_unstable_by(|a, b| (a.ns, a.name).cmp(&(b.ns, b.name)));
            let has_glob = tape.bool("glob");
            if has_glob {
                with alloc = alloc {
                    sb_root.globs.push(GlobEdge { source: Def::module(sub), vis: Visibility::Public, expansion: 0 });
                }
            }
            let root_scope = sb_root.write(alloc).map_err(|e| Broke::Oracle(std::format!("write scope: {e:?}")))?;
            let root_scope = encoded(root, sb_root, root_scope);
            let sub_builder = guard(ScopeBuilder::<&str>::new(sub), alloc);
            let sub_scope = sub_builder.0.write(alloc).map_err(|e| Broke::Oracle(std::format!("write sub: {e:?}")))?;
            let mods = [
                Module { key: root, scope: &root_scope.bytes, chain: None },
                Module { key: sub, scope: &sub_scope, chain: Some(&[sub, root]) },
            ];
            let parts = Parts {
                key: krate,
                root,
                edition: Edition::E2024,
                proc_key: None,
                errored: false,
                name: "demo",
                reaches: &[],
                modules: &mods,
                enums: &[],
                macros: &[],
                macro_effects: None,
            };
            let raw = write(&parts, alloc).map_err(|e| Broke::Oracle(std::format!("write bzcs: {e:?}")))?;
            let direct = write_with_blooms(&parts, &[root_scope.bloom, 0], Some(&[]), alloc)
                .map_err(|e| Broke::Oracle(std::format!("write with builder masks: {e:?}")))?;
            assert_eq!(direct.as_slice(), raw.as_slice());
            let aligned_bytes = crate::resolve::aligned(&raw, bump);
            let verified = Verified::check(aligned_bytes).map_err(|e| Broke::Oracle(std::format!("check: {e:?}")))?;
            let dep = DepRecord::open(verified);
            let lazy = Verified::check_header(aligned_bytes).map_err(|e| Broke::Oracle(std::format!("check header: {e:?}")))?;
            assert_eq!(dep.name(), parts.name);
            assert_eq!(DepRecord::open(lazy).name(), parts.name);

            // Zero false negatives for every exported binding.
            for &(ns, name) in exported.iter() {
                if !dep.may_export(root, ns, name) {
                    return Err(Broke::Oracle(std::format!("false negative for ({ns:?}, {name})")));
                }
            }
            // Public glob forces u128::MAX.
            if has_glob && dep.module_export_bloom(root) != Some(u128::MAX) {
                return Err(Broke::Oracle(std::string::String::from("exported glob must store u128::MAX bloom")));
            }
            // Empty submodule exports nothing and absent module returns false.
            if dep.module_export_bloom(sub) != Some(0) {
                return Err(Broke::Oracle(std::string::String::from("empty module must store 0 bloom")));
            }
            if dep.may_export(key("absent"), Namespace::Types, "alpha") {
                return Err(Broke::Oracle(std::string::String::from("absent module must return false")));
            }
            Ok(())
        });

        // Corrupted `export_bloom` bytes must be refused by `Verified::check`.
        let alloc = heap.alloc();
        let arena = TestArena::new(TestArenaOpts { chunk: 16 << 10 });
        let bump = arena.arena().bump();
        let krate = CrateItemKey(ContentId([0x55; 32]));
        let root = key("corrupt_root");
        let mut sb = guard(ScopeBuilder::new(root), alloc);
        with alloc = alloc {
            sb.0.bindings.push(ScopeEntry {
                ns: Namespace::Values,
                name: "pub_fn",
                binding: Binding {
                    def: Def { key: key("d"), kind: DefKind::Other },
                    vis: Visibility::Public,
                    origin: Origin::Declared,
                    expansion: 0,
                    state: BindingState::Determined,
                },
            });
        }
        let scope = sb.0.write(alloc).expect("write scope");
        let mods = [Module { key: root, scope: &scope, chain: None }];
        let parts = Parts {
            key: krate,
            root,
            edition: Edition::E2024,
            proc_key: None,
            errored: false,
            name: "corrupt",
            reaches: &[],
            modules: &mods,
            enums: &[],
            macros: &[],
            macro_effects: None,
        };
        let mut raw = write(&parts, alloc).expect("write bzcs");
        // Exact same crate and row, different backing. A cached bit from the original
        // scope must not bypass the typed first read of a corrupt copy.
        let original = crate::resolve::aligned(&raw, bump);
        let lazy = Verified::check_header(original).expect("exports header");
        let cache = lazy.new_module_cache(alloc);
        let record = DepRecord::open(lazy.bind_cache(&cache));
        assert!(matches!(record.try_scope(root), Ok(Some(_))));
        assert!(matches!(record.try_scope(root), Ok(Some(_))));
        assert!(matches!(record.try_scope(key("missing")), Ok(None)));
        let blob_at = idx(le32(&raw, field_of(BLOB) + 4));
        raw[blob_at] ^= 1;
        let copied = crate::resolve::aligned(&raw, bump);
        let other = Verified::check_header(copied).expect("intact outer header");
        let corrupt = DepRecord::open(other.bind_cache(&cache));
        assert!(matches!(corrupt.try_scope(root), Err(RecordRead::Scope { module, .. }) if module == root));
        assert!(corrupt.scope(root).is_none());
        assert!(Verified::check(copied).is_err());
        raw[blob_at] ^= 1;
        let mod_at = idx(le32(&raw, field_of(MODULES) + 4));
        raw[mod_at + 48] ^= 0xFF;
        let aligned_corrupt = crate::resolve::aligned(&raw, bump);
        assert!(matches!(Verified::check(aligned_corrupt), Err(RecordRead::BadByte { what: "module export bloom", .. })));
    }
}

/// Domain for the 128-bit `(ns, ident)` Bloom mask used for module exports.
pub const BLOOM_DOMAIN: &str = "blaze v2 interface bloom 1";

pub(crate) fn ns_bloom_tag(ns: Namespace) -> u8 {
    match ns {
        Namespace::Types => 0,
        Namespace::Values => 1,
        Namespace::Macros => 2,
    }
}

/// Maps `(ns, name)` to a deterministic 2-bit mask inside a 128-bit Bloom filter (`u128`).
#[inline]
pub fn name_bloom_bits(ns: Namespace, name: &str) -> u128 {
    static BLOOM: blaze_ids::Domain = blaze_ids::Domain::new(BLOOM_DOMAIN);
    let digest = crate::cell_key::tagged_digest(&BLOOM, ns_bloom_tag(ns), &[], name.as_bytes());
    let b0 = u32::from(digest.0[0] & 127);
    let b1 = u32::from(digest.0[1] & 127);
    (1u128 << b0) | (1u128 << b1)
}

/// Returns `true` if `mask` may contain `(ns, name)` (zero false negatives).
#[inline]
pub fn bloom_may_contain(mask: u128, ns: Namespace, name: &str) -> bool {
    let bits = name_bloom_bits(ns, name);
    (mask & bits) == bits
}

#[inline]
pub(crate) fn is_exported_vis(module: ItemKey, vis: blaze_surface::Visibility) -> bool {
    vis != blaze_surface::Visibility::Restricted(module)
}

/// Computes the canonical 128-bit export Bloom mask for `module`'s [`ScopeView`].
///
/// Returns `u128::MAX` if `view` carries any exported glob edge or a refused macro call (so
/// `may_export` has zero false negatives); otherwise the bitwise OR of [`name_bloom_bits`] over
/// every exported binding and every `#[macro_export]` definition in `view`.
pub fn mod_export_bloom(view: &ScopeView<'_>, module: ItemKey) -> u128 {
    export_bloom(module, view.refused().is_some(), view.globs(), view.bindings(), view.macro_exports())
}

fn export_bloom<'a>(
    module: ItemKey,
    refused: bool,
    globs: impl Iterator<Item = GlobEdge>,
    bindings: impl Iterator<Item = ScopeEntry<&'a str>>,
    macros: impl Iterator<Item = TextualDef<&'a str>>,
) -> u128 {
    if refused {
        return u128::MAX;
    }
    for edge in globs {
        if is_exported_vis(module, edge.vis) {
            return u128::MAX;
        }
    }
    let mut bits = 0u128;
    for entry in bindings {
        if is_exported_vis(module, entry.binding.vis) {
            bits |= name_bloom_bits(entry.ns, entry.name);
        }
    }
    for def in macros {
        bits |= name_bloom_bits(Namespace::Macros, def.name);
    }
    bits
}
