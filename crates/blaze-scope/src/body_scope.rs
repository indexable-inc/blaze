//! D189 step 4: `BodyScope(body)`. A body's block scopes are the BODY'S OWN: solved by the one
//! cell solver over the body's own block tree, the outermost blocks' parent the body's module
//! in the crate's FINISHED names, after the crate's names are finished
//! ([`crate::resolve::solve_held_body`], `crate::cells::solve_body_in`). Nothing of the crate is
//! solved again; nothing the crate solve wrote moves.
//!
//! [`body_scope`] is the one function: a surface body's `BodyScope` task calls it once and its
//! record ([`BodyScope`]) is written once; any other body's lowering calls the same function in
//! its own process when it meets a block that writes an item. Under `BlockScopes::Modules` (the
//! default) nothing here runs: the crate solve makes every block a module of the crate
//! (resolve.rs `make_blocks`), as before.
//!
//! The record's KEY is from text, before the work (rules 21, 65): [`body_scope_key`], the
//! version, `BlockScopes::Bodies.key_byte()`, the crate, the body's item key and module, and
//! the body's text. Its READ LIST is what the solve read outside the body's text
//! ([`crate::resolve::BodyReads`]): each finished module of the crate a block's lookup read,
//! with its scope's bytes; each enum of the crate asked of, with its variants; each macro of
//! the crate a call expanded, with its source's digest; every question asked of the
//! dependencies; and the body's cut of its module's `macro_rules!` sequence. An edit to a name
//! the body reads moves the READ LIST, not the key: the record is valid by its key, or else by
//! its read list checked against today's facts (AGENTS.md, the design), so an edit elsewhere
//! re-checks the list and keeps the record when what it read is unchanged.
//!
//! A block is named by its ORDINAL ([`BlockRow::ordinal`]): the index of its `{` among the
//! body's WRITTEN blocks, in the order their `{` is written, from 0 (a written block holds an
//! item that makes a module, a macro call in statement position, or a local `fn`/`const`/
//! `static` whose own body writes one, or is around such a block: crate::expanded_blocks
//! `written`). It is the `N` of the block's module name (`__blaze_block_N`, crate::blocks), so
//! the module's key is `(body, ordinal)`: it is stable under every edit outside the body's text,
//! and under an edit inside it that adds or removes no written block before it.

#![blaze::sans_io]

use core::fmt;

use blaze_id::{CrateItemKey, ItemKey};
use blaze_ids::{ContentId, Hasher};
use blaze_own::cap::Vec;
use blaze_own::{Alloc, Arena, Bump};
use blaze_surface::{BuildError, ExternTarget, Namespace, Rename, ScopeBuilder};

use crate::guarded::{Guarded, GuardedVec, guard};
use crate::prepares::Prepares;
use crate::resolve::{At, BodyDeps, BodyReads, BodySolveError, BodySolved, CrateInput, CrateNames, HeldBody, ReadTree, SourceTexts, solve_held_body_scratch};
use crate::surface::BlockScopes;
use crate::{Def, DefKind};

mod impl_table;
pub mod merged;
mod view;
mod world;

pub use view::{BodyScopeReadError, BodyScopeView, ImplAt, RoundTripDiff};
pub use impl_table::{BlockScopesVerdict, BlocksTally, DifferentialError, ImplDiff, ImplHeaders, ImplRow, ModulesSide, OneLine, bodies_impl_table, impl_diff, inside_only, modules_impl_table, written_in_a_body};
pub use world::{BodyWorld, RecordBodyWorld};

/// Version 7 invalidates solves that reset macro depth across module boundaries
/// or omitted the crate's recursion limit from the read digest.
pub const BODY_SCOPE_VERSION: u32 = 7;

const KEY_DOMAIN: &str = "blaze-scope body scope 1";
const READS_DOMAIN: &str = "blaze-scope body scope reads 3";
const MAGIC: [u8; 4] = *b"BSCP";

/// One block's module of the body: its scope, the names it declares, where it is.
#[derive(Debug)]
pub struct BlockRow<'a> {
    pub origin: crate::blocks::ModuleOrigin,
    pub module: ItemKey,
    /// Its ordinal among the body's written blocks (the module doc); `None` for a module made
    /// inside a block, not by the body's own text (an expansion's module or block, or a block
    /// of a local item's body), named by its key alone, which is made from the text that
    /// wrote it.
    pub ordinal: Option<u32>,
    /// The block or module around it: the body's module for an outermost block.
    pub parent: Option<ItemKey>,
    /// What it declares, in text order: its items, then its `mod`s, as its lowering lists them,
    /// then the names its `extern crate`s bind.
    pub declared: GuardedVec<'a, (Namespace, &'a str, Def)>,
    /// Its whole scope, as the cell core wrote it.
    pub scope: Guarded<'a, ScopeBuilder<'a, &'a str>>,
}

/// One `impl` written anywhere in the body (a block's, or in a module a block's call wrote).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct BodyImpl<'a> {
    pub key: ItemKey,
    /// The module its header and members are read in.
    pub module: ItemKey,
    /// Its header as written (`impl<T> Tr for X<T>`).
    pub header: &'a str,
}

/// One local item an impl of the body may reach: every type-namespace item a block declares
/// that is no module (a struct, enum, union, trait or alias): a superset of those the body's
/// impls name (rule 3: never fewer).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct LocalHead<'a> {
    pub key: ItemKey,
    pub module: ItemKey,
    pub name: &'a str,
}

/// One body's `BodyScope` record.
#[derive(Debug)]
pub struct BodyScope<'a> {
    /// [`body_scope_key`].
    pub key: ContentId,
    /// The digest of the read list ([`reads_digest`]): with the key, what the record is
    /// checked by.
    pub reads: ContentId,
    /// The digest of the body's impl rows as the crate's impl table takes them
    /// ([`merged::impl_rows_digest`]: each impl's key, module, header and filing through the
    /// body's blocks). What the crate's merged impl table is keyed by, so an edit to the body's
    /// statements that moves no impl moves no table (D189 step 5, S2).
    pub impl_rows: ContentId,
    /// Each block's module, by key.
    pub blocks: GuardedVec<'a, BlockRow<'a>>,
    /// Each impl, by key.
    pub impls: GuardedVec<'a, BodyImpl<'a>>,
    /// Each local item an impl may reach, by key.
    pub locals: GuardedVec<'a, LocalHead<'a>>,
    /// The body's outermost block modules, sorted.
    pub outermost: GuardedVec<'a, ItemKey>,
    /// Shared textual boundary of the outermost blocks in their enclosing module.
    pub cut: Option<u32>,
    /// The whole solve: the tables, expansions and notes its items add (what the body's own
    /// check and the impl table read beside the rows).
    pub solved: BodySolved<'a>,
}

/// Why `body_scope` gave no record: a typed refusal naming the body (rules 3, 19).
#[derive(Clone, Debug)]
pub enum BodyScopeRefusal<'a> {
    /// A `#[macro_export]` macro an EXPANSION in the body wrote (not literal in the body's
    /// text): it would be a name of the crate root, which the finished names do not hold and
    /// no read of the body's text shows (D189: Names solves module-level items only).
    ExportedFromExpansion {
        body: ItemKey,
        /// The block's module the expansion lowered into.
        block: ItemKey,
        name: &'a str,
        def: ItemKey,
        /// The call whose expansion wrote it, and that call's macro name, where the tables
        /// place the definition in an expansion.
        call: Option<ItemKey>,
        call_name: Option<&'a str>,
    },
    /// The body's blocks could not be decided: the solve's own refusal, named
    /// ([`BodySolveError`]: a read the finished names cannot answer, an ambiguity, a walk out of
    /// the body with no cut, too many rounds, or unavailable proc-macro module exports).
    Undecided { body: ItemKey, error: BodySolveError<'a> },
    /// The record's read list or bytes could not be written.
    Record { body: ItemKey, error: BuildError },
    /// An impl of the body could not be filed (its header's tokens), so its rows digest could
    /// not be made.
    Rows { body: ItemKey, error: crate::items_record::ItemsRecordError },
}

impl fmt::Display for BodyScopeRefusal<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            BodyScopeRefusal::ExportedFromExpansion { body, block, name, def, call, call_name } => write!(
                f,
                "body {body:?}: block {block:?}: `#[macro_export] macro_rules! {name}` ({def:?}) is written by the expansion of {} ({call:?}): an exported macro from an expansion in a body is refused under --block-scopes=bodies (D189 step 4)",
                call_name.unwrap_or("a call")
            ),
            BodyScopeRefusal::Undecided { body: _, error } => write!(f, "{error} (D189 step 4, rule 3)"),
            BodyScopeRefusal::Record { body, error } => write!(f, "body {body:?}: its BodyScope record: {error:?}"),
            BodyScopeRefusal::Rows { body, error } => write!(f, "body {body:?}: an impl's filing for its impl rows digest: {error:?}"),
        }
    }
}

/// The key of `body`'s `BodyScope` record (rules 21, 65: from text, before the work): the
/// version, the strategy's byte, the crate, the body's item key and module, and its text.
pub fn body_scope_key(krate: CrateItemKey, body: &HeldBody<'_>) -> ContentId {
    body_scope_key_from_parts(krate, body.src.key, body.src.module, body.src.text)
}

/// [`body_scope_key`] directly from `(krate, body_key, module, body_text)` so record-backed
/// callers do not need an in-memory [`HeldBody`].
pub fn body_scope_key_from_parts(krate: CrateItemKey, body_key: ItemKey, module: ItemKey, text: &str) -> ContentId {
    let mut h = Hasher::new(KEY_DOMAIN);
    h.update(&BODY_SCOPE_VERSION.to_le_bytes())
        .update(&[BlockScopes::Bodies.key_byte()])
        .update(&krate.0.0)
        .update(&body_key.0.0)
        .update(&module.0.0)
        .update(&u64::try_from(text.len()).unwrap_or(u64::MAX).to_le_bytes())
        .update(text.as_bytes());
    h.finish()
}

/// Record-backed analogue of [`reads_digest`]: hashes the same read list from a persisted
/// [`crate::names_record::NamesRecord`], producing a byte-identical digest to [`reads_digest`].
pub fn reads_digest_from_records(
    names: &crate::names_record::NamesRecord<'_>,
    cut: Option<u32>,
    reads: &BodyReads<'_>,
    alloc: Alloc<'_>,
) -> Result<ContentId, BuildError> {
    let mut h = Hasher::new(READS_DOMAIN);
    h.update(&names.crate_root().head().recursion_limit.to_le_bytes());
    match cut {
        Some(len) => h.update(&[1]).update(&len.to_le_bytes()),
        None => h.update(&[0]),
    };
    h.update(&count(reads.modules.len()));
    for m in reads.modules.iter() {
        h.update(&m.0.0).update(&[u8::from(names.anonymous(*m))]);
        match names.scope(*m) {
            Some(view) => {
                let scope = with alloc = alloc { guard(ScopeBuilder::from(&view), alloc) };
                let bytes = scope.0.write(alloc)?;
                h.update(&[1]).update(&count(bytes.len())).update(&bytes);
            }
            None => {
                h.update(&[0]);
            }
        }
    }
    h.update(&count(reads.enums.len()));
    for e in reads.enums.iter() {
        h.update(&e.0.0);
        match names.variants(*e) {
            Some(vs) => {
                h.update(&[1]).update(&count(vs.len()));
                for v in vs.iter() {
                    h.update(&v.key.0.0).update(&[u8::from(v.record)]).update(&count(v.name.len())).update(v.name.as_bytes());
                }
            }
            None => {
                h.update(&[0]);
            }
        }
    }
    h.update(&count(reads.macros.len()));
    for (k, d) in reads.macros.iter() {
        h.update(&k.0.0).update(&d.0);
    }
    h.update(&count(reads.deps.len())).update(&reads.deps);
    Ok(h.finish())
}

/// The digest of a body solve's read list as today's facts answer it: each read with what it
/// read now (a finished scope's bytes, an enum's variants, a macro source's digest), the
/// dependencies' questions, and the body's cut. Equal digests: the record still holds.
pub fn reads_digest(c: &CrateNames<'_>, cut: Option<u32>, reads: &BodyReads<'_>, alloc: Alloc<'_>) -> Result<ContentId, BuildError> {
    let mut h = Hasher::new(READS_DOMAIN);
    h.update(&c.crate_root.0.head.recursion_limit.to_le_bytes());
    match cut {
        Some(len) => h.update(&[1]).update(&len.to_le_bytes()),
        None => h.update(&[0]),
    };
    h.update(&count(reads.modules.len()));
    for m in reads.modules.iter() {
        h.update(&m.0.0).update(&[u8::from(c.anonymous(*m))]);
        match c.done.get(m) {
            Some(r) => {
                let bytes = r.scope.0.write(alloc)?;
                h.update(&[1]).update(&count(bytes.len())).update(&bytes);
            }
            None => {
                h.update(&[0]);
            }
        }
    }
    h.update(&count(reads.enums.len()));
    for e in reads.enums.iter() {
        h.update(&e.0.0);
        match c.tables.enums.get(e) {
            Some(vs) => {
                h.update(&[1]).update(&count(vs.len()));
                for v in vs.iter() {
                    h.update(&v.key.0.0).update(&[u8::from(v.record)]).update(&count(v.name.len())).update(v.name.as_bytes());
                }
            }
            None => {
                h.update(&[0]);
            }
        }
    }
    h.update(&count(reads.macros.len()));
    for (k, d) in reads.macros.iter() {
        h.update(&k.0.0).update(&d.0);
    }
    h.update(&count(reads.deps.len())).update(&reads.deps);
    Ok(h.finish())
}

fn count(n: usize) -> [u8; 8] {
    u64::try_from(n).unwrap_or(u64::MAX).to_le_bytes()
}

/// `BodyScope(body)`: the blocks of `body` of the finished crate `c`, solved as the body's own
/// ([`crate::resolve::solve_held_body`]) over its dependencies `deps`, as a record ([`BodyScope`]). `input` and
/// `source` are the crate's input and its index for `sources`, as its crate solve had them.
#[expect(clippy::too_many_arguments, reason = "one body's every input, named")]
pub fn body_scope<'a, S: SourceTexts<'a>>(
    c: &'a CrateNames<'a>,
    deps: &BodyDeps<'_, 'a>,
    input: &CrateInput<'a>,
    source: usize,
    body: HeldBody<'a>,
    sources: &S,
    prepares: &'a Prepares<'a>,
    alloc: Bump<'a>,
) -> Result<BodyScope<'a>, BodyScopeRefusal<'a>> {
    let tree = ReadTree::of(c, alloc).map_err(|error| BodyScopeRefusal::Undecided { body: body.src.key, error: BodySolveError::TreeRecord { body: body.src.key, error } })?;
    body_scope_in(&tree, deps, input, source, body, sources, prepares, alloc)
}

/// [`body_scope`] given the crate's tree record already read ([`crate::resolve::ReadTree`]):
/// what a pass over a crate's held bodies calls, reading the record once for all of them.
#[expect(clippy::too_many_arguments, reason = "one body's every input, named")]
pub fn body_scope_in<'a, S: SourceTexts<'a>>(
    tree: &ReadTree<'a>,
    deps: &BodyDeps<'_, 'a>,
    input: &CrateInput<'a>,
    source: usize,
    body: HeldBody<'a>,
    sources: &S,
    prepares: &'a Prepares<'a>,
    alloc: Bump<'a>,
) -> Result<BodyScope<'a>, BodyScopeRefusal<'a>> {
    body_scope_scratch(tree, deps, input, source, body, sources, prepares, &crate::task::Scratch::kept, alloc)
}

/// [`body_scope_in`] with the body's working memory in the driver's scratch `hook`, reset
/// after each use (crate::task::Scratch::run): the cell core's solve of the blocks
/// (resolve.rs `solve_held_body_scratch`) and the bytes of each finished scope the read list
/// digests ([`reads_digest`]). Both are the size of the crate, not of the body; a pass over
/// every held body of a crate calls this so its frame holds the records, never bodies ×
/// modules (crate_scope.rs `block_scopes_bodies_side`). The record is equal under both hooks.
#[expect(clippy::too_many_arguments, reason = "one body's every input, named, and the driver's scratch")]
pub fn body_scope_scratch<'a, S: SourceTexts<'a>>(
    tree: &ReadTree<'a>,
    deps: &BodyDeps<'_, 'a>,
    input: &CrateInput<'a>,
    source: usize,
    body: HeldBody<'a>,
    sources: &S,
    prepares: &'a Prepares<'a>,
    hook: crate::task::ScratchHook<'_>,
    bump: Bump<'a>,
) -> Result<BodyScope<'a>, BodyScopeRefusal<'a>> {
    let c = tree.names();
    let at = body.src.key;
    // Record-backed bodies have a u32 text_len already. A caller-created
    // HeldBody must also fit the nested scanner's byte offsets.
    if u32::try_from(body.src.text.len()).is_err() {
        return Err(BodyScopeRefusal::Record { body: at, error: BuildError::TooLarge { table: "body text" } });
    }
    let key = body_scope_key(c.key, &body);
    let solved = solve_held_body_scratch(tree, deps, input, source, body, sources, prepares, hook, bump).map_err(|error| BodyScopeRefusal::Undecided { body: at, error })?;

    finish_body(BodyHost::Memory(c, body.cut), at, body.src.text, key, solved, hook, bump)
}

/// Record-backed [`body_scope_scratch`] (D189 Step 2): solves one held body's `BodyScope` record
/// directly from [`crate::resolve::RecordHost`] + [`crate::held_bodies_record::HeldBodyRow`]
/// without retaining [`CrateNames`] in memory.
#[expect(clippy::too_many_arguments, reason = "record-backed BodyScope inputs, each named")]
pub fn body_scope_from_records<'a, S: SourceTexts<'a>>(
    host: &crate::resolve::RecordHost<'a>,
    row: crate::held_bodies_record::HeldBodyRow<'a>,
    deps: &BodyDeps<'_, 'a>,
    input: crate::resolve::RecordBodyInput<'a>,
    source: usize,
    sources: &S,
    prepares: &'a Prepares<'a>,
    hook: crate::task::ScratchHook<'_>,
    bump: Bump<'a>,
) -> Result<BodyScope<'a>, BodyScopeRefusal<'a>> {
    let krate = host.names.key();
    let at = row.key;
    let (body_text, _) = host.held_source(row).map_err(|error| BodyScopeRefusal::Undecided { body: at, error })?;
    let key = body_scope_key_from_parts(krate, row.key, row.module, body_text);
    let solved = crate::resolve::solve_held_body_from_records(host, row, deps, input, source, sources, prepares, hook, bump)
        .map_err(|error| BodyScopeRefusal::Undecided { body: at, error })?;

    finish_body(BodyHost::Records(host, row.cut), at, body_text, key, solved, hook, bump)
}

/// Where to look up the finished names and the body's textual cut.
enum BodyHost<'r, 'a> {
    Memory(&'r CrateNames<'a>, Option<u32>),
    Records(&'r crate::resolve::RecordHost<'a>, Option<u32>),
}

fn finish_body<'a>(
    host: BodyHost<'_, 'a>,
    at: ItemKey,
    text: &str,
    key: ContentId,
    mut solved: BodySolved<'a>,
    hook: crate::task::ScratchHook<'_>,
    bump: Bump<'a>,
) -> Result<BodyScope<'a>, BodyScopeRefusal<'a>> {
    let alloc = bump.alloc();
    let krate = match host {
        BodyHost::Memory(c, _) => c.key,
        BodyHost::Records(records, _) => records.names.key(),
    };
    // The ordinals: the body's written blocks in text order, as crate::blocks numbers them.
    let nested = with alloc = alloc { blaze_zir::nested::scan(text) };
    let ordinals = with alloc = alloc {
        block_ordinals(krate, at, &nested)
    };
    let ordinals = ordinals.0.as_slice();

    let scopes = core::mem::replace(&mut solved.scopes, GuardedVec::new_in(alloc));
    let mut blocks: GuardedVec<'a, BlockRow<'a>> = GuardedVec::with_capacity_in(scopes.len(), alloc);
    let mut locals: GuardedVec<'a, LocalHead<'a>> = GuardedVec::new_in(alloc);
    for (module, scope) in scopes {
        // An exported macro an expansion of the body wrote (cells/write.rs lists a module's
        // `#[macro_export]`s from an expansion, depth > 0, in `macro_exports`).
        if let Some(d) = scope.0.macro_exports.first() {
            let call = match solved.tables.texts.get(&d.def) {
                Some((_, At::Expansion(call))) => Some(*call),
                Some((_, At::File(_))) | None => None,
            };
            let call_name = call.and_then(|k| solved.tables.calls.get(&k).map(|s| s.name));
            return Err(BodyScopeRefusal::ExportedFromExpansion { body: at, block: module, name: d.name, def: d.def, call, call_name });
        }
        let made = solved.made.get(&module).ok_or(BodyScopeRefusal::Undecided {
            body: at,
            error: BodySolveError::HeldBodySource { body: at, why: "body scope missing its made module" },
        })?;
        let declared = {
            let mut declared: GuardedVec<'a, (Namespace, &'a str, Def)> = GuardedVec::new_in(alloc);
            for it in made.decls.0.items.iter() {
                declared.push((it.ns, it.name, it.def));
                if it.ns == Namespace::Types && it.def.kind != DefKind::Module {
                    locals.push(LocalHead { key: it.def.key, module, name: it.name });
                }
            }
            for ch in made.decls.0.mods.iter() {
                if !solved.made.get(&ch.module).map_or(false, |child| child.origin.is_block()) {
                    declared.push((Namespace::Types, ch.name, Def::module(ch.module)));
                }
            }
            // The Reference, "Extern crate declarations" [items.extern-crate.intro]: "The
            // external crate is then bound into the declaring scope as the given identifier in
            // the type namespace" (proptest's `prop_assert!` writes `if !c { extern crate
            // alloc; .. alloc::format!(..) }`): a name the block declares, its definition the
            // crate's root as the block's scope binds it. `as _` binds nothing, and `extern
            // crate self;` without `as` is no binding ([items.extern-crate.self]). The cells
            // bind every one they accept in the block's own scope; one they refuse fails the
            // solve before this (`Unwritten`), so a name the scope lacks is no binding here.
            for ec in made.decls.0.extern_crates.iter() {
                let name = match (ec.rename, ec.target) {
                    (Rename::To(name), _) | (Rename::Same, ExternTarget::Dep(name)) => name,
                    (Rename::Underscore, _) | (Rename::Same, ExternTarget::SelfCrate) => continue,
                };
                if let Some(bound) = scope.0.get(Namespace::Types, name) {
                    declared.push((Namespace::Types, name, bound.def));
                }
            }
            declared
        };
        let ordinal = ordinals.binary_search_by_key(&module, |o| o.0).ok().and_then(|i| ordinals.get(i).map(|o| o.1));
        blocks.push(BlockRow { origin: made.origin, module, ordinal, parent: made.info.parent, declared, scope });
    }
    blocks.sort_unstable_by_key(|b| b.module);
    locals.sort_unstable();
    locals.dedup();

    let mut impls: GuardedVec<'a, BodyImpl<'a>> = GuardedVec::with_capacity_in(solved.tables.impls.len(), alloc);
    impls.extend(solved.tables.impls.iter().map(|i| BodyImpl { key: i.key, module: i.module, header: i.header }));
    impls.sort_unstable();

    let reads = crate::task::Scratch::run(hook, Arena::of(bump), |work| match host {
        BodyHost::Memory(c, cut) => reads_digest(c, cut, &solved.reads, work.alloc()),
        BodyHost::Records(records, cut) => reads_digest_from_records(&records.names, cut, &solved.reads, work.alloc()),
    }).map_err(|error| BodyScopeRefusal::Record { body: at, error })?;
    let outermost = core::mem::replace(&mut solved.outermost, GuardedVec::new_in(alloc));
    let cut = match host {
        BodyHost::Memory(_, cut) | BodyHost::Records(_, cut) => cut,
    };
    let mut scope = BodyScope { key, reads, impl_rows: ContentId([0; 32]), blocks, impls, locals, outermost, cut, solved };
    // File through the body's own blocks before digesting.
    scope.impl_rows = match host {
        BodyHost::Memory(c, _) => merged::body_rows(c, &scope, alloc)
            .map(|rows| merged::impl_rows_digest(&scope, &rows)),
        BodyHost::Records(records, _) => merged::body_rows_from_records(records, &scope, alloc)
            .map(|rows| merged::impl_rows_digest(&scope, &rows)),
    }.map_err(|error| BodyScopeRefusal::Rows { body: at, error })?;
    Ok(scope)
}

fn block_ordinals<'a>(
    krate: CrateItemKey,
    body: ItemKey,
    nested: &blaze_zir::nested::Nested<'_>,
) -> Guarded<'a, Vec<(ItemKey, u32)>> using alloc: Alloc<'a> {
    let keys = crate::blocks::block_modules(krate, body, nested, alloc);
    let mut ordinals = guard(Vec::with_capacity(keys.len()), alloc);
    for &key in keys.iter().flatten() {
        // The writer refuses the reserved value instead of aliasing a smaller ordinal.
        let ordinal = u32::try_from(ordinals.0.len()).unwrap_or(u32::MAX);
        ordinals.0.push((key, ordinal));
    }
    if !nested.head_calls.is_empty() {
        let ordinal = u32::try_from(ordinals.0.len()).unwrap_or(u32::MAX);
        ordinals.0.push((crate::blocks::head_call_module(krate, body), ordinal));
    }
    ordinals.0.sort_unstable();
    ordinals
}

impl<'a> BodyScope<'a> {
    /// The record's bytes: one deterministic layout (every list sorted by key, integers little
    /// endian, each string and scope by its length): the magic, the version, the key, the read
    /// list's digest, the impl rows' digest (version 3), the blocks (module, origin byte, ordinal or `u32::MAX`, parent or zeros, the declared
    /// names, the scope's own record bytes), the impls (key, module, header), the locals (key,
    /// module, name), the outermost blocks and their cut (`u32::MAX` for absent).
    pub fn write<'o>(&self, alloc: Alloc<'o>) -> Result<GuardedVec<'o, u8>, BuildError> {
        let mut out: GuardedVec<'o, u8> = GuardedVec::new_in(alloc);
        out.extend_from_slice(&MAGIC);
        out.extend_from_slice(&BODY_SCOPE_VERSION.to_le_bytes());
        out.extend_from_slice(&self.key.0);
        out.extend_from_slice(&self.reads.0);
        out.extend_from_slice(&self.impl_rows.0);
        out.extend_from_slice(&count(self.blocks.len()));
        for b in self.blocks.iter() {
            if b.ordinal == Some(u32::MAX) {
                return Err(BuildError::TooLarge { table: "BodyScope block ordinal" });
            }
            if b.ordinal.is_some() && !b.origin.is_block() {
                return Err(BuildError::Disagrees { table: "BodyScope", what: "named module with block ordinal" });
            }
            out.extend_from_slice(&b.module.0.0);
            out.push(u8::from(b.origin.is_block()));
            out.extend_from_slice(&b.ordinal.unwrap_or(u32::MAX).to_le_bytes());
            out.extend_from_slice(&b.parent.map_or([0u8; 32], |p| p.0.0));
            out.extend_from_slice(&count(b.declared.len()));
            for &(ns, name, def) in b.declared.iter() {
                out.push(ns_byte(ns));
                str_into(&mut out, name);
                out.extend_from_slice(&def.key.0.0);
                out.push(kind_byte(def.kind));
            }
            let scope = b.scope.0.write(alloc)?;
            out.extend_from_slice(&count(scope.len()));
            // The scope's record starts at a multiple of `blaze_format::ALIGN` from the record's
            // start, so a reader of a record placed aligned reads it in place (view.rs).
            let aligned = crate::names_record::padded_end(out.len())
                .ok_or(BuildError::TooLarge { table: "BodyScope scope padding" })?;
            out.resize(aligned, 0);
            out.extend_from_slice(&scope);
        }
        out.extend_from_slice(&count(self.impls.len()));
        for i in self.impls.iter() {
            out.extend_from_slice(&i.key.0.0);
            out.extend_from_slice(&i.module.0.0);
            str_into(&mut out, i.header);
        }
        out.extend_from_slice(&count(self.locals.len()));
        for l in self.locals.iter() {
            out.extend_from_slice(&l.key.0.0);
            out.extend_from_slice(&l.module.0.0);
            str_into(&mut out, l.name);
        }
        out.extend_from_slice(&count(self.outermost.len()));
        for o in self.outermost.iter() {
            out.extend_from_slice(&o.0.0);
        }
        if self.cut == Some(u32::MAX) {
            return Err(BuildError::TooLarge { table: "BodyScope textual cut" });
        }
        out.extend_from_slice(&self.cut.unwrap_or(u32::MAX).to_le_bytes());
        Ok(out)
    }

    /// The names block `module` declares, in text order; `None` when it is no block of this body.
    pub fn declared(&self, module: ItemKey) -> Option<&[(Namespace, &'a str, Def)]> {
        let i = self.blocks.binary_search_by_key(&module, |b| b.module).ok()?;
        self.blocks.get(i).map(|b| b.declared.as_slice())
    }

    /// The scope of block `module`; `None` when it is no block of this body.
    pub fn scope(&self, module: ItemKey) -> Option<&ScopeBuilder<'a, &'a str>> {
        let i = self.blocks.binary_search_by_key(&module, |b| b.module).ok()?;
        self.blocks.get(i).map(|b| &b.scope.0)
    }
}

fn str_into(out: &mut GuardedVec<'_, u8>, s: &str) {
    out.extend_from_slice(&count(s.len()));
    out.extend_from_slice(s.as_bytes());
}

fn ns_byte(ns: Namespace) -> u8 {
    match ns {
        Namespace::Types => 0,
        Namespace::Values => 1,
        Namespace::Macros => 2,
    }
}

/// A definition kind's byte; a macro's call shapes are its scope's (the scope bytes hold them).
fn kind_byte(kind: DefKind) -> u8 {
    match kind {
        DefKind::Module => 0,
        DefKind::Enum => 1,
        DefKind::Trait => 2,
        DefKind::Macro(_) => 3,
        DefKind::Other => 4,
    }
}
