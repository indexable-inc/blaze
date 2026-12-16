//! Transitive code identity (`code_id(f)`) — sans-IO core.
//!
//! During constant evaluation a linked crate can have no checked bodies yet. The
//! production source path [`linked_code_id`] covers the linked units conservatively.
//! The finer-grained [`compute_fn_code_id`] takes an already resolved call graph.
//!
//! Computes a deterministic, span-free, machine-free 32-byte BLAKE3 digest over the exact static
//! call-graph closure reachable from a single canonical function/closure/static root under a
//! specific [`BuildEnv`].
//!
//! # Guarantees
//!
//! - **Item-grained stability:** editing an unreached sibling function in the same crate does not
//!   move `compute_fn_code_id(root)`.
//! - **Transitive soundness (Rule 21):** editing any transitively reached direct callee, closed-world
//!   `dyn` vtable method target, pinned FFI `c_unit_digest`, local body/read-list/const digest, or
//!   build environment setting moves the digest.
//! - **Zero silent fallbacks (Rule 3):** open-world `dyn` dispatch (`vtable_targets: None`),
//!   unpinned ambient FFI symbols (`c_unit_digest: None`), opaque indirect calls (e.g. transmuted
//!   function pointers), self-referential const evaluation cycles (`is_active_const == true`),
//!   missing nodes, non-function items, and worklist explosions past [`MAX_REACHABLE_NODES`] all
//!   return typed [`CodeIdError`]s.
//! - **Determinism (Rule 25):** mutual recursion terminates via an explicit visited set; reached
//!   nodes, outgoing [`CodeEdge`]s, `dyn` trait IDs, and pinned [`FfiCall`]s are sorted and
//!   deduplicated before hashing so edge insertion order never affects the output.
//! - **Explicit memory & bounded progress (Rules 11, 14, 18, 75):** `#![blaze::sans_io]`,
//!   `#![forbid(unsafe_code)]`, iterative worklist with explicit `blaze_own::Alloc<'_>`, fallible
//!   allocation returning [`CodeIdError::Alloc`], and hard cap [`MAX_REACHABLE_NODES`].

#![blaze::sans_io]
#![forbid(unsafe_code)]

use core::fmt;

use blaze_hash::cap::Set;
use blaze_consteval::code_id::DeferredReads;
use blaze_ids::{ContentId, Hasher};
use blaze_own::fixed::FixedString;
use blaze_own::{Alloc, cap::Vec};

use crate::guarded::{dedup_sorted, guard};

pub use crate::code_records::PanicStrategy;

pub(super) type CodeInputs = blaze_hash::HashMap<usize, UnitInputs, Alloc<'static>>;

/// Keep the edges too. A second reflected function in this evaluation should
/// not decode the crate's aliases and expansion inventory again.
pub(super) struct UnitInputs {
    digest: ContentId,
    reads: DeferredReads<'static>,
    deps: blaze_own::Vec<usize, Alloc<'static>>,
}

/// A type argument may provide an impl outside the defining crate's links.
/// The crate merely asking for the identity contributes no root.
pub(super) fn linked_code_id<'n, S: super::source::NamesSource<'n>>(
    names: S,
    sources: Option<&'n dyn super::body_host::BodySources>,
    keys: &super::keys::Keys,
    item: blaze_typeck::ItemKey,
    owner: blaze_id::ItemKey,
    definition: &str,
    dependencies: &[blaze_typeck::ItemKey],
    inputs: &mut CodeInputs,
    alloc: Alloc<'_>,
) -> Option<ContentId> {
    let home = names.crate_of(owner)?;
    let mut roots = guard(Vec::new(), alloc);
    with alloc = alloc {
        roots.0.try_push(home).ok()?;
        for &dependency in dependencies {
            if dependency.0 == 0 {
                return None;
            }
            let defining = match keys.origin(dependency) {
                Some(super::keys::Origin::Member { container, .. }) => *container,
                Some(super::keys::Origin::Item(_)) | None => dependency,
            };
            let lib = keys.library_in(names, defining)?;
            roots.0.try_push(names.crate_of(lib)?).ok()?;
        }
    }
    // Include the entire nameable dependency set, including proc macros and
    // sysroot units accessible via an anonymous or macro-written extern crate.
    let linked = super::linked::Linked::closure(
        names.crate_count(),
        roots.0.as_slice(),
        alloc,
        |at, link| -> Result<(), ()> {
            if !inputs.contains_key(&at) {
                let unit = source_digest(names, sources, at, *inputs.allocator(), alloc).map_err(|error| {
                    match error {
                        DigestError::Unit(reason) => names.gap(reason, names.root_module(at)),
                        DigestError::At(reason, key) => names.gap(reason, Some(key)),
                    }
                })?;
                inputs.try_reserve(1).map_err(|_| {
                    names.gap("code_id_of cannot allocate unit cache", names.root_module(at));
                })?;
                inputs.insert(at, unit);
            }
            for &dep in inputs.get(&at).ok_or(())?.deps.iter() {
                link(dep);
            }
            Ok(())
        },
        |_| Ok(false),
    ).ok()?.ok()?;
    let mut crates = guard(Vec::new(), alloc);
    let mut deferred = DeferredReads::new(*inputs.allocator());
    with alloc = alloc {
        for krate in linked.crates() {
            let unit = inputs.get(&krate)?;
            deferred.merge(&unit.reads)?;
            crates.0.try_push((names.crate_key(krate)?.0, unit.digest)).ok()?;
        }
    }
    if deferred.complete().is_none() {
        names.gap("code_id_of could not close the linked macros' deferred reads", Some(owner));
        return None;
    }
    blaze_consteval::code_id::closure(item, definition, names.crate_key(home)?.0, crates.0.as_mut_slice(), alloc)
}

/// Unit failures identify the crate root. For a bad edge or source row,
/// retain the exact key even when no record exists for it.
#[derive(Debug)]
pub(super) enum DigestError {
    Unit(&'static str),
    At(&'static str, blaze_id::ItemKey),
}

/// Item calls have already expanded. Their outputs have their own rows,
/// and their arguments are not deferred calls in the containing body.
pub(super) fn scans_body(kind: blaze_surface::ItemKind) -> bool {
    use blaze_surface::ItemKind;
    !matches!(kind, ItemKind::Module | ItemKind::MacroRules | ItemKind::Macro2 | ItemKind::MacroCall | ItemKind::Use)
}

/// Hash one complete unit. Only the inventory readers differ. Both feed the
/// same ordered fields, deferred macro graph and active body host queries.
fn source_digest<'n, S: super::source::NamesSource<'n>>(
    names: S,
    sources: Option<&'n dyn super::body_host::BodySources>,
    krate: usize,
    kept: Alloc<'static>,
    alloc: Alloc<'_>,
) -> Result<UnitInputs, DigestError> {
    use DigestError::{At, Unit};
    let key = names.crate_key(krate).ok_or(Unit("code_id_of missing crate key"))?;
    let edition = names.edition_of(krate).ok_or(Unit("code_id_of missing crate edition"))?;
    let cfg = names.cfg_atoms(krate).ok_or(Unit("code_id_of unreadable crate cfg"))?;
    let mut inputs = blaze_consteval::code_id::CrateInputs::new(key.0, cfg)
        .ok_or(Unit("code_id_of zero crate key"))?;
    let mut deferred = DeferredReads::new(kept);
    let mut deps = blaze_own::Vec::new_in(kept);
    #[derive(Clone, Copy)]
    enum Source<'a> {
        Solved(&'a blaze_scope::resolve::CrateNames<'a>),
        Records(&'a super::source::Records<'a>, &'a blaze_scope::items_record::ItemsRecord<'a>),
    }
    let (source, host_alloc, name, runner, mut inventory) = match names.solved() {
        Some(solved) => {
            let c = solved.krate(krate);
            let inventory = c.code_inventory(alloc).ok_or(Unit("code_id_of incomplete solved inventory"))?;
            (Source::Solved(c), solved.alloc(), c.name, c.proc_key, inventory)
        }
        None => {
            let records = names.code_records(krate).ok_or(Unit("code_id_of missing records source"))?;
            let record = records.items_record(krate).ok_or(Unit("code_id_of missing items record"))?;
            if record.key() != key {
                return Err(Unit("code_id_of items record has the wrong crate key"));
            }
            let name = record.name().map_err(|_| Unit("code_id_of unreadable crate name"))?;
            let inventory = record.code_inventory(alloc)
                .ok_or(Unit("code_id_of missing or invalid recorded code inventory"))?;
            (Source::Records(records, record), records.code_alloc(), name, record.proc_key(), inventory)
        }
    };
    inputs.edition(edition.byte());
    inputs.environment("crate", name);
    inputs.environment("prelude", inventory.prelude);
    let environment = sources.and_then(|s| s.code_environment(krate, &mut inputs));
    if let Some(runner) = runner {
        inputs.external("proc-macro runner", runner.0);
    }
    for &(original, alias) in inventory.aliases.iter() {
        deferred.alias(original, alias).ok_or(Unit("code_id_of cannot allocate macro alias"))?;
    }
    for &(name, dep) in inventory.injected.iter() {
        inputs.external(name, dep.0);
    }
    inputs.environment("externs", "nameable");
    for &(name, dep) in inventory.deps.iter() {
        // Item keys start with the crate prefix. Check the full key after
        // the prefix lookup, since graph indices are local to this run.
        let target = blaze_id::ItemKey(dep.0);
        let index = names.crate_of(target).ok_or(At("code_id_of missing dependency crate", target))?;
        if names.crate_key(index) != Some(dep) {
            return Err(At("code_id_of dependency crate key mismatch", target));
        }
        deps.try_push(index).map_err(|_| At("code_id_of cannot allocate dependency edge", target))?;
        inputs.external(name, dep.0);
    }
    match source {
        Source::Solved(c) => {
            for file in c.files.iter() {
                inputs.digested_file(file.package.as_str(), file.id);
            }
        }
        Source::Records(records, record) => {
            for i in 0..record.files() {
                let file = u32::try_from(i).map_err(|_| Unit("code_id_of file index overflow"))?;
                let path = names.file_paths(krate, file).ok_or(Unit("code_id_of missing file path"))?.package;
                // A body-only edit can reuse the items section. FileItems' id
                // uses a different domain from SourceFile::id; memoize per snapshot slice.
                let text = names.file_text(krate, file).ok_or(Unit("code_id_of missing current file text"))?;
                inputs.digested_file(path.as_str(), records.code_file_id(krate, file, text));
            }
        }
    }
    inputs.expansions(&mut inventory.expansions[..], alloc)
        .ok_or(Unit("code_id_of invalid expansion digests or insufficient scratch"))?;
    let syntax = blaze_zir::parser_edition(edition);
    let mut definition_read = |key, definition: &blaze_scope::task::MacroSrc<'n>| {
        use blaze_scope::task::MacroBody;
        match definition.body {
            MacroBody::Rules(body) | MacroBody::Macro2 { body, .. } => {
                if !definition.body.accepts_fn_like(edition, alloc) {
                    return Ok(());
                }
                let lexed = parser::LexedStr::new(syntax, body);
                if lexed.errors().next().is_some() {
                    return Err(At("code_id_of lexical error in macro template", key));
                }
                deferred.template(definition.name, tokens(&lexed))
                    .ok_or(At("code_id_of cannot track macro template", key))?;
            }
            MacroBody::Proc { kind: blaze_surface::ProcKind::FnLike, .. } => {
                deferred.opaque(definition.name).ok_or(At("code_id_of cannot track procedural macro", key))?;
            }
            MacroBody::Proc { kind: blaze_surface::ProcKind::Attr | blaze_surface::ProcKind::Derive, .. }
            | MacroBody::BuiltinFn(_) | MacroBody::BuiltinOther(_) | MacroBody::BuiltinDerive { .. } => {}
        }
        Ok(())
    };
    match source {
        Source::Solved(c) => {
            for (&key, definition) in c.tables.macros.iter() {
                definition_read(key, definition)?;
            }
        }
        Source::Records(records, _) => records.code_macros(krate, definition_read)?,
    }

    // Expansion-written members use their container's call site, just like
    // the enclosing body's macro host.
    let mut rows = guard(Vec::new(), alloc);
    let mut reads = |owner, module, key: blaze_id::ItemKey, text: &str| -> Result<(), DigestError> {
        use blaze_consteval::code_id::MacroInput;
        use blaze_expand::{ExpandCx, IncludeAs, Included};
        if !text.contains('!') && !(text.contains("use") && text.contains("as")) {
            return Ok(());
        }
        let requests = macro_inputs(text, syntax, environment, key, &mut deferred, alloc)?;
        if requests.is_empty() {
            return Ok(());
        }
        let host = super::body_host::BodyHost::of(names, sources, krate, owner, module, host_alloc);
        let mut digest = Hasher::new("blaze code identity body host reads 1");
        for request in requests.iter() {
            match request {
                MacroInput::Env(name) => {
                    let value = host.env(name).map_err(|_| At("code_id_of host refused environment lookup", key))?;
                    digest.update(b"v").part(name.as_bytes()).opt_part(value);
                }
                MacroInput::Source(path) | MacroInput::Include(path) => {
                    let included = host.include(path, IncludeAs::Bytes)
                        .map_err(|_| At("code_id_of host refused include", key))?;
                    let bytes = match included {
                        Included::Bytes(bytes) | Included::At { bytes, .. } => bytes,
                        Included::Missing | Included::MissingAt { .. } => return Err(At("code_id_of included file missing", key)),
                        Included::Outside => return Err(At("code_id_of include outside source roots", key)),
                    };
                    if matches!(request, MacroInput::Source(_)) {
                        let source = core::str::from_utf8(bytes)
                            .map_err(|_| At("code_id_of included source is not UTF-8", key))?;
                        if !macro_inputs(source, syntax, environment, key, &mut deferred, alloc)?.is_empty() {
                            return Err(At("code_id_of nested host read in included source", key));
                        }
                    }
                    digest.update(b"f").part(path.as_bytes()).part(bytes);
                }
            }
        }
        with alloc = alloc {
            rows.0.try_push((key.0, digest.finish())).map_err(|_| At("code_id_of cannot allocate host read", key))?;
        }
        Ok(())
    };
    match source {
        Source::Solved(c) => {
            for (item, at) in c.tables.texts.values() {
                let (_, outline) = c.outline_at(*at).ok_or(At("code_id_of missing outline", item.key))?;
                let row = outline.items().get(item.item.at()).ok_or(At("code_id_of missing outline item", item.key))?;
                if !scans_body(row.detail.kind()) {
                    continue;
                }
                reads(item.key, item.module, item.key, item.text)?;
                if let Some(members) = c.tables.members.get(&item.key) {
                    for member in members.iter().filter(|m| m.written_by.is_some()) {
                        reads(item.key, item.module, member.key, member.text)?;
                    }
                }
            }
        }
        Source::Records(records, _) => records.code_bodies(krate, reads)?,
    }
    inputs.expansions(rows.0.as_mut_slice(), alloc)
        .ok_or(Unit("code_id_of invalid body read digests or insufficient scratch"))?;
    let digest = inputs.finish().ok_or(Unit("code_id_of empty unit or zero input digest"))?;
    Ok(UnitInputs { digest, reads: deferred, deps })
}

fn tokens<'t>(lexed: &'t parser::LexedStr<'t>) -> impl Iterator<Item = &'t str> {
    (0..lexed.len()).filter(move |&i| !lexed.kind(i).is_trivia()).map(move |i| lexed.text(i))
}

fn macro_inputs<'a>(
    text: &str,
    syntax: parser::Edition,
    environment: Option<blaze_consteval::code_id::HashedEnvironment>,
    key: blaze_id::ItemKey,
    deferred: &mut DeferredReads<'_>,
    alloc: Alloc<'a>,
) -> Result<blaze_consteval::code_id::MacroInputs<'a>, DigestError> {
    use DigestError::At;
    let lexed = parser::LexedStr::new(syntax, text);
    if lexed.errors().next().is_some() {
        return Err(At("code_id_of lexical error in item text", key));
    }
    match environment {
        Some(proof) => deferred.body_with_environment(tokens(&lexed), proof),
        None => deferred.body(tokens(&lexed)),
    }.ok_or(At("code_id_of cannot verify forwarded macro inputs", key))?;
    blaze_consteval::code_id::macro_inputs(tokens(&lexed), alloc)
        .ok_or(At("code_id_of invalid or computed include path or environment name", key))
}

/// BLAKE3 domain for a function's transitive code-identity closure digest.
pub const CODE_ID_CLOSURE_DOMAIN: &str = "blaze-ladder fn code identity closure 1";

/// BLAKE3 domain for a single node's local semantic digest ([`hash_local_node`]).
pub const CODE_ID_NODE_DOMAIN: &str = "blaze-ladder fn code identity node 1";

/// Hard upper bound on distinct nodes visited in one transitive code-identity walk (Rule 18).
pub const MAX_REACHABLE_NODES: usize = 65_536;

/// Build settings that affect a function's semantics or generated code.
///
/// Every field is hashed into the transitive closure digest under [`CODE_ID_CLOSURE_DOMAIN`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BuildEnv<'a> {
    pub target_arch: &'a str,
    pub target_os: &'a str,
    pub target_env: &'a str,
    pub debug_assertions: bool,
    pub overflow_checks: bool,
    pub panic_strategy: PanicStrategy,
}

/// One `dyn Trait` dispatch site inside a [`CodeNode`].
///
/// Closed-world resolution supplies `vtable_targets: Some(&[...])` listing every concrete method
/// symbol reachable through that trait object. `None` indicates open-world `dyn` dispatch whose
/// target set cannot be pinned and is refused with [`CodeIdError::UnidentifiedDyn`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DynCallSite<'a> {
    pub trait_id: [u8; 32],
    pub vtable_targets: Option<&'a [[u8; 32]]>,
}

/// One `extern` / FFI call referenced by a [`CodeNode`].
///
/// `c_unit_digest: None` indicates an unpinned ambient host symbol and is refused with
/// [`CodeIdError::UnpinnedFfi`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FfiCall<'a> {
    pub abi: &'a str,
    pub symbol_name: &'a str,
    pub linked_lib: &'a str,
    pub c_unit_digest: Option<[u8; 32]>,
}

/// One canonical outgoing dependency edge from a reached [`CodeNode`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CodeEdge {
    /// Direct call, closure invocation, static initializer, or drop-glue edge.
    Direct { target: [u8; 32] },
    /// Closed-world `dyn Trait` vtable dispatch target for `trait_id`.
    DynVtable { trait_id: [u8; 32], target: [u8; 32] },
}

impl CodeEdge {
    /// Returns the canonical symbol of the target node referenced by this edge.
    #[inline]
    pub const fn target(self) -> [u8; 32] {
        match self {
            CodeEdge::Direct { target } => target,
            CodeEdge::DynVtable { target, .. } => target,
        }
    }
}

/// One canonical reached function, closure, or static instance in the static call graph.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CodeNode<'a> {
    /// 100% machine-free and span-free canonical identity of this instance.
    pub canonical_symbol: [u8; 32],
    /// Digest of this node's local semantics (canonical symbol, normalized span-free body/tokens,
    /// `BodyReads` digest, `ReadList` answers, const `DataRecord` digests), computed via
    /// [`hash_local_node`].
    pub local_digest: [u8; 32],
    /// Direct callees (sorted and deduplicated during the closure walk).
    pub direct_callees: &'a [[u8; 32]],
    /// `dyn Trait` call sites inside this node.
    pub dyn_calls: &'a [DynCallSite<'a>],
    /// External/FFI calls inside this node.
    pub ffi_calls: &'a [FfiCall<'a>],
    /// `true` when this node performs an opaque indirect call (e.g., transmuted `fn` pointer)
    /// whose target set cannot be statically enumerated.
    pub has_opaque_indirect: bool,
}

/// Typed refusal from computing a function's transitive code identity.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CodeIdError {
    /// The queried item is not a function, closure, or callable item.
    NotAFnItem,
    /// A reached node invokes a `dyn Trait` method without a closed-world vtable target list.
    UnidentifiedDyn { caller: [u8; 32], trait_id: [u8; 32] },
    /// A reached node calls an FFI symbol without a pinned C-unit / library digest.
    UnpinnedFfi { caller: [u8; 32], symbol: FixedString<96> },
    /// A reached node contains an opaque indirect call (e.g., transmuted `fn` pointer).
    OpaqueIndirectCall { caller: [u8; 32] },
    /// Computing `code_id` encountered a node currently undergoing const evaluation.
    SelfCycle { node: [u8; 32] },
    /// The reachable call graph exceeded the configured worklist node cap.
    NodeLimitExceeded { limit: usize },
    /// A referenced symbol has no corresponding node in the provider.
    MissingNode { symbol: [u8; 32] },
    /// The caller-supplied allocator refused an allocation.
    Alloc,
}

impl fmt::Display for CodeIdError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CodeIdError::NotAFnItem => write!(f, "code identity requires a function item"),
            CodeIdError::UnidentifiedDyn { caller, trait_id } => write!(
                f,
                "unidentified open-world dyn call in {} for trait {}",
                ContentId(*caller),
                ContentId(*trait_id),
            ),
            CodeIdError::UnpinnedFfi { caller, symbol } => write!(
                f,
                "unpinned FFI call `{}` in {}",
                symbol.as_str(),
                ContentId(*caller),
            ),
            CodeIdError::OpaqueIndirectCall { caller } => {
                write!(f, "opaque indirect call in {}", ContentId(*caller))
            }
            CodeIdError::SelfCycle { node } => {
                write!(f, "self-referential const evaluation cycle at {}", ContentId(*node))
            }
            CodeIdError::NodeLimitExceeded { limit } => {
                write!(f, "reachable call graph exceeded node limit of {limit}")
            }
            CodeIdError::MissingNode { symbol } => {
                write!(f, "missing call-graph node for symbol {}", ContentId(*symbol))
            }
            CodeIdError::Alloc => write!(f, "allocator refused memory during code-id walk"),
        }
    }
}

impl core::error::Error for CodeIdError {}

/// Sans-IO call-graph provider for [`compute_fn_code_id`].
///
/// Implementors map canonical 32-byte symbols to their [`CodeNode`] views (where
/// `node.canonical_symbol == symbol`) and report whether a symbol is currently active on the
/// const-evaluation stack.
pub trait CodeGraphProvider {
    /// Looks up the canonical call-graph node for `symbol`.
    ///
    /// Returns:
    /// - `Ok(Some(node))` when `symbol` is a known callable/static node,
    /// - `Ok(None)` when `symbol` is absent (which [`compute_fn_code_id`] turns into
    ///   [`CodeIdError::MissingNode`]),
    /// - `Err(err)` when the symbol is invalid (e.g., [`CodeIdError::NotAFnItem`]).
    fn node(&self, symbol: [u8; 32]) -> Result<Option<CodeNode<'_>>, CodeIdError>;

    /// Returns `true` iff `symbol` is currently being const-evaluated, detecting self-referential
    /// `code_id(f)` inside `f`'s own const evaluation ([`CodeIdError::SelfCycle`]).
    fn is_active_const(&self, symbol: [u8; 32]) -> bool;
}

/// Computes a node's deterministic [`CodeNode::local_digest`] under [`CODE_ID_NODE_DOMAIN`].
///
/// Hashes every local semantic input of a single function, closure, or static instance:
/// - `canonical_symbol`: span-free, machine-free identity,
/// - `normalized_body`: span-free, trivia-free lowered body or normalized tokens,
/// - `body_reads_digest`: optional checked-body `BodyReads` digest,
/// - `read_list_digests`: canonical `ReadList` answer digests (caller-sorted),
/// - `const_data_digests`: canonical referenced const `DataRecord` digests (caller-sorted).
pub fn hash_local_node(
    canonical_symbol: [u8; 32],
    normalized_body: &[u8],
    body_reads_digest: Option<[u8; 32]>,
    read_list_digests: &[[u8; 32]],
    const_data_digests: &[[u8; 32]],
) -> [u8; 32] {
    let mut h = Hasher::new(CODE_ID_NODE_DOMAIN);
    h.update(&canonical_symbol);
    h.part(normalized_body);
    match body_reads_digest {
        Some(digest) => {
            h.update(&[1u8]);
            h.update(&digest);
        }
        None => {
            h.update(&[0u8]);
        }
    }
    h.update(&(read_list_digests.len() as u64).to_le_bytes());
    for digest in read_list_digests {
        h.update(digest);
    }
    h.update(&(const_data_digests.len() as u64).to_le_bytes());
    for digest in const_data_digests {
        h.update(digest);
    }
    h.finish().0
}

/// Computes the deterministic transitive code identity of `root_symbol` under `env`, capped at
/// [`MAX_REACHABLE_NODES`].
///
/// Uses an iterative worklist over `alloc` (zero recursion, zero global heap). Refuses open-world
/// `dyn` calls, unpinned FFI symbols, opaque indirect calls, active const self-cycles, missing
/// nodes, non-function items, and graphs exceeding [`MAX_REACHABLE_NODES`].
pub fn compute_fn_code_id<P: CodeGraphProvider>(
    provider: &P,
    env: &BuildEnv<'_>,
    root_symbol: [u8; 32],
    alloc: Alloc<'_>,
) -> Result<[u8; 32], CodeIdError> {
    compute_fn_code_id_with_limit(provider, env, root_symbol, MAX_REACHABLE_NODES, alloc)
}

/// Same as [`compute_fn_code_id`], with an explicit node-count cap `max_nodes`.
pub fn compute_fn_code_id_with_limit<P: CodeGraphProvider>(
    provider: &P,
    env: &BuildEnv<'_>,
    root_symbol: [u8; 32],
    max_nodes: usize,
    alloc: Alloc<'_>,
) -> Result<[u8; 32], CodeIdError> {
    with alloc = alloc {
        compute_closure_id(provider, env, root_symbol, max_nodes)
    }
}

fn compute_closure_id<P: CodeGraphProvider>(
    provider: &P,
    env: &BuildEnv<'_>,
    root_symbol: [u8; 32],
    max_nodes: usize,
) -> Result<[u8; 32], CodeIdError> using alloc: Alloc<'_> {
    let mut visited = guard(Set::new(), alloc);
    let mut worklist = guard(Vec::new(), alloc);
    let mut reached = guard(Vec::new(), alloc);

    enqueue_symbol(root_symbol, max_nodes, &mut visited.0, &mut worklist.0)?;

    while let Some(sym) = worklist.0.pop() {
        if provider.is_active_const(sym) {
            return Err(CodeIdError::SelfCycle { node: sym });
        }
        let Some(node) = provider.node(sym)? else {
            return Err(CodeIdError::MissingNode { symbol: sym });
        };
        if node.canonical_symbol != sym || node.local_digest == [0; 32] {
            return Err(CodeIdError::MissingNode { symbol: sym });
        }
        if node.has_opaque_indirect {
            return Err(CodeIdError::OpaqueIndirectCall { caller: node.canonical_symbol });
        }
        for dyn_site in node.dyn_calls {
            let Some(targets) = dyn_site.vtable_targets else {
                return Err(CodeIdError::UnidentifiedDyn {
                    caller: node.canonical_symbol,
                    trait_id: dyn_site.trait_id,
                });
            };
            for &target in targets {
                enqueue_symbol(target, max_nodes, &mut visited.0, &mut worklist.0)?;
            }
        }
        for ffi in node.ffi_calls {
            if ffi.c_unit_digest.is_none_or(|digest| digest == [0; 32]) {
                return Err(CodeIdError::UnpinnedFfi {
                    caller: node.canonical_symbol,
                    symbol: fixed_symbol_name(ffi.symbol_name),
                });
            }
        }
        for &callee in node.direct_callees {
            enqueue_symbol(callee, max_nodes, &mut visited.0, &mut worklist.0)?;
        }
        reached.0.try_push(node).map_err(|_| CodeIdError::Alloc)?;
    }

    reached.0.sort_unstable_by_key(|node| node.canonical_symbol);

    let mut h = Hasher::new(CODE_ID_CLOSURE_DOMAIN);
    hash_build_env(&mut h, env);
    h.update(&root_symbol);
    h.update(&(reached.0.len() as u64).to_le_bytes());

    let mut edges = guard(Vec::new(), alloc);
    let mut dyn_traits = guard(Vec::new(), alloc);
    let mut ffis = guard(Vec::new(), alloc);
    let edges = &mut edges.0;
    let dyn_traits = &mut dyn_traits.0;
    let ffis = &mut ffis.0;

    for node in reached.0.iter() {
        h.update(&node.canonical_symbol);
        h.update(&node.local_digest);

        edges.clear();
        for &target in node.direct_callees {
            edges.try_push(CodeEdge::Direct { target }).map_err(|_| CodeIdError::Alloc)?;
        }
        dyn_traits.clear();
        for dyn_site in node.dyn_calls {
            dyn_traits.try_push(dyn_site.trait_id).map_err(|_| CodeIdError::Alloc)?;
            let Some(targets) = dyn_site.vtable_targets else {
                return Err(CodeIdError::UnidentifiedDyn {
                    caller: node.canonical_symbol,
                    trait_id: dyn_site.trait_id,
                });
            };
            for &target in targets {
                edges
                    .try_push(CodeEdge::DynVtable { trait_id: dyn_site.trait_id, target })
                    .map_err(|_| CodeIdError::Alloc)?;
            }
        }
        edges.sort_unstable();
        dedup_sorted(edges);
        h.update(&(edges.len() as u64).to_le_bytes());
        for &edge in edges.iter() {
            match edge {
                CodeEdge::Direct { target } => {
                    h.update(&[0u8]);
                    h.update(&target);
                }
                CodeEdge::DynVtable { trait_id, target } => {
                    h.update(&[1u8]);
                    h.update(&trait_id);
                    h.update(&target);
                }
            }
        }

        dyn_traits.sort_unstable();
        dedup_sorted(dyn_traits);
        h.update(&(dyn_traits.len() as u64).to_le_bytes());
        for trait_id in dyn_traits.iter() {
            h.update(trait_id);
        }

        ffis.clear();
        for &ffi in node.ffi_calls {
            ffis.try_push(ffi).map_err(|_| CodeIdError::Alloc)?;
        }
        ffis.sort_unstable();
        dedup_sorted(ffis);
        h.update(&(ffis.len() as u64).to_le_bytes());
        for ffi in ffis.iter() {
            let Some(c_unit_digest) = ffi.c_unit_digest else {
                return Err(CodeIdError::UnpinnedFfi {
                    caller: node.canonical_symbol,
                    symbol: fixed_symbol_name(ffi.symbol_name),
                });
            };
            h.part(ffi.abi.as_bytes());
            h.part(ffi.symbol_name.as_bytes());
            h.part(ffi.linked_lib.as_bytes());
            h.update(&c_unit_digest);
        }
    }

    Ok(h.finish().0)
}

fn enqueue_symbol(
    symbol: [u8; 32],
    max_nodes: usize,
    visited: &mut Set<[u8; 32]>,
    worklist: &mut Vec<[u8; 32]>,
) -> Result<(), CodeIdError> using alloc: Alloc<'_> {
    if symbol == [0; 32] {
        return Err(CodeIdError::MissingNode { symbol });
    }
    if visited.contains(&symbol) {
        return Ok(());
    }
    if visited.len() >= max_nodes {
        return Err(CodeIdError::NodeLimitExceeded { limit: max_nodes });
    }
    visited.try_reserve(1).map_err(|_| CodeIdError::Alloc)?;
    worklist.try_push(symbol).map_err(|_| CodeIdError::Alloc)?;
    visited.try_insert(symbol).map_err(|_| CodeIdError::Alloc)?;
    Ok(())
}

fn hash_build_env(h: &mut Hasher, env: &BuildEnv<'_>) {
    h.part(env.target_arch.as_bytes());
    h.part(env.target_os.as_bytes());
    h.part(env.target_env.as_bytes());
    let panic_tag = match env.panic_strategy {
        PanicStrategy::Unwind => 0u8,
        PanicStrategy::Abort => 1u8,
    };
    h.update(&[
        u8::from(env.debug_assertions),
        u8::from(env.overflow_checks),
        panic_tag,
    ]);
}

fn fixed_symbol_name(name: &str) -> FixedString<96> {
    let mut out = FixedString::<96>::new();
    let prefix = if name.len() <= 96 {
        name
    } else {
        let mut end = 96;
        while end > 0 && !name.is_char_boundary(end) {
            end -= 1;
        }
        &name[..end]
    };
    if out.try_push_str(prefix).is_err() {
        debug_assert!(false, "UTF-8 prefix exceeded FixedString<96> capacity");
    }
    out
}

#[cfg(test)]
mod tests {
    use blaze_hash::cap::{Map, Set};
    use blaze_own::fixed::Inline;
    use blaze_own::{Alloc, Erased};

    use crate::guarded::Covariant;

    use super::{
        BuildEnv, CodeEdge, CodeGraphProvider, CodeIdError, CodeNode, DynCallSite, FfiCall,
        PanicStrategy, compute_fn_code_id, compute_fn_code_id_with_limit, hash_local_node,
    };

    fn sym(tag: u8) -> [u8; 32] {
        let mut out = [0u8; 32];
        out[0] = tag;
        out[31] = tag.wrapping_mul(17).wrapping_add(1);
        out
    }

    fn default_env() -> BuildEnv<'static> {
        BuildEnv {
            target_arch: "aarch64",
            target_os: "macos",
            target_env: "",
            debug_assertions: false,
            overflow_checks: true,
            panic_strategy: PanicStrategy::Abort,
        }
    }

    struct MockGraph<'a> {
        nodes: Covariant<'a, Map<[u8; 32], Result<CodeNode<'a>, CodeIdError>>>,
        active_consts: Covariant<'a, Set<[u8; 32]>>,
    }

    impl<'a> MockGraph<'a> {
        fn new(alloc: Alloc<'a>) -> Self {
            MockGraph {
                nodes: Covariant::new(Map::new(), alloc),
                active_consts: Covariant::new(Set::new(), alloc),
            }
        }

        fn insert(&mut self, node: CodeNode<'a>) {
            with alloc = self.nodes.get().1 {
                self.nodes.insert(node.canonical_symbol, Ok(node));
            }
        }

        fn insert_err(&mut self, symbol: [u8; 32], err: CodeIdError) {
            with alloc = self.nodes.get().1 {
                self.nodes.insert(symbol, Err(err));
            }
        }

        fn mark_active_const(&mut self, symbol: [u8; 32]) {
            with alloc = self.active_consts.get().1 {
                self.active_consts.insert(symbol);
            }
        }
    }

    impl CodeGraphProvider for MockGraph<'_> {
        fn node(&self, symbol: [u8; 32]) -> Result<Option<CodeNode<'_>>, CodeIdError> {
            match (*self.nodes).get(&symbol) {
                Some(Ok(node)) => Ok(Some(*node)),
                Some(Err(err)) => Err(*err),
                None => Ok(None),
            }
        }

        fn is_active_const(&self, symbol: [u8; 32]) -> bool {
            self.active_consts.contains(&symbol)
        }
    }

    fn leaf_node(symbol: [u8; 32], body: &[u8]) -> CodeNode<'static> {
        CodeNode {
            canonical_symbol: symbol,
            local_digest: hash_local_node(symbol, body, None, &[], &[]),
            direct_callees: &[],
            dyn_calls: &[],
            ffi_calls: &[],
            has_opaque_indirect: false,
        }
    }

    #[test]
    fn unreached_sibling_edit_does_not_change_root_code_id() {
        let alloc = blaze_own::testing::heap().alloc();
        let env = default_env();
        let root = sym(1);
        let helper = sym(2);
        let sibling = sym(3);
        let root_callees = [helper];

        let mut g = MockGraph::new(alloc);
        g.insert(CodeNode {
            canonical_symbol: root,
            local_digest: hash_local_node(root, b"fn root() { helper() }", Some(sym(10)), &[], &[]),
            direct_callees: &root_callees,
            dyn_calls: &[],
            ffi_calls: &[],
            has_opaque_indirect: false,
        });
        g.insert(leaf_node(helper, b"fn helper() -> u64 { 42 }"));
        g.insert(leaf_node(sibling, b"fn sibling() -> u64 { 1 }"));

        let before = compute_fn_code_id(&g, &env, root, alloc).expect("root code id");

        // Edit the unreached sibling's body and reads — root's transitive closure is untouched.
        g.insert(CodeNode {
            canonical_symbol: sibling,
            local_digest: hash_local_node(
                sibling,
                b"fn sibling() -> u64 { 999_999 }",
                Some(sym(99)),
                &[sym(98)],
                &[sym(97)],
            ),
            direct_callees: &root_callees,
            dyn_calls: &[],
            ffi_calls: &[],
            has_opaque_indirect: true,
        });

        let after = compute_fn_code_id(&g, &env, root, alloc).expect("root code id after sibling edit");
        assert_eq!(before, after, "editing an unreached sibling must not move root code_id");
    }

    #[test]
    fn transitive_callee_three_hops_deep_invalidates_only_reaching_root() {
        let alloc = blaze_own::testing::heap().alloc();
        let env = default_env();
        let root_a = sym(1);
        let hop1 = sym(2);
        let hop2 = sym(3);
        let hop3 = sym(4);
        let root_b = sym(5);
        let leaf_b = sym(6);

        let a_edges = [hop1];
        let h1_edges = [hop2];
        let h2_edges = [hop3];
        let b_edges = [leaf_b];

        let mut g = MockGraph::new(alloc);
        g.insert(CodeNode {
            canonical_symbol: root_a,
            local_digest: hash_local_node(root_a, b"root_a", None, &[], &[]),
            direct_callees: &a_edges,
            dyn_calls: &[],
            ffi_calls: &[],
            has_opaque_indirect: false,
        });
        g.insert(CodeNode {
            canonical_symbol: hop1,
            local_digest: hash_local_node(hop1, b"hop1", None, &[], &[]),
            direct_callees: &h1_edges,
            dyn_calls: &[],
            ffi_calls: &[],
            has_opaque_indirect: false,
        });
        g.insert(CodeNode {
            canonical_symbol: hop2,
            local_digest: hash_local_node(hop2, b"hop2", None, &[], &[]),
            direct_callees: &h2_edges,
            dyn_calls: &[],
            ffi_calls: &[],
            has_opaque_indirect: false,
        });
        g.insert(leaf_node(hop3, b"hop3_v1"));
        g.insert(CodeNode {
            canonical_symbol: root_b,
            local_digest: hash_local_node(root_b, b"root_b", None, &[], &[]),
            direct_callees: &b_edges,
            dyn_calls: &[],
            ffi_calls: &[],
            has_opaque_indirect: false,
        });
        g.insert(leaf_node(leaf_b, b"leaf_b"));

        let a_before = compute_fn_code_id(&g, &env, root_a, alloc).expect("root_a before");
        let b_before = compute_fn_code_id(&g, &env, root_b, alloc).expect("root_b before");

        // Edit the 3-hop-deep callee.
        g.insert(leaf_node(hop3, b"hop3_v2"));

        let a_after = compute_fn_code_id(&g, &env, root_a, alloc).expect("root_a after");
        let b_after = compute_fn_code_id(&g, &env, root_b, alloc).expect("root_b after");

        assert_ne!(a_before, a_after, "3-hop transitive callee edit must move root_a code_id");
        assert_eq!(b_before, b_after, "independent root_b code_id must stay byte-identical");
    }

    #[test]
    fn source_identity_requires_a_complete_inventory_and_covers_empty_modules() {
        use blaze_id::{ContentId, CrateItemKey};
        use blaze_scope::graph::Sysroot;
        use blaze_scope::resolve::{CrateInput, SourceTexts, resolve_crates};
        use blaze_scope::task::Serial;
        use blaze_unit_graph::{Implicit, Prelude, StdIs};
        use crate::front2::consts::item_code_id;
        use crate::front2::keys::{Keys, checker_of};

        const ROOT: &str = "#![no_core]\nfn root() -> u32 { helper() } fn helper() -> u32 { 1 } mod last;";
        struct Files(&'static str);
        impl SourceTexts<'static> for Files {
            fn read(&self, krate: usize, path: &str) -> Option<&'static str> {
                if krate != 0 {
                    return None;
                }
                if path == "/app/lib.rs" {
                    Some(ROOT)
                } else {
                    (path == "/app/last.rs").then_some(self.0)
                }
            }
        }

        let alloc = blaze_own::testing::heap().alloc();
        let ids = |last: &'static str| {
            let frame = blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer).expect("frame");
            let frame: &'static blaze_mem::Frame = blaze_own::Box::leak_static(blaze_own::Box::new_in(frame, alloc));
            let bump = frame.alloc(Erased::new(frame)).bump();
            let input = CrateInput {
                name: "app",
                key: CrateItemKey(ContentId::of("code id test", b"app")),
                edition: blaze_surface::Edition::E2021,
                implicit: Implicit { std: StdIs::Rust, prelude: Prelude::Rust(edition::Edition::Edition2021), proc_macro: false, entry: false },
                root: "/app/lib.rs",
                shown_from: "/app/",
                features: &[],
                deps: &[],
                cfg: &[],
                script: None,
            };
            let solved = resolve_crates(&[input], Sysroot::default(), &Files(last), &Serial, bump).unwrap();
            let names: &'static blaze_scope::resolve::Names<'static> =
                blaze_own::Box::leak_static(blaze_own::Box::new_in(solved, alloc));
            let root = names.krate(0).tables.texts.values().find(|(row, _)| row.name == Some("root")).unwrap().0;
            let item = checker_of(root.key);
            let symbol = item_code_id(item, Some(root.text));
            let keys = Keys::new_in(alloc);
            let mut inputs = blaze_hash::HashMap::new_in(alloc);
            let mut code = |deps: &[blaze_typeck::ItemKey]| {
                super::linked_code_id(names, None, &keys, item, root.key, root.text, deps, &mut inputs, alloc)
            };
            let behavior = code(&[]).expect("resolved unit closure");
            assert_eq!(code(&[item, item]), Some(behavior));
            assert_eq!(code(&[blaze_typeck::ItemKey(0)]), None);
            assert_eq!(code(&[blaze_typeck::ItemKey(u128::MAX)]), None);
            (symbol, behavior)
        };
        let before = ids("// no item rows");
        let after = ids("// changed");
        assert_eq!(before.0, after.0);
        assert_ne!(before.1, after.1);
    }

    #[test]
    fn shared_dependency_below_recursive_helpers_moves_both_roots() {
        use blaze_ids::producer::{Producers, Row, SubsystemCodeIds};

        let alloc = blaze_own::testing::heap().alloc();
        let env = default_env();
        let [names, emit, a, b, ty, ids] = [sym(1), sym(2), sym(3), sym(4), sym(5), sym(6)];
        let names_edges = [a];
        let backend = sym(7);
        let emit_edges = [b, backend];
        let a_edges = [b, ty];
        let b_edges = [a];
        let ty_edges = [ids];
        let mut g = MockGraph::new(alloc);
        g.insert(CodeNode { direct_callees: &names_edges, ..leaf_node(names, b"names") });
        g.insert(CodeNode { direct_callees: &emit_edges, ..leaf_node(emit, b"emit") });
        g.insert(CodeNode { direct_callees: &a_edges, ..leaf_node(a, b"a") });
        g.insert(CodeNode { direct_callees: &b_edges, ..leaf_node(b, b"b") });
        g.insert(CodeNode { direct_callees: &ty_edges, ..leaf_node(ty, b"layout") });
        g.insert(leaf_node(ids, b"first"));
        g.insert(leaf_node(backend, b"emit v1"));
        let table = |graph: &MockGraph<'_>| {
            let mut roots = SubsystemCodeIds::new();
            for row in Row::SUBSYSTEMS {
                let root = if row == Row::CodeBuilder { emit } else { names };
                roots = roots.with(row, compute_fn_code_id(graph, &env, root, alloc).unwrap());
            }
            Producers::of_subsystems(b"same image", b"same config", &roots).unwrap()
        };
        let baseline = table(&g);
        g.insert(leaf_node(backend, b"emit v2"));
        let emitted = table(&g);
        for row in Row::ALL {
            assert_eq!(
                baseline.row(row) != emitted.row(row),
                matches!(row, Row::CodeBuilder | Row::Native | Row::Scripts),
                "backend change at {row:?}",
            );
        }
        let before = [names, emit].map(|root| compute_fn_code_id(&g, &env, root, alloc).unwrap());
        g.insert(leaf_node(ids, b"second"));
        let shared = table(&g);
        for row in Row::ALL {
            assert_eq!(emitted.row(row) != shared.row(row), row != Row::Whole, "shared change at {row:?}");
        }
        for (root, old) in [names, emit].into_iter().zip(before) {
            assert_ne!(old, compute_fn_code_id(&g, &env, root, alloc).unwrap());
        }
        g.insert(CodeNode { local_digest: [0; 32], ..leaf_node(ids, b"") });
        for root in [names, emit] {
            assert_eq!(
                compute_fn_code_id(&g, &env, root, alloc),
                Err(CodeIdError::MissingNode { symbol: ids }),
            );
        }
    }

    #[test]
    fn mutual_recursion_terminates_and_is_edge_order_independent() {
        let alloc = blaze_own::testing::heap().alloc();
        let env = default_env();
        let a = sym(10);
        let b = sym(20);
        let c = sym(30);

        let a_edges_1 = [b, c, a, b];
        let b_edges_1 = [a, c];

        let mut g1 = MockGraph::new(alloc);
        g1.insert(CodeNode {
            canonical_symbol: a,
            local_digest: hash_local_node(a, b"fn a()", None, &[], &[]),
            direct_callees: &a_edges_1,
            dyn_calls: &[],
            ffi_calls: &[],
            has_opaque_indirect: false,
        });
        g1.insert(CodeNode {
            canonical_symbol: b,
            local_digest: hash_local_node(b, b"fn b()", None, &[], &[]),
            direct_callees: &b_edges_1,
            dyn_calls: &[],
            ffi_calls: &[],
            has_opaque_indirect: false,
        });
        g1.insert(leaf_node(c, b"fn c()"));

        let a_edges_2 = [c, a, b];
        let b_edges_2 = [c, a, a];

        let mut g2 = MockGraph::new(alloc);
        g2.insert(CodeNode {
            canonical_symbol: a,
            local_digest: hash_local_node(a, b"fn a()", None, &[], &[]),
            direct_callees: &a_edges_2,
            dyn_calls: &[],
            ffi_calls: &[],
            has_opaque_indirect: false,
        });
        g2.insert(CodeNode {
            canonical_symbol: b,
            local_digest: hash_local_node(b, b"fn b()", None, &[], &[]),
            direct_callees: &b_edges_2,
            dyn_calls: &[],
            ffi_calls: &[],
            has_opaque_indirect: false,
        });
        g2.insert(leaf_node(c, b"fn c()"));

        let id_a1 = compute_fn_code_id(&g1, &env, a, alloc).expect("a in g1");
        let id_a2 = compute_fn_code_id(&g2, &env, a, alloc).expect("a in g2");
        let id_b1 = compute_fn_code_id(&g1, &env, b, alloc).expect("b in g1");
        let id_b2 = compute_fn_code_id(&g2, &env, b, alloc).expect("b in g2");

        assert_eq!(id_a1, id_a2, "edge order and duplicates must not change code_id(A)");
        assert_eq!(id_b1, id_b2, "edge order and duplicates must not change code_id(B)");
        assert_ne!(id_a1, id_b1, "distinct mutually recursive entry points must have distinct code_ids");
    }

    #[test]
    fn dyn_calls_closed_world_tracks_vtable_targets_and_open_world_refuses() {
        let alloc = blaze_own::testing::heap().alloc();
        let env = default_env();
        let root = sym(1);
        let trait_id = sym(40);
        let impl1 = sym(41);
        let impl2 = sym(42);

        let targets_order_1 = [impl1, impl2];
        let targets_order_2 = [impl2, impl1];
        let dyn_1 = [DynCallSite { trait_id, vtable_targets: Some(&targets_order_1) }];
        let dyn_2 = [DynCallSite { trait_id, vtable_targets: Some(&targets_order_2) }];
        let open_dyn = [DynCallSite { trait_id, vtable_targets: None }];

        let mut g = MockGraph::new(alloc);
        g.insert(CodeNode {
            canonical_symbol: root,
            local_digest: hash_local_node(root, b"dyn_caller", None, &[], &[]),
            direct_callees: &[],
            dyn_calls: &dyn_1,
            ffi_calls: &[],
            has_opaque_indirect: false,
        });
        g.insert(leaf_node(impl1, b"impl1_v1"));
        g.insert(leaf_node(impl2, b"impl2_v1"));

        let id1 = compute_fn_code_id(&g, &env, root, alloc).expect("closed-world dyn order 1");

        // Reversed vtable target order must yield the exact same digest.
        g.insert(CodeNode {
            canonical_symbol: root,
            local_digest: hash_local_node(root, b"dyn_caller", None, &[], &[]),
            direct_callees: &[],
            dyn_calls: &dyn_2,
            ffi_calls: &[],
            has_opaque_indirect: false,
        });
        let id2 = compute_fn_code_id(&g, &env, root, alloc).expect("closed-world dyn order 2");
        assert_eq!(id1, id2, "closed-world dyn vtable target order must not change digest");

        // Editing a closed-world vtable method target must move the digest.
        g.insert(leaf_node(impl2, b"impl2_v2"));
        let id_after_edit = compute_fn_code_id(&g, &env, root, alloc).expect("closed-world after edit");
        assert_ne!(id1, id_after_edit, "editing a closed-world dyn target must move root code_id");

        // Open-world dyn (`None`) must be refused with `UnidentifiedDyn`.
        g.insert(CodeNode {
            canonical_symbol: root,
            local_digest: hash_local_node(root, b"dyn_caller", None, &[], &[]),
            direct_callees: &[],
            dyn_calls: &open_dyn,
            ffi_calls: &[],
            has_opaque_indirect: false,
        });
        let err = compute_fn_code_id(&g, &env, root, alloc).expect_err("open-world dyn must refuse");
        assert_eq!(err, CodeIdError::UnidentifiedDyn { caller: root, trait_id });
    }

    #[test]
    fn ffi_calls_unpinned_refuses_and_pinned_tracks_c_unit_digest() {
        let alloc = blaze_own::testing::heap().alloc();
        let env = default_env();
        let root = sym(1);
        let c_digest_1 = sym(70);
        let c_digest_2 = sym(71);

        let unpinned = [FfiCall {
            abi: "C",
            symbol_name: "ambient_host_clock",
            linked_lib: "c",
            c_unit_digest: None,
        }];
        let long_name = "very_long_unpinned_ffi_symbol_name_that_exceeds_ninety_six_bytes_for_truncation_boundary_testing_xyz";
        let unpinned_long = [FfiCall {
            abi: "C",
            symbol_name: long_name,
            linked_lib: "c",
            c_unit_digest: None,
        }];
        let pinned_a = [
            FfiCall {
                abi: "C",
                symbol_name: "zstd_compress",
                linked_lib: "zstd",
                c_unit_digest: Some(c_digest_1),
            },
            FfiCall {
                abi: "C",
                symbol_name: "zstd_decompress",
                linked_lib: "zstd",
                c_unit_digest: Some(c_digest_1),
            },
        ];
        let pinned_a_reordered = [pinned_a[1], pinned_a[0]];
        let pinned_b = [
            FfiCall {
                abi: "C",
                symbol_name: "zstd_compress",
                linked_lib: "zstd",
                c_unit_digest: Some(c_digest_2),
            },
            pinned_a[1],
        ];

        // Unpinned ambient FFI symbol must refuse.
        let mut g = MockGraph::new(alloc);
        g.insert(CodeNode {
            canonical_symbol: root,
            local_digest: hash_local_node(root, b"ffi_caller", None, &[], &[]),
            direct_callees: &[],
            dyn_calls: &[],
            ffi_calls: &unpinned,
            has_opaque_indirect: false,
        });

        let err = compute_fn_code_id(&g, &env, root, alloc).expect_err("unpinned FFI must refuse");
        match err {
            CodeIdError::UnpinnedFfi { caller, symbol } => {
                assert_eq!(caller, root);
                assert_eq!(symbol.as_str(), "ambient_host_clock");
            }
            other => panic!("expected UnpinnedFfi, got {other:?}"),
        }

        // Overlong (>96-byte) unpinned FFI symbol name truncates cleanly on a UTF-8 boundary.
        g.insert(CodeNode {
            canonical_symbol: root,
            local_digest: hash_local_node(root, b"ffi_caller", None, &[], &[]),
            direct_callees: &[],
            dyn_calls: &[],
            ffi_calls: &unpinned_long,
            has_opaque_indirect: false,
        });
        let long_err =
            compute_fn_code_id(&g, &env, root, alloc).expect_err("long unpinned FFI must refuse");
        match long_err {
            CodeIdError::UnpinnedFfi { caller, symbol } => {
                assert_eq!(caller, root);
                assert_eq!(symbol.len(), 96);
                assert_eq!(symbol.as_str(), &long_name[..96]);
            }
            other => panic!("expected UnpinnedFfi, got {other:?}"),
        }

        // Pinned FFI succeeds, is order-independent, and changes when `c_unit_digest` changes.
        g.insert(CodeNode {
            canonical_symbol: root,
            local_digest: hash_local_node(root, b"ffi_caller", None, &[], &[]),
            direct_callees: &[],
            dyn_calls: &[],
            ffi_calls: &pinned_a,
            has_opaque_indirect: false,
        });
        let id_a = compute_fn_code_id(&g, &env, root, alloc).expect("pinned FFI A");

        g.insert(CodeNode {
            canonical_symbol: root,
            local_digest: hash_local_node(root, b"ffi_caller", None, &[], &[]),
            direct_callees: &[],
            dyn_calls: &[],
            ffi_calls: &pinned_a_reordered,
            has_opaque_indirect: false,
        });
        let id_a_reordered = compute_fn_code_id(&g, &env, root, alloc).expect("pinned FFI A reordered");
        assert_eq!(id_a, id_a_reordered, "FFI call order must not affect code_id");

        g.insert(CodeNode {
            canonical_symbol: root,
            local_digest: hash_local_node(root, b"ffi_caller", None, &[], &[]),
            direct_callees: &[],
            dyn_calls: &[],
            ffi_calls: &pinned_b,
            has_opaque_indirect: false,
        });
        let id_b = compute_fn_code_id(&g, &env, root, alloc).expect("pinned FFI B");
        assert_ne!(id_a, id_b, "changing pinned FFI c_unit_digest must move code_id");
    }

    #[test]
    fn opaque_indirect_call_and_active_const_self_cycle_refuse() {
        let alloc = blaze_own::testing::heap().alloc();
        let env = default_env();
        let root = sym(1);
        let callee = sym(2);
        let edges = [callee];

        // 1. Opaque indirect call on a transitive callee refuses naming the offending caller.
        let mut g = MockGraph::new(alloc);
        g.insert(CodeNode {
            canonical_symbol: root,
            local_digest: hash_local_node(root, b"root", None, &[], &[]),
            direct_callees: &edges,
            dyn_calls: &[],
            ffi_calls: &[],
            has_opaque_indirect: false,
        });
        g.insert(CodeNode {
            canonical_symbol: callee,
            local_digest: hash_local_node(callee, b"transmuted_fn_ptr", None, &[], &[]),
            direct_callees: &[],
            dyn_calls: &[],
            ffi_calls: &[],
            has_opaque_indirect: true,
        });

        let opaque_err =
            compute_fn_code_id(&g, &env, root, alloc).expect_err("opaque indirect must refuse");
        assert_eq!(opaque_err, CodeIdError::OpaqueIndirectCall { caller: callee });

        // 2. Active const self-cycle on root refuses with `SelfCycle { node: root }`.
        g.insert(leaf_node(callee, b"clean_callee"));
        g.mark_active_const(root);
        let root_cycle =
            compute_fn_code_id(&g, &env, root, alloc).expect_err("root active const must refuse");
        assert_eq!(root_cycle, CodeIdError::SelfCycle { node: root });

        // 3. Active const cycle on a transitive callee also refuses with `SelfCycle { node: callee }`.
        let mut g2 = MockGraph::new(alloc);
        g2.insert(CodeNode {
            canonical_symbol: root,
            local_digest: hash_local_node(root, b"root", None, &[], &[]),
            direct_callees: &edges,
            dyn_calls: &[],
            ffi_calls: &[],
            has_opaque_indirect: false,
        });
        g2.insert(leaf_node(callee, b"clean_callee"));
        g2.mark_active_const(callee);
        let callee_cycle =
            compute_fn_code_id(&g2, &env, root, alloc).expect_err("transitive active const must refuse");
        assert_eq!(callee_cycle, CodeIdError::SelfCycle { node: callee });
    }

    #[test]
    fn build_env_changes_invalidate_digest() {
        let alloc = blaze_own::testing::heap().alloc();
        let root = sym(1);
        let mut g = MockGraph::new(alloc);
        g.insert(leaf_node(root, b"fn pure(x: u64) -> u64 { x + 1 }"));

        let base_env = default_env();
        let base_id = compute_fn_code_id(&g, &base_env, root, alloc).expect("base id");

        let debug_env = BuildEnv { debug_assertions: true, ..base_env };
        let debug_id = compute_fn_code_id(&g, &debug_env, root, alloc).expect("debug id");
        assert_ne!(base_id, debug_id, "debug_assertions change must move code_id");

        let arch_env = BuildEnv { target_arch: "x86_64", ..base_env };
        let arch_id = compute_fn_code_id(&g, &arch_env, root, alloc).expect("arch id");
        assert_ne!(base_id, arch_id, "target_arch change must move code_id");

        let os_env = BuildEnv { target_os: "linux", ..base_env };
        let os_id = compute_fn_code_id(&g, &os_env, root, alloc).expect("os id");
        assert_ne!(base_id, os_id, "target_os change must move code_id");

        let abi_env = BuildEnv { target_env: "gnu", ..base_env };
        let abi_id = compute_fn_code_id(&g, &abi_env, root, alloc).expect("target_env id");
        assert_ne!(base_id, abi_id, "target_env change must move code_id");

        let overflow_env = BuildEnv { overflow_checks: false, ..base_env };
        let overflow_id = compute_fn_code_id(&g, &overflow_env, root, alloc).expect("overflow id");
        assert_ne!(base_id, overflow_id, "overflow_checks change must move code_id");

        let unwind_env = BuildEnv { panic_strategy: PanicStrategy::Unwind, ..base_env };
        let unwind_id = compute_fn_code_id(&g, &unwind_env, root, alloc).expect("unwind id");
        assert_ne!(base_id, unwind_id, "panic_strategy change must move code_id");
    }

    #[test]
    fn hash_local_node_and_code_edge_cover_every_input() {
        let s = sym(1);
        let d1 = sym(2);
        let d2 = sym(3);
        let base = hash_local_node(s, b"body", None, &[], &[]);
        assert_ne!(base, hash_local_node(s, b"body2", None, &[], &[]));
        assert_ne!(base, hash_local_node(s, b"body", Some(d1), &[], &[]));
        assert_ne!(base, hash_local_node(s, b"body", None, &[d1], &[]));
        assert_ne!(base, hash_local_node(s, b"body", None, &[], &[d2]));
        assert_ne!(
            hash_local_node(s, b"body", None, &[d1], &[]),
            hash_local_node(s, b"body", None, &[], &[d1]),
            "read_list_digests and const_data_digests must not collide",
        );

        assert_eq!(CodeEdge::Direct { target: d1 }.target(), d1);
        assert_eq!(CodeEdge::DynVtable { trait_id: s, target: d2 }.target(), d2);
    }

    #[test]
    fn node_limit_missing_not_a_fn_and_oom_refuse_cleanly() {
        let alloc = blaze_own::testing::heap().alloc();
        let env = default_env();
        let n1 = sym(1);
        let n2 = sym(2);
        let n3 = sym(3);
        let n4 = sym(4);
        let e1 = [n2];
        let e2 = [n3];
        let e3 = [n4];

        let mut g = MockGraph::new(alloc);
        g.insert(CodeNode {
            canonical_symbol: n1,
            local_digest: hash_local_node(n1, b"n1", None, &[], &[]),
            direct_callees: &e1,
            dyn_calls: &[],
            ffi_calls: &[],
            has_opaque_indirect: false,
        });
        g.insert(CodeNode {
            canonical_symbol: n2,
            local_digest: hash_local_node(n2, b"n2", None, &[], &[]),
            direct_callees: &e2,
            dyn_calls: &[],
            ffi_calls: &[],
            has_opaque_indirect: false,
        });
        g.insert(CodeNode {
            canonical_symbol: n3,
            local_digest: hash_local_node(n3, b"n3", None, &[], &[]),
            direct_callees: &e3,
            dyn_calls: &[],
            ffi_calls: &[],
            has_opaque_indirect: false,
        });
        g.insert(leaf_node(n4, b"n4"));

        // Exact cap passes; smaller cap refuses with `NodeLimitExceeded`.
        let ok = compute_fn_code_id_with_limit(&g, &env, n1, 4, alloc);
        assert!(ok.is_ok(), "4-node graph must succeed under limit 4: {ok:?}");
        let over = compute_fn_code_id_with_limit(&g, &env, n1, 3, alloc);
        assert_eq!(over, Err(CodeIdError::NodeLimitExceeded { limit: 3 }));

        // Missing node refuses cleanly.
        let missing = compute_fn_code_id(&g, &env, sym(99), alloc);
        assert_eq!(missing, Err(CodeIdError::MissingNode { symbol: sym(99) }));

        // Non-function item error propagates from provider.
        let struct_sym = sym(88);
        g.insert_err(struct_sym, CodeIdError::NotAFnItem);
        assert_eq!(compute_fn_code_id(&g, &env, struct_sym, alloc), Err(CodeIdError::NotAFnItem));

        // Zero-byte inline allocator returns typed `CodeIdError::Alloc` without panicking.
        let zero_buf = Inline::<0>::new();
        let erased = Erased::new(&zero_buf);
        let oom = compute_fn_code_id(&g, &env, n1, erased.handle());
        assert_eq!(oom, Err(CodeIdError::Alloc));
    }
}
