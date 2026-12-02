//! First-class Atomic LLM `DbRefactor` Engine (`#![no_std]`, `#![blaze::sans_io]`, zero stored
//! allocators).
//!
//! Reuses [`blaze_codemod`] token/arg/span/`add_use` helpers and [`TypedSnapshot`]'s reverse
//! `MerkleEdge` graph to execute cross-module refactorings atomically inside ONE in-memory
//! [`CodeDbTx`]:
//!
//! - Operations: `RenameItem`, `MoveItem`, `AddParam` (`DefaultExpr` | `ThreadInScope` |
//!   `PerCallerMap`), `RemoveParam`, `ReorderParams`, `ChangeReturnType`, `InlineFunction`,
//!   `ExtractFunction`.
//! - Two-phase execution (`RefactorMode::DryRun` / `RefactorMode::CommitIfClean`): stages every
//!   definition + caller edit in ONE in-memory `CodeDbTx`, computes [`BlastRadius`] and
//!   [`TypedSemanticDiff`], runs an optional in-memory [`CodeDbTree`] checker, reports any
//!   [`UnresolvedHole`]s with each ambiguous caller's exact in-scope typed bindings, and flips
//!   the alternating superblock atomically ONLY when clean (or aborts with zero disk writes).

#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_codemod::{
    RuleKind, SignificantToken, add_use_idempotent, apply_rule_to_file_in, splice_borrowed_edits,
    split_delimited_args, tokenize_significant,
};
use blaze_id::ItemKey;
use blaze_lex::TokenKind;
use blaze_own::planted::{NoPlant, Planted};
use blaze_own::{BrandedAlloc, DropWith, LinearGuard, UnmanagedString, UnmanagedVec};
use bstd::block::BlockIoExt;

use crate::format::{CodeDbError, RecordKind, SnapshotDigest, VerifiedSnapshot};
use crate::ingest::{
    IngestOpts, WorkspaceFile, edition_from_u8, import_workspace, render_module_source,
};
use crate::plant::CodeDbPlant;
use crate::query::{BlastRadius, TypedSemanticDiff, TypedSnapshot, UsageHit, semantic_diff};
use crate::store::{CodeDb, CodeDbTx, read_asset_bytes};
use crate::world_tree::CodeDbTree;

/// How [`RefactorOp::AddParam`] fills the new argument at every discovered call site.
#[derive(Clone, Copy, Debug)]
pub enum ParamFillStrategy<'a> {
    /// Insert the given default expression verbatim at every call site.
    DefaultExpr(&'a str),
    /// Match against each caller's in-scope typed bindings (`fn` params + `let x: Ty`).
    /// Synthesizes automatically iff **exactly 1** binding matches `ty`; emits an
    /// [`UnresolvedHole`] with all in-scope bindings otherwise.
    ThreadInScope,
    /// Explicit `(caller_key, arg_expr)` overrides (typically turn 2 after resolving holes).
    PerCallerMap(&'a [(ItemKey, &'a str)]),
}

/// One structural refactoring operation executed atomically by [`execute_refactor`].
#[derive(Clone, Copy, Debug)]
pub enum RefactorOp<'a> {
    RenameItem {
        item: ItemKey,
        new_name: &'a str,
    },
    MoveItem {
        item: ItemKey,
        dest_module: &'a str,
        leave_reexport: bool,
    },
    AddParam {
        fn_key: ItemKey,
        name: &'a str,
        ty: &'a str,
        index: usize,
        strategy: ParamFillStrategy<'a>,
    },
    RemoveParam {
        fn_key: ItemKey,
        index: usize,
    },
    ReorderParams {
        fn_key: ItemKey,
        permutation: &'a [usize],
    },
    ChangeReturnType {
        fn_key: ItemKey,
        new_ty: &'a str,
        wrap_body_prefix: Option<&'a str>,
        wrap_body_suffix: Option<&'a str>,
    },
    InlineFunction {
        fn_key: ItemKey,
        call_sites: Option<&'a [ItemKey]>,
    },
    ExtractFunction {
        from_item: ItemKey,
        byte_range: (usize, usize),
        new_name: &'a str,
        visibility: &'a str,
        return_ty: &'a str,
    },
}

/// Execution mode for [`execute_refactor`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RefactorMode {
    /// Stage all edits in memory, compute diff/holes/verification, abort with zero disk writes.
    DryRun,
    /// Atomically commit (ONE superblock flip) ONLY if `unresolved_holes.is_empty()` and
    /// `predicted_errors == 0`; otherwise abort with zero disk writes.
    CommitIfClean,
}

/// One in-scope typed binding discovered inside a caller (zero stored allocator).
#[blaze::linear]
#[derive(Debug)]
pub struct TypedBinding<'id> {
    pub name: UnmanagedString<'id>,
    pub ty: UnmanagedString<'id>,
}

impl<'id> TypedBinding<'id> {
    #[inline]
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let TypedBinding { name, ty } = self;
        let _g = LinearGuard::new(ty, move |s| s.free(alloc));
        name.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for TypedBinding<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Structured hole reported when a caller cannot be automatically filled (zero stored allocator).
#[blaze::linear]
#[derive(Debug)]
pub struct UnresolvedHole<'id> {
    pub caller_key: ItemKey,
    pub call_span: (u32, u32),
    pub param_name: UnmanagedString<'id>,
    pub expected_ty: UnmanagedString<'id>,
    pub in_scope_bindings: UnmanagedVec<'id, TypedBinding<'id>>,
}

impl<'id> UnresolvedHole<'id> {
    #[inline]
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let UnresolvedHole {
            caller_key: _,
            call_span: _,
            param_name,
            expected_ty,
            in_scope_bindings,
        } = self;
        let _g1 = LinearGuard::new(in_scope_bindings, move |v| v.free_elements_with(alloc));
        let _g2 = LinearGuard::new(expected_ty, move |s| s.free(alloc));
        param_name.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for UnresolvedHole<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Complete structured outcome returned by [`execute_refactor`] (zero stored allocator).
#[blaze::linear]
#[derive(Debug)]
pub struct DbRefactorOutcome<'id> {
    pub committed: bool,
    pub snapshot_digest: Option<SnapshotDigest>,
    pub predicted_errors: u32,
    pub blast_radius: BlastRadius<'id>,
    pub semantic_diff: TypedSemanticDiff<'id>,
    pub unresolved_holes: UnmanagedVec<'id, UnresolvedHole<'id>>,
}

impl<'id> DbRefactorOutcome<'id> {
    #[inline]
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let DbRefactorOutcome {
            committed: _,
            snapshot_digest: _,
            predicted_errors: _,
            blast_radius,
            semantic_diff,
            unresolved_holes,
        } = self;
        let _g1 = LinearGuard::new(unresolved_holes, move |v| v.free_elements_with(alloc));
        let _g2 = LinearGuard::new(semantic_diff, move |d| d.free(alloc));
        blast_radius.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for DbRefactorOutcome<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Mutable in-memory module source buffer during multi-op staging (zero stored allocator).
#[blaze::linear]
struct WorkingFile<'id> {
    crate_name: UnmanagedString<'id>,
    rel_path: UnmanagedString<'id>,
    bytes: UnmanagedVec<'id, u8>,
}

impl<'id> WorkingFile<'id> {
    #[blaze::consumes]
    fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let WorkingFile { crate_name, rel_path, bytes } = self;
        let _g1 = LinearGuard::new(bytes, move |v| v.free(alloc));
        let _g2 = LinearGuard::new(rel_path, move |s| s.free(alloc));
        crate_name.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for WorkingFile<'id> {
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Executes `ops` atomically over `base_snapshot` (defaulting to `db.head_snapshot()`) in ONE
/// in-memory [`CodeDbTx`].
///
/// The optional `verify_tree` callback inspects the staged [`CodeDbTree`] in memory (zero disk
/// writes) and returns the number of error diagnostics predicted (0 = clean).
pub fn execute_refactor<'id, B: BlockIoExt, P: Planted<CodeDbPlant>, A: Allocator>(
    db: &mut CodeDb<'id, B, P>,
    base_snapshot: Option<SnapshotDigest>,
    ops: &[RefactorOp<'_>],
    mode: RefactorMode,
    timestamp_ns: u64,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<DbRefactorOutcome<'id>, CodeDbError> {
    execute_refactor_with_verifier(
        db,
        base_snapshot,
        ops,
        mode,
        timestamp_ns,
        |_tree| Ok(0),
        NoPlant,
        alloc,
    )
}

/// Internal/testable seam for `execute_refactor` accepting a custom in-memory `CodeDbTree`
/// verifier and a [`Planted<CodeDbPlant>`] control.
pub fn execute_refactor_planted<'id, B: BlockIoExt, P: Planted<CodeDbPlant>, A: Allocator>(
    db: &mut CodeDb<'id, B, P>,
    base_snapshot: Option<SnapshotDigest>,
    ops: &[RefactorOp<'_>],
    mode: RefactorMode,
    timestamp_ns: u64,
    verify_tree: impl FnMut(&CodeDbTree<'id>) -> Result<u32, CodeDbError>,
    plant: impl Planted<CodeDbPlant>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<DbRefactorOutcome<'id>, CodeDbError> {
    execute_refactor_with_verifier(
        db,
        base_snapshot,
        ops,
        mode,
        timestamp_ns,
        verify_tree,
        plant,
        alloc,
    )
}

fn execute_refactor_with_verifier<'id, B: BlockIoExt, P: Planted<CodeDbPlant>, A: Allocator>(
    db: &mut CodeDb<'id, B, P>,
    base_snapshot: Option<SnapshotDigest>,
    ops: &[RefactorOp<'_>],
    mode: RefactorMode,
    timestamp_ns: u64,
    mut verify_tree: impl FnMut(&CodeDbTree<'id>) -> Result<u32, CodeDbError>,
    plant: impl Planted<CodeDbPlant>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<DbRefactorOutcome<'id>, CodeDbError> {
    let base = base_snapshot.unwrap_or_else(|| db.head_snapshot());
    if base.is_empty() {
        return Err(CodeDbError::Refactor { what: "cannot refactor an empty database" });
    }

    let old_typed = LinearGuard::new(
        TypedSnapshot::load(db, None, base, alloc)?,
        move |s: TypedSnapshot<'id>| s.free(alloc),
    );

    // Load all workspace files from `base` into mutable working buffers.
    let snap_bytes = LinearGuard::new(
        db.read_record(RecordKind::Snapshot, base.as_bytes(), alloc)?,
        move |v: UnmanagedVec<'id, u8>| v.free(alloc),
    );
    let sv = VerifiedSnapshot::open(snap_bytes.as_slice())?;

    let mut working = LinearGuard::new(
        UnmanagedVec::new(),
        move |v: UnmanagedVec<'id, WorkingFile<'id>>| v.free_elements_with(alloc),
    );

    let mut default_edition = 3u8;
    for m in sv.modules() {
        let mod_raw = LinearGuard::new(
            db.read_record(RecordKind::Module, m.module_digest.as_bytes(), alloc)?,
            move |v: UnmanagedVec<'id, u8>| v.free(alloc),
        );
        let mv = crate::format::VerifiedModuleRecord::open(mod_raw.as_slice())?;
        default_edition = mv.edition();
        let src = LinearGuard::new(
            render_module_source(db, None, m.module_digest, alloc)?,
            move |s: UnmanagedString<'id>| s.free(alloc),
        );
        let mut bvec = LinearGuard::new(
            UnmanagedVec::try_with_capacity_in(alloc, src.len())
                .map_err(|_| CodeDbError::AllocFailure)?,
            move |v: UnmanagedVec<'id, u8>| v.free(alloc),
        );
        bvec.try_extend_from_slice(alloc, src.as_bytes())
            .map_err(|_| CodeDbError::AllocFailure)?;
        // Infer crate name from items in this module or default crate name.
        let cname = crate_name_for_module(&old_typed, m.rel_path).unwrap_or("workspace");
        let wf_crate = LinearGuard::new(
            UnmanagedString::try_from_str_in(alloc, cname).map_err(|_| CodeDbError::AllocFailure)?,
            move |s: UnmanagedString<'id>| s.free(alloc),
        );
        let wf_rel = LinearGuard::new(
            UnmanagedString::try_from_str_in(alloc, m.rel_path)
                .map_err(|_| CodeDbError::AllocFailure)?,
            move |s: UnmanagedString<'id>| s.free(alloc),
        );
        let wf = WorkingFile {
            crate_name: LinearGuard::dismiss(wf_crate),
            rel_path: LinearGuard::dismiss(wf_rel),
            bytes: LinearGuard::dismiss(bvec),
        };
        if let Err(r) = working.try_push(alloc, wf) {
            r.value.free(alloc);
            return Err(CodeDbError::AllocFailure);
        }
    }
    for a in sv.assets() {
        let content = read_asset_bytes(db, None, a.content_id, alloc)?;
        let content = LinearGuard::new(content, move |v| v.free(alloc));
        let wf_crate = LinearGuard::new(
            UnmanagedString::try_from_str_in(alloc, "workspace")
                .map_err(|_| CodeDbError::AllocFailure)?,
            move |s: UnmanagedString<'id>| s.free(alloc),
        );
        let wf_rel = LinearGuard::new(
            UnmanagedString::try_from_str_in(alloc, a.rel_path)
                .map_err(|_| CodeDbError::AllocFailure)?,
            move |s: UnmanagedString<'id>| s.free(alloc),
        );
        let wf = WorkingFile {
            crate_name: LinearGuard::dismiss(wf_crate),
            rel_path: LinearGuard::dismiss(wf_rel),
            bytes: LinearGuard::dismiss(content),
        };
        if let Err(r) = working.try_push(alloc, wf) {
            r.value.free(alloc);
            return Err(CodeDbError::AllocFailure);
        }
    }

    let mut edited_keys = LinearGuard::new(
        UnmanagedVec::new(),
        move |v: UnmanagedVec<'id, ItemKey>| v.free(alloc),
    );
    let mut holes = LinearGuard::new(
        UnmanagedVec::new(),
        move |v: UnmanagedVec<'id, UnresolvedHole<'id>>| v.free_elements_with(alloc),
    );

    // Execute every requested refactoring op over `working` using `old_typed` + `blaze_codemod`.
    for &op in ops {
        apply_refactor_op(&old_typed, op, &mut working, &mut edited_keys, &mut holes, alloc)?;
    }

    let blast_radius = LinearGuard::new(
        old_typed.blast_radius(edited_keys.as_slice(), alloc)?,
        move |b: BlastRadius<'id>| b.free(alloc),
    );

    // Stage ALL modified modules & assets into ONE in-memory `CodeDbTx` (zero disk writes yet!).
    let mut tx = LinearGuard::new(CodeDbTx::begin(base), move |t: CodeDbTx<'id>| t.abort(alloc));
    let mut ws_files = LinearGuard::new(
        UnmanagedVec::try_with_capacity_in(alloc, working.len())
            .map_err(|_| CodeDbError::AllocFailure)?,
        move |v: UnmanagedVec<'id, WorkspaceFile<'_>>| v.free(alloc),
    );
    for wf in working.as_slice() {
        ws_files
            .try_push(
                alloc,
                WorkspaceFile {
                    crate_name: wf.crate_name.as_str(),
                    rel_path: wf.rel_path.as_str(),
                    bytes: wf.bytes.as_slice(),
                },
            )
            .map_err(|_| CodeDbError::AllocFailure)?;
    }
    let staged_snap = import_workspace(
        &mut tx,
        ws_files.as_slice(),
        IngestOpts {
            edition: edition_from_u8(default_edition),
            timestamp_ns,
            preserve_origin_map: false,
        },
        alloc,
    )?;

    // Build in-memory `CodeDbTree::over_tx` and run pre-commit verification (zero disk writes!).
    let tree = LinearGuard::new(
        CodeDbTree::over_tx(db, &mut tx, alloc)?,
        move |t: CodeDbTree<'id>| t.free(alloc),
    );
    let predicted_errors = verify_tree(&tree)?;
    drop(tree);

    let new_typed = LinearGuard::new(
        TypedSnapshot::load(db, Some(&tx), staged_snap, alloc)?,
        move |s: TypedSnapshot<'id>| s.free(alloc),
    );
    let sem_diff = LinearGuard::new(
        semantic_diff(&old_typed, &new_typed, alloc)?,
        move |d: TypedSemanticDiff<'id>| d.free(alloc),
    );

    let holes_ok = holes.is_empty() || plant.has(CodeDbPlant::SkipRefactorHoleCheck);
    let can_commit = mode == RefactorMode::CommitIfClean && holes_ok && predicted_errors == 0;

    if can_commit {
        let committed_snap = db.commit_tx(LinearGuard::dismiss(tx), alloc)?;
        Ok(DbRefactorOutcome {
            committed: true,
            snapshot_digest: Some(committed_snap),
            predicted_errors,
            blast_radius: LinearGuard::dismiss(blast_radius),
            semantic_diff: LinearGuard::dismiss(sem_diff),
            unresolved_holes: LinearGuard::dismiss(holes),
        })
    } else {
        // Explicit abort on DryRun or non-clean state: ZERO disk writes!
        LinearGuard::dismiss(tx).abort(alloc);
        Ok(DbRefactorOutcome {
            committed: false,
            snapshot_digest: None,
            predicted_errors,
            blast_radius: LinearGuard::dismiss(blast_radius),
            semantic_diff: LinearGuard::dismiss(sem_diff),
            unresolved_holes: LinearGuard::dismiss(holes),
        })
    }
}

fn crate_name_for_module<'a, 'id>(typed: &'a TypedSnapshot<'id>, rel_path: &str) -> Option<&'a str> {
    for idx in 0..typed.item_count() {
        if let Some(meta) = typed.item_meta(idx)
            && meta.module_path == rel_path
        {
            return Some(meta.crate_name);
        }
    }
    None
}

fn find_working_file<'id>(working: &[WorkingFile<'id>], rel_path: &str) -> Option<usize> {
    working.iter().position(|w| w.rel_path.as_str() == rel_path)
}

fn replace_working_str<'id, A: Allocator>(
    wf: &mut WorkingFile<'id>,
    new_src: &str,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), CodeDbError> {
    wf.bytes.clear();
    wf.bytes
        .try_extend_from_slice(alloc, new_src.as_bytes())
        .map_err(|_| CodeDbError::AllocFailure)
}

fn working_str<'a, 'id>(wf: &'a WorkingFile<'id>) -> Result<&'a str, CodeDbError> {
    core::str::from_utf8(wf.bytes.as_slice()).map_err(|_| CodeDbError::InvalidUtf8)
}

fn apply_refactor_op<'id, A: Allocator>(
    typed: &TypedSnapshot<'id>,
    op: RefactorOp<'_>,
    working: &mut UnmanagedVec<'id, WorkingFile<'id>>,
    edited_keys: &mut UnmanagedVec<'id, ItemKey>,
    holes: &mut UnmanagedVec<'id, UnresolvedHole<'id>>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), CodeDbError> {
    match op {
        RefactorOp::RenameItem { item, new_name } => {
            if new_name.is_empty() {
                return Err(CodeDbError::Refactor { what: "new_name cannot be empty" });
            }
            let idx = typed.index_of_key(item).ok_or(CodeDbError::MissingItem { key: item })?;
            let meta = typed
                .item_meta(idx)
                .ok_or(CodeDbError::Refactor { what: "missing item metadata" })?;
            let old_name = meta.item_name;
            edited_keys.try_push(alloc, item).map_err(|_| CodeDbError::AllocFailure)?;

            // Collect target module + every caller/user module via reverse MerkleEdges.
            let mut touched_modules = LinearGuard::new(
                UnmanagedVec::new(),
                move |v: UnmanagedVec<'id, usize>| v.free(alloc),
            );
            if let Some(wi) = find_working_file(working.as_slice(), meta.module_path) {
                touched_modules.try_push(alloc, wi).map_err(|_| CodeDbError::AllocFailure)?;
            }
            let usages = LinearGuard::new(
                typed.usages(item, 1, alloc)?,
                move |v: UnmanagedVec<'id, UsageHit>| v.free(alloc),
            );
            for u in usages.as_slice() {
                if let Some(uidx) = typed.index_of_key(u.key)
                    && let Some(umeta) = typed.item_meta(uidx)
                    && let Some(wi) = find_working_file(working.as_slice(), umeta.module_path)
                    && !touched_modules.as_slice().contains(&wi)
                {
                    touched_modules.try_push(alloc, wi).map_err(|_| CodeDbError::AllocFailure)?;
                }
            }

            let rule = RuleKind::RenamePath { from: old_name, to: new_name };
            for &wi in touched_modules.as_slice() {
                let src = working_str(&working[wi])?;
                let plan = apply_rule_to_file_in(
                    working[wi].rel_path.as_str(),
                    src,
                    &rule,
                    None,
                    alloc.alloc(),
                )
                .map_err(|_| CodeDbError::Refactor { what: "RenamePath codemod failed" })?;
                if let Some(p) = plan {
                    replace_working_str(&mut working[wi], p.rewritten.as_str(), alloc)?;
                }
            }
            Ok(())
        }

        RefactorOp::MoveItem { item, dest_module, leave_reexport } => {
            crate::format::validate_rel_path(dest_module)?;
            let idx = typed.index_of_key(item).ok_or(CodeDbError::MissingItem { key: item })?;
            let meta = typed
                .item_meta(idx)
                .ok_or(CodeDbError::Refactor { what: "missing item metadata" })?;
            let surf = typed.item_surface_str(idx).unwrap_or("");
            let body = typed.item_body_str(idx).unwrap_or("");
            edited_keys.try_push(alloc, item).map_err(|_| CodeDbError::AllocFailure)?;

            // Build full item source text to move.
            let mut full_item = LinearGuard::new(
                UnmanagedString::new(),
                move |s: UnmanagedString<'id>| s.free(alloc),
            );
            full_item.try_push_str(alloc, surf).map_err(|_| CodeDbError::AllocFailure)?;
            if !body.is_empty() {
                full_item.try_push(alloc, ' ').map_err(|_| CodeDbError::AllocFailure)?;
                full_item.try_push_str(alloc, body).map_err(|_| CodeDbError::AllocFailure)?;
            }

            // Remove item from origin module (and optionally add `pub use`).
            let orig_wi = find_working_file(working.as_slice(), meta.module_path)
                .ok_or(CodeDbError::Refactor { what: "origin module not found" })?;
            let orig_src = working_str(&working[orig_wi])?;
            let removed = LinearGuard::new(
                remove_item_text(orig_src, full_item.as_str(), alloc)?,
                move |s: UnmanagedString<'id>| s.free(alloc),
            );
            let mut final_orig = LinearGuard::new(
                UnmanagedString::try_from_str_in(alloc, removed.as_str())
                    .map_err(|_| CodeDbError::AllocFailure)?,
                move |s: UnmanagedString<'id>| s.free(alloc),
            );
            let mod_ident = module_ident_from_path(dest_module);
            if leave_reexport {
                let mut reexp = LinearGuard::new(
                    UnmanagedString::new(),
                    move |s: UnmanagedString<'id>| s.free(alloc),
                );
                reexp.try_push_str(alloc, "pub use crate::").map_err(|_| CodeDbError::AllocFailure)?;
                reexp.try_push_str(alloc, mod_ident).map_err(|_| CodeDbError::AllocFailure)?;
                reexp.try_push_str(alloc, "::").map_err(|_| CodeDbError::AllocFailure)?;
                reexp.try_push_str(alloc, meta.item_name).map_err(|_| CodeDbError::AllocFailure)?;
                reexp.try_push_str(alloc, ";\n").map_err(|_| CodeDbError::AllocFailure)?;
                final_orig.try_push_str(alloc, reexp.as_str()).map_err(|_| CodeDbError::AllocFailure)?;
            }
            replace_working_str(&mut working[orig_wi], final_orig.as_str(), alloc)?;

            // Append item to destination module (creating the module file if new).
            if let Some(dest_wi) = find_working_file(working.as_slice(), dest_module) {
                let dsrc = working_str(&working[dest_wi])?;
                let mut appended = LinearGuard::new(
                    UnmanagedString::try_from_str_in(alloc, dsrc)
                        .map_err(|_| CodeDbError::AllocFailure)?,
                    move |s: UnmanagedString<'id>| s.free(alloc),
                );
                if !appended.is_empty() && !appended.as_str().ends_with('\n') {
                    appended.try_push(alloc, '\n').map_err(|_| CodeDbError::AllocFailure)?;
                }
                appended.try_push(alloc, '\n').map_err(|_| CodeDbError::AllocFailure)?;
                appended.try_push_str(alloc, full_item.as_str()).map_err(|_| CodeDbError::AllocFailure)?;
                appended.try_push(alloc, '\n').map_err(|_| CodeDbError::AllocFailure)?;
                replace_working_str(&mut working[dest_wi], appended.as_str(), alloc)?;
            } else {
                let mut bvec = LinearGuard::new(
                    UnmanagedVec::new(),
                    move |v: UnmanagedVec<'id, u8>| v.free(alloc),
                );
                bvec.try_extend_from_slice(alloc, full_item.as_bytes())
                    .map_err(|_| CodeDbError::AllocFailure)?;
                bvec.try_push(alloc, b'\n').map_err(|_| CodeDbError::AllocFailure)?;
                let wf_crate = LinearGuard::new(
                    UnmanagedString::try_from_str_in(alloc, meta.crate_name)
                        .map_err(|_| CodeDbError::AllocFailure)?,
                    move |s: UnmanagedString<'id>| s.free(alloc),
                );
                let wf_rel = LinearGuard::new(
                    UnmanagedString::try_from_str_in(alloc, dest_module)
                        .map_err(|_| CodeDbError::AllocFailure)?,
                    move |s: UnmanagedString<'id>| s.free(alloc),
                );
                let wf = WorkingFile {
                    crate_name: LinearGuard::dismiss(wf_crate),
                    rel_path: LinearGuard::dismiss(wf_rel),
                    bytes: LinearGuard::dismiss(bvec),
                };
                if let Err(r) = working.try_push(alloc, wf) {
                    r.value.free(alloc);
                    return Err(CodeDbError::AllocFailure);
                }
            }

            // Add idempotent `use crate::<dest_mod>::<item>;` in direct callers if !leave_reexport.
            if !leave_reexport {
                let mut use_path = LinearGuard::new(
                    UnmanagedString::new(),
                    move |s: UnmanagedString<'id>| s.free(alloc),
                );
                use_path.try_push_str(alloc, "crate::").map_err(|_| CodeDbError::AllocFailure)?;
                use_path.try_push_str(alloc, mod_ident).map_err(|_| CodeDbError::AllocFailure)?;
                use_path.try_push_str(alloc, "::").map_err(|_| CodeDbError::AllocFailure)?;
                use_path.try_push_str(alloc, meta.item_name).map_err(|_| CodeDbError::AllocFailure)?;

                let usages = LinearGuard::new(
                    typed.usages(item, 1, alloc)?,
                    move |v: UnmanagedVec<'id, UsageHit>| v.free(alloc),
                );
                for u in usages.as_slice() {
                    if let Some(uidx) = typed.index_of_key(u.key)
                        && let Some(umeta) = typed.item_meta(uidx)
                        && umeta.module_path != dest_module
                        && let Some(wi) = find_working_file(working.as_slice(), umeta.module_path)
                    {
                        let csrc = working_str(&working[wi])?;
                        let (rewritten, inserted) =
                            add_use_idempotent(csrc, use_path.as_str(), alloc.alloc()).map_err(
                                |_| CodeDbError::Refactor { what: "add_use_idempotent failed" },
                            )?;
                        if inserted {
                            replace_working_str(&mut working[wi], rewritten.as_str(), alloc)?;
                        }
                    }
                }
            }
            Ok(())
        }

        RefactorOp::AddParam { fn_key, name, ty, index, strategy } => {
            if name.is_empty() || ty.is_empty() {
                return Err(CodeDbError::Refactor { what: "param name and ty must be non-empty" });
            }
            let idx = typed.index_of_key(fn_key).ok_or(CodeDbError::MissingItem { key: fn_key })?;
            let meta = typed
                .item_meta(idx)
                .ok_or(CodeDbError::Refactor { what: "missing fn metadata" })?;
            let fn_name = meta.item_name;
            edited_keys.try_push(alloc, fn_key).map_err(|_| CodeDbError::AllocFailure)?;

            // 1. Update function definition parameter list.
            let def_wi = find_working_file(working.as_slice(), meta.module_path)
                .ok_or(CodeDbError::Refactor { what: "fn module not found" })?;
            let def_src = working_str(&working[def_wi])?;
            let mut param_decl = LinearGuard::new(
                UnmanagedString::new(),
                move |s: UnmanagedString<'id>| s.free(alloc),
            );
            param_decl.try_push_str(alloc, name).map_err(|_| CodeDbError::AllocFailure)?;
            param_decl.try_push_str(alloc, ": ").map_err(|_| CodeDbError::AllocFailure)?;
            param_decl.try_push_str(alloc, ty).map_err(|_| CodeDbError::AllocFailure)?;

            let updated_def = LinearGuard::new(
                edit_fn_param_list(
                    def_src,
                    fn_name,
                    ParamListEdit::Insert { index, text: param_decl.as_str() },
                    alloc,
                )?,
                move |s: UnmanagedString<'id>| s.free(alloc),
            );
            replace_working_str(&mut working[def_wi], updated_def.as_str(), alloc)?;

            // 2. Update every caller discovered via reverse MerkleEdges.
            let usages = LinearGuard::new(
                typed.usages(fn_key, 1, alloc)?,
                move |v: UnmanagedVec<'id, UsageHit>| v.free(alloc),
            );
            for u in usages.as_slice() {
                let Some(cidx) = typed.index_of_key(u.key) else { continue };
                let Some(cmeta) = typed.item_meta(cidx) else { continue };
                let Some(cwi) = find_working_file(working.as_slice(), cmeta.module_path) else {
                    continue;
                };

                // Determine argument expression for this caller according to `strategy`.
                let chosen_arg: Option<UnmanagedString<'id>> = match strategy {
                    ParamFillStrategy::DefaultExpr(expr) => Some(
                        UnmanagedString::try_from_str_in(alloc, expr)
                            .map_err(|_| CodeDbError::AllocFailure)?,
                    ),
                    ParamFillStrategy::PerCallerMap(map) => {
                        match map.iter().find(|&&(k, _)| k == u.key) {
                            Some(&(_, expr)) => Some(
                                UnmanagedString::try_from_str_in(alloc, expr)
                                    .map_err(|_| CodeDbError::AllocFailure)?,
                            ),
                            None => None,
                        }
                    }
                    ParamFillStrategy::ThreadInScope => {
                        let caller_surf = typed.item_surface_str(cidx).unwrap_or("");
                        let caller_body = typed.item_body_str(cidx).unwrap_or("");
                        let bindings = LinearGuard::new(
                            extract_in_scope_bindings(caller_surf, caller_body, alloc)?,
                            move |v: UnmanagedVec<'id, TypedBinding<'id>>| v.free_elements_with(alloc),
                        );
                        let mut matched_name: Option<&str> = None;
                        let mut match_count = 0usize;
                        for b in bindings.as_slice() {
                            if types_match(b.ty.as_str(), ty) {
                                matched_name = Some(b.name.as_str());
                                match_count += 1;
                            }
                        }
                        if match_count == 1
                            && let Some(mname) = matched_name
                        {
                            Some(
                                UnmanagedString::try_from_str_in(alloc, mname)
                                    .map_err(|_| CodeDbError::AllocFailure)?,
                            )
                        } else {
                            None
                        }
                    }
                };

                let chosen_arg = LinearGuard::new(
                    chosen_arg,
                    move |opt: Option<UnmanagedString<'id>>| {
                        if let Some(s) = opt {
                            s.free(alloc);
                        }
                    },
                );

                let csrc = working_str(&working[cwi])?;
                let call_spans = LinearGuard::new(
                    find_call_sites_in_item(csrc, cmeta.item_name, fn_name, alloc)?,
                    move |v: UnmanagedVec<'id, (usize, usize)>| v.free(alloc),
                );
                if call_spans.is_empty() {
                    continue;
                }

                if let Some(arg_str) = LinearGuard::dismiss(chosen_arg) {
                    let arg_guard = LinearGuard::new(arg_str, move |s| s.free(alloc));
                    let rewritten = LinearGuard::new(
                        edit_call_args_in_item(
                            csrc,
                            cmeta.item_name,
                            fn_name,
                            ParamListEdit::Insert { index, text: arg_guard.as_str() },
                            alloc,
                        )?,
                        move |s: UnmanagedString<'id>| s.free(alloc),
                    );
                    replace_working_str(&mut working[cwi], rewritten.as_str(), alloc)?;
                } else {
                    // Emit structured UnresolvedHole(s) carrying every in-scope typed binding!
                    let caller_surf = typed.item_surface_str(cidx).unwrap_or("");
                    let caller_body = typed.item_body_str(cidx).unwrap_or("");
                    for &(cs, ce) in call_spans.as_slice() {
                        let bindings = extract_in_scope_bindings(caller_surf, caller_body, alloc)?;
                        let bindings_guard = LinearGuard::new(bindings, move |v| {
                            v.free_elements_with(alloc)
                        });
                        let hole_param = LinearGuard::new(
                            UnmanagedString::try_from_str_in(alloc, name)
                                .map_err(|_| CodeDbError::AllocFailure)?,
                            move |s: UnmanagedString<'id>| s.free(alloc),
                        );
                        let hole_ty = LinearGuard::new(
                            UnmanagedString::try_from_str_in(alloc, ty)
                                .map_err(|_| CodeDbError::AllocFailure)?,
                            move |s: UnmanagedString<'id>| s.free(alloc),
                        );
                        let hole = UnresolvedHole {
                            caller_key: u.key,
                            call_span: (cs as u32, ce as u32),
                            param_name: LinearGuard::dismiss(hole_param),
                            expected_ty: LinearGuard::dismiss(hole_ty),
                            in_scope_bindings: LinearGuard::dismiss(bindings_guard),
                        };
                        if let Err(r) = holes.try_push(alloc, hole) {
                            r.value.free(alloc);
                            return Err(CodeDbError::AllocFailure);
                        }
                    }
                }
            }
            Ok(())
        }

        RefactorOp::RemoveParam { fn_key, index } => {
            let idx = typed.index_of_key(fn_key).ok_or(CodeDbError::MissingItem { key: fn_key })?;
            let meta = typed
                .item_meta(idx)
                .ok_or(CodeDbError::Refactor { what: "missing fn metadata" })?;
            let fn_name = meta.item_name;
            edited_keys.try_push(alloc, fn_key).map_err(|_| CodeDbError::AllocFailure)?;

            let def_wi = find_working_file(working.as_slice(), meta.module_path)
                .ok_or(CodeDbError::Refactor { what: "fn module not found" })?;
            let def_src = working_str(&working[def_wi])?;
            let updated_def = LinearGuard::new(
                edit_fn_param_list(def_src, fn_name, ParamListEdit::Remove { index }, alloc)?,
                move |s: UnmanagedString<'id>| s.free(alloc),
            );
            replace_working_str(&mut working[def_wi], updated_def.as_str(), alloc)?;

            let usages = LinearGuard::new(
                typed.usages(fn_key, 1, alloc)?,
                move |v: UnmanagedVec<'id, UsageHit>| v.free(alloc),
            );
            for u in usages.as_slice() {
                if let Some(cidx) = typed.index_of_key(u.key)
                    && let Some(cmeta) = typed.item_meta(cidx)
                    && let Some(cwi) = find_working_file(working.as_slice(), cmeta.module_path)
                {
                    let csrc = working_str(&working[cwi])?;
                    let rewritten = LinearGuard::new(
                        edit_call_args_in_item(
                            csrc,
                            cmeta.item_name,
                            fn_name,
                            ParamListEdit::Remove { index },
                            alloc,
                        )?,
                        move |s: UnmanagedString<'id>| s.free(alloc),
                    );
                    replace_working_str(&mut working[cwi], rewritten.as_str(), alloc)?;
                }
            }
            Ok(())
        }

        RefactorOp::ReorderParams { fn_key, permutation } => {
            let idx = typed.index_of_key(fn_key).ok_or(CodeDbError::MissingItem { key: fn_key })?;
            let meta = typed
                .item_meta(idx)
                .ok_or(CodeDbError::Refactor { what: "missing fn metadata" })?;
            let fn_name = meta.item_name;
            edited_keys.try_push(alloc, fn_key).map_err(|_| CodeDbError::AllocFailure)?;

            let def_wi = find_working_file(working.as_slice(), meta.module_path)
                .ok_or(CodeDbError::Refactor { what: "fn module not found" })?;
            let def_src = working_str(&working[def_wi])?;
            let updated_def = LinearGuard::new(
                edit_fn_param_list(
                    def_src,
                    fn_name,
                    ParamListEdit::Reorder { permutation },
                    alloc,
                )?,
                move |s: UnmanagedString<'id>| s.free(alloc),
            );
            replace_working_str(&mut working[def_wi], updated_def.as_str(), alloc)?;

            let usages = LinearGuard::new(
                typed.usages(fn_key, 1, alloc)?,
                move |v: UnmanagedVec<'id, UsageHit>| v.free(alloc),
            );
            for u in usages.as_slice() {
                if let Some(cidx) = typed.index_of_key(u.key)
                    && let Some(cmeta) = typed.item_meta(cidx)
                    && let Some(cwi) = find_working_file(working.as_slice(), cmeta.module_path)
                {
                    let csrc = working_str(&working[cwi])?;
                    let rewritten = LinearGuard::new(
                        edit_call_args_in_item(
                            csrc,
                            cmeta.item_name,
                            fn_name,
                            ParamListEdit::Reorder { permutation },
                            alloc,
                        )?,
                        move |s: UnmanagedString<'id>| s.free(alloc),
                    );
                    replace_working_str(&mut working[cwi], rewritten.as_str(), alloc)?;
                }
            }
            Ok(())
        }

        RefactorOp::ChangeReturnType { fn_key, new_ty, wrap_body_prefix, wrap_body_suffix } => {
            let idx = typed.index_of_key(fn_key).ok_or(CodeDbError::MissingItem { key: fn_key })?;
            let meta = typed
                .item_meta(idx)
                .ok_or(CodeDbError::Refactor { what: "missing fn metadata" })?;
            edited_keys.try_push(alloc, fn_key).map_err(|_| CodeDbError::AllocFailure)?;

            let def_wi = find_working_file(working.as_slice(), meta.module_path)
                .ok_or(CodeDbError::Refactor { what: "fn module not found" })?;
            let def_src = working_str(&working[def_wi])?;
            let updated = LinearGuard::new(
                rewrite_fn_return_type(
                    def_src,
                    meta.item_name,
                    new_ty,
                    wrap_body_prefix,
                    wrap_body_suffix,
                    alloc,
                )?,
                move |s: UnmanagedString<'id>| s.free(alloc),
            );
            replace_working_str(&mut working[def_wi], updated.as_str(), alloc)?;
            Ok(())
        }

        RefactorOp::InlineFunction { fn_key, call_sites } => {
            let idx = typed.index_of_key(fn_key).ok_or(CodeDbError::MissingItem { key: fn_key })?;
            let meta = typed
                .item_meta(idx)
                .ok_or(CodeDbError::Refactor { what: "missing fn metadata" })?;
            let fn_name = meta.item_name;
            let fn_surf = typed.item_surface_str(idx).unwrap_or("");
            let fn_body = typed.item_body_str(idx).unwrap_or("");
            edited_keys.try_push(alloc, fn_key).map_err(|_| CodeDbError::AllocFailure)?;

            // Extract formal param names from `fn_surf` and inner expression from `fn_body`.
            let formal_params = LinearGuard::new(
                extract_param_names(fn_surf, alloc)?,
                move |v: UnmanagedVec<'id, UnmanagedString<'id>>| v.free_elements_with(alloc),
            );
            let inner_body = fn_body
                .trim()
                .strip_prefix('{')
                .and_then(|s| s.strip_suffix('}'))
                .map(str::trim)
                .ok_or(CodeDbError::Refactor { what: "cannot inline bodyless function" })?;

            let usages = LinearGuard::new(
                typed.usages(fn_key, 1, alloc)?,
                move |v: UnmanagedVec<'id, UsageHit>| v.free(alloc),
            );
            for u in usages.as_slice() {
                if let Some(filter) = call_sites
                    && !filter.contains(&u.key)
                {
                    continue;
                }
                if let Some(cidx) = typed.index_of_key(u.key)
                    && let Some(cmeta) = typed.item_meta(cidx)
                    && let Some(cwi) = find_working_file(working.as_slice(), cmeta.module_path)
                {
                    let csrc = working_str(&working[cwi])?;
                    let rewritten = LinearGuard::new(
                        inline_calls_in_item(
                            csrc,
                            cmeta.item_name,
                            fn_name,
                            formal_params.as_slice(),
                            inner_body,
                            alloc,
                        )?,
                        move |s: UnmanagedString<'id>| s.free(alloc),
                    );
                    replace_working_str(&mut working[cwi], rewritten.as_str(), alloc)?;
                }
            }

            // If all call sites were inlined (`call_sites.is_none()`), remove the inlined fn def.
            if call_sites.is_none() {
                let def_wi = find_working_file(working.as_slice(), meta.module_path)
                    .ok_or(CodeDbError::Refactor { what: "fn module not found" })?;
                let mut full_item = LinearGuard::new(
                    UnmanagedString::new(),
                    move |s: UnmanagedString<'id>| s.free(alloc),
                );
                full_item.try_push_str(alloc, fn_surf).map_err(|_| CodeDbError::AllocFailure)?;
                full_item.try_push(alloc, ' ').map_err(|_| CodeDbError::AllocFailure)?;
                full_item.try_push_str(alloc, fn_body).map_err(|_| CodeDbError::AllocFailure)?;
                let dsrc = working_str(&working[def_wi])?;
                let pruned = LinearGuard::new(
                    remove_item_text(dsrc, full_item.as_str(), alloc)?,
                    move |s: UnmanagedString<'id>| s.free(alloc),
                );
                replace_working_str(&mut working[def_wi], pruned.as_str(), alloc)?;
            }
            Ok(())
        }

        RefactorOp::ExtractFunction {
            from_item,
            byte_range: (rstart, rend),
            new_name,
            visibility,
            return_ty,
        } => {
            if new_name.is_empty() || rstart >= rend {
                return Err(CodeDbError::Refactor { what: "invalid ExtractFunction range or name" });
            }
            let idx =
                typed.index_of_key(from_item).ok_or(CodeDbError::MissingItem { key: from_item })?;
            let meta = typed
                .item_meta(idx)
                .ok_or(CodeDbError::Refactor { what: "missing source item metadata" })?;
            let surf = typed.item_surface_str(idx).unwrap_or("");
            let body = typed.item_body_str(idx).unwrap_or("");
            let extracted = body
                .get(rstart..rend)
                .ok_or(CodeDbError::Refactor { what: "ExtractFunction byte_range out of bounds" })?;
            edited_keys.try_push(alloc, from_item).map_err(|_| CodeDbError::AllocFailure)?;

            // Discover free variables used in `extracted` that are bound in `from_item`.
            let bindings = LinearGuard::new(
                extract_in_scope_bindings(surf, body, alloc)?,
                move |v: UnmanagedVec<'id, TypedBinding<'id>>| v.free_elements_with(alloc),
            );
            let ext_toks = tokenize_significant(extracted, alloc.alloc())
                .map_err(|_| CodeDbError::Refactor { what: "lex extracted slice failed" })?;

            let mut param_sig = LinearGuard::new(
                UnmanagedString::new(),
                move |s: UnmanagedString<'id>| s.free(alloc),
            );
            let mut call_args = LinearGuard::new(
                UnmanagedString::new(),
                move |s: UnmanagedString<'id>| s.free(alloc),
            );
            for b in bindings.as_slice() {
                let used = ext_toks.as_slice().iter().any(|t| {
                    t.kind == TokenKind::Ident && t.text(extracted) == b.name.as_str()
                });
                if used {
                    if !param_sig.is_empty() {
                        param_sig.try_push_str(alloc, ", ").map_err(|_| CodeDbError::AllocFailure)?;
                        call_args.try_push_str(alloc, ", ").map_err(|_| CodeDbError::AllocFailure)?;
                    }
                    param_sig.try_push_str(alloc, b.name.as_str()).map_err(|_| CodeDbError::AllocFailure)?;
                    param_sig.try_push_str(alloc, ": ").map_err(|_| CodeDbError::AllocFailure)?;
                    param_sig.try_push_str(alloc, b.ty.as_str()).map_err(|_| CodeDbError::AllocFailure)?;
                    call_args.try_push_str(alloc, b.name.as_str()).map_err(|_| CodeDbError::AllocFailure)?;
                }
            }

            let mut call_expr = LinearGuard::new(
                UnmanagedString::new(),
                move |s: UnmanagedString<'id>| s.free(alloc),
            );
            call_expr.try_push_str(alloc, new_name).map_err(|_| CodeDbError::AllocFailure)?;
            call_expr.try_push(alloc, '(').map_err(|_| CodeDbError::AllocFailure)?;
            call_expr.try_push_str(alloc, call_args.as_str()).map_err(|_| CodeDbError::AllocFailure)?;
            call_expr.try_push(alloc, ')').map_err(|_| CodeDbError::AllocFailure)?;

            let mut new_fn = LinearGuard::new(
                UnmanagedString::new(),
                move |s: UnmanagedString<'id>| s.free(alloc),
            );
            if !visibility.is_empty() {
                new_fn.try_push_str(alloc, visibility).map_err(|_| CodeDbError::AllocFailure)?;
                new_fn.try_push(alloc, ' ').map_err(|_| CodeDbError::AllocFailure)?;
            }
            new_fn.try_push_str(alloc, "fn ").map_err(|_| CodeDbError::AllocFailure)?;
            new_fn.try_push_str(alloc, new_name).map_err(|_| CodeDbError::AllocFailure)?;
            new_fn.try_push(alloc, '(').map_err(|_| CodeDbError::AllocFailure)?;
            new_fn.try_push_str(alloc, param_sig.as_str()).map_err(|_| CodeDbError::AllocFailure)?;
            new_fn.try_push(alloc, ')').map_err(|_| CodeDbError::AllocFailure)?;
            if !return_ty.is_empty() && return_ty != "()" {
                new_fn.try_push_str(alloc, " -> ").map_err(|_| CodeDbError::AllocFailure)?;
                new_fn.try_push_str(alloc, return_ty).map_err(|_| CodeDbError::AllocFailure)?;
            }
            new_fn.try_push_str(alloc, " { ").map_err(|_| CodeDbError::AllocFailure)?;
            new_fn.try_push_str(alloc, extracted.trim()).map_err(|_| CodeDbError::AllocFailure)?;
            new_fn.try_push_str(alloc, " }\n").map_err(|_| CodeDbError::AllocFailure)?;

            let wi = find_working_file(working.as_slice(), meta.module_path)
                .ok_or(CodeDbError::Refactor { what: "source module not found" })?;
            let src = working_str(&working[wi])?;
            let body_pos = src
                .find(body)
                .ok_or(CodeDbError::Refactor { what: "source body not found in module" })?;
            let abs_start = body_pos + rstart;
            let abs_end = body_pos + rend;
            let spliced = splice_borrowed_edits(
                src,
                &[(abs_start, abs_end, call_expr.as_str())],
                alloc.alloc(),
            )
            .map_err(|_| CodeDbError::Refactor { what: "ExtractFunction splice failed" })?;

            let mut combined = LinearGuard::new(
                UnmanagedString::try_from_str_in(alloc, spliced.as_str())
                    .map_err(|_| CodeDbError::AllocFailure)?,
                move |s: UnmanagedString<'id>| s.free(alloc),
            );
            if !combined.as_str().ends_with('\n') {
                combined.try_push(alloc, '\n').map_err(|_| CodeDbError::AllocFailure)?;
            }
            combined.try_push(alloc, '\n').map_err(|_| CodeDbError::AllocFailure)?;
            combined.try_push_str(alloc, new_fn.as_str()).map_err(|_| CodeDbError::AllocFailure)?;
            replace_working_str(&mut working[wi], combined.as_str(), alloc)?;
            Ok(())
        }
    }
}

// ---------------------------------------------------------------------------
// Token-exact codemod helpers (powered by blaze_codemod)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy)]
enum ParamListEdit<'a> {
    Insert { index: usize, text: &'a str },
    Remove { index: usize },
    Reorder { permutation: &'a [usize] },
}

/// Finds the opening `(` token index of `fn <fn_name>(...)` in `tokens`.
fn find_fn_open_paren(src: &str, tokens: &[SignificantToken], fn_name: &str) -> Option<usize> {
    for i in 0..tokens.len() {
        if tokens[i].kind == TokenKind::Ident
            && tokens[i].text(src) == "fn"
            && let Some(name_tok) = tokens.get(i + 1)
            && name_tok.kind == TokenKind::Ident
            && name_tok.text(src) == fn_name
        {
            // Skip optional generic parameter list `<...>` before `(`.
            let mut j = i + 2;
            if tokens.get(j).map(|t| t.kind) == Some(TokenKind::Lt) {
                let mut depth = 0usize;
                while j < tokens.len() {
                    if tokens[j].kind == TokenKind::Lt {
                        depth += 1;
                    } else if tokens[j].kind == TokenKind::Gt {
                        depth = depth.saturating_sub(1);
                        if depth == 0 {
                            j += 1;
                            break;
                        }
                    }
                    j += 1;
                }
            }
            if tokens.get(j).map(|t| t.kind) == Some(TokenKind::OpenParen)
                && tokens[j].has_matching_close()
            {
                return Some(j);
            }
        }
    }
    None
}

/// Finds the body token range `(body_start_tok, body_end_tok)` of `fn <item_name>(...) { ... }`.
fn find_fn_body_tok_range(
    src: &str,
    tokens: &[SignificantToken],
    fn_name: &str,
) -> Option<(usize, usize)> {
    let open_paren = find_fn_open_paren(src, tokens, fn_name)?;
    let close_paren = tokens[open_paren].matching_close;
    let mut j = close_paren + 1;
    while j < tokens.len() {
        if tokens[j].kind == TokenKind::OpenBrace && tokens[j].has_matching_close() {
            return Some((j + 1, tokens[j].matching_close));
        }
        if tokens[j].kind == TokenKind::Semi {
            return None;
        }
        j += 1;
    }
    None
}

fn rebuild_delimited_list<'id, A: Allocator>(
    src: &str,
    tokens: &[SignificantToken],
    open_idx: usize,
    edit: ParamListEdit<'_>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(usize, usize, UnmanagedString<'id>), CodeDbError> {
    let close_idx = tokens[open_idx].matching_close;
    let args = split_delimited_args(tokens, open_idx, alloc.alloc())
        .map_err(|_| CodeDbError::Refactor { what: "split_delimited_args failed" })?;

    let mut out = LinearGuard::new(
        UnmanagedString::new(),
        move |s: UnmanagedString<'id>| s.free(alloc),
    );
    out.try_push(alloc, '(').map_err(|_| CodeDbError::AllocFailure)?;

    match edit {
        ParamListEdit::Insert { index, text } => {
            if index > args.len() {
                return Err(CodeDbError::Refactor { what: "Insert param index out of bounds" });
            }
            let mut emitted = 0usize;
            for i in 0..=args.len() {
                if i == index {
                    if emitted > 0 {
                        out.try_push_str(alloc, ", ").map_err(|_| CodeDbError::AllocFailure)?;
                    }
                    out.try_push_str(alloc, text).map_err(|_| CodeDbError::AllocFailure)?;
                    emitted += 1;
                }
                if i < args.len() {
                    if emitted > 0 {
                        out.try_push_str(alloc, ", ").map_err(|_| CodeDbError::AllocFailure)?;
                    }
                    out.try_push_str(alloc, args[i].text(src))
                        .map_err(|_| CodeDbError::AllocFailure)?;
                    emitted += 1;
                }
            }
        }
        ParamListEdit::Remove { index } => {
            if index >= args.len() {
                return Err(CodeDbError::Refactor { what: "Remove param index out of bounds" });
            }
            let mut emitted = 0usize;
            for (i, a) in args.as_slice().iter().enumerate() {
                if i == index {
                    continue;
                }
                if emitted > 0 {
                    out.try_push_str(alloc, ", ").map_err(|_| CodeDbError::AllocFailure)?;
                }
                out.try_push_str(alloc, a.text(src)).map_err(|_| CodeDbError::AllocFailure)?;
                emitted += 1;
            }
        }
        ParamListEdit::Reorder { permutation } => {
            if permutation.len() != args.len() {
                return Err(CodeDbError::Refactor {
                    what: "ReorderParams permutation length mismatch",
                });
            }
            for (pos, &src_idx) in permutation.iter().enumerate() {
                if src_idx >= args.len()
                    || permutation[..pos].contains(&src_idx)
                {
                    return Err(CodeDbError::Refactor {
                        what: "ReorderParams permutation is not a valid bijection",
                    });
                }
                if pos > 0 {
                    out.try_push_str(alloc, ", ").map_err(|_| CodeDbError::AllocFailure)?;
                }
                out.try_push_str(alloc, args[src_idx].text(src))
                    .map_err(|_| CodeDbError::AllocFailure)?;
            }
        }
    }

    out.try_push(alloc, ')').map_err(|_| CodeDbError::AllocFailure)?;
    Ok((tokens[open_idx].start, tokens[close_idx].end, LinearGuard::dismiss(out)))
}

fn edit_fn_param_list<'id, A: Allocator>(
    src: &str,
    fn_name: &str,
    edit: ParamListEdit<'_>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UnmanagedString<'id>, CodeDbError> {
    let tokens = tokenize_significant(src, alloc.alloc())
        .map_err(|_| CodeDbError::Refactor { what: "tokenize_significant failed" })?;
    let open_idx = find_fn_open_paren(src, tokens.as_slice(), fn_name)
        .ok_or(CodeDbError::Refactor { what: "target function signature not found" })?;
    let (bs, be, replacement) =
        rebuild_delimited_list(src, tokens.as_slice(), open_idx, edit, alloc)?;
    let repl = LinearGuard::new(replacement, move |s| s.free(alloc));
    let spliced = splice_borrowed_edits(src, &[(bs, be, repl.as_str())], alloc.alloc())
        .map_err(|_| CodeDbError::Refactor { what: "splice fn param list failed" })?;
    UnmanagedString::try_from_str_in(alloc, spliced.as_str()).map_err(|_| CodeDbError::AllocFailure)
}

fn find_call_sites_in_item<'id, A: Allocator>(
    src: &str,
    caller_fn_name: &str,
    callee_name: &str,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UnmanagedVec<'id, (usize, usize)>, CodeDbError> {
    let tokens = tokenize_significant(src, alloc.alloc())
        .map_err(|_| CodeDbError::Refactor { what: "tokenize caller failed" })?;
    let (start_tok, end_tok) = find_fn_body_tok_range(src, tokens.as_slice(), caller_fn_name)
        .unwrap_or((0, tokens.len()));

    let mut spans = LinearGuard::new(
        UnmanagedVec::new(),
        move |v: UnmanagedVec<'id, (usize, usize)>| v.free(alloc),
    );
    let toks = tokens.as_slice();
    for i in start_tok..end_tok {
        if toks[i].kind == TokenKind::Ident
            && toks[i].text(src) == callee_name
            && i + 1 < end_tok
            && toks[i + 1].kind == TokenKind::OpenParen
            && toks[i + 1].has_matching_close()
        {
            // Skip `fn callee_name(...)` declarations.
            if i > 0 && toks[i - 1].kind == TokenKind::Ident && toks[i - 1].text(src) == "fn" {
                continue;
            }
            let close = toks[i + 1].matching_close;
            spans
                .try_push(alloc, (toks[i].start, toks[close].end))
                .map_err(|_| CodeDbError::AllocFailure)?;
        }
    }
    Ok(LinearGuard::dismiss(spans))
}

fn edit_call_args_in_item<'id, A: Allocator>(
    src: &str,
    caller_fn_name: &str,
    callee_name: &str,
    edit: ParamListEdit<'_>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UnmanagedString<'id>, CodeDbError> {
    let tokens = tokenize_significant(src, alloc.alloc())
        .map_err(|_| CodeDbError::Refactor { what: "tokenize caller failed" })?;
    let (start_tok, end_tok) = find_fn_body_tok_range(src, tokens.as_slice(), caller_fn_name)
        .unwrap_or((0, tokens.len()));

    let mut owned_edits = LinearGuard::new(
        UnmanagedVec::new(),
        move |v: UnmanagedVec<'id, (usize, usize, UnmanagedString<'id>)>| {
            let mut m = v;
            while let Some((_, _, s)) = m.pop() {
                s.free(alloc);
            }
            m.free(alloc);
        },
    );

    let toks = tokens.as_slice();
    for i in start_tok..end_tok {
        if toks[i].kind == TokenKind::Ident
            && toks[i].text(src) == callee_name
            && i + 1 < end_tok
            && toks[i + 1].kind == TokenKind::OpenParen
            && toks[i + 1].has_matching_close()
        {
            if i > 0 && toks[i - 1].kind == TokenKind::Ident && toks[i - 1].text(src) == "fn" {
                continue;
            }
            let (bs, be, repl) = rebuild_delimited_list(src, toks, i + 1, edit, alloc)?;
            if let Err(r) = owned_edits.try_push(alloc, (bs, be, repl)) {
                r.value.2.free(alloc);
                return Err(CodeDbError::AllocFailure);
            }
        }
    }

    if owned_edits.is_empty() {
        return UnmanagedString::try_from_str_in(alloc, src).map_err(|_| CodeDbError::AllocFailure);
    }

    let mut borrowed = LinearGuard::new(
        UnmanagedVec::try_with_capacity_in(alloc, owned_edits.len())
            .map_err(|_| CodeDbError::AllocFailure)?,
        move |v: UnmanagedVec<'id, (usize, usize, &str)>| v.free(alloc),
    );
    for (bs, be, s) in owned_edits.as_slice() {
        borrowed
            .try_push(alloc, (*bs, *be, s.as_str()))
            .map_err(|_| CodeDbError::AllocFailure)?;
    }

    let spliced = splice_borrowed_edits(src, borrowed.as_slice(), alloc.alloc())
        .map_err(|_| CodeDbError::Refactor { what: "splice call args failed" })?;
    UnmanagedString::try_from_str_in(alloc, spliced.as_str()).map_err(|_| CodeDbError::AllocFailure)
}

fn rewrite_fn_return_type<'id, A: Allocator>(
    src: &str,
    fn_name: &str,
    new_ty: &str,
    wrap_prefix: Option<&str>,
    wrap_suffix: Option<&str>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UnmanagedString<'id>, CodeDbError> {
    let tokens = tokenize_significant(src, alloc.alloc())
        .map_err(|_| CodeDbError::Refactor { what: "tokenize fn failed" })?;
    let toks = tokens.as_slice();
    let open_paren = find_fn_open_paren(src, toks, fn_name)
        .ok_or(CodeDbError::Refactor { what: "fn signature not found" })?;
    let close_paren = toks[open_paren].matching_close;

    // Locate the opening `{` of the function body (or `where` clause).
    let mut brace_idx = None;
    let mut arrow_idx = None;
    let mut ret_end_idx = None;
    let mut j = close_paren + 1;
    while j < toks.len() {
        if toks[j].kind == TokenKind::Minus
            && j + 1 < toks.len()
            && toks[j + 1].kind == TokenKind::Gt
            && arrow_idx.is_none()
        {
            arrow_idx = Some(j);
            j += 2;
            continue;
        }
        if toks[j].kind == TokenKind::Ident && toks[j].text(src) == "where" && ret_end_idx.is_none()
        {
            ret_end_idx = Some(j);
        }
        if toks[j].kind == TokenKind::OpenBrace && toks[j].has_matching_close() {
            if ret_end_idx.is_none() {
                ret_end_idx = Some(j);
            }
            brace_idx = Some(j);
            break;
        }
        j += 1;
    }

    let brace = brace_idx.ok_or(CodeDbError::Refactor { what: "fn body brace not found" })?;
    let ret_end_tok = ret_end_idx.unwrap_or(brace);
    let close_brace = toks[brace].matching_close;

    let mut ret_repl = LinearGuard::new(
        UnmanagedString::new(),
        move |s: UnmanagedString<'id>| s.free(alloc),
    );
    let (ret_start_byte, ret_end_byte) = if let Some(aidx) = arrow_idx {
        ret_repl.try_push_str(alloc, "-> ").map_err(|_| CodeDbError::AllocFailure)?;
        ret_repl.try_push_str(alloc, new_ty).map_err(|_| CodeDbError::AllocFailure)?;
        ret_repl.try_push(alloc, ' ').map_err(|_| CodeDbError::AllocFailure)?;
        (toks[aidx].start, toks[ret_end_tok].start)
    } else {
        ret_repl.try_push_str(alloc, " -> ").map_err(|_| CodeDbError::AllocFailure)?;
        ret_repl.try_push_str(alloc, new_ty).map_err(|_| CodeDbError::AllocFailure)?;
        (toks[close_paren].end, toks[close_paren].end)
    };

    let mut body_repl = LinearGuard::new(
        UnmanagedString::new(),
        move |s: UnmanagedString<'id>| s.free(alloc),
    );
    let mut edits: [(usize, usize, &str); 2] = [(0, 0, ""), (0, 0, "")];
    let mut edit_count = 1usize;
    edits[0] = (ret_start_byte, ret_end_byte, ret_repl.as_str());

    if wrap_prefix.is_some() || wrap_suffix.is_some() {
        let inner = src
            .get(toks[brace].end..toks[close_brace].start)
            .unwrap_or("")
            .trim();
        body_repl.try_push(alloc, ' ').map_err(|_| CodeDbError::AllocFailure)?;
        if let Some(p) = wrap_prefix {
            body_repl.try_push_str(alloc, p).map_err(|_| CodeDbError::AllocFailure)?;
        }
        body_repl.try_push_str(alloc, inner).map_err(|_| CodeDbError::AllocFailure)?;
        if let Some(s) = wrap_suffix {
            body_repl.try_push_str(alloc, s).map_err(|_| CodeDbError::AllocFailure)?;
        }
        body_repl.try_push(alloc, ' ').map_err(|_| CodeDbError::AllocFailure)?;
        edits[1] = (toks[brace].end, toks[close_brace].start, body_repl.as_str());
        edit_count = 2;
    }

    let spliced = splice_borrowed_edits(src, &edits[..edit_count], alloc.alloc())
        .map_err(|_| CodeDbError::Refactor { what: "ChangeReturnType splice failed" })?;
    UnmanagedString::try_from_str_in(alloc, spliced.as_str()).map_err(|_| CodeDbError::AllocFailure)
}

fn inline_calls_in_item<'id, A: Allocator>(
    src: &str,
    caller_fn_name: &str,
    callee_name: &str,
    formal_params: &[UnmanagedString<'id>],
    callee_inner_body: &str,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UnmanagedString<'id>, CodeDbError> {
    let tokens = tokenize_significant(src, alloc.alloc())
        .map_err(|_| CodeDbError::Refactor { what: "tokenize caller failed" })?;
    let (start_tok, end_tok) = find_fn_body_tok_range(src, tokens.as_slice(), caller_fn_name)
        .unwrap_or((0, tokens.len()));
    let toks = tokens.as_slice();

    let mut owned_edits = LinearGuard::new(
        UnmanagedVec::new(),
        move |v: UnmanagedVec<'id, (usize, usize, UnmanagedString<'id>)>| {
            let mut m = v;
            while let Some((_, _, s)) = m.pop() {
                s.free(alloc);
            }
            m.free(alloc);
        },
    );

    for i in start_tok..end_tok {
        if toks[i].kind == TokenKind::Ident
            && toks[i].text(src) == callee_name
            && i + 1 < end_tok
            && toks[i + 1].kind == TokenKind::OpenParen
            && toks[i + 1].has_matching_close()
        {
            if i > 0 && toks[i - 1].kind == TokenKind::Ident && toks[i - 1].text(src) == "fn" {
                continue;
            }
            let close = toks[i + 1].matching_close;
            let actuals = split_delimited_args(toks, i + 1, alloc.alloc())
                .map_err(|_| CodeDbError::Refactor { what: "inline call args parse failed" })?;
            if actuals.len() != formal_params.len() {
                return Err(CodeDbError::Refactor {
                    what: "inline call site arg count mismatch",
                });
            }

            // Substitute formal parameter identifiers inside `callee_inner_body` token-by-token.
            let body_toks = tokenize_significant(callee_inner_body, alloc.alloc())
                .map_err(|_| CodeDbError::Refactor { what: "lex inline body failed" })?;
            let mut sub_edits = LinearGuard::new(
                UnmanagedVec::new(),
                move |v: UnmanagedVec<'id, (usize, usize, &str)>| v.free(alloc),
            );
            for bt in body_toks.as_slice() {
                if bt.kind == TokenKind::Ident {
                    let btxt = bt.text(callee_inner_body);
                    for (pi, fp) in formal_params.iter().enumerate() {
                        if fp.as_str() == btxt {
                            sub_edits
                                .try_push(alloc, (bt.start, bt.end, actuals[pi].text(src)))
                                .map_err(|_| CodeDbError::AllocFailure)?;
                            break;
                        }
                    }
                }
            }
            let expanded = splice_borrowed_edits(
                callee_inner_body,
                sub_edits.as_slice(),
                alloc.alloc(),
            )
            .map_err(|_| CodeDbError::Refactor { what: "inline body substitution failed" })?;
            let mut wrapped = LinearGuard::new(
                UnmanagedString::new(),
                move |s: UnmanagedString<'id>| s.free(alloc),
            );
            wrapped.try_push(alloc, '(').map_err(|_| CodeDbError::AllocFailure)?;
            wrapped.try_push_str(alloc, expanded.as_str()).map_err(|_| CodeDbError::AllocFailure)?;
            wrapped.try_push(alloc, ')').map_err(|_| CodeDbError::AllocFailure)?;

            if let Err(r) = owned_edits.try_push(
                alloc,
                (toks[i].start, toks[close].end, LinearGuard::dismiss(wrapped)),
            ) {
                r.value.2.free(alloc);
                return Err(CodeDbError::AllocFailure);
            }
        }
    }

    if owned_edits.is_empty() {
        return UnmanagedString::try_from_str_in(alloc, src).map_err(|_| CodeDbError::AllocFailure);
    }

    let mut borrowed = LinearGuard::new(
        UnmanagedVec::try_with_capacity_in(alloc, owned_edits.len())
            .map_err(|_| CodeDbError::AllocFailure)?,
        move |v: UnmanagedVec<'id, (usize, usize, &str)>| v.free(alloc),
    );
    for (bs, be, s) in owned_edits.as_slice() {
        borrowed
            .try_push(alloc, (*bs, *be, s.as_str()))
            .map_err(|_| CodeDbError::AllocFailure)?;
    }

    let spliced = splice_borrowed_edits(src, borrowed.as_slice(), alloc.alloc())
        .map_err(|_| CodeDbError::Refactor { what: "inline call splice failed" })?;
    UnmanagedString::try_from_str_in(alloc, spliced.as_str()).map_err(|_| CodeDbError::AllocFailure)
}

/// Extracts parameter names from a function signature string.
fn extract_param_names<'id, A: Allocator>(
    sig: &str,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UnmanagedVec<'id, UnmanagedString<'id>>, CodeDbError> {
    let bindings = LinearGuard::new(
        extract_in_scope_bindings(sig, "", alloc)?,
        move |v: UnmanagedVec<'id, TypedBinding<'id>>| v.free_elements_with(alloc),
    );
    let mut names = LinearGuard::new(
        UnmanagedVec::new(),
        move |v: UnmanagedVec<'id, UnmanagedString<'id>>| v.free_elements_with(alloc),
    );
    for b in bindings.as_slice() {
        let cloned = b.name.try_clone_in(alloc).map_err(|_| CodeDbError::AllocFailure)?;
        if let Err(r) = names.try_push(alloc, cloned) {
            r.value.free(alloc);
            return Err(CodeDbError::AllocFailure);
        }
    }
    Ok(LinearGuard::dismiss(names))
}

/// Extracts all in-scope typed bindings from a caller's signature (`fn f(a: T, b: U)`) and
/// explicitly typed local `let x: Ty = ...;` bindings in its body.
pub fn extract_in_scope_bindings<'id, A: Allocator>(
    sig: &str,
    body: &str,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UnmanagedVec<'id, TypedBinding<'id>>, CodeDbError> {
    let mut out = LinearGuard::new(
        UnmanagedVec::new(),
        move |v: UnmanagedVec<'id, TypedBinding<'id>>| v.free_elements_with(alloc),
    );

    // 1. Parse parameter list from signature.
    let sig_toks = tokenize_significant(sig, alloc.alloc())
        .map_err(|_| CodeDbError::Refactor { what: "lex signature bindings failed" })?;
    if let Some(open_idx) = sig_toks
        .as_slice()
        .iter()
        .position(|t| t.kind == TokenKind::OpenParen && t.has_matching_close())
    {
        let args = split_delimited_args(sig_toks.as_slice(), open_idx, alloc.alloc())
            .map_err(|_| CodeDbError::Refactor { what: "split param bindings failed" })?;
        for a in args.as_slice() {
            let txt = a.text(sig);
            if let Some((lhs, rhs)) = txt.split_once(':') {
                let pname = lhs.trim().strip_prefix("mut ").unwrap_or(lhs.trim()).trim();
                let pty = rhs.trim();
                if !pname.is_empty() && !pty.is_empty() {
                    push_binding(&mut out, pname, pty, alloc)?;
                }
            }
        }
    }

    // 2. Scan `let [mut] ident: Ty = ...;` inside body.
    if !body.is_empty() {
        let btoks = tokenize_significant(body, alloc.alloc())
            .map_err(|_| CodeDbError::Refactor { what: "lex body bindings failed" })?;
        let ts = btoks.as_slice();
        let mut i = 0usize;
        while i < ts.len() {
            if ts[i].kind == TokenKind::Ident && ts[i].text(body) == "let" {
                let mut j = i + 1;
                if j < ts.len() && ts[j].kind == TokenKind::Ident && ts[j].text(body) == "mut" {
                    j += 1;
                }
                if j + 2 < ts.len()
                    && ts[j].kind == TokenKind::Ident
                    && ts[j + 1].kind == TokenKind::Colon
                {
                    let name = ts[j].text(body);
                    let ty_start = ts[j + 2].start;
                    let mut k = j + 2;
                    let mut ty_end = ts[j + 2].end;
                    while k < ts.len()
                        && ts[k].kind != TokenKind::Eq
                        && ts[k].kind != TokenKind::Semi
                    {
                        ty_end = ts[k].end;
                        k += 1;
                    }
                    if let Some(ty_str) = body.get(ty_start..ty_end) {
                        let pty = ty_str.trim();
                        if !pty.is_empty() {
                            push_binding(&mut out, name, pty, alloc)?;
                        }
                    }
                }
            }
            i += 1;
        }
    }

    Ok(LinearGuard::dismiss(out))
}

fn push_binding<'id, A: Allocator>(
    out: &mut UnmanagedVec<'id, TypedBinding<'id>>,
    name: &str,
    ty: &str,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), CodeDbError> {
    let b_name = LinearGuard::new(
        UnmanagedString::try_from_str_in(alloc, name).map_err(|_| CodeDbError::AllocFailure)?,
        move |s: UnmanagedString<'id>| s.free(alloc),
    );
    let b_ty = LinearGuard::new(
        UnmanagedString::try_from_str_in(alloc, ty).map_err(|_| CodeDbError::AllocFailure)?,
        move |s: UnmanagedString<'id>| s.free(alloc),
    );
    let entry = TypedBinding {
        name: LinearGuard::dismiss(b_name),
        ty: LinearGuard::dismiss(b_ty),
    };
    if let Err(r) = out.try_push(alloc, entry) {
        r.value.free(alloc);
        return Err(CodeDbError::AllocFailure);
    }
    Ok(())
}

/// Compares two Rust type strings ignoring whitespace differences (`& Cx` == `&Cx`).
fn types_match(a: &str, b: &str) -> bool {
    let mut ia = a.bytes().filter(|c| !c.is_ascii_whitespace());
    let mut ib = b.bytes().filter(|c| !c.is_ascii_whitespace());
    loop {
        match (ia.next(), ib.next()) {
            (None, None) => return true,
            (Some(x), Some(y)) if x == y => {}
            _ => return false,
        }
    }
}

fn remove_item_text<'id, A: Allocator>(
    src: &str,
    item_text: &str,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UnmanagedString<'id>, CodeDbError> {
    let Some(pos) = src.find(item_text) else {
        return Err(CodeDbError::Refactor { what: "item source slice not found in module" });
    };
    let end = pos + item_text.len();
    let spliced = splice_borrowed_edits(src, &[(pos, end, "")], alloc.alloc())
        .map_err(|_| CodeDbError::Refactor { what: "remove item splice failed" })?;
    UnmanagedString::try_from_str_in(alloc, spliced.as_str()).map_err(|_| CodeDbError::AllocFailure)
}

fn module_ident_from_path(rel_path: &str) -> &str {
    let base = rel_path.rsplit('/').next().unwrap_or(rel_path);
    base.strip_suffix(".rs").unwrap_or(base)
}
