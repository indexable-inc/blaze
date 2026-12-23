//! Transactional persistent REPL session (`ReplSession`) and incremental cell renderer (`render_cell`).
//!
//! Collections use the caller's `Alloc` capability for growth and teardown.
//!
//! Every turn goes through a two-phase transaction:
//! 1. [`ReplSession::stage`] classifies the snippet, computes transitive BLAKE3 layout hashes,
//!    identifies stale live slots to evict on type redefinition, infers per-variable
//!    [`VarAccess`] (`&T` / `&mut T` / move), and renders the incremental cell crate **without
//!    mutating** committed session state.
//! 2. On compile + JIT run success, [`ReplSession::commit`] (or [`ReplSession::commit_with_slot`])
//!    atomically commits the new state and returns any [`EvictedSlot`]s to drop.
//! 3. On compile error or `catch_unwind` panic, [`ReplSession::rollback`] discards and frees the
//!    staged turn, leaving prior `turn`, `items`, `vars`, and `state_table` 100% untouched.

#![blaze::sans_io]

use core::fmt;
use core::mem;

use blaze_own::cap::{BTreeMap, BTreeSet, CompactString, CompactVec};
use blaze_own::{Alloc, DropWith, replace_linear};

use crate::state::{
    DropFnAddr, EvictReason, EvictedSlot, ReplStateTable, SlotAddr, StateSlot, VarAccess, VarBinding,
    swap_survivor,
};
use crate::syntax::{
    ItemKind, MetaCommand, ReplDefKey, Snippet, TokKind, TokenIter, canonical_token_text, classify_snippet,
    infer_rhs_type_hint, infer_var_accesses, needs_continuation,
};
use crate::{ReplEdition, ReplError};

pub(super) fn push_u64(out: &mut CompactString, mut n: u64) using alloc: Alloc<'_> {
    let mut buf = [0u8; 20];
    let mut first = buf.len();
    for (index, byte) in buf.iter_mut().enumerate().rev() {
        first = index;
        *byte = b'0' | u8::try_from(n % 10).unwrap_or_default();
        n /= 10;
        if n == 0 {
            break;
        }
    }
    if let Some(bytes) = buf.get(first..) {
        if let Ok(s) = core::str::from_utf8(bytes) {
            out.push_str(s);
        }
    }
}

fn push_hex_byte(out: &mut CompactString, byte: u8) using alloc: Alloc<'_> {
    let buf = blaze_hex::encode_array::<1, 2>(&[byte]);
    if let Ok(s) = core::str::from_utf8(&buf) {
        out.push_str("0x");
        out.push_str(s);
    }
}

/// One accumulated top-level item stored in `defs.rs` (zero stored allocator).
#[blaze::linear]
pub struct ItemEntry {
    pub key: ReplDefKey,
    pub src: CompactString,
    /// BLAKE3 digest of canonicalized tokens for this item alone.
    pub self_hash: [u8; 32],
    pub defined_turn: u64,
}

impl ItemEntry {
    pub fn clone_in(&self) -> Self using alloc: Alloc<'_> {
        Self {
            key: self.key.clone_in(),
            src: CompactString::from_str(self.src.as_str()),
            self_hash: self.self_hash,
            defined_turn: self.defined_turn,
        }
    }

    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.key.free();
        self.src.free();
    }
}

impl<'a> DropWith<Alloc<'a>> for ItemEntry {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx {
            self.free();
        }
    }
}

impl PartialEq for ItemEntry {
    fn eq(&self, other: &ItemEntry) -> bool {
        self.key == other.key
            && self.src.as_str() == other.src.as_str()
            && self.self_hash == other.self_hash
            && self.defined_turn == other.defined_turn
    }
}

impl Eq for ItemEntry {}

impl fmt::Debug for ItemEntry {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ItemEntry")
            .field("key", &self.key)
            .field("src", &self.src.as_str())
            .field("self_hash", &blaze_hex::Hex(&self.self_hash))
            .field("defined_turn", &self.defined_turn)
            .finish()
    }
}

/// One persistent variable imported into a rendered cell's auto-prelude (zero stored allocator).
#[blaze::linear]
pub struct CellVarUse {
    pub name: CompactString,
    pub ty_text: CompactString,
    pub layout_hash: [u8; 32],
    pub access: VarAccess,
}

impl CellVarUse {
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.name.free();
        self.ty_text.free();
    }
}

impl<'a> DropWith<Alloc<'a>> for CellVarUse {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx {
            self.free();
        }
    }
}

impl fmt::Debug for CellVarUse {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CellVarUse")
            .field("name", &self.name.as_str())
            .field("ty_text", &self.ty_text.as_str())
            .field("layout_hash", &blaze_hex::Hex(&self.layout_hash))
            .field("access", &self.access)
            .finish()
    }
}

/// Optional paths/knobs supplied by the thin driver when rendering a cell crate.
#[derive(Clone, Copy, Debug, Default)]
pub struct RenderOpts<'a> {
    /// Optional path to `crates/blaze-api` so snippets can use typed `blaze_api::Request` directly.
    pub blaze_api_path: Option<&'a str>,
}

/// Rendered incremental crate sources produced by [`render_cell`] (zero stored allocator).
#[blaze::linear]
pub struct RenderedCell {
    /// Cell turn number (`session.turn + 1`).
    pub turn: u64,
    /// `Cargo.toml` for the REPL session crate.
    pub cargo_toml: CompactString,
    /// `src/defs.rs` holding all persistent items (unchanged across non-item turns → cache hit!).
    pub defs_rs: CompactString,
    /// `src/state_rt.rs` holding the typed `ReplState` slot ABI (`layout_hash`, `ptr`, `drop_fn`).
    pub state_rt_rs: CompactString,
    /// `src/cell.rs` holding `pub fn cell_<N>(state: &mut ReplState)` with auto-prelude borrows.
    pub cell_rs: CompactString,
    /// `src/main.rs` entry point invoking `cell_<N>` under `catch_unwind` isolation.
    pub main_rs: CompactString,
}

impl RenderedCell {
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.cargo_toml.free();
        self.defs_rs.free();
        self.state_rt_rs.free();
        self.cell_rs.free();
        self.main_rs.free();
    }
}

impl<'a> DropWith<Alloc<'a>> for RenderedCell {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx {
            self.free();
        }
    }
}

impl fmt::Debug for RenderedCell {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RenderedCell")
            .field("turn", &self.turn)
            .field("cargo_toml_len", &self.cargo_toml.len())
            .field("defs_rs_len", &self.defs_rs.len())
            .field("cell_rs_len", &self.cell_rs.len())
            .finish()
    }
}

/// Pending variable binding staged for commit (zero stored allocator).
#[blaze::linear]
pub struct StagedBinding {
    pub name: CompactString,
    pub ty_text: CompactString,
    pub layout_hash: [u8; 32],
    pub mutable: bool,
}

impl StagedBinding {
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.name.free();
        self.ty_text.free();
    }
}

impl<'a> DropWith<Alloc<'a>> for StagedBinding {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx {
            self.free();
        }
    }
}

/// Staged transaction produced by [`ReplSession::stage`] without mutating the committed session.
///
/// Pass to [`ReplSession::commit`] / [`ReplSession::commit_with_slot`] on success, or pass to
/// [`ReplSession::rollback`] on compile error / runtime panic.
#[blaze::linear]
pub struct StagedCell {
    pub next_turn: u64,
    pub snippet: Snippet,
    /// Persistent variables imported by this cell and their inferred access modes.
    pub var_uses: CompactVec<CellVarUse>,
    /// Names of live variables whose `layout_hash` became stale because this turn redefined a type.
    pub stale_var_names: CompactVec<CompactString>,
    /// New or rebound persistent variable produced by this cell (if `Snippet::Binding`).
    pub new_binding: Option<StagedBinding>,
    /// Rendered incremental cell crate sources (`None` for `Empty` and `Meta` snippets).
    pub rendered: Option<RenderedCell>,
}

impl StagedCell {
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.snippet.free();
        self.var_uses.drop_with_alloc_elems(alloc);
        self.stale_var_names.drop_with_alloc_elems(alloc);
        self.new_binding.drop_with(alloc);
        self.rendered.drop_with(alloc);
    }
}

impl<'a> DropWith<Alloc<'a>> for StagedCell {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx {
            self.free();
        }
    }
}

impl fmt::Debug for StagedCell {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        struct Names<'a>(&'a [CompactString]);

        impl fmt::Debug for Names<'_> {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.debug_list().entries(self.0.iter().map(|name| name.as_str())).finish()
            }
        }

        f.debug_struct("StagedCell")
            .field("next_turn", &self.next_turn)
            .field("snippet", &self.snippet)
            .field("var_uses", &self.var_uses.as_slice())
            .field("stale_var_names", &Names(self.stale_var_names.as_slice()))
            .field("has_new_binding", &self.new_binding.is_some())
            .field("has_rendered", &self.rendered.is_some())
            .finish()
    }
}

/// Summary returned by [`ReplSession::commit`] (zero stored allocator).
#[blaze::linear]
pub struct CommitOutcome {
    pub turn: u64,
    /// Slots evicted during this commit (moved, rebound, stale-type, or reset) to drop in runtime.
    pub evicted_slots: CompactVec<EvictedSlot>,
    /// Name of variable newly bound or rebound on this turn, if any.
    pub bound_var: Option<CompactString>,
    /// Names of variables moved out of persistent state during this turn.
    pub moved_vars: CompactVec<CompactString>,
}

impl CommitOutcome {
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.evicted_slots.drop_with_alloc_elems(alloc);
        self.bound_var.drop_with(alloc);
        self.moved_vars.drop_with_alloc_elems(alloc);
    }
}

impl<'a> DropWith<Alloc<'a>> for CommitOutcome {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx {
            self.free();
        }
    }
}

/// Persistent sans-IO REPL session state (zero stored allocator; `64 B` header on 64-bit targets).
#[blaze::linear]
pub struct ReplSession {
    edition: ReplEdition,
    items: CompactVec<ItemEntry>,
    vars: CompactVec<VarBinding>,
    state_table: ReplStateTable,
    turn: u64,
}

impl Default for ReplSession {
    fn default() -> Self {
        Self::new(ReplEdition::default())
    }
}

impl ReplSession {
    /// Start a new empty REPL session with zero allocations.
    pub const fn new(edition: ReplEdition) -> Self {
        Self {
            edition,
            items: CompactVec::new(),
            vars: CompactVec::new(),
            state_table: ReplStateTable::new(),
            turn: 0,
        }
    }

    /// Current Rust/Blaze edition.
    pub const fn edition(&self) -> ReplEdition {
        self.edition
    }

    /// Set the session's edition (takes effect on the next staged cell).
    pub fn set_edition(&mut self, edition: ReplEdition) {
        self.edition = edition;
    }

    /// Current committed turn counter (starts at `0`).
    pub const fn turn(&self) -> u64 {
        self.turn
    }

    /// Committed persistent top-level items (`defs.rs`).
    pub fn items(&self) -> &[ItemEntry] {
        self.items.as_slice()
    }

    /// Committed persistent variable bindings.
    pub fn vars(&self) -> &[VarBinding] {
        self.vars.as_slice()
    }

    /// Live type-erased slot protocol table.
    pub fn state_table(&self) -> &ReplStateTable {
        &self.state_table
    }

    /// Look up a committed variable binding by name.
    pub fn var(&self, name: &str) -> Option<&VarBinding> {
        self.vars.iter().find(|v| v.name.as_str() == name)
    }

    /// Compute the deterministic transitive BLAKE3 `layout_hash` for `ty_text` against the
    /// session's committed item definitions.
    pub fn compute_layout_hash(
        &self,
        ty_text: &str,
    ) -> [u8; 32] using alloc: Alloc<'_> {
        compute_type_layout_hash(ty_text, self.items.as_slice())
    }

    /// Stage a snippet transactionally **without mutating** committed state.
    /// Limit source before tokenization and bound replay history between resets.
    /// After turn 4096 only read-only expressions and meta-commands remain available.
    pub fn stage(
        &self,
        raw_snippet: &str,
        opts: RenderOpts<'_>,
    ) -> Result<StagedCell, ReplError> using alloc: Alloc<'_> {
        const MAX_SNIPPET_BYTES: usize = 64 * 1024;
        const MAX_TURNS: u64 = 4096;
        if raw_snippet.len() > MAX_SNIPPET_BYTES {
            return Err(ReplError::SessionLimit);
        }
        if needs_continuation(raw_snippet) {
            return Err(ReplError::Incomplete);
        }
        let snippet = classify_snippet(raw_snippet);
        let limited = match &snippet {
            Snippet::Empty | Snippet::Meta(_) => false,
            Snippet::Expr { .. } => self.turn == u64::MAX,
            Snippet::Stmts { .. } => self.turn >= MAX_TURNS,
            Snippet::Item { .. } | Snippet::Binding { .. } => {
                // Canonical use/impl keys can grow when tokens are separated.
                // Count the actual key, and omit the definition being replaced.
                let mut bytes = if let Snippet::Item { key, src } = &snippet {
                    src.len().saturating_add(key.name.len())
                } else {
                    // The binding name and explicit type are slices of the source.
                    // A synthesized type hint may instead be a short fixed string.
                    raw_snippet.len().strict_add(16)
                };
                for item in self.items.iter() {
                    if !matches!(&snippet, Snippet::Item { key, .. } if key == &item.key) {
                        bytes = bytes.saturating_add(item.src.len()).saturating_add(item.key.name.len());
                    }
                }
                for var in self.vars.iter() {
                    if !matches!(&snippet, Snippet::Binding { name, .. } if name == &var.name) {
                        bytes = bytes.saturating_add(var.name.len()).saturating_add(var.ty_text.len());
                    }
                }
                self.turn >= MAX_TURNS || bytes > 8 * 1024 * 1024
            }
        };
        if limited {
            snippet.free();
            return Err(ReplError::SessionLimit);
        }
        let next_turn = self.turn.saturating_add(1);

        match snippet {
            empty @ Snippet::Empty => Ok(StagedCell {
                next_turn: self.turn,
                snippet: empty,
                var_uses: CompactVec::new(),
                stale_var_names: CompactVec::new(),
                new_binding: None,
                rendered: None,
            }),
            Snippet::Meta(MetaCommand::Unknown(raw)) => Err(ReplError::UnknownMetaCommand(raw)),
            Snippet::Meta(cmd) => Ok(StagedCell {
                next_turn: self.turn,
                snippet: Snippet::Meta(cmd),
                var_uses: CompactVec::new(),
                stale_var_names: CompactVec::new(),
                new_binding: None,
                rendered: None,
            }),
            Snippet::Item { key, src } => {
                let mut cand_items = CompactVec::with_capacity(
                    self.items.len().saturating_add(1).min(crate::MAX_PREALLOC),
                );
                let mut replaced = false;
                let mut affects_layout = defines_type(key.kind, src.as_str());
                let new_hash = hash_item_tokens(src.as_str());
                for item in self.items.iter() {
                    if item.key.kind == key.kind && item.key.name.as_str() == key.name.as_str() {
                        affects_layout |= defines_type(item.key.kind, item.src.as_str());
                        cand_items.push(
                            ItemEntry {
                                key: key.clone_in(),
                                src: CompactString::from_str(src.as_str()),
                                self_hash: new_hash,
                                defined_turn: next_turn,
                            },
                        );
                        replaced = true;
                    } else {
                        cand_items.push(item.clone_in());
                    }
                }
                if !replaced {
                    cand_items.push(
                        ItemEntry {
                            key: key.clone_in(),
                            src: CompactString::from_str(src.as_str()),
                            self_hash: new_hash,
                            defined_turn: next_turn,
                        },
                    );
                }

                let mut stale_var_names = CompactVec::new();
                if affects_layout {
                    let definitions = type_definitions(cand_items.as_slice());
                    for var in self.vars.iter() {
                        let expected = indexed_layout_hash(var.ty_text.as_str(), &definitions);
                        if var.layout_hash != expected {
                            stale_var_names.push(CompactString::from_str(var.name.as_str()));
                        }
                    }
                    definitions.free();
                }

                let snippet = Snippet::Item { key, src };
                let var_uses = CompactVec::new();
                let rendered = render_cell(
                    next_turn,
                    self.edition,
                    cand_items.as_slice(),
                    &snippet,
                    var_uses.as_slice(),
                    None,
                    opts,
                );
                cand_items.drop_with_alloc_elems(alloc);

                Ok(StagedCell {
                    next_turn,
                    snippet,
                    var_uses,
                    stale_var_names,
                    new_binding: None,
                    rendered: Some(rendered),
                })
            }
            Snippet::Binding { name, mutable, ty_text, rhs, src } => {
                let var_uses = self.cell_var_uses(rhs.as_str());

                let resolved_ty = match &ty_text {
                    Some(explicit) => CompactString::from_str(explicit.as_str()),
                    None => {
                        let mut known = CompactVec::new();
                        for item in self.items.iter() {
                            if item.key.kind.affects_type_layout() {
                                known.push(item.key.name.as_str());
                            }
                        }
                        let hint = infer_rhs_type_hint(rhs.as_str(), known.as_slice());
                        known.free();
                        hint
                    }
                };
                let layout_hash =
                    compute_type_layout_hash(resolved_ty.as_str(), self.items.as_slice());
                let binding = StagedBinding {
                    name: CompactString::from_str(name.as_str()),
                    ty_text: resolved_ty,
                    layout_hash,
                    mutable,
                };

                let snippet = Snippet::Binding { name, mutable, ty_text, rhs, src };
                let rendered = render_cell(
                    next_turn,
                    self.edition,
                    self.items.as_slice(),
                    &snippet,
                    var_uses.as_slice(),
                    Some(&binding),
                    opts,
                );
                Ok(StagedCell {
                    next_turn,
                    snippet,
                    var_uses,
                    stale_var_names: CompactVec::new(),
                    new_binding: Some(binding),
                    rendered: Some(rendered),
                })
            }
            Snippet::Expr { src } => {
                let (var_uses, rendered) =
                    self.stage_eval_body(next_turn, src.as_str(), true, opts);
                if self.turn >= MAX_TURNS && var_uses.iter().any(|u| u.access != VarAccess::Borrow) {
                    src.free();
                    var_uses.drop_with_alloc_elems(alloc);
                    rendered.free();
                    return Err(ReplError::SessionLimit);
                }
                Ok(StagedCell {
                    next_turn,
                    snippet: Snippet::Expr { src },
                    var_uses,
                    stale_var_names: CompactVec::new(),
                    new_binding: None,
                    rendered: Some(rendered),
                })
            }
            Snippet::Stmts { src } => {
                let (var_uses, rendered) =
                    self.stage_eval_body(next_turn, src.as_str(), false, opts);
                Ok(StagedCell {
                    next_turn,
                    snippet: Snippet::Stmts { src },
                    var_uses,
                    stale_var_names: CompactVec::new(),
                    new_binding: None,
                    rendered: Some(rendered),
                })
            }
        }
    }

    fn cell_var_uses(&self, src: &str) -> CompactVec<CellVarUse> using alloc: Alloc<'_> {
        let uses_idx = infer_var_accesses(src, self.vars.as_slice());
        let mut var_uses = CompactVec::with_capacity(uses_idx.len().min(crate::MAX_PREALLOC));
        // Inference enumerates this same immutable slice.
        for (u, v) in uses_idx.iter().filter_map(|u| self.vars.get(u.var_index).map(|v| (u, v))) {
            var_uses.push(
                CellVarUse {
                    name: CompactString::from_str(v.name.as_str()),
                    ty_text: CompactString::from_str(v.ty_text.as_str()),
                    layout_hash: v.layout_hash,
                    access: u.access,
                },
            );
        }
        uses_idx.free();
        var_uses
    }

    fn stage_eval_body(
        &self,
        next_turn: u64,
        src: &str,
        is_expr: bool,
        opts: RenderOpts<'_>,
    ) -> (CompactVec<CellVarUse>, RenderedCell) using alloc: Alloc<'_> {
        let var_uses = self.cell_var_uses(src);
        let dummy_src = CompactString::from_str(src);
        let temp_snippet = if is_expr {
            Snippet::Expr { src: dummy_src }
        } else {
            Snippet::Stmts { src: dummy_src }
        };
        let rendered = render_cell(
            next_turn,
            self.edition,
            self.items.as_slice(),
            &temp_snippet,
            var_uses.as_slice(),
            None,
            opts,
        );
        temp_snippet.free();
        (var_uses, rendered)
    }

    /// Commit a staged cell using symbolic slot addresses (`SlotAddr::NONE`, `DropFnAddr::NONE`).
    pub fn commit(
        &mut self,
        staged: StagedCell,
    ) -> CommitOutcome using alloc: Alloc<'_> {
        self.commit_with_slot(staged, SlotAddr::NONE, DropFnAddr::NONE, None)
    }

    /// Commit a staged cell after compile + JIT execution succeeded, attaching the live runtime
    /// `(ptr, drop_fn)` and optional compiler-resolved concrete type for any newly bound variable.
    pub fn commit_with_slot(
        &mut self,
        staged: StagedCell,
        ptr: SlotAddr,
        drop_fn: DropFnAddr,
        resolved_ty: Option<&str>,
    ) -> CommitOutcome using alloc: Alloc<'_> {
        let StagedCell { next_turn, snippet, var_uses, stale_var_names, new_binding, rendered } =
            staged;
        stale_var_names.drop_with_alloc_elems(alloc);
        rendered.drop_with(alloc);

        let mut evicted_slots = CompactVec::new();
        let mut moved_vars = CompactVec::new();
        let bound_var = match snippet {
            empty @ Snippet::Empty => {
                empty.free();
                var_uses.drop_with_alloc_elems(alloc);
                new_binding.drop_with(alloc);
                None
            }
            Snippet::Meta(cmd @ MetaCommand::Reset) => {
                cmd.free();
                var_uses.drop_with_alloc_elems(alloc);
                new_binding.drop_with(alloc);
                let cleared = self.reset();
                evicted_slots.drop_with_alloc_elems(alloc);
                return CommitOutcome {
                    turn: self.turn,
                    evicted_slots: cleared,
                    bound_var: None,
                    moved_vars,
                };
            }
            Snippet::Meta(cmd @ MetaCommand::Edition(ed)) => {
                cmd.free();
                var_uses.drop_with_alloc_elems(alloc);
                new_binding.drop_with(alloc);
                self.edition = ed;
                None
            }
            Snippet::Meta(other) => {
                other.free();
                var_uses.drop_with_alloc_elems(alloc);
                new_binding.drop_with(alloc);
                None
            }
            Snippet::Item { key, src } => {
                var_uses.drop_with_alloc_elems(alloc);
                new_binding.drop_with(alloc);
                let mut affects_layout = defines_type(key.kind, src.as_str());
                let self_hash = hash_item_tokens(src.as_str());
                let entry = ItemEntry { key, src, self_hash, defined_turn: next_turn };

                if let Some(item) = self.items.as_mut_slice().iter_mut().find(|it| it.key == entry.key) {
                    let old = replace_linear(item, entry);
                    affects_layout |= defines_type(old.key.kind, old.src.as_str());
                    old.free();
                } else {
                    self.items.push(entry);
                }
                self.turn = next_turn;

                if affects_layout {
                    let definitions = type_definitions(self.items.as_slice());
                    self.state_table.evict_matching(
                        EvictReason::StaleType,
                        &mut evicted_slots,
                        |slot| indexed_layout_hash(slot.ty_text.as_str(), &definitions) != slot.layout_hash,
                    );
                    definitions.free();
                    self.remove_evicted_vars(evicted_slots.as_slice());
                }
                None
            }
            Snippet::Binding { name, ty_text, rhs, src, .. } => {
                name.free();
                ty_text.drop_with(alloc);
                rhs.free();
                src.free();

                self.apply_moves(var_uses.as_slice(), &mut moved_vars, &mut evicted_slots);
                var_uses.drop_with_alloc_elems(alloc);

                let bound = if let Some(binding) = new_binding {
                    let StagedBinding { name, ty_text, mutable, layout_hash: _ } = binding;
                    let final_ty = match resolved_ty {
                        Some(ty) => {
                            ty_text.free();
                            CompactString::from_str(ty)
                        }
                        None => ty_text,
                    };
                    let final_hash = compute_type_layout_hash(
                        final_ty.as_str(),
                        self.items.as_slice(),
                    );
                    let binding = VarBinding::new(
                        CompactString::from_str(name.as_str()),
                        CompactString::from_str(final_ty.as_str()),
                        final_hash,
                        mutable,
                        next_turn,
                    );
                    if let Some(pos) =
                        self.vars.iter().position(|v| v.name.as_str() == binding.name.as_str())
                    {
                        self.vars.remove_shift(pos).free();
                    }
                    self.vars.push(binding);

                    let slot = StateSlot {
                        name: CompactString::from_str(name.as_str()),
                        ty_text: final_ty,
                        layout_hash: final_hash,
                        ptr,
                        drop_fn,
                        defined_turn: next_turn,
                    };
                    if let Some(rebound) = self.state_table.store(slot) {
                        evicted_slots.push(rebound);
                    }
                    Some(name)
                } else {
                    None
                };
                self.turn = next_turn;
                bound
            }
            Snippet::Expr { src } | Snippet::Stmts { src } => {
                src.free();
                new_binding.drop_with(alloc);
                self.apply_moves(var_uses.as_slice(), &mut moved_vars, &mut evicted_slots);
                var_uses.drop_with_alloc_elems(alloc);
                self.turn = next_turn;
                None
            }
        };

        CommitOutcome { turn: self.turn, evicted_slots, bound_var, moved_vars }
    }

    fn apply_moves(
        &mut self,
        var_uses: &[CellVarUse],
        moved_vars: &mut CompactVec<CompactString>,
        evicted_slots: &mut CompactVec<EvictedSlot>,
    ) using alloc: Alloc<'_> {
        if !var_uses.iter().any(|u| u.access == VarAccess::Move) {
            return;
        }
        let mut moves = BTreeMap::new();
        for u in var_uses {
            if u.access == VarAccess::Move {
                let _ = moves.insert(u.name.as_str(), u.layout_hash);
                moved_vars.push(CompactString::from_str(u.name.as_str()));
            }
        }
        self.state_table.evict_matching(EvictReason::Moved, evicted_slots, |slot| {
            moves.get(slot.name.as_str()) == Some(&slot.layout_hash)
        });
        moves.free();
        self.remove_evicted_vars(evicted_slots.as_slice());
    }

    /// Bindings and slots share definition order, including after rebinding. Match the
    /// ordered evictions in one pass, then free the removed bindings in the tail.
    fn remove_evicted_vars(&mut self, evicted: &[EvictedSlot]) using alloc: Alloc<'_> {
        if evicted.is_empty() {
            return;
        }
        let mut removed = 0usize;
        for i in 0..self.vars.len() {
            if evicted.get(removed).zip(self.vars.get(i)).is_some_and(|(slot, var)| {
                slot.name.as_str() == var.name.as_str()
            }) {
                removed = removed.strict_add(1);
            } else if removed != 0 {
                swap_survivor(self.vars.as_mut_slice(), i, i.strict_sub(removed));
            }
        }
        for _ in 0..removed {
            if let Some(var) = self.vars.pop() {
                var.free();
            }
        }
    }

    /// Explicitly roll back and free a staged cell (e.g., on compile error or `catch_unwind`
    /// panic), leaving `turn`, `items`, `vars`, and `state_table` 100% untouched.
    pub fn rollback(&self, staged: StagedCell) using alloc: Alloc<'_> {
        staged.free();
    }

    /// Reset the entire session, clearing items, variables, and turn count, and returning all
    /// previously live slots in LIFO drop order for cleanup by the host runtime.
    pub fn reset(&mut self) -> CompactVec<EvictedSlot> using alloc: Alloc<'_> {
        while let Some(it) = self.items.pop() {
            it.free();
        }
        while let Some(v) = self.vars.pop() {
            v.free();
        }
        self.turn = 0;
        self.state_table.clear()
    }

    /// Deep-clone this session (items, vars, state table, edition, turn) into `alloc` for
    /// transactional multi-unit staging and rollback.
    pub fn clone_in(&self) -> Self using alloc: Alloc<'_> {
        let mut items = CompactVec::with_capacity(self.items.len().min(crate::MAX_PREALLOC));
        for it in self.items.iter() {
            items.push(it.clone_in());
        }
        let mut vars = CompactVec::with_capacity(self.vars.len().min(crate::MAX_PREALLOC));
        for v in self.vars.iter() {
            vars.push(v.clone_in());
        }
        Self {
            edition: self.edition,
            items,
            vars,
            state_table: self.state_table.clone_in(),
            turn: self.turn,
        }
    }

    /// Consume and free all session items, variables, and state slots in `alloc`.
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.items.drop_with_alloc_elems(alloc);
        self.vars.drop_with_alloc_elems(alloc);
        self.state_table.free();
    }
}

impl<'a> DropWith<Alloc<'a>> for ReplSession {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx {
            self.free();
        }
    }
}

#[cfg(target_pointer_width = "64")]
const _: () = {
    // 3x 16-byte CompactVecs (48 B) + u64 turn (8 B) + 1-byte ReplEdition (+7 pad) = 64 B.
    assert!(mem::size_of::<ReplSession>() == 64);
};

// ---------------------------------------------------------------------------
// Deterministic transitive BLAKE3 layout hashing
// ---------------------------------------------------------------------------

fn hash_item_tokens(src: &str) -> [u8; 32] using alloc: Alloc<'_> {
    let canonical = canonical_token_text(src);
    let digest = blaze_blake3::hash(canonical.as_str().as_bytes());
    canonical.free();
    digest
}

/// Compute a deterministic 32-byte BLAKE3 layout hash for `ty_text`, transitively incorporating
/// the canonical token hashes of every session-defined type or type function referenced by
/// `ty_text` (and their referenced types, cycle-safe via a visited set).
pub fn compute_type_layout_hash(
    ty_text: &str,
    items: &[ItemEntry],
) -> [u8; 32] using alloc: Alloc<'_> {
    let definitions = type_definitions(items);
    let digest = indexed_layout_hash(ty_text, &definitions);
    definitions.free();
    digest
}

// Type functions share the function replacement key with ordinary functions.
// Ignore tokens inside attributes and restricted visibility before the declaration.
fn defines_type(kind: ItemKind, src: &str) -> bool {
    if kind != ItemKind::Fn {
        return kind.affects_type_layout();
    }
    let mut depth = 0usize;
    let mut previous = "";
    for token in TokenIter::new(src) {
        if depth == 0 && token.text == "fn" {
            return previous == "comptime";
        }
        match token.kind {
            TokKind::OpenDelim => depth = depth.strict_add(1),
            TokKind::CloseDelim => depth = depth.saturating_sub(1),
            TokKind::Ident | TokKind::Literal | TokKind::Punct => {}
        }
        previous = token.text;
    }
    false
}

// Share one name index across an entire stale-slot scan. Reverse insertion
// preserves the first definition when two kinds have the same name.
fn type_definitions<'a>(items: &'a [ItemEntry]) -> BTreeMap<&'a str, &'a ItemEntry> using alloc: Alloc<'_> {
    let mut definitions = BTreeMap::new();
    for item in items.iter().rev() {
        if defines_type(item.key.kind, item.src.as_str()) {
            let _ = definitions.insert(item.key.name.as_str(), item);
        }
    }
    definitions
}

fn indexed_layout_hash(
    ty_text: &str,
    definitions: &BTreeMap<&str, &ItemEntry>,
) -> [u8; 32] using alloc: Alloc<'_> {
    let mut material = CompactString::from_str("ty:");
    let canon_ty = canonical_token_text(ty_text);
    material.push_str(canon_ty.as_str());

    let mut visited = BTreeSet::new();
    let mut queue = CompactVec::new();
    let mut head = 0;
    let mut source = canon_ty.as_str();
    loop {
        for tok in TokenIter::new(source) {
            if tok.kind == TokKind::Ident {
                if let Some(&item) = definitions.get(tok.text) {
                    if visited.insert(item.key.name.as_str()) {
                        queue.push(item);
                    }
                }
            }
        }
        let Some(&item) = queue.get(head) else {
            break;
        };
        head = head.strict_add(1);
        material.push('\n');
        material.push_str(item.key.kind.as_str());
        material.push(':');
        material.push_str(item.key.name.as_str());
        material.push('=');
        let hex_arr = blaze_hex::encode_array::<32, 64>(&item.self_hash);
        if let Ok(hex_str) = core::str::from_utf8(&hex_arr) {
            material.push_str(hex_str);
        }
        source = item.src.as_str();
    }
    visited.free();
    queue.free();
    canon_ty.free();

    let digest = blaze_blake3::hash(material.as_str().as_bytes());
    material.free();
    digest
}

// ---------------------------------------------------------------------------
// Incremental cell crate rendering (`defs.rs` + `state_rt.rs` + `cell.rs` + `main.rs`)
// ---------------------------------------------------------------------------

/// Render the incremental REPL cell crate for a staged turn.
///
/// `defs.rs` stays byte-identical across non-item turns so Blaze's item-level cache hits every
/// unchanged `struct`/`enum`/`fn` while only `cell_<turn>` compiles (~ms warm).
pub fn render_cell(
    turn: u64,
    edition: ReplEdition,
    items: &[ItemEntry],
    snippet: &Snippet,
    var_uses: &[CellVarUse],
    new_binding: Option<&StagedBinding>,
    opts: RenderOpts<'_>,
) -> RenderedCell using alloc: Alloc<'_> {
    let cargo_toml = render_cargo_toml(edition, opts);
    let defs_rs = render_defs_rs(items);
    let state_rt_rs = render_state_rt_rs();
    let cell_rs = render_cell_rs(turn, snippet, var_uses, new_binding);
    let main_rs = render_main_rs(turn);

    RenderedCell { turn, cargo_toml, defs_rs, state_rt_rs, cell_rs, main_rs }
}

fn render_cargo_toml(
    edition: ReplEdition,
    opts: RenderOpts<'_>,
) -> CompactString using alloc: Alloc<'_> {
    let mut out = CompactString::new();
    out.push_str("[package]\n");
    out.push_str("name = \"blaze_repl_session\"\n");
    out.push_str("version = \"0.0.0\"\n");
    out.push_str("edition = \"");
    out.push_str(edition.as_str());
    out.push_str("\"\n");
    out.push_str("publish = false\n\n");
    // The session driver assembles main.rs independently of the staged cells.
    // Select its IO grants from the same edition that selects the cell prelude.
    out.push_str("[features]\nblaze_entry = []\n");
    if edition == ReplEdition::Blaze2026_11 {
        out.push_str("default = [\"blaze_entry\"]\n");
    }
    out.push_str("[dependencies]\n");
    if let Some(api_path) = opts.blaze_api_path {
        out.push_str("blaze-api = { path = \"");
        out.push_str(api_path);
        out.push_str("\" }\n");
    }
    out
}

fn render_defs_rs(items: &[ItemEntry]) -> CompactString using alloc: Alloc<'_> {
    let mut out = CompactString::new();
    out.push_str("// Generated by blaze-repl: persistent top-level definitions.\n");
    for item in items {
        out.push('\n');
        out.push_str(item.src.as_str());
        out.push('\n');
    }
    out
}

fn render_state_rt_rs() -> CompactString using alloc: Alloc<'_> {
    CompactString::from_str(
        "// Generated by blaze-repl: persistent cross-turn type-erased slot runtime ABI.\n\
         pub struct Slot {\n\
             pub layout_hash: [u8; 32],\n\
             pub ptr: *mut u8,\n\
             pub drop_fn: unsafe fn(*mut u8),\n\
         }\n\
         \n\
         pub struct ReplState {\n\
             host: crate::TurnHost,\n\
             slots: ::alloc::vec::Vec<(&'static str, Slot, ::core::any::TypeId)>,\n\
         }\n\
         pub struct SplitSlot<'a>(&'a mut (&'static str, Slot, ::core::any::TypeId), &'a crate::TurnHost);\n\
         // Slot access has no valid default. Fail the isolated turn before accessing erased storage.\n\
         fn check_slot<T: 'static>(host: &crate::TurnHost, slot: &Slot, ty: ::core::any::TypeId, layout_hash: [u8; 32]) {\n\
             if ty != ::core::any::TypeId::of::<T>() || slot.layout_hash != layout_hash {\n\
                 host.exit(101);\n\
             }\n\
         }\n\
         impl<'a> SplitSlot<'a> {\n\
             pub fn into_mut<T: 'static>(self, name: &str, layout_hash: [u8; 32]) -> &'a mut T {\n\
                 let (key, slot, ty) = self.0;\n\
                 if *key != name { self.1.exit(101); }\n\
                 check_slot::<T>(self.1, slot, *ty, layout_hash);\n\
                 // Each view consumes a unique slot with the checked boxed type.\n\
                 unsafe { &mut *slot.ptr.cast::<T>() }\n\
             }\n\
             pub fn into_ref<T: 'static>(self, name: &str, layout_hash: [u8; 32]) -> &'a T {\n\
                 self.into_mut::<T>(name, layout_hash)\n\
             }\n\
         }\n\
         \n\
         impl ReplState {\n\
             pub(crate) fn new(host: crate::TurnHost) -> Self { Self { host, slots: ::alloc::vec::Vec::new() } }\n\
             pub fn store<T: 'static>(&mut self, name: &'static str, value: T, layout_hash: [u8; 32]) {\n\
                 unsafe fn drop_erased<T>(p: *mut u8) { unsafe { ::core::mem::drop(::alloc::boxed::Box::from_raw(p.cast::<T>())); } }\n\
                 let ptr = ::alloc::boxed::Box::into_raw(::alloc::boxed::Box::new(value)).cast::<u8>();\n\
                 let slot = Slot { layout_hash, ptr, drop_fn: drop_erased::<T> };\n\
                 if let ::core::option::Option::Some(pos) = self.slots.iter().position(|(k, _, _)| *k == name) {\n\
                     let (_, prev, _) = self.slots.remove(pos);\n\
                     self.slots.push((name, slot, ::core::any::TypeId::of::<T>()));\n\
                     unsafe { (prev.drop_fn)(prev.ptr); }\n\
                 } else {\n\
                     self.slots.push((name, slot, ::core::any::TypeId::of::<T>()));\n\
                 }\n\
             }\n\
             pub fn borrow<T: 'static>(&self, name: &str, layout_hash: [u8; 32]) -> &T {\n\
                 let (_, slot, ty) = self.slots.iter().find(|(k, _, _)| *k == name)\n\
                     .unwrap_or_else(|| self.host.exit(101));\n\
                 check_slot::<T>(&self.host, slot, *ty, layout_hash);\n\
                 unsafe { &*slot.ptr.cast::<T>() }\n\
             }\n\
             pub fn borrow_mut<T: 'static>(&mut self, name: &str, layout_hash: [u8; 32]) -> &mut T {\n\
                 let entry = self.slots.iter_mut().find(|(k, _, _)| *k == name)\n\
                     .unwrap_or_else(|| self.host.exit(101));\n\
                 SplitSlot(entry, &self.host).into_mut::<T>(name, layout_hash)\n\
             }\n\
             pub fn split_mut<const N: usize>(&mut self, names: [&str; N]) -> [SplitSlot<'_>; N] {\n\
                 let mut order: [usize; N] = ::core::array::from_fn(|i| i);\n\
                 let name_at = |&i: &usize| names.get(i).copied().unwrap_or_else(|| self.host.exit(101));\n\
                 order.sort_unstable_by_key(name_at);\n\
                 let mut views: [::core::option::Option<SplitSlot<'_>>; N] = ::core::array::from_fn(|_| ::core::option::Option::None);\n\
                 for entry in self.slots.iter_mut() {\n\
                     if let ::core::result::Result::Ok(i) = order.binary_search_by_key(&entry.0, name_at) {\n\
                         let view = order.get(i).and_then(|&j| views.get_mut(j)).unwrap_or_else(|| self.host.exit(101));\n\
                         *view = ::core::option::Option::Some(SplitSlot(entry, &self.host));\n\
                     }\n\
                 }\n\
                 views.map(|view| view.unwrap_or_else(|| self.host.exit(101)))\n\
             }\n\
             pub fn take<T: 'static>(&mut self, name: &str, layout_hash: [u8; 32]) -> T {\n\
                 let (pos, (_, slot, ty)) = self.slots.iter().enumerate().find(|(_, entry)| entry.0 == name)\n\
                     .unwrap_or_else(|| self.host.exit(101));\n\
                 check_slot::<T>(&self.host, slot, *ty, layout_hash);\n\
                 let (_, slot, _) = self.slots.remove(pos);\n\
                 unsafe { *::alloc::boxed::Box::from_raw(slot.ptr.cast::<T>()) }\n\
             }\n\
         }\n\
         impl ::core::ops::Drop for ReplState {\n\
             fn drop(&mut self) {\n\
                 while let ::core::option::Option::Some((_, slot, _)) = self.slots.pop() {\n\
                     unsafe { (slot.drop_fn)(slot.ptr); }\n\
                 }\n\
             }\n\
         }\n",
    )
}

fn format_hash_literal(
    out: &mut CompactString,
    hash: &[u8; 32],
) using alloc: Alloc<'_> {
    out.push_str("[");
    for (i, byte) in hash.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        push_hex_byte(out, *byte);
    }
    out.push_str("]");
}

fn render_cell_rs(
    turn: u64,
    snippet: &Snippet,
    var_uses: &[CellVarUse],
    new_binding: Option<&StagedBinding>,
) -> CompactString using alloc: Alloc<'_> {
    let mut out = CompactString::new();
    out.push_str("// Generated by blaze-repl: turn ");
    push_u64(&mut out, turn);
    out.push_str(" incremental cell.\n");
    out.push_str("use crate::defs::*;\n");
    out.push_str("use crate::state_rt::ReplState;\n\n");
    out.push_str("pub fn cell_");
    push_u64(&mut out, turn);
    // A user binding named state must not shadow the receiver of later calls.
    let mut receiver = CompactString::from_str("state");
    while var_uses.iter().any(|u| {
        let name = u.name.as_str();
        name.strip_prefix("r#").unwrap_or(name) == receiver.as_str()
    }) {
        receiver.push('_');
    }
    out.push('(');
    out.push_str(receiver.as_str());
    out.push_str(": &mut ReplState) -> ::core::option::Option<::alloc::string::String> {\n");

    // Taking a value removes a slot, so finish all moves before borrowing.
    for u in var_uses.iter().filter(|u| u.access == VarAccess::Move) {
        out.push_str("    let ");
        out.push_str(u.name.as_str());
        out.push_str(": ");
        out.push_str(u.ty_text.as_str());
        out.push_str(" = ");
        out.push_str(receiver.as_str());
        out.push_str(".take::<");
        out.push_str(u.ty_text.as_str());
        out.push_str(">(\"");
        out.push_str(u.name.as_str());
        out.push_str("\", ");
        format_hash_literal(&mut out, &u.layout_hash);
        out.push_str(");\n");
    }
    let borrows = var_uses.iter().filter(|u| u.access != VarAccess::Move);
    let split = borrows.clone().any(|u| u.access == VarAccess::BorrowMut)
        && borrows.clone().count() > 1;
    if split {
        out.push_str("    let [");
        for u in borrows.clone() {
            out.push_str(u.name.as_str());
            out.push_str(", ");
        }
        out.push_str("] = ");
        out.push_str(receiver.as_str());
        out.push_str(".split_mut([");
        for u in borrows.clone() {
            out.push_str("\"");
            out.push_str(u.name.as_str());
            out.push_str("\", ");
        }
        out.push_str("]);\n");
    }
    for u in borrows {
        let name = u.name.as_str();
        let ty = u.ty_text.as_str();
        let mutable = u.access == VarAccess::BorrowMut;
        out.push_str("    let ");
        out.push_str(name);
        out.push_str(if mutable { ": &mut " } else { ": &" });
        out.push_str(ty);
        if split {
            out.push_str(" = ");
            out.push_str(name);
            out.push_str(if mutable { ".into_mut::<" } else { ".into_ref::<" });
        } else {
            out.push_str(" = ");
            out.push_str(receiver.as_str());
            out.push_str(if mutable { ".borrow_mut::<" } else { ".borrow::<" });
        }
        out.push_str(ty);
        out.push_str(">(\"");
        out.push_str(name);
        out.push_str("\", ");
        format_hash_literal(&mut out, &u.layout_hash);
        out.push_str(");\n");
    }

    match snippet {
        Snippet::Item { .. } | Snippet::Empty | Snippet::Meta(_) => {
            out.push_str("    let _ = ");
            out.push_str(receiver.as_str());
            out.push_str(";\n");
            out.push_str("    ::core::option::Option::None\n");
        }
        Snippet::Binding { name, ty_text, rhs, .. } => {
            let inferred_ty = new_binding
                .map(|b| b.ty_text.as_str())
                .filter(|t| *t != "_" && !t.is_empty());
            let ann = ty_text.as_ref().map(|t| t.as_str()).or(inferred_ty);
            out.push_str("    let __bound_val");
            if let Some(ty) = ann {
                out.push_str(": ");
                out.push_str(ty);
            }
            out.push_str(" = { ");
            out.push_str(rhs.as_str());
            out.push_str("\n    };\n");
            let hash = new_binding.map_or([0u8; 32], |b| b.layout_hash);
            out.push_str("    ");
            out.push_str(receiver.as_str());
            out.push_str(".store(\"");
            out.push_str(name.as_str());
            out.push_str("\", __bound_val, ");
            format_hash_literal(&mut out, &hash);
            out.push_str(");\n");
            out.push_str("    ::core::option::Option::None\n");
        }
        Snippet::Expr { src } => {
            out.push_str("    let __val = { ");
            out.push_str(src.as_str());
            out.push_str("\n    };\n");
            out.push_str("    ::core::option::Option::Some(::alloc::fmt::format(::core::format_args!(\"{:?}\", &__val)))\n");
        }
        Snippet::Stmts { src } => {
            out.push_str("    {\n        ");
            out.push_str(src.as_str());
            out.push_str("\n    }\n");
            out.push_str("    ::core::option::Option::None\n");
        }
    }

    receiver.free();
    out.push_str("}\n");
    out
}

// Descendants of defs see private items. The anonymous const isolates generated
// module names even if a user defines a type named cell_1.
const CELL_MODULES_START: &str = r#"extern crate alloc;
mod state_rt;
struct Runner;

#[cfg(feature = "blaze_entry")]
type TurnHost = ::std::host::Host;
#[cfg(feature = "blaze_entry")]
fn main(cx: &Cx, out: Out, host: Host) -> Result<(), ::std::out::OutError> {
    Runner::run(state_rt::ReplState::new(host), |text| {
        out.write(cx, text)?;
        out.flush(cx)
    })
}

#[cfg(not(feature = "blaze_entry"))]
struct TurnHost;
#[cfg(not(feature = "blaze_entry"))]
impl TurnHost {
    fn exit(&self, status: i32) -> ! { ::std::process::exit(status) }
}
#[cfg(not(feature = "blaze_entry"))]
fn main() -> ::std::io::Result<()> {
    ::std::panic::catch_unwind(|| {
        use ::std::io::Write;
        Runner::run(state_rt::ReplState::new(TurnHost), |text| {
            let mut out = ::std::io::stdout().lock();
            out.write_all(text.as_bytes())?;
            out.flush()
        })
    }).unwrap_or_else(|_| ::std::process::exit(101))
}

#[path = ""]
mod defs {
    ::core::include!("defs.rs");
    const _: () = {
"#;
const CELL_MODULES_END: &str = r#"        impl crate::Runner {
            pub(crate) fn run<E>(
                mut state: crate::state_rt::ReplState,
                mut emit: impl ::core::ops::FnMut(&str) -> ::core::result::Result<(), E>,
            ) -> ::core::result::Result<(), E> {
"#;
const RUN_END: &str = "    ::core::result::Result::Ok(())\n            }\n        }\n    };\n}\n";

fn render_main_rs(turn: u64) -> CompactString using alloc: Alloc<'_> {
    let mut out = CompactString::new();
    out.push_str("// Generated by blaze-repl: turn ");
    push_u64(&mut out, turn);
    out.push_str(" isolated entry harness.\n");
    out.push_str(CELL_MODULES_START);
    out.push_str("        #[path = \"cell.rs\"] mod cell;\n");
    out.push_str(CELL_MODULES_END);
    out.push_str("    if let ::core::option::Option::Some(val) = cell::cell_");
    push_u64(&mut out, turn);
    out.push_str("(&mut state) {\n");
    out.push_str("        emit(&val)?;\n        emit(\"\\n\")?;\n");
    out.push_str("    }\n");
    out.push_str(RUN_END);
    out
}

/// Render `src/main.rs` for a multi-turn incremental REPL session crate where each committed
/// state-modifying turn lives in its own immutable `src/cell_<turn>.rs` module (hitting Blaze's
/// item-level cache across turns), followed by `turn_marker`, followed by `active_turns`
/// emitting `value_marker` before the final evaluated value in the isolated process.
pub fn render_session_main_rs(
    replay_turns: &[u64],
    active_turns: &[u64],
    turn_marker: &str,
    value_marker: &str,
) -> CompactString using alloc: Alloc<'_> {
    let mut out = CompactString::new();
    out.push_str("// Generated by blaze-repl: incremental multi-turn session entry.\n");
    out.push_str(CELL_MODULES_START);
    let mut declared = BTreeSet::new();
    for &t in replay_turns.iter().chain(active_turns.iter()) {
        if declared.insert(t) {
            out.push_str("        #[path = \"cell_");
            push_u64(&mut out, t);
            out.push_str(".rs\"] mod cell_");
            push_u64(&mut out, t);
            out.push_str(";\n");
        }
    }
    declared.free();
    out.push_str(CELL_MODULES_END);
    for &t in replay_turns {
        out.push_str("    let _ = cell_");
        push_u64(&mut out, t);
        out.push_str("::cell_");
        push_u64(&mut out, t);
        out.push_str("(&mut state);\n");
    }
    out.push_str("    emit(\"\")?;\n    emit(\"");
    for c in turn_marker.escape_debug() {
        out.push(c);
    }
    out.push_str("\")?;\n");
    out.push_str("    use ::core;\n    let res = {\n");
    out.push_str("        let mut last: core::option::Option<::alloc::string::String> = ::core::option::Option::None;\n");
    for &t in active_turns {
        out.push_str("        if let ::core::option::Option::Some(v) = cell_");
        push_u64(&mut out, t);
        out.push_str("::cell_");
        push_u64(&mut out, t);
        out.push_str("(&mut state) { last = ::core::option::Option::Some(v); }\n");
    }
    out.push_str("        last\n");
    out.push_str("    };\n");
    out.push_str("    match res {\n");
    out.push_str("        ::core::option::Option::Some(val) => {\n");
    out.push_str("            emit(\"");
    for c in value_marker.escape_debug() {
        out.push(c);
    }
    out.push_str("\")?;\n            emit(&val)?;\n");
    out.push_str("        }\n");
    out.push_str("        ::core::option::Option::None => emit(\"\")?,\n");
    out.push_str("    }\n");
    out.push_str(r#"    use ::core::ops::{Bound, RangeBounds};
    match crate::completion().end_bound() {
        Bound::Included(text) | Bound::Excluded(text) => emit(text)?,
        Bound::Unbounded => {}
    }
"#);
    out.push_str(RUN_END);
    // blaze-tool-repl appends print!("..."); before the last brace. Capture
    // its literal with a builtin so both editions use the same checked writer.
    // Without a driver the open range has no completion marker.
    out.push_str(r#"fn completion() -> impl ::core::ops::RangeBounds<&'static str> {
    use ::core::concat as print;
    return ..
}
"#);
    out
}

/// Separate the active turn's stdout and optional final evaluated value from the raw stdout
/// captured from [`render_session_main_rs`].
pub fn split_repl_output<'a>(
    raw_stdout: &'a str,
    turn_marker: &str,
    value_marker: &str,
) -> (&'a str, Option<&'a str>) {
    let active = raw_stdout.rsplit_once(turn_marker).map_or(raw_stdout, |(_, tail)| tail);
    match active.rsplit_once(value_marker) {
        Some((output, value)) => (output, Some(value)),
        None => (active, None),
    }
}
