//! Transactional persistent REPL session (`ReplSession`) and incremental cell renderer (`render_cell`).
//!
//! Stores **zero allocators**: every collection field is a branded `UnmanagedVec<'id, _>` or
//! `UnmanagedString<'id>` accepting `&BrandedAlloc<'id, A>` on allocating/teardown methods and
//! implementing [`DropWith`].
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

use core::alloc::Allocator;
use core::fmt;
use core::mem;

use blaze_own::{BrandedAlloc, DropWith, UnmanagedString, UnmanagedVec, replace_linear};

use crate::state::{
    DropFnAddr, EvictedSlot, ReplStateTable, SlotAddr, StateSlot, VarAccess, VarBinding,
};
use crate::syntax::{
    MetaCommand, ReplDefKey, Snippet, canonical_token_text, classify_snippet, collect_idents,
    infer_rhs_type_hint, infer_var_accesses,
};
use crate::{ReplEdition, ReplError};

fn push_u64<'id, A: Allocator>(out: &mut UnmanagedString<'id>, alloc: &BrandedAlloc<'id, A>, mut n: u64) {
    let mut buf = [0u8; 20];
    let mut i = buf.len();
    loop {
        i -= 1;
        buf[i] = b'0' + (n % 10).to_le_bytes()[0];
        n /= 10;
        if n == 0 {
            break;
        }
    }
    if let Ok(s) = core::str::from_utf8(&buf[i..]) {
        out.push_str(alloc, s);
    }
}

fn push_hex_byte<'id, A: Allocator>(out: &mut UnmanagedString<'id>, alloc: &BrandedAlloc<'id, A>, byte: u8) {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let buf = [b'0', b'x', HEX[usize::from(byte >> 4)], HEX[usize::from(byte & 0x0f)]];
    if let Ok(s) = core::str::from_utf8(&buf) {
        out.push_str(alloc, s);
    }
}

/// One accumulated top-level item stored in `defs.rs` (zero stored allocator).
#[blaze::linear]
pub struct ItemEntry<'id> {
    pub key: ReplDefKey<'id>,
    pub src: UnmanagedString<'id>,
    /// BLAKE3 digest of canonicalized tokens for this item alone.
    pub self_hash: [u8; 32],
    pub defined_turn: u64,
}

impl<'id> ItemEntry<'id> {
    pub fn clone_in<A: Allocator>(&self, alloc: &BrandedAlloc<'id, A>) -> Self {
        Self {
            key: self.key.clone_in(alloc),
            src: self.src.clone_in(alloc),
            self_hash: self.self_hash,
            defined_turn: self.defined_turn,
        }
    }

    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.key.free(alloc);
        self.src.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for ItemEntry<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

impl PartialEq<ItemEntry<'_>> for ItemEntry<'_> {
    fn eq(&self, other: &ItemEntry<'_>) -> bool {
        self.key == other.key
            && self.src.as_str() == other.src.as_str()
            && self.self_hash == other.self_hash
            && self.defined_turn == other.defined_turn
    }
}

impl Eq for ItemEntry<'_> {}

impl fmt::Debug for ItemEntry<'_> {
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
pub struct CellVarUse<'id> {
    pub name: UnmanagedString<'id>,
    pub ty_text: UnmanagedString<'id>,
    pub layout_hash: [u8; 32],
    pub access: VarAccess,
}

impl<'id> CellVarUse<'id> {
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.name.free(alloc);
        self.ty_text.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for CellVarUse<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

impl fmt::Debug for CellVarUse<'_> {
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
pub struct RenderedCell<'id> {
    /// Cell turn number (`session.turn + 1`).
    pub turn: u64,
    /// `Cargo.toml` for the REPL session crate.
    pub cargo_toml: UnmanagedString<'id>,
    /// `src/defs.rs` holding all persistent items (unchanged across non-item turns → cache hit!).
    pub defs_rs: UnmanagedString<'id>,
    /// `src/state_rt.rs` holding the typed `ReplState` slot ABI (`layout_hash`, `ptr`, `drop_fn`).
    pub state_rt_rs: UnmanagedString<'id>,
    /// `src/cell.rs` holding `pub fn cell_<N>(state: &mut ReplState)` with auto-prelude borrows.
    pub cell_rs: UnmanagedString<'id>,
    /// `src/main.rs` entry point invoking `cell_<N>` under `catch_unwind` isolation.
    pub main_rs: UnmanagedString<'id>,
}

impl<'id> RenderedCell<'id> {
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.cargo_toml.free(alloc);
        self.defs_rs.free(alloc);
        self.state_rt_rs.free(alloc);
        self.cell_rs.free(alloc);
        self.main_rs.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for RenderedCell<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

impl fmt::Debug for RenderedCell<'_> {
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
pub struct StagedBinding<'id> {
    pub name: UnmanagedString<'id>,
    pub ty_text: UnmanagedString<'id>,
    pub layout_hash: [u8; 32],
    pub mutable: bool,
}

impl<'id> StagedBinding<'id> {
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.name.free(alloc);
        self.ty_text.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for StagedBinding<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Staged transaction produced by [`ReplSession::stage`] without mutating the committed session.
///
/// Pass to [`ReplSession::commit`] / [`ReplSession::commit_with_slot`] on success, or pass to
/// [`ReplSession::rollback`] on compile error / runtime panic.
#[blaze::linear]
pub struct StagedCell<'id> {
    pub next_turn: u64,
    pub snippet: Snippet<'id>,
    /// Persistent variables imported by this cell and their inferred access modes.
    pub var_uses: UnmanagedVec<'id, CellVarUse<'id>>,
    /// Names of live variables whose `layout_hash` became stale because this turn redefined a type.
    pub stale_var_names: UnmanagedVec<'id, UnmanagedString<'id>>,
    /// New or rebound persistent variable produced by this cell (if `Snippet::Binding`).
    pub new_binding: Option<StagedBinding<'id>>,
    /// Rendered incremental cell crate sources (`None` for `Empty` and `Meta` snippets).
    pub rendered: Option<RenderedCell<'id>>,
}

impl<'id> StagedCell<'id> {
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.snippet.free(alloc);
        self.var_uses.free_elements_with(alloc);
        self.stale_var_names.free_elements_with(alloc);
        self.new_binding.drop_with(alloc);
        self.rendered.drop_with(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for StagedCell<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

impl fmt::Debug for StagedCell<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("StagedCell")
            .field("next_turn", &self.next_turn)
            .field("snippet", &self.snippet)
            .field("var_uses", &self.var_uses.as_slice())
            .field("stale_var_names", &self.stale_var_names.as_slice())
            .field("has_new_binding", &self.new_binding.is_some())
            .field("has_rendered", &self.rendered.is_some())
            .finish()
    }
}

/// Summary returned by [`ReplSession::commit`] (zero stored allocator).
#[blaze::linear]
pub struct CommitOutcome<'id> {
    pub turn: u64,
    /// Slots evicted during this commit (moved, rebound, stale-type, or reset) to drop in runtime.
    pub evicted_slots: UnmanagedVec<'id, EvictedSlot<'id>>,
    /// Name of variable newly bound or rebound on this turn, if any.
    pub bound_var: Option<UnmanagedString<'id>>,
    /// Names of variables moved out of persistent state during this turn.
    pub moved_vars: UnmanagedVec<'id, UnmanagedString<'id>>,
}

impl<'id> CommitOutcome<'id> {
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.evicted_slots.free_elements_with(alloc);
        self.bound_var.drop_with(alloc);
        self.moved_vars.free_elements_with(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for CommitOutcome<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Persistent sans-IO REPL session state (zero stored allocator; `64 B` header on 64-bit targets).
#[blaze::linear]
pub struct ReplSession<'id> {
    edition: ReplEdition,
    items: UnmanagedVec<'id, ItemEntry<'id>>,
    vars: UnmanagedVec<'id, VarBinding<'id>>,
    state_table: ReplStateTable<'id>,
    turn: u64,
}

impl<'id> ReplSession<'id> {
    /// Start a new empty REPL session with zero allocations.
    pub const fn new(edition: ReplEdition) -> Self {
        Self {
            edition,
            items: UnmanagedVec::new(),
            vars: UnmanagedVec::new(),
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
    pub fn items(&self) -> &[ItemEntry<'id>] {
        self.items.as_slice()
    }

    /// Committed persistent variable bindings.
    pub fn vars(&self) -> &[VarBinding<'id>] {
        self.vars.as_slice()
    }

    /// Live type-erased slot protocol table.
    pub fn state_table(&self) -> &ReplStateTable<'id> {
        &self.state_table
    }

    /// Look up a committed variable binding by name.
    pub fn var(&self, name: &str) -> Option<&VarBinding<'id>> {
        self.vars.iter().find(|v| v.name.as_str() == name)
    }

    /// Compute the deterministic transitive BLAKE3 `layout_hash` for `ty_text` against the
    /// session's committed item definitions.
    pub fn compute_layout_hash<A: Allocator>(
        &self,
        ty_text: &str,
        alloc: &BrandedAlloc<'id, A>,
    ) -> [u8; 32] {
        compute_type_layout_hash(ty_text, self.items.as_slice(), alloc)
    }

    /// Stage a snippet transactionally **without mutating** committed state.
    pub fn stage<A: Allocator>(
        &self,
        raw_snippet: &str,
        opts: RenderOpts<'_>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<StagedCell<'id>, ReplError<'id>> {
        let snippet = classify_snippet(raw_snippet, alloc);
        let next_turn = self.turn + 1;

        match snippet {
            empty @ Snippet::Empty => Ok(StagedCell {
                next_turn: self.turn,
                snippet: empty,
                var_uses: UnmanagedVec::new(),
                stale_var_names: UnmanagedVec::new(),
                new_binding: None,
                rendered: None,
            }),
            Snippet::Meta(MetaCommand::Unknown(raw)) => Err(ReplError::UnknownMetaCommand(raw)),
            Snippet::Meta(cmd) => Ok(StagedCell {
                next_turn: self.turn,
                snippet: Snippet::Meta(cmd),
                var_uses: UnmanagedVec::new(),
                stale_var_names: UnmanagedVec::new(),
                new_binding: None,
                rendered: None,
            }),
            Snippet::Item { key, src } => {
                let mut cand_items = UnmanagedVec::with_capacity_in(alloc, self.items.len() + 1);
                let mut replaced = false;
                let new_hash = hash_item_tokens(src.as_str(), alloc);
                for item in self.items.iter() {
                    if item.key.kind == key.kind && item.key.name.as_str() == key.name.as_str() {
                        cand_items.push(
                            alloc,
                            ItemEntry {
                                key: key.clone_in(alloc),
                                src: src.clone_in(alloc),
                                self_hash: new_hash,
                                defined_turn: next_turn,
                            },
                        );
                        replaced = true;
                    } else {
                        cand_items.push(alloc, item.clone_in(alloc));
                    }
                }
                if !replaced {
                    cand_items.push(
                        alloc,
                        ItemEntry {
                            key: key.clone_in(alloc),
                            src: src.clone_in(alloc),
                            self_hash: new_hash,
                            defined_turn: next_turn,
                        },
                    );
                }

                let mut stale_var_names = UnmanagedVec::new();
                if key.kind.affects_type_layout() {
                    for var in self.vars.iter() {
                        let expected = compute_type_layout_hash(
                            var.ty_text.as_str(),
                            cand_items.as_slice(),
                            alloc,
                        );
                        if var.layout_hash != expected {
                            stale_var_names.push(alloc, var.name.clone_in(alloc));
                        }
                    }
                }

                let snippet = Snippet::Item { key, src };
                let var_uses = UnmanagedVec::new();
                let rendered = render_cell(
                    next_turn,
                    self.edition,
                    cand_items.as_slice(),
                    &snippet,
                    var_uses.as_slice(),
                    None,
                    opts,
                    alloc,
                );
                cand_items.free_elements_with(alloc);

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
                let uses_idx = infer_var_accesses(rhs.as_str(), self.vars.as_slice(), alloc);
                let mut var_uses = UnmanagedVec::with_capacity_in(alloc, uses_idx.len());
                for u in uses_idx.iter() {
                    let v = &self.vars[u.var_index];
                    var_uses.push(
                        alloc,
                        CellVarUse {
                            name: v.name.clone_in(alloc),
                            ty_text: v.ty_text.clone_in(alloc),
                            layout_hash: v.layout_hash,
                            access: u.access,
                        },
                    );
                }
                uses_idx.free(alloc);

                let resolved_ty = match &ty_text {
                    Some(explicit) => explicit.clone_in(alloc),
                    None => {
                        let mut known = UnmanagedVec::new();
                        for item in self.items.iter() {
                            if item.key.kind.affects_type_layout() {
                                known.push(alloc, item.key.name.as_str());
                            }
                        }
                        let hint = infer_rhs_type_hint(rhs.as_str(), known.as_slice(), alloc);
                        known.free(alloc);
                        hint
                    }
                };
                let layout_hash =
                    compute_type_layout_hash(resolved_ty.as_str(), self.items.as_slice(), alloc);
                let binding = StagedBinding {
                    name: name.clone_in(alloc),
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
                    alloc,
                );
                Ok(StagedCell {
                    next_turn,
                    snippet,
                    var_uses,
                    stale_var_names: UnmanagedVec::new(),
                    new_binding: Some(binding),
                    rendered: Some(rendered),
                })
            }
            Snippet::Expr { src } => {
                let (var_uses, rendered) =
                    self.stage_eval_body(next_turn, src.as_str(), true, opts, alloc);
                Ok(StagedCell {
                    next_turn,
                    snippet: Snippet::Expr { src },
                    var_uses,
                    stale_var_names: UnmanagedVec::new(),
                    new_binding: None,
                    rendered: Some(rendered),
                })
            }
            Snippet::Stmts { src } => {
                let (var_uses, rendered) =
                    self.stage_eval_body(next_turn, src.as_str(), false, opts, alloc);
                Ok(StagedCell {
                    next_turn,
                    snippet: Snippet::Stmts { src },
                    var_uses,
                    stale_var_names: UnmanagedVec::new(),
                    new_binding: None,
                    rendered: Some(rendered),
                })
            }
        }
    }

    fn stage_eval_body<A: Allocator>(
        &self,
        next_turn: u64,
        src: &str,
        is_expr: bool,
        opts: RenderOpts<'_>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> (UnmanagedVec<'id, CellVarUse<'id>>, RenderedCell<'id>) {
        let uses_idx = infer_var_accesses(src, self.vars.as_slice(), alloc);
        let mut var_uses = UnmanagedVec::with_capacity_in(alloc, uses_idx.len());
        for u in uses_idx.iter() {
            let v = &self.vars[u.var_index];
            var_uses.push(
                alloc,
                CellVarUse {
                    name: v.name.clone_in(alloc),
                    ty_text: v.ty_text.clone_in(alloc),
                    layout_hash: v.layout_hash,
                    access: u.access,
                },
            );
        }
        uses_idx.free(alloc);

        let dummy_src = UnmanagedString::from_str_in(alloc, src);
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
            alloc,
        );
        temp_snippet.free(alloc);
        (var_uses, rendered)
    }

    /// Commit a staged cell using symbolic slot addresses (`SlotAddr::NONE`, `DropFnAddr::NONE`).
    pub fn commit<A: Allocator>(
        &mut self,
        staged: StagedCell<'id>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> CommitOutcome<'id> {
        self.commit_with_slot(staged, SlotAddr::NONE, DropFnAddr::NONE, None, alloc)
    }

    /// Commit a staged cell after compile + JIT execution succeeded, attaching the live runtime
    /// `(ptr, drop_fn)` and optional compiler-resolved concrete type for any newly bound variable.
    pub fn commit_with_slot<A: Allocator>(
        &mut self,
        staged: StagedCell<'id>,
        ptr: SlotAddr,
        drop_fn: DropFnAddr,
        resolved_ty: Option<&str>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> CommitOutcome<'id> {
        let StagedCell { next_turn, snippet, var_uses, stale_var_names, new_binding, rendered } =
            staged;
        stale_var_names.free_elements_with(alloc);
        rendered.drop_with(alloc);

        let mut evicted_slots = UnmanagedVec::new();
        let mut moved_vars = UnmanagedVec::new();
        let mut bound_var = None;

        match snippet {
            empty @ Snippet::Empty => {
                empty.free(alloc);
                var_uses.free_elements_with(alloc);
                new_binding.drop_with(alloc);
                return CommitOutcome { turn: self.turn, evicted_slots, bound_var, moved_vars };
            }
            Snippet::Meta(cmd @ MetaCommand::Reset) => {
                cmd.free(alloc);
                var_uses.free_elements_with(alloc);
                new_binding.drop_with(alloc);
                let cleared = self.reset(alloc);
                evicted_slots.free_elements_with(alloc);
                return CommitOutcome {
                    turn: self.turn,
                    evicted_slots: cleared,
                    bound_var,
                    moved_vars,
                };
            }
            Snippet::Meta(cmd @ MetaCommand::Edition(ed)) => {
                cmd.free(alloc);
                var_uses.free_elements_with(alloc);
                new_binding.drop_with(alloc);
                self.edition = ed;
                return CommitOutcome { turn: self.turn, evicted_slots, bound_var, moved_vars };
            }
            Snippet::Meta(other) => {
                other.free(alloc);
                var_uses.free_elements_with(alloc);
                new_binding.drop_with(alloc);
                return CommitOutcome { turn: self.turn, evicted_slots, bound_var, moved_vars };
            }
            Snippet::Item { key, src } => {
                var_uses.free_elements_with(alloc);
                new_binding.drop_with(alloc);
                let affects_layout = key.kind.affects_type_layout();
                let self_hash = hash_item_tokens(src.as_str(), alloc);
                let entry = ItemEntry { key, src, self_hash, defined_turn: next_turn };

                if let Some(pos) = self.items.iter().position(|it| it.key == entry.key) {
                    let old = replace_linear(&mut self.items[pos], entry);
                    old.free(alloc);
                } else {
                    self.items.push(alloc, entry);
                }
                self.turn = next_turn;

                if affects_layout {
                    let items_ref = self.items.as_slice();
                    let mut stale = self.state_table.evict_stale(alloc, |ty| {
                        compute_type_layout_hash(ty, items_ref, alloc)
                    });
                    // Preserve eviction order by iterating index 0..len and moving out.
                    while !stale.is_empty() {
                        let ev = stale.remove_shift(0);
                        if let Some(vpos) =
                            self.vars.iter().position(|v| v.name.as_str() == ev.name.as_str())
                        {
                            let old_var = self.vars.remove_shift(vpos);
                            old_var.free(alloc);
                        }
                        evicted_slots.push(alloc, ev);
                    }
                    stale.free(alloc);
                }
            }
            Snippet::Binding { name, ty_text, rhs, src, .. } => {
                name.free(alloc);
                ty_text.drop_with(alloc);
                rhs.free(alloc);
                src.free(alloc);

                self.apply_moves(var_uses.as_slice(), &mut moved_vars, &mut evicted_slots, alloc);
                var_uses.free_elements_with(alloc);

                if let Some(sb) = new_binding {
                    let final_ty = match resolved_ty {
                        Some(ty) => {
                            sb.ty_text.free(alloc);
                            UnmanagedString::from_str_in(alloc, ty)
                        }
                        None => sb.ty_text,
                    };
                    let final_hash = compute_type_layout_hash(
                        final_ty.as_str(),
                        self.items.as_slice(),
                        alloc,
                    );
                    let binding = VarBinding::new(
                        sb.name.clone_in(alloc),
                        final_ty.clone_in(alloc),
                        final_hash,
                        sb.mutable,
                        next_turn,
                    );
                    if let Some(pos) =
                        self.vars.iter().position(|v| v.name.as_str() == binding.name.as_str())
                    {
                        let old = replace_linear(&mut self.vars[pos], binding);
                        old.free(alloc);
                    } else {
                        self.vars.push(alloc, binding);
                    }

                    let slot = StateSlot {
                        name: sb.name.clone_in(alloc),
                        ty_text: final_ty,
                        layout_hash: final_hash,
                        ptr,
                        drop_fn,
                        defined_turn: next_turn,
                    };
                    if let Some(rebound) = self.state_table.store(alloc, slot) {
                        evicted_slots.push(alloc, rebound);
                    }
                    bound_var = Some(sb.name);
                }
                self.turn = next_turn;
            }
            Snippet::Expr { src } | Snippet::Stmts { src } => {
                src.free(alloc);
                new_binding.drop_with(alloc);
                self.apply_moves(var_uses.as_slice(), &mut moved_vars, &mut evicted_slots, alloc);
                var_uses.free_elements_with(alloc);
                self.turn = next_turn;
            }
        }

        CommitOutcome { turn: self.turn, evicted_slots, bound_var, moved_vars }
    }

    fn apply_moves<A: Allocator>(
        &mut self,
        var_uses: &[CellVarUse<'id>],
        moved_vars: &mut UnmanagedVec<'id, UnmanagedString<'id>>,
        evicted_slots: &mut UnmanagedVec<'id, EvictedSlot<'id>>,
        alloc: &BrandedAlloc<'id, A>,
    ) {
        for u in var_uses {
            if u.access != VarAccess::Move {
                continue;
            }
            match self.state_table.take(alloc, u.name.as_str(), u.layout_hash) {
                Ok(ev) => evicted_slots.push(alloc, ev),
                Err(err) => err.free(alloc),
            }
            if let Some(pos) = self.vars.iter().position(|v| v.name.as_str() == u.name.as_str()) {
                let old = self.vars.remove_shift(pos);
                old.free(alloc);
            }
            moved_vars.push(alloc, u.name.clone_in(alloc));
        }
    }

    /// Explicitly roll back and free a staged cell (e.g., on compile error or `catch_unwind`
    /// panic), leaving `turn`, `items`, `vars`, and `state_table` 100% untouched.
    pub fn rollback<A: Allocator>(&self, staged: StagedCell<'id>, alloc: &BrandedAlloc<'id, A>) {
        staged.free(alloc);
    }

    /// Reset the entire session, clearing items, variables, and turn count, and returning all
    /// previously live slots in LIFO drop order for cleanup by the host runtime.
    pub fn reset<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
    ) -> UnmanagedVec<'id, EvictedSlot<'id>> {
        while let Some(it) = self.items.pop() {
            it.free(alloc);
        }
        while let Some(v) = self.vars.pop() {
            v.free(alloc);
        }
        self.turn = 0;
        self.state_table.clear(alloc)
    }

    /// Deep-clone this session (items, vars, state table, edition, turn) into `alloc` for
    /// transactional multi-unit staging and rollback.
    pub fn clone_in<A: Allocator>(&self, alloc: &BrandedAlloc<'id, A>) -> Self {
        let mut items = UnmanagedVec::with_capacity_in(alloc, self.items.len());
        for it in self.items.iter() {
            items.push(alloc, it.clone_in(alloc));
        }
        let mut vars = UnmanagedVec::with_capacity_in(alloc, self.vars.len());
        for v in self.vars.iter() {
            vars.push(alloc, v.clone_in(alloc));
        }
        Self {
            edition: self.edition,
            items,
            vars,
            state_table: self.state_table.clone_in(alloc),
            turn: self.turn,
        }
    }

    /// Consume and free all session items, variables, and state slots in `alloc`.
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.items.free_elements_with(alloc);
        self.vars.free_elements_with(alloc);
        self.state_table.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for ReplSession<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

#[cfg(target_pointer_width = "64")]
const _: () = {
    // 3x 16-byte UnmanagedVecs (48 B) + u64 turn (8 B) + 1-byte ReplEdition (+7 pad) = 64 B.
    assert!(mem::size_of::<ReplSession<'_>>() == 64);
};

// ---------------------------------------------------------------------------
// Deterministic transitive BLAKE3 layout hashing
// ---------------------------------------------------------------------------

fn hash_item_tokens<'id, A: Allocator>(src: &str, alloc: &BrandedAlloc<'id, A>) -> [u8; 32] {
    let canonical = canonical_token_text(src, alloc);
    let digest = blaze_blake3::hash(canonical.as_str().as_bytes());
    canonical.free(alloc);
    digest
}

/// Compute a deterministic 32-byte BLAKE3 layout hash for `ty_text`, transitively incorporating
/// the canonical token hashes of every session-defined `struct`/`enum`/`type` referenced by
/// `ty_text` (and their referenced types, cycle-safe via a visited set).
pub fn compute_type_layout_hash<'id, A: Allocator>(
    ty_text: &str,
    items: &[ItemEntry<'id>],
    alloc: &BrandedAlloc<'id, A>,
) -> [u8; 32] {
    let mut material: UnmanagedString<'id> = UnmanagedString::new();
    material.push_str(alloc, "ty:");
    let canon_ty = canonical_token_text(ty_text, alloc);
    material.push_str(alloc, canon_ty.as_str());

    let mut queue = collect_idents(canon_ty.as_str(), alloc);
    canon_ty.free(alloc);
    let mut visited: UnmanagedVec<'id, UnmanagedString<'id>> = UnmanagedVec::new();
    let mut head = 0usize;

    while head < queue.len() {
        let name = queue[head].clone_in(alloc);
        head += 1;
        if visited.iter().any(|v| v.as_str() == name.as_str()) {
            name.free(alloc);
            continue;
        }
        visited.push(alloc, name.clone_in(alloc));

        if let Some(item) = items
            .iter()
            .find(|it| it.key.kind.affects_type_layout() && it.key.name.as_str() == name.as_str())
        {
            material.push(alloc, '\n');
            material.push_str(alloc, item.key.kind.as_str());
            material.push(alloc, ':');
            material.push_str(alloc, item.key.name.as_str());
            material.push(alloc, '=');
            let hex_arr = blaze_hex::encode_array::<32, 64>(&item.self_hash);
            if let Ok(hex_str) = core::str::from_utf8(&hex_arr) {
                material.push_str(alloc, hex_str);
            }

            let nested = collect_idents(item.src.as_str(), alloc);
            for dep in nested.iter() {
                if !visited.iter().any(|v| v.as_str() == dep.as_str()) {
                    queue.push(alloc, dep.clone_in(alloc));
                }
            }
            nested.free_elements_with(alloc);
        }
        name.free(alloc);
    }

    let digest = blaze_blake3::hash(material.as_str().as_bytes());
    visited.free_elements_with(alloc);
    queue.free_elements_with(alloc);
    material.free(alloc);
    digest
}

// ---------------------------------------------------------------------------
// Incremental cell crate rendering (`defs.rs` + `state_rt.rs` + `cell.rs` + `main.rs`)
// ---------------------------------------------------------------------------

/// Render the incremental REPL cell crate for a staged turn.
///
/// `defs.rs` stays byte-identical across non-item turns so Blaze's item-level cache hits every
/// unchanged `struct`/`enum`/`fn` while only `cell_<turn>` compiles (~ms warm).
pub fn render_cell<'id, A: Allocator>(
    turn: u64,
    edition: ReplEdition,
    items: &[ItemEntry<'id>],
    snippet: &Snippet<'id>,
    var_uses: &[CellVarUse<'id>],
    new_binding: Option<&StagedBinding<'id>>,
    opts: RenderOpts<'_>,
    alloc: &BrandedAlloc<'id, A>,
) -> RenderedCell<'id> {
    let cargo_toml = render_cargo_toml(edition, opts, alloc);
    let defs_rs = render_defs_rs(items, alloc);
    let state_rt_rs = render_state_rt_rs(alloc);
    let cell_rs = render_cell_rs(turn, snippet, var_uses, new_binding, alloc);
    let main_rs = render_main_rs(turn, alloc);

    RenderedCell { turn, cargo_toml, defs_rs, state_rt_rs, cell_rs, main_rs }
}

fn render_cargo_toml<'id, A: Allocator>(
    edition: ReplEdition,
    opts: RenderOpts<'_>,
    alloc: &BrandedAlloc<'id, A>,
) -> UnmanagedString<'id> {
    let mut out = UnmanagedString::new();
    out.push_str(alloc, "[package]\n");
    out.push_str(alloc, "name = \"blaze_repl_session\"\n");
    out.push_str(alloc, "version = \"0.0.0\"\n");
    out.push_str(alloc, "edition = \"");
    out.push_str(alloc, edition.as_str());
    out.push_str(alloc, "\"\n");
    out.push_str(alloc, "publish = false\n\n");
    out.push_str(alloc, "[dependencies]\n");
    if let Some(api_path) = opts.blaze_api_path {
        out.push_str(alloc, "blaze-api = { path = \"");
        out.push_str(alloc, api_path);
        out.push_str(alloc, "\" }\n");
    }
    out
}

fn render_defs_rs<'id, A: Allocator>(
    items: &[ItemEntry<'id>],
    alloc: &BrandedAlloc<'id, A>,
) -> UnmanagedString<'id> {
    let mut out = UnmanagedString::new();
    out.push_str(alloc, "// Generated by blaze-repl: persistent top-level definitions.\n");
    out.push_str(alloc, "#![allow(dead_code, unused_imports)]\n");
    for item in items {
        out.push_str(alloc, "\n");
        out.push_str(alloc, item.src.as_str());
        out.push_str(alloc, "\n");
    }
    out
}

fn render_state_rt_rs<'id, A: Allocator>(alloc: &BrandedAlloc<'id, A>) -> UnmanagedString<'id> {
    UnmanagedString::from_str_in(
        alloc,
        "// Generated by blaze-repl: persistent cross-turn type-erased slot runtime ABI.\n\
         pub struct Slot {\n\
             pub layout_hash: [u8; 32],\n\
             pub ptr: *mut u8,\n\
             pub drop_fn: unsafe fn(*mut u8),\n\
         }\n\
         \n\
         pub struct ReplState {\n\
             slots: Vec<(&'static str, Slot)>,\n\
         }\n\
         \n\
         impl ReplState {\n\
             pub fn new() -> Self { Self { slots: Vec::new() } }\n\
             pub fn store<T: 'static>(&mut self, name: &'static str, value: T, layout_hash: [u8; 32]) {\n\
                 unsafe fn drop_erased<T>(p: *mut u8) { unsafe { drop(Box::from_raw(p.cast::<T>())); } }\n\
                 let ptr = Box::into_raw(Box::new(value)).cast::<u8>();\n\
                 let slot = Slot { layout_hash, ptr, drop_fn: drop_erased::<T> };\n\
                 if let Some((_, old)) = self.slots.iter_mut().find(|(k, _)| *k == name) {\n\
                     let prev = core::mem::replace(old, slot);\n\
                     unsafe { (prev.drop_fn)(prev.ptr); }\n\
                 } else {\n\
                     self.slots.push((name, slot));\n\
                 }\n\
             }\n\
             pub fn borrow<T: 'static>(&self, name: &str, layout_hash: [u8; 32]) -> &T {\n\
                 let (_, slot) = self.slots.iter().find(|(k, _)| *k == name)\n\
                     .unwrap_or_else(|| panic!(\"missing REPL slot `{name}`\"));\n\
                 assert_eq!(slot.layout_hash, layout_hash, \"stale layout hash for `{name}`\");\n\
                 unsafe { &*slot.ptr.cast::<T>() }\n\
             }\n\
             pub fn borrow_mut<T: 'static>(&mut self, name: &str, layout_hash: [u8; 32]) -> &mut T {\n\
                 let (_, slot) = self.slots.iter_mut().find(|(k, _)| *k == name)\n\
                     .unwrap_or_else(|| panic!(\"missing REPL slot `{name}`\"));\n\
                 assert_eq!(slot.layout_hash, layout_hash, \"stale layout hash for `{name}`\");\n\
                 unsafe { &mut *slot.ptr.cast::<T>() }\n\
             }\n\
             pub fn take<T: 'static>(&mut self, name: &str, layout_hash: [u8; 32]) -> T {\n\
                 let pos = self.slots.iter().position(|(k, _)| *k == name)\n\
                     .unwrap_or_else(|| panic!(\"missing REPL slot `{name}`\"));\n\
                 assert_eq!(self.slots[pos].1.layout_hash, layout_hash, \"stale layout hash for `{name}`\");\n\
                 let (_, slot) = self.slots.remove(pos);\n\
                 unsafe { *Box::from_raw(slot.ptr.cast::<T>()) }\n\
             }\n\
         }\n\
         impl Drop for ReplState {\n\
             fn drop(&mut self) {\n\
                 while let Some((_, slot)) = self.slots.pop() {\n\
                     unsafe { (slot.drop_fn)(slot.ptr); }\n\
                 }\n\
             }\n\
         }\n",
    )
}

fn format_hash_literal<'id, A: Allocator>(
    out: &mut UnmanagedString<'id>,
    alloc: &BrandedAlloc<'id, A>,
    hash: &[u8; 32],
) {
    out.push_str(alloc, "[");
    for (i, byte) in hash.iter().enumerate() {
        if i > 0 {
            out.push_str(alloc, ", ");
        }
        push_hex_byte(out, alloc, *byte);
    }
    out.push_str(alloc, "]");
}

fn render_cell_rs<'id, A: Allocator>(
    turn: u64,
    snippet: &Snippet<'id>,
    var_uses: &[CellVarUse<'id>],
    new_binding: Option<&StagedBinding<'id>>,
    alloc: &BrandedAlloc<'id, A>,
) -> UnmanagedString<'id> {
    let mut out = UnmanagedString::new();
    out.push_str(alloc, "// Generated by blaze-repl: turn ");
    push_u64(&mut out, alloc, turn);
    out.push_str(alloc, " incremental cell.\n");
    out.push_str(alloc, "#![allow(unused_variables, unused_mut)]\n");
    out.push_str(alloc, "use crate::defs::*;\n");
    out.push_str(alloc, "use crate::state_rt::ReplState;\n\n");
    out.push_str(alloc, "pub fn cell_");
    push_u64(&mut out, alloc, turn);
    out.push_str(alloc, "(state: &mut ReplState) -> Option<String> {\n");

    for u in var_uses {
        let name = u.name.as_str();
        let ty = u.ty_text.as_str();
        match u.access {
            VarAccess::Borrow => {
                out.push_str(alloc, "    let ");
                out.push_str(alloc, name);
                out.push_str(alloc, ": &");
                out.push_str(alloc, ty);
                out.push_str(alloc, " = state.borrow::<");
                out.push_str(alloc, ty);
                out.push_str(alloc, ">(\"");
                out.push_str(alloc, name);
                out.push_str(alloc, "\", ");
                format_hash_literal(&mut out, alloc, &u.layout_hash);
                out.push_str(alloc, ");\n");
            }
            VarAccess::BorrowMut => {
                out.push_str(alloc, "    let ");
                out.push_str(alloc, name);
                out.push_str(alloc, ": &mut ");
                out.push_str(alloc, ty);
                out.push_str(alloc, " = state.borrow_mut::<");
                out.push_str(alloc, ty);
                out.push_str(alloc, ">(\"");
                out.push_str(alloc, name);
                out.push_str(alloc, "\", ");
                format_hash_literal(&mut out, alloc, &u.layout_hash);
                out.push_str(alloc, ");\n");
            }
            VarAccess::Move => {
                out.push_str(alloc, "    let ");
                out.push_str(alloc, name);
                out.push_str(alloc, ": ");
                out.push_str(alloc, ty);
                out.push_str(alloc, " = state.take::<");
                out.push_str(alloc, ty);
                out.push_str(alloc, ">(\"");
                out.push_str(alloc, name);
                out.push_str(alloc, "\", ");
                format_hash_literal(&mut out, alloc, &u.layout_hash);
                out.push_str(alloc, ");\n");
            }
        }
    }

    match snippet {
        Snippet::Item { .. } | Snippet::Empty | Snippet::Meta(_) => {
            out.push_str(alloc, "    let _ = state;\n");
            out.push_str(alloc, "    None\n");
        }
        Snippet::Binding { name, ty_text, rhs, .. } => {
            let inferred_ty = new_binding
                .map(|b| b.ty_text.as_str())
                .filter(|t| *t != "_" && !t.is_empty());
            let ann = ty_text.as_ref().map(|t| t.as_str()).or(inferred_ty);
            if let Some(ty) = ann {
                out.push_str(alloc, "    let __bound_val: ");
                out.push_str(alloc, ty);
                out.push_str(alloc, " = { ");
                out.push_str(alloc, rhs.as_str());
                out.push_str(alloc, " };\n");
            } else {
                out.push_str(alloc, "    let __bound_val = { ");
                out.push_str(alloc, rhs.as_str());
                out.push_str(alloc, " };\n");
            }
            let hash = new_binding.map_or([0u8; 32], |b| b.layout_hash);
            out.push_str(alloc, "    state.store(\"");
            out.push_str(alloc, name.as_str());
            out.push_str(alloc, "\", __bound_val, ");
            format_hash_literal(&mut out, alloc, &hash);
            out.push_str(alloc, ");\n");
            out.push_str(alloc, "    None\n");
        }
        Snippet::Expr { src } => {
            out.push_str(alloc, "    let __val = { ");
            out.push_str(alloc, src.as_str());
            out.push_str(alloc, " };\n");
            out.push_str(alloc, "    Some(format!(\"{:?}\", &__val))\n");
        }
        Snippet::Stmts { src } => {
            out.push_str(alloc, "    {\n        ");
            out.push_str(alloc, src.as_str());
            out.push_str(alloc, "\n    }\n");
            out.push_str(alloc, "    None\n");
        }
    }

    out.push_str(alloc, "}\n");
    out
}

fn render_main_rs<'id, A: Allocator>(
    turn: u64,
    alloc: &BrandedAlloc<'id, A>,
) -> UnmanagedString<'id> {
    let mut out = UnmanagedString::new();
    out.push_str(alloc, "// Generated by blaze-repl: turn ");
    push_u64(&mut out, alloc, turn);
    out.push_str(alloc, " isolated entry harness.\n");
    out.push_str(alloc, "mod defs;\n");
    out.push_str(alloc, "mod state_rt;\n");
    out.push_str(alloc, "mod cell;\n\n");
    out.push_str(alloc, "fn main() {\n");
    out.push_str(alloc, "    let mut state = state_rt::ReplState::new();\n");
    out.push_str(alloc, "    let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| cell::cell_");
    push_u64(&mut out, alloc, turn);
    out.push_str(alloc, "(&mut state)));\n");
    out.push_str(alloc, "    match res {\n");
    out.push_str(alloc, "        Ok(Some(val)) => println!(\"{val}\"),\n");
    out.push_str(alloc, "        Ok(None) => {}\n");
    out.push_str(alloc, "        Err(_) => std::process::exit(101),\n");
    out.push_str(alloc, "    }\n");
    out.push_str(alloc, "}\n");
    out
}

/// Render `src/main.rs` for a multi-turn incremental REPL session crate where each committed
/// state-modifying turn lives in its own immutable `src/cell_<turn>.rs` module (hitting Blaze's
/// item-level cache across turns), followed by `turn_marker`, followed by `active_turns` under
/// `catch_unwind` isolation emitting `value_marker` before the final evaluated value.
pub fn render_session_main_rs<'id, A: Allocator>(
    replay_turns: &[u64],
    active_turns: &[u64],
    turn_marker: &str,
    value_marker: &str,
    alloc: &BrandedAlloc<'id, A>,
) -> UnmanagedString<'id> {
    let mut out = UnmanagedString::new();
    out.push_str(alloc, "// Generated by blaze-repl: incremental multi-turn session entry.\n");
    out.push_str(alloc, "#![allow(dead_code, unused_imports)]\n");
    out.push_str(alloc, "mod defs;\n");
    out.push_str(alloc, "mod state_rt;\n");
    for &t in replay_turns {
        out.push_str(alloc, "mod cell_");
        push_u64(&mut out, alloc, t);
        out.push_str(alloc, ";\n");
    }
    for &t in active_turns {
        if !replay_turns.contains(&t) {
            out.push_str(alloc, "mod cell_");
            push_u64(&mut out, alloc, t);
            out.push_str(alloc, ";\n");
        }
    }
    out.push_str(alloc, "\nfn main() {\n");
    out.push_str(alloc, "    let mut state = state_rt::ReplState::new();\n");
    for &t in replay_turns {
        out.push_str(alloc, "    let _ = cell_");
        push_u64(&mut out, alloc, t);
        out.push_str(alloc, "::cell_");
        push_u64(&mut out, alloc, t);
        out.push_str(alloc, "(&mut state);\n");
    }
    out.push_str(alloc, "    {\n");
    out.push_str(alloc, "        use std::io::Write as _;\n");
    out.push_str(alloc, "        let _ = std::io::stdout().flush();\n");
    out.push_str(alloc, "    }\n");
    out.push_str(alloc, "    print!(\"");
    out.push_str(alloc, turn_marker);
    out.push_str(alloc, "\");\n");
    out.push_str(alloc, "    {\n");
    out.push_str(alloc, "        use std::io::Write as _;\n");
    out.push_str(alloc, "        let _ = std::io::stdout().flush();\n");
    out.push_str(alloc, "    }\n");
    out.push_str(alloc, "    let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {\n");
    out.push_str(alloc, "        let mut last: Option<String> = None;\n");
    for &t in active_turns {
        out.push_str(alloc, "        if let Some(v) = cell_");
        push_u64(&mut out, alloc, t);
        out.push_str(alloc, "::cell_");
        push_u64(&mut out, alloc, t);
        out.push_str(alloc, "(&mut state) { last = Some(v); }\n");
    }
    out.push_str(alloc, "        last\n");
    out.push_str(alloc, "    }));\n");
    out.push_str(alloc, "    match res {\n");
    out.push_str(alloc, "        Ok(Some(val)) => {\n");
    out.push_str(alloc, "            print!(\"");
    out.push_str(alloc, value_marker);
    out.push_str(alloc, "{val}\");\n");
    out.push_str(alloc, "        }\n");
    out.push_str(alloc, "        Ok(None) => {}\n");
    out.push_str(alloc, "        Err(_) => std::process::exit(101),\n");
    out.push_str(alloc, "    }\n");
    out.push_str(alloc, "}\n");
    out
}

/// Separate the active turn's stdout and optional final evaluated value from the raw stdout
/// captured from [`render_session_main_rs`].
pub fn split_repl_output<'a>(
    raw_stdout: &'a str,
    turn_marker: &str,
    value_marker: &str,
) -> (&'a str, Option<&'a str>) {
    let active = match raw_stdout.rfind(turn_marker) {
        Some(pos) => &raw_stdout[pos + turn_marker.len()..],
        None => raw_stdout,
    };
    match active.rfind(value_marker) {
        Some(pos) => (&active[..pos], Some(&active[pos + value_marker.len()..])),
        None => (active, None),
    }
}
