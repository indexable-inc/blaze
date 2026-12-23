//! Session tree and output blocks with O(1) copy-on-write state forks.
//!
//! Every executed command produces a [`Block`] holding its source, prompt snapshot, O(1) forked
//! [`EngineState`] snapshots (`state_before` and `state_after`), timing, and typed [`BlockBody`].
//! Clicking **Fork** on any historical block creates a sibling [`Branch`] in O(1) time without
//! copying tables, variables, or `def`s.

use std::sync::Arc;

use blaze_sh::{EngineState, ShellError, Value};
use blaze_vt::terminal::{Terminal, Which};

use crate::host::{ExternalEnd, RunWatch};
use crate::prompt::PromptInfo;

/// Default maximum rows shown in a folded table viewport (~1/3 screen height on standard windows).
pub const TABLE_FOLD_ROWS: usize = 8;

/// Unique identifier for a block in [`BlockStore`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct BlockId(pub u64);

/// Unique identifier for a session branch in [`BlockStore`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct BranchId(pub u64);

/// Rich typed body of an executed shell block.
pub enum BlockBody {
    /// A structured `blaze-sh` value (table, record, list, scalar, etc.).
    Value(Value<'static>),
    /// Streamed output lines (e.g. `print`) paired with a final structured value.
    StreamAndValue { lines: Vec<String>, value: Value<'static> },
    /// A typed diagnostic error carrying source span and optional help note.
    Error { err: ShellError<'static> },
    /// An external program running on a PTY rendered through `blaze-vt`.
    Terminal {
        term: Terminal<'static>,
        pid: Option<u32>,
        running: bool,
        exit_code: Option<i32>,
    },
    /// A live `rust { ... }` / `:rs` cell compiled & executed by `blaze run`.
    RustCell {
        code: String,
        compile_ms: u64,
        run_ms: u64,
        stdout: String,
        value: Value<'static>,
    },
    /// A command running asynchronously while the prompt is already live on the next line.
    Running {
        label: String,
        /// The run's live view, shared with the job thread running it: the external program's
        /// pid, its last line of output, the elapsed time (`run.view(now).status_line()` is the
        /// block's line) and the cancel that stops it.
        run: Arc<RunWatch>,
    },
    /// Native Metal btop + macOS Activity & GPU Monitor (`top` / `btop` / `htop` / `sysmon`).
    SysMon(Box<crate::sysmon_view::SysMonState>),
}

/// One submitted command and its structured output card.
pub struct Block {
    pub id: BlockId,
    pub branch_id: BranchId,
    pub source: String,
    pub prompt_snapshot: PromptInfo,
    /// O(1) CoW engine state before this block ran.
    pub state_before: EngineState<'static>,
    /// O(1) CoW engine state after this block committed (used when forking from this block).
    pub state_after: EngineState<'static>,
    pub started_ms: u64,
    pub duration_ms: u64,
    /// Exact nanosecond execution duration for crisp `ns` / `µs` / `ms` / `s` display.
    pub duration_ns: u64,
    pub exit_code: i32,
    /// Whether large tables (> 25 rows) are currently folded.
    pub folded: bool,
    /// Optional user override for compact grid vs detailed table view on file tables.
    pub grid_override: Option<bool>,
    /// When true, reveals columns marked hidden by default on the table (e.g. `type` in `ls`).
    pub show_hidden_cols: bool,
    /// Smooth per-table vertical scroll offset in logical pixels (snapped to row grid in layout).
    pub table_scroll_y: f32,
    /// Smooth per-table horizontal scroll offset in logical pixels (for wide tables).
    pub table_scroll_x: f32,
    /// Optional interactive UI sort override `(col_idx, descending)` toggled by clicking table headers.
    pub table_sort: Option<(usize, bool)>,
    /// User-dragged custom widths `(col_idx, width_px)` for interactive column resizing.
    pub col_width_overrides: Vec<(usize, f32)>,
    /// `(row, col)` table cells currently expanded inline (for nested lists/records/tables).
    pub expanded_cells: Vec<(usize, usize)>,
    pub body: BlockBody,
    /// How the line's last captured external program ended, when it ended other than by
    /// exiting ([`ExternalEnd::needs_statement`]): a cancel, a passed deadline, a signal. The
    /// block states it under the output, which it keeps whole.
    pub external_end: Option<ExternalEnd>,
}

impl Block {
    /// True when this block is a live pinned view (running inline terminal / alternate-screen TUI,
    /// live `top` monitor, or in-flight command) that `Cmd+K` / `clear` should keep visible.
    pub fn is_pinned_live(&self) -> bool {
        match &self.body {
            BlockBody::Terminal { running: true, .. } | BlockBody::Running { .. } => true,
            BlockBody::SysMon(sm) => sm.running,
            BlockBody::Terminal { running: false, .. }
            | BlockBody::Value(_)
            | BlockBody::StreamAndValue { .. }
            | BlockBody::Error { .. }
            | BlockBody::RustCell { .. } => false,
        }
    }

    pub fn is_grid_view(&self, default_grid: bool) -> bool {
        self.grid_override.unwrap_or(default_grid)
    }

    pub fn is_cell_expanded(&self, row: usize, col: usize) -> bool {
        self.expanded_cells.contains(&(row, col))
    }

    pub fn toggle_cell_expanded(&mut self, row: usize, col: usize) {
        if let Some(pos) = self.expanded_cells.iter().position(|&rc| rc == (row, col)) {
            self.expanded_cells.remove(pos);
        } else {
            self.expanded_cells.push((row, col));
        }
    }
}

/// One branch in the session tree.
pub struct Branch {
    pub id: BranchId,
    pub name: String,
    pub parent_branch: Option<BranchId>,
    pub parent_block: Option<BlockId>,
    /// Live persistent CoW engine state at the tip of this branch.
    pub state: EngineState<'static>,
    /// Ordered blocks visible on this branch (may share historical prefix `BlockId`s with parent).
    pub blocks: Vec<BlockId>,
}

/// A running PTY terminal block moved out of one [`BlockStore`] by
/// [`BlockStore::take_running_terminal`]; only [`BlockStore::adopt_terminal`] consumes it.
pub struct HandedOffTerminal {
    source: String,
    prompt_snapshot: PromptInfo,
    state_before: EngineState<'static>,
    state_after: EngineState<'static>,
    started_ms: u64,
    /// Always `BlockBody::Terminal { running: true, .. }`.
    body: BlockBody,
}

/// Session tree store managing all branches and blocks.
pub struct BlockStore {
    branches: Vec<Branch>,
    // Branches are append-only. Keep the initial CoW snapshot as a total
    // fallback for the reference-returning accessors if the list is ever empty.
    initial_branch: Branch,
    blocks: Vec<Block>,
    active_branch: BranchId,
    next_block_id: u64,
    next_branch_id: u64,
}

impl Drop for BlockStore {
    fn drop(&mut self) {
        // A closing pane owns all its jobs, including those on inactive branches.
        for block in &self.blocks {
            if let BlockBody::Running { run, .. } = &block.body {
                run.cancel();
            }
        }
    }
}

impl BlockStore {
    pub fn new(initial_state: EngineState<'static>) -> Self {
        let main_id = BranchId(1);
        let main_branch = |state| Branch {
            id: main_id,
            name: "main".to_owned(),
            parent_branch: None,
            parent_block: None,
            state,
            blocks: Vec::new(),
        };
        Self {
            branches: vec![main_branch(initial_state.fork())],
            initial_branch: main_branch(initial_state),
            blocks: Vec::new(),
            active_branch: main_id,
            next_block_id: 1,
            next_branch_id: 2,
        }
    }

    pub fn active_branch_id(&self) -> BranchId {
        self.active_branch
    }

    pub fn branches(&self) -> &[Branch] {
        &self.branches
    }

    pub fn active_branch(&self) -> &Branch {
        self.branches.iter().find(|b| b.id == self.active_branch)
            .or_else(|| self.branches.first())
            .unwrap_or(&self.initial_branch)
    }

    pub fn active_branch_mut(&mut self) -> &mut Branch {
        let id = self.active_branch;
        let Some((first, rest)) = self.branches.split_first_mut() else {
            return &mut self.initial_branch;
        };
        if first.id == id {
            return first;
        }
        rest.iter_mut().find(|b| b.id == id).unwrap_or(first)
    }

    pub fn active_state(&self) -> &EngineState<'static> {
        &self.active_branch().state
    }

    pub fn set_active_state(&mut self, state: EngineState<'static>) {
        self.active_branch_mut().state = state;
    }

    /// Apply only the completed job's changes to its historical snapshot and
    /// its owner's current tip. Neither is a snapshot of the selected branch.
    /// Returns whether the visible prompt belongs to the owner.
    pub fn finish_run(
        &mut self,
        id: BlockId,
        code: i32,
        duration_ns: u64,
        apply: impl Fn(&mut EngineState<'static>),
    ) -> bool {
        let Some(block) = self.blocks.iter_mut().find(|block| block.id == id) else {
            return false;
        };
        let owner = block.branch_id;
        let Some(branch) = self.branches.iter_mut().find(|b| b.id == owner) else {
            return false;
        };
        block.exit_code = code;
        block.duration_ns = duration_ns;
        block.duration_ms = duration_ns / 1_000_000;
        apply(&mut block.state_after);
        block.state_after.last_exit = code;
        apply(&mut branch.state);
        branch.state.last_exit = code;
        self.active_branch == owner
    }

    /// Allocate the next [`BlockId`] and append `block` to the active branch.
    pub fn push_block(&mut self, mut block: Block) -> BlockId {
        let id = BlockId(self.next_block_id);
        self.next_block_id = self.next_block_id.saturating_add(1);
        block.id = id;
        block.branch_id = self.active_branch;
        self.blocks.push(block);
        self.active_branch_mut().blocks.push(id);
        id
    }

    /// Helper to allocate a fresh `Block` with default fold state and push it.
    pub fn record_block(
        &mut self,
        source: String,
        prompt_snapshot: PromptInfo,
        state_before: EngineState<'static>,
        state_after: EngineState<'static>,
        started_ms: u64,
        duration_ms: u64,
        exit_code: i32,
        body: BlockBody,
    ) -> BlockId {
        let (folded, initial_sort) = match &body {
            BlockBody::Value(Value::Table(t))
            | BlockBody::StreamAndValue { value: Value::Table(t), .. }
            | BlockBody::RustCell { value: Value::Table(t), .. } => {
                // Default large tables to folded so layout can cap them at <= 1/3 pane height
                // (layout only folds when `nrows` actually exceeds the viewport-derived cap).
                (t.nrows() > 4, t.initial_sort)
            }
            BlockBody::Value(Value::List(l))
            | BlockBody::StreamAndValue { value: Value::List(l), .. }
            | BlockBody::RustCell { value: Value::List(l), .. } => {
                (l.len() > TABLE_FOLD_ROWS, None)
            }
            BlockBody::Value(_) | BlockBody::StreamAndValue { .. } | BlockBody::RustCell { .. }
            | BlockBody::Error { .. } | BlockBody::Terminal { .. } | BlockBody::Running { .. }
            | BlockBody::SysMon(_) => (false, None),
        };
        let block = Block {
            id: BlockId(0),
            branch_id: self.active_branch,
            source,
            prompt_snapshot,
            state_before,
            state_after,
            started_ms,
            duration_ms,
            duration_ns: duration_ms.saturating_mul(1_000_000),
            exit_code,
            folded,
            grid_override: None,
            show_hidden_cols: false,
            table_scroll_y: 0.0,
            table_scroll_x: 0.0,
            table_sort: initial_sort,
            col_width_overrides: Vec::new(),
            expanded_cells: Vec::new(),
            body,
            external_end: None,
        };
        self.push_block(block)
    }

    /// Toggle compact grid vs detailed table view for a file-table block.
    pub fn toggle_table_view(&mut self, id: BlockId) -> bool {
        if let Some(blk) = self.block_mut(id) {
            let default_grid = match &blk.body {
                BlockBody::Value(Value::Table(t))
                | BlockBody::StreamAndValue { value: Value::Table(t), .. }
                | BlockBody::RustCell { value: Value::Table(t), .. } => t.default_grid,
                BlockBody::Value(_) | BlockBody::StreamAndValue { .. } | BlockBody::RustCell { .. }
                | BlockBody::Error { .. } | BlockBody::Terminal { .. } | BlockBody::Running { .. }
                | BlockBody::SysMon(_) => false,
            };
            let cur = blk.grid_override.unwrap_or(default_grid);
            blk.grid_override = Some(!cur);
            true
        } else {
            false
        }
    }

    /// Toggle revealing default-hidden columns (e.g. `type` in `ls`) for a table block.
    pub fn toggle_hidden_cols(&mut self, id: BlockId) -> bool {
        if let Some(blk) = self.block_mut(id) {
            blk.show_hidden_cols = !blk.show_hidden_cols;
            true
        } else {
            false
        }
    }

    /// Set or update an interactive dragged width (clamped `48..=680` px) for column `col`.
    pub fn set_table_col_width(&mut self, id: BlockId, col: usize, width_px: f32) -> bool {
        let clamped = width_px.clamp(48.0, 680.0);
        if let Some(blk) = self.block_mut(id) {
            if let Some((_, w)) = blk.col_width_overrides.iter_mut().find(|(c, _)| *c == col) {
                if (*w - clamped).abs() < 0.5 {
                    return false;
                }
                *w = clamped;
            } else {
                blk.col_width_overrides.push((col, clamped));
            }
            true
        } else {
            false
        }
    }

    pub fn block(&self, id: BlockId) -> Option<&Block> {
        self.blocks.iter().find(|b| b.id == id)
    }

    pub fn block_mut(&mut self, id: BlockId) -> Option<&mut Block> {
        self.blocks.iter_mut().find(|b| b.id == id)
    }

    /// Ordered slice of blocks on the active branch.
    pub fn active_blocks(&self) -> Vec<&Block> {
        let ids = &self.active_branch().blocks;
        ids.iter().filter_map(|&id| self.block(id)).collect()
    }

    /// Switch the active branch to `branch_id`. Returns `true` if the branch exists.
    pub fn switch_branch(&mut self, branch_id: BranchId) -> bool {
        if self.branches.iter().any(|b| b.id == branch_id) {
            self.active_branch = branch_id;
            true
        } else {
            false
        }
    }

    /// Fork a new branch in O(1) from the exact historical state of `block_id`.
    ///
    /// Copies the block prefix up to and including `block_id` from the owning/active branch,
    /// forks `block.state_after` in O(1) (falling back to `state_before` if the block erred),
    /// and switches the active branch to the new fork.
    pub fn fork_from_block(&mut self, block_id: BlockId, label: Option<&str>) -> Option<BranchId> {
        let blk = self.block(block_id)?;
        let forked_state = if blk.exit_code == 0 {
            blk.state_after.fork()
        } else {
            blk.state_before.fork()
        };

        // Find the prefix of blocks containing `block_id` (prefer active branch, then owning branch).
        let source_branch = if self.active_branch().blocks.contains(&block_id) {
            self.active_branch()
        } else {
            self.branches
                .iter()
                .find(|b| b.blocks.contains(&block_id))
                .unwrap_or_else(|| self.active_branch())
        };
        let parent_branch = source_branch.id;
        let prefix: Vec<BlockId> = match source_branch.blocks.iter().position(|&id| id == block_id) {
            Some(idx) => source_branch.blocks.get(..=idx)?.to_vec(),
            None => vec![block_id],
        };

        Some(self.push_fork(parent_branch, Some(block_id), forked_state, prefix, label))
    }

    /// Fork the tip of the currently active branch in O(1).
    pub fn fork_active_branch(&mut self, label: Option<&str>) -> BranchId {
        let parent_branch = self.active_branch;
        let cur = self.active_branch();
        let forked_state = cur.state.fork();
        let prefix = cur.blocks.clone();
        self.push_fork(parent_branch, prefix.last().copied(), forked_state, prefix, label)
    }

    fn push_fork(
        &mut self,
        parent_branch: BranchId,
        parent_block: Option<BlockId>,
        forked_state: EngineState<'static>,
        prefix: Vec<BlockId>,
        label: Option<&str>,
    ) -> BranchId {
        let id = BranchId(self.next_branch_id);
        self.next_branch_id = self.next_branch_id.saturating_add(1);
        let name = match label {
            Some(l) if !l.trim().is_empty() => l.trim().to_owned(),
            Some(_) | None => format!("fork-{}", id.0 - 1),
        };
        self.branches.push(Branch {
            id,
            name,
            parent_branch: Some(parent_branch),
            parent_block,
            state: forked_state,
            blocks: prefix,
        });
        self.active_branch = id;
        id
    }

    pub fn toggle_fold(&mut self, block_id: BlockId) -> bool {
        if let Some(b) = self.block_mut(block_id) {
            b.folded = !b.folded;
            b.table_scroll_y = 0.0;
            true
        } else {
            false
        }
    }

    /// Toggle interactive column sort on a table block (`size`/`date`/numeric start descending;
    /// strings start ascending; clicking the same column again flips direction).
    pub fn toggle_table_sort(&mut self, block_id: BlockId, col: usize) -> bool {
        let Some(blk) = self.block_mut(block_id) else {
            return false;
        };
        let desc_first = match &blk.body {
            BlockBody::Value(Value::Table(t)) => matches!(
                t.col_display.get(col).copied(),
                Some(blaze_sh::ColDisplay::FileSize | blaze_sh::ColDisplay::HumanTime)
            ) || matches!(
                t.cell(0, col),
                Some(
                    Value::Int(_)
                        | Value::Float(_)
                        | Value::Size(_)
                        | Value::Duration(_)
                        | Value::Date(_)
                )
            ),
            BlockBody::Value(_) | BlockBody::StreamAndValue { .. } | BlockBody::RustCell { .. }
            | BlockBody::Error { .. } | BlockBody::Terminal { .. } | BlockBody::Running { .. }
            | BlockBody::SysMon(_) => false,
        };
        blk.table_sort = match blk.table_sort {
            Some((c, desc)) if c == col => Some((col, !desc)),
            Some(_) | None => Some((col, desc_first)),
        };
        blk.table_scroll_y = 0.0;
        true
    }

    /// Scroll a table block vertically/horizontally within its clamped bounds; returns `true` if
    /// the scroll offset actually moved (so trackpad scroll chains cleanly to the main feed at edges).
    pub fn scroll_table(
        &mut self,
        block_id: BlockId,
        dy: f32,
        dx: f32,
        max_y: f32,
        max_x: f32,
    ) -> bool {
        let Some(blk) = self.block_mut(block_id) else {
            return false;
        };
        let prev_y = blk.table_scroll_y;
        let prev_x = blk.table_scroll_x;
        if max_y > 0.0 {
            blk.table_scroll_y = (blk.table_scroll_y - dy).clamp(0.0, max_y);
        } else {
            blk.table_scroll_y = 0.0;
        }
        if max_x > 0.0 {
            blk.table_scroll_x = (blk.table_scroll_x - dx).clamp(0.0, max_x);
        } else {
            blk.table_scroll_x = 0.0;
        }
        (blk.table_scroll_y - prev_y).abs() > 0.05 || (blk.table_scroll_x - prev_x).abs() > 0.05
    }

    pub fn toggle_expand_cell(&mut self, block_id: BlockId, row: usize, col: usize) -> bool {
        if let Some(b) = self.block_mut(block_id) {
            b.toggle_cell_expanded(row, col);
            true
        } else {
            false
        }
    }

    /// Clear all non-pinned blocks on the active branch while preserving its live `EngineState`
    /// and keeping live pinned blocks (running inline terminals / alternate-screen TUIs, live
    /// `top` monitors, and in-flight async commands) intact.
    pub fn clear_active_branch(&mut self) {
        let mut retained: std::collections::HashSet<BlockId> = self
            .blocks
            .iter()
            .filter(|block| block.is_pinned_live())
            .map(|block| block.id)
            .collect();
        self.active_branch_mut().blocks.retain(|id| retained.contains(id));
        // Other branches share history, and fork previews still read the parent
        // block even after both branches have cleared their scrollback.
        for branch in &self.branches {
            if branch.id != self.active_branch {
                retained.extend(branch.blocks.iter().copied());
            }
            if let Some(id) = branch.parent_block {
                retained.insert(id);
            }
        }
        self.blocks.retain(|block| retained.contains(&block.id));
    }

    /// Return the `BlockId` of the currently running interactive terminal block on the active branch.
    pub fn active_running_terminal(&self) -> Option<BlockId> {
        let ids = &self.active_branch().blocks;
        for &id in ids.iter().rev() {
            if self.block(id).is_some_and(|b| matches!(b.body, BlockBody::Terminal { running: true, .. })) {
                return Some(id);
            }
        }
        None
    }

    /// Take the running PTY terminal out of block `id` so another pane's store can
    /// [`adopt_terminal`](Self::adopt_terminal) it. The block stays in this store's scrollback with
    /// `note` as its output (it no longer runs here). `None` when `id` is not a running terminal.
    pub fn take_running_terminal(&mut self, id: BlockId, note: &str) -> Option<HandedOffTerminal> {
        let blk = self.block_mut(id)?;
        if !matches!(blk.body, BlockBody::Terminal { running: true, .. }) {
            return None;
        }
        let body = core::mem::replace(
            &mut blk.body,
            BlockBody::StreamAndValue { lines: vec![note.to_owned()], value: Value::Nothing },
        );
        Some(HandedOffTerminal {
            source: blk.source.as_str().to_owned(),
            prompt_snapshot: blk.prompt_snapshot.clone(),
            state_before: blk.state_before.fork(),
            state_after: blk.state_after.fork(),
            started_ms: blk.started_ms,
            body,
        })
    }

    /// Append a terminal taken from another store as a new block on the active branch.
    pub fn adopt_terminal(&mut self, t: HandedOffTerminal) -> BlockId {
        self.record_block(
            t.source,
            t.prompt_snapshot,
            t.state_before,
            t.state_after,
            t.started_ms,
            0,
            0,
            t.body,
        )
    }

    /// True if block `id` is a running terminal currently showing its alternate screen.
    pub fn is_terminal_on_alternate_screen(&self, id: BlockId) -> bool {
        matches!(
            self.block(id),
            Some(Block { body: BlockBody::Terminal { term, running: true, .. }, .. })
                if term.active() == Which::Alternate
        )
    }

    /// True if the active running terminal has switched to the alternate screen (vim, htop, less).
    pub fn is_alternate_screen(&self) -> bool {
        let Some(id) = self.active_running_terminal() else {
            return false;
        };
        if let Some(Block { body: BlockBody::Terminal { term, running: true, .. }, .. }) =
            self.block(id)
        {
            term.active() == Which::Alternate
        } else {
            false
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Arc, BlockBody, BlockStore, EngineState, PromptInfo, RunWatch, Value};
    use blaze_vt::terminal::{Opts as VtOpts, Terminal};

    #[test]
    fn late_result_preserves_history_branch_and_newer_edits() {
        let alloc = blaze_own::testing::heap().alloc();
        let state = EngineState::new("/start", &[], alloc);
        let mut store = BlockStore::new(state.fork());
        let owner = store.active_branch_id();
        let run = Arc::new(RunWatch::new(std::time::Instant::now()));
        let id = store.record_block(
            "job".to_owned(), PromptInfo::from_cwd("/start", "/", 0, 0),
            state.fork(), state, 0, 0, 0,
            BlockBody::Running { label: "job".to_owned(), run: Arc::clone(&run) },
        );
        store.active_branch_mut().state.set_env("NEW", "kept");
        store.fork_active_branch(None);
        assert!(!store.finish_run(id, 17, 2_345_678, |s| s.set_env("RESULT", "done")));
        assert_eq!(store.active_state().last_exit, 0);
        assert_eq!(store.active_state().get_env("RESULT"), None);
        assert!(store.switch_branch(owner));
        assert_eq!(store.active_state().last_exit, 17);
        assert_eq!(store.active_state().get_env("NEW"), Some("kept"));
        assert_eq!(store.active_state().get_env("RESULT"), Some("done"));
        let Some(block) = store.block(id) else { panic!("finished block missing from history") };
        assert_eq!(block.state_after.get_env("NEW"), None);
        assert_eq!(block.state_after.last_exit, 17);
        assert_eq!(block.duration_ms, 2);
        assert_eq!(block.duration_ns, 2_345_678);
        drop(store);
        assert!(run.view(std::time::Instant::now()).cancelling);
    }

    #[test]
    fn clear_active_branch_preserves_pinned_live_blocks() -> Result<(), blaze_own::AllocFailure> {
        let alloc = blaze_own::testing::heap().alloc();
        let state = EngineState::new("/tmp", &[], alloc);
        let prompt = PromptInfo::from_cwd("/tmp", "/tmp", 0, 0);
        let mut store = BlockStore::new(state.fork());

        let done_id = store.record_block(
            "echo hi".to_owned(),
            prompt.clone(),
            state.fork(),
            state.fork(),
            0,
            1,
            0,
            BlockBody::Value(Value::Int(42)),
        );
        let exited_pty = store.record_block(
            "vim old".to_owned(),
            prompt.clone(),
            state.fork(),
            state.fork(),
            0,
            2,
            0,
            BlockBody::Terminal {
                term: Terminal::new_in(VtOpts::new(80, 24, 1 << 16), alloc)?,
                running: false,
                exit_code: Some(0),
                pid: None,
            },
        );
        let live_pty = store.record_block(
            "claude".to_owned(),
            prompt.clone(),
            state.fork(),
            state.fork(),
            0,
            0,
            0,
            BlockBody::Terminal {
                term: Terminal::new_in(VtOpts::new(80, 24, 1 << 16), alloc)?,
                running: true,
                exit_code: None,
                pid: Some(4242),
            },
        );
        let live_job = store.record_block(
            "sleep 10".to_owned(),
            prompt,
            state.fork(),
            state,
            0,
            0,
            0,
            BlockBody::Running {
                label: "sleep 10".to_owned(),
                run: Arc::new(crate::host::RunWatch::new(std::time::Instant::now())),
            },
        );
        assert_eq!(store.active_branch().blocks, vec![done_id, exited_pty, live_pty, live_job]);

        store.clear_active_branch();
        assert_eq!(store.active_branch().blocks, vec![live_pty, live_job]);
        assert!(store.block(done_id).is_none());
        assert!(store.block(exited_pty).is_none());
        assert_eq!(store.active_blocks().len(), 2);
        Ok(())
    }

    #[test]
    fn clear_releases_shared_history_only_after_last_use() {
        let alloc = blaze_own::testing::heap().alloc();
        let state = EngineState::new("/tmp", &[], alloc);
        let mut store = BlockStore::new(state.fork());
        let main = store.active_branch_id();
        for n in 1_i64..=2 {
            store.record_block(
                n.to_string(),
                PromptInfo::from_cwd("/tmp", "/tmp", 0, 0),
                state.fork(),
                state.fork(),
                0,
                1,
                0,
                BlockBody::Value(Value::Int(n)),
            );
        }
        let shared = store.active_branch().blocks[0];
        let origin = store.active_branch().blocks[1];
        store.fork_active_branch(None);
        store.clear_active_branch();
        assert!(store.switch_branch(main));
        assert_eq!(store.active_blocks().len(), 2);
        store.clear_active_branch();
        assert!(store.block(shared).is_none());
        assert!(store.block(origin).is_some());
    }
}
