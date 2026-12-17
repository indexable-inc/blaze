//! `blaze store` & `store.usage(...)` — first-class `dust`-style Blaze storage visualizer.
//!
//! One pure sans-IO core powering:
//! - Interactive TTY `blaze store` and `blaze repl` (`store.usage(...)`): inverted bottom-up
//!   `dust`-style Unicode tree with right-aligned sizes, nested shaded proportional bars (`█` live,
//!   `▓` reclaimable, `▒`/`░` parent slice), right-aligned percentages, and responsive width clamping.
//! - Non-TTY pipes, `blaze eval`, and `blaze mcp` (`blaze_eval`): pure compact `blaze-tab` rows
//!   (`path`, `kind`, `bytes`, `human`, `pct`, `records`, `reclaimable_bytes`) with zero ANSI and
//!   zero box-drawing chrome, composable with `.where(...)` / `.sort_by_desc(...)`.
//! - `blaze store --json`: deterministic structured JSON report.
//!
//! Store inspection is 100% read-only: it never acquires `flock`, never writes files, and never
//! maps or reads full segment payloads (reading only 128 B headers, 48 B footers, compact 48 B
//! index entries, and bounded 8 B magic peeks for `ReservedTag::Drive` classification).

use core::fmt::Write as _;

use blaze_cas::plain::{self, Entry, PlaceName, ENTRY, FOOTER, HEADER};
use blaze_cli_spec::blaze_app::BLAZE_APP;
use blaze_build_script::guarded::GuardedVec;
use blaze_drive::Kind as DriveKind;
use blaze_keyed::kind::{self as keyed_kind, Kind as _, ReservedTag, Tag as KeyedTag};
use blaze_own::{Alloc, Erased, Heap, String, Vec};
use bstd::int::Cast;
use blaze_report::frame::{Background, Caps, Choice, Colour};
use blaze_report::palette::{Depth, Ground, Token, sgr};
use bstd::Cx;
use bstd::args::Args;
use bstd::cli::{ParseOutcome, parse_in};
use bstd::data::{Int, Map, Value};
use bstd::entry::Status;
use bstd::env::Env;
use bstd::fs::{Dir, Entries, EntryKind, Fs, FsKind, ReadOnly};
use bstd::mem::Bytes;
use bstd::out::Out;
use bstd::path::Path;

use crate::CliError;
use crate::store::HomeRoot;
use crate::store::plain_place::{STORE_DIR, STORE_ROOT};

/// Default tree depth (`-d`).
pub(crate) const DEFAULT_DEPTH: usize = 2;
/// Default maximum visible rows (`--top`) before folding tail into `(other)`.
pub(crate) const DEFAULT_TOP: usize = 24;
/// Default terminal width when stdout is not attached to a sized TTY.
const DEFAULT_WIDTH: usize = 100;
/// Minimum terminal width supported before clamping hard.
const MIN_WIDTH: usize = 40;
/// Bounded filesystem scan limits (Rule 18 bounded work).
const MAX_SCAN_DEPTH: usize = 16;
const MAX_SCAN_ENTRIES: usize = 200_000;
/// Bounded 8-byte payload magic peeks across all `ReservedTag::Drive` records so even a 50 GiB
/// store finishes in tens of milliseconds.
const MAX_DRIVE_PROBES: usize = 1024;
const MAX_DRIVE_PROBES_PER_SEGMENT: usize = 64;
/// Grouping mode for `blaze store --by <hybrid|kind|path|crate>`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum StoreUsageBy {
    Hybrid,
    Kind,
    Path,
    Crate,
}

impl StoreUsageBy {
    pub(crate) fn parse(raw: &str) -> Option<Self> {
        match raw {
            "hybrid" => Some(Self::Hybrid),
            "kind" => Some(Self::Kind),
            "path" => Some(Self::Path),
            "crate" => Some(Self::Crate),
            _ => None,
        }
    }

    pub(crate) const fn as_str(self) -> &'static str {
        match self {
            Self::Hybrid => "hybrid",
            Self::Kind => "kind",
            Self::Path => "path",
            Self::Crate => "crate",
        }
    }
}

/// Options controlling tree aggregation, depth collapsing, and top-N folding.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct UsageOptions {
    pub depth: usize,
    pub top: usize,
    pub by: StoreUsageBy,
}

impl Default for UsageOptions {
    fn default() -> Self {
        Self { depth: DEFAULT_DEPTH, top: DEFAULT_TOP, by: StoreUsageBy::Hybrid }
    }
}

/// Semantic visual category of a [`UsageNode`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum NodeKind {
    Root,
    Dir,
    Store,
    RecordKind,
    Reclaimable,
    File,
    Other,
}

/// Hierarchical storage usage tree node (pure sans-IO, zero stored global allocator).
pub(crate) struct UsageNode<'a> {
    pub name: String<Alloc<'a>>,
    pub path: String<Alloc<'a>>,
    pub kind_label: String<Alloc<'a>>,
    pub node_kind: NodeKind,
    pub bytes: u64,
    pub records: u64,
    pub reclaimable_bytes: u64,
    pub children: GuardedVec<'a, UsageNode<'a>>,
}

impl<'a> UsageNode<'a> {
    pub(crate) fn new(
        name: &str,
        path: &str,
        kind_label: &str,
        node_kind: NodeKind,
        bytes: u64,
        records: u64,
        reclaimable_bytes: u64,
        alloc: Alloc<'a>,
    ) -> Self {
        Self {
            name: String::from_str_in(name, alloc),
            path: String::from_str_in(path, alloc),
            kind_label: String::from_str_in(kind_label, alloc),
            node_kind,
            bytes,
            records,
            reclaimable_bytes,
            children: GuardedVec::new_in(alloc),
        }
    }

    pub(crate) fn push_child(&mut self, child: UsageNode<'a>) {
        self.children.push(child);
    }

    /// Recompute inclusive `bytes`, `records`, and `reclaimable_bytes` bottom-up from children
    /// (preserving leaf values on nodes with no children).
    pub(crate) fn rollup(&mut self) {
        if self.children.is_empty() {
            return;
        }
        let (mut bytes, mut records, mut reclaimable) = (0u64, 0u64, 0u64);
        for child in self.children.iter_mut() {
            child.rollup();
            bytes = bytes.saturating_add(child.bytes);
            records = records.saturating_add(child.records);
            reclaimable = reclaimable.saturating_add(child.reclaimable_bytes);
        }
        self.bytes = self.bytes.max(bytes);
        self.records = self.records.max(records);
        self.reclaimable_bytes = self.reclaimable_bytes.max(reclaimable);
    }

    /// Sort all children ascending by `(bytes, name)` so the largest sibling lands closest to its
    /// parent in `dust`'s inverted bottom-up tree.
    pub(crate) fn sort_ascending(&mut self) {
        for child in self.children.iter_mut() {
            child.sort_ascending();
        }
        self.children.sort_unstable_by(|a, b| {
            a.bytes
                .cmp(&b.bytes)
                .then_with(|| a.name.as_str().cmp(b.name.as_str()))
        });
    }

    /// Collapse all subtrees deeper than `max_depth` cleanly into their parent node.
    pub(crate) fn collapse_to_depth(&mut self, max_depth: usize) {
        fn recurse(node: &mut UsageNode<'_>, depth: usize, max_depth: usize) {
            if depth >= max_depth {
                node.children.clear();
                return;
            }
            for child in node.children.iter_mut() {
                recurse(child, depth + 1, max_depth);
            }
        }
        recurse(self, 0, max_depth);
    }

    /// Total number of nodes in this subtree (including `self`).
    pub(crate) fn node_count(&self) -> usize {
        let mut total = 1usize;
        for child in self.children.iter() {
            total += child.node_count();
        }
        total
    }
}

/// Complete read-only usage snapshot of `$BLAZE_HOME` and its active store.
pub(crate) struct UsageTree<'a> {
    pub root: UsageNode<'a>,
    pub active_store_format: Option<String<Alloc<'a>>>,
    pub active_segments: u64,
    pub retired_segments: u64,
    pub other_form_bytes: u64,
}

impl<'a> UsageTree<'a> {
    /// Apply `depth` collapsing, `top` row pruning (folding tail into `(other)`), and ascending
    /// bottom-up sorting.
    pub(crate) fn finalize(&mut self, opts: UsageOptions, alloc: Alloc<'a>) {
        self.root.collapse_to_depth(opts.depth);
        prune_to_top(&mut self.root, opts.top.max(1), alloc);
        self.root.sort_ascending();
    }
}

/// One flattened tabular row for `blaze-tab`, `--json`, and `blaze-repl::TableValue`.
pub(crate) struct UsageRow<'a> {
    pub path: String<Alloc<'a>>,
    pub kind: String<Alloc<'a>>,
    pub bytes: u64,
    pub human: String<Alloc<'a>>,
    pub pct: u64,
    pub records: u64,
    pub reclaimable_bytes: u64,
}

// ---------------------------------------------------------------------------
// Top-N pruning with exact byte conservation into `(other)`
// ---------------------------------------------------------------------------

/// Prune `root` so its total visible node count is at most `max_rows` (`>= 1`), keeping the
/// largest nodes first and folding dropped siblings into a single `(other)` leaf under their
/// parent whenever budget allows, without losing a single byte from parent totals.
pub(crate) fn prune_to_top<'a>(root: &mut UsageNode<'a>, max_rows: usize, alloc: Alloc<'a>) {
    let limit = max_rows.max(1);
    if root.node_count() <= limit {
        return;
    }
    if limit == 1 {
        root.children.clear();
        return;
    }

    // Assign stable pre-order node IDs so we can select kept nodes without raw pointers.
    struct FlatEntry {
        parent: Option<usize>,
        bytes: u64,
        child_count: usize,
        path_order: usize,
    }
    let mut flat = GuardedVec::new_in(alloc);
    fn collect_flat(
        node: &UsageNode<'_>,
        parent: Option<usize>,
        out: &mut GuardedVec<'_, FlatEntry>,
    ) {
        let id = out.len();
        out.push(FlatEntry {
            parent,
            bytes: node.bytes,
            child_count: node.children.len(),
            path_order: id,
        });
        for child in node.children.iter() {
            collect_flat(child, Some(id), out);
        }
    }
    collect_flat(root, None, &mut flat);

    let n = flat.len();
    let mut kept = GuardedVec::new_in(alloc);
    kept.resize(n, false);
    kept[0] = true;

    let mut kept_children_of = GuardedVec::new_in(alloc);
    kept_children_of.resize(n, 0usize);

    let mut used_rows = 1usize;

    // Frontier of unkept children of already-kept parents.
    loop {
        if used_rows >= limit {
            break;
        }
        let mut best_id: Option<(usize, usize)> = None;
        for id in 1..n {
            if kept[id] {
                continue;
            }
            let Some(p) = flat[id].parent else { continue };
            if !kept[p] {
                continue;
            }
            let better = match best_id {
                None => true,
                Some((prev, _)) => {
                    flat[id].bytes > flat[prev].bytes
                        || (flat[id].bytes == flat[prev].bytes
                            && flat[id].path_order < flat[prev].path_order)
                }
            };
            if better {
                best_id = Some((id, p));
            }
        }
        let Some((chosen, parent)) = best_id else { break };
        let already_kept = kept_children_of[parent];
        let total_siblings = flat[parent].child_count;
        // Keeping the first child of a parent that has >= 2 siblings reserves 1 extra row for a
        // potential `(other)` summary unless we later keep all remaining siblings (which frees the
        // `(other)` slot!).
        let delta = if total_siblings <= 1 {
            1usize
        } else if already_kept == 0 {
            // 1 for `chosen` + 1 reserved for `(other)`
            2
        } else if already_kept + 1 == total_siblings {
            // Keeping the very last sibling eliminates the `(other)` slot -> net 0 extra rows!
            0
        } else {
            1
        };

        if delta > limit - used_rows {
            // If we only had 1 slot left and this parent has 0 kept children, skip expanding this
            // parent further unless there is another candidate with delta <= limit - used_rows.
            // Check if any zero-delta or 1-delta candidate exists.
            let remaining = limit - used_rows;
            let mut alt: Option<(usize, usize, usize)> = None;
            for id in 1..n {
                if kept[id] {
                    continue;
                }
                let Some(p) = flat[id].parent else { continue };
                if !kept[p] {
                    continue;
                }
                let ak = kept_children_of[p];
                let ts = flat[p].child_count;
                let d: usize = if ts <= 1 {
                    1
                } else if ak == 0 {
                    2
                } else if ak + 1 == ts {
                    0
                } else {
                    1
                };
                if d <= remaining {
                    let better = match alt {
                        None => true,
                        Some((prev, _, _)) => flat[id].bytes > flat[prev].bytes,
                    };
                    if better {
                        alt = Some((id, p, d));
                    }
                }
            }
            let Some((alt_id, ap, d)) = alt else { break };
            kept[alt_id] = true;
            kept_children_of[ap] += 1;
            used_rows += d;
            continue;
        }

        kept[chosen] = true;
        kept_children_of[parent] += 1;
        if delta > 0 {
            used_rows += delta;
        }
    }

    // Never emit `(1 other)` when the sole remaining unkept sibling fits in that exact same row
    // at zero extra row cost (`delta == 0`).
    for id in 1..n {
        let Some(p) = flat[id].parent else { continue };
        if !kept[id] && kept[p]
            && flat[p].child_count > 1
            && kept_children_of[p] + 1 == flat[p].child_count
        {
            kept[id] = true;
            kept_children_of[p] += 1;
        }
    }

    // Rebuild tree keeping selected nodes and folding unkept siblings into `(other)`.
    fn rebuild<'a>(
        node: &mut UsageNode<'a>,
        cursor: &mut usize,
        kept: &[bool],
        alloc: Alloc<'a>,
    ) {
        let my_id = *cursor;
        *cursor += 1;
        let _ = my_id;
        let old_children = core::mem::replace(&mut node.children, GuardedVec::new_in(alloc));
        let mut new_children = GuardedVec::new_in(alloc);
        let mut other_bytes = 0u64;
        let mut other_records = 0u64;
        let mut other_reclaimable = 0u64;
        let mut other_count = 0usize;

        for mut child in old_children {
            let child_id = *cursor;
            if kept[child_id] {
                rebuild(&mut child, cursor, kept, alloc);
                new_children.push(child);
            } else {
                // Advance cursor past skipped subtree.
                *cursor += child.node_count();
                other_bytes = other_bytes.saturating_add(child.bytes);
                other_records = other_records.saturating_add(child.records);
                other_reclaimable = other_reclaimable.saturating_add(child.reclaimable_bytes);
                other_count += 1;
            }
        }

        if other_count > 0 && !new_children.is_empty() {
            let mut other_path = String::new_in(alloc);
            if node.node_kind == NodeKind::Root {
                other_path.push_str("(other)");
            } else {
                other_path.push_str(node.path.as_str());
                other_path.push_str("/(other)");
            }
            let mut label = String::new_in(alloc);
            let _ = write!(label, "({other_count} other)");
            new_children.push(UsageNode {
                name: label,
                path: other_path,
                kind_label: String::from_str_in("other", alloc),
                node_kind: NodeKind::Other,
                bytes: other_bytes,
                records: other_records,
                reclaimable_bytes: other_reclaimable,
                children: GuardedVec::new_in(alloc),
            });
        }

        node.children = new_children;
    }

    let mut cursor = 0usize;
    rebuild(root, &mut cursor, &kept, alloc);
}

// ---------------------------------------------------------------------------
// Compact `dust`-style byte formatting (`4.0K`, `8.0K`, `32M`, `1.8G`)
// ---------------------------------------------------------------------------

/// Format a byte count into `dust`'s crisp compact units (`0B`, `4.0K`, `8.0K`, `32M`, `1.8G`).
pub(crate) fn fmt_dust_size_in<'a>(bytes: u64, alloc: Alloc<'a>) -> String<Alloc<'a>> {
    const KIB: u64 = 1024;
    const MIB: u64 = 1024 * KIB;
    const GIB: u64 = 1024 * MIB;
    const TIB: u64 = 1024 * GIB;

    let mut out = String::with_capacity_in(8, alloc);
    if bytes < KIB {
        let _ = write!(out, "{bytes}B");
    } else if bytes < MIB {
        let v = crate::metric(bytes) / crate::metric(KIB);
        if v < 9.95 {
            let _ = write!(out, "{v:.1}K");
        } else {
            let _ = write!(out, "{v:.0}K");
        }
    } else if bytes < GIB {
        let v = crate::metric(bytes) / crate::metric(MIB);
        if v < 9.95 {
            let _ = write!(out, "{v:.1}M");
        } else {
            let _ = write!(out, "{v:.0}M");
        }
    } else if bytes < TIB {
        let v = crate::metric(bytes) / crate::metric(GIB);
        if v < 9.95 {
            let _ = write!(out, "{v:.1}G");
        } else {
            let _ = write!(out, "{v:.0}G");
        }
    } else {
        let v = crate::metric(bytes) / crate::metric(TIB);
        let _ = write!(out, "{v:.1}T");
    }
    out
}

/// Compute rounded integer percentage (`0..=100`), returning `100` for root when `total == 0`
/// and `0` otherwise.
fn calc_pct(bytes: u64, total: u64, is_root: bool) -> u64 {
    if total == 0 {
        return if is_root { 100 } else { 0 };
    }
    let num = u128::from(bytes).saturating_mul(100);
    let den = u128::from(total);
    let rounded = (num + den / 2) / den;
    Cast::<u128, u64>::saturate(rounded).min(100)
}

// ---------------------------------------------------------------------------
// Exact `dust`-Style Inverted Shaded-Bar TTY Renderer
// ---------------------------------------------------------------------------

struct PaintStyle {
    depth: Depth,
    ground: Ground,
}

impl PaintStyle {
    fn from_caps(caps: Caps) -> Self {
        Self {
            depth: match caps.colour {
                Colour::None => Depth::None,
                Colour::Ansi16 => Depth::Ansi16,
                Colour::Ansi256 => Depth::Ansi256,
                Colour::True => Depth::True,
            },
            ground: if caps.background == Background::Light { Ground::Light } else { Ground::Dark },
        }
    }

    fn push_styled(&self, out: &mut String<Alloc<'_>>, token: Token, text: &str) {
        let code = sgr(token, self.depth, self.ground);
        if code.is_empty() {
            out.push_str(text);
        } else {
            out.push_str("\x1b[");
            out.push_str(code);
            out.push('m');
            out.push_str(text);
            out.push_str("\x1b[0m");
        }
    }

    fn push_repeated_styled(&self, out: &mut String<Alloc<'_>>, token: Token, ch: char, count: usize) {
        if count == 0 {
            return;
        }
        let code = sgr(token, self.depth, self.ground);
        if !code.is_empty() {
            out.push_str("\x1b[");
            out.push_str(code);
            out.push('m');
        }
        for _ in 0..count {
            out.push(ch);
        }
        if !code.is_empty() {
            out.push_str("\x1b[0m");
        }
    }
}

struct RenderedRow<'n, 'a> {
    node: &'n UsageNode<'a>,
    depth: usize,
    parent_bytes: u64,
    size_str: String<Alloc<'a>>,
    prefix: String<Alloc<'a>>,
    prefix_cols: usize,
    name_cols: usize,
}

/// Truncate `text` to at most `max_cols` display columns (UTF-8 & char-width safe), appending an
/// ellipsis (`…` or `...`) when shortened. Returns `(rendered, display_cols)`.
fn truncate_cols<'a>(
    text: &str,
    max_cols: usize,
    unicode: bool,
    alloc: Alloc<'a>,
) -> (String<Alloc<'a>>, usize) {
    let total_cols = text.chars().count();
    if total_cols <= max_cols {
        return (String::from_str_in(text, alloc), total_cols);
    }
    let ellipsis = if unicode { "…" } else { "..." };
    let ell_cols = ellipsis.chars().count();
    let mut out = String::with_capacity_in(max_cols + 3, alloc);
    if max_cols <= ell_cols {
        for ch in ellipsis.chars().take(max_cols) {
            out.push(ch);
        }
        return (out, max_cols);
    }
    let keep = max_cols - ell_cols;
    for ch in text.chars().take(keep) {
        out.push(ch);
    }
    out.push_str(ellipsis);
    (out, max_cols)
}

/// Render `tree` as an exact `dust`-style inverted bottom-up tree with nested proportional shaded
/// bars, right-aligned sizes, right-aligned percentages, and strict terminal-width clamping.
///
/// - When `caps.colour == Colour::None`, emits ZERO ANSI escapes.
/// - When `!caps.unicode`, falls back cleanly to crisp ASCII connectors and bar characters.
pub(crate) fn render_dust_tree<'a>(
    tree: &UsageTree<'a>,
    caps: Caps,
    alloc: Alloc<'a>,
) -> String<Alloc<'a>> {
    let paint = PaintStyle::from_caps(caps);
    let unicode = caps.unicode;
    let total_width = if caps.width == 0 {
        DEFAULT_WIDTH
    } else {
        usize::from(caps.width).max(MIN_WIDTH)
    };
    let total_bytes = tree.root.bytes;

    // 1. Walk tree in exact `dust` inverted bottom-up order (children above parent, smallest at
    //    top, largest right above parent, root `100%` on the very bottom row).
    let mut rows = GuardedVec::new_in(alloc);
    let mut ancestors = GuardedVec::new_in(alloc);

    #[expect(clippy::too_many_arguments, reason = "pure bottom-up tree layout walker")]
    fn walk<'n, 'a>(
        node: &'n UsageNode<'a>,
        depth: usize,
        sibling_idx: usize,
        parent_bytes: u64,
        ancestors: &mut GuardedVec<'a, bool>,
        unicode: bool,
        alloc: Alloc<'a>,
        rows: &mut GuardedVec<'a, RenderedRow<'n, 'a>>,
    ) {
        // Emit children ABOVE this node first.
        if !node.children.is_empty() {
            if depth >= 1 {
                // At ancestor level `depth - 1`, an earlier sibling (`sibling_idx > 0`) means the
                // vertical rail is ALREADY open above `node`'s children.
                ancestors.push(sibling_idx > 0);
            }
            for (idx, child) in node.children.iter().enumerate() {
                walk(child, depth + 1, idx, node.bytes, ancestors, unicode, alloc, rows);
            }
            if depth >= 1 {
                let _ = ancestors.pop();
            }
        }

        let mut prefix = String::new_in(alloc);
        let mut prefix_cols = 0usize;
        if depth == 0 {
            let root_conn = if unicode { "└── " } else { "`-- " };
            prefix.push_str(root_conn);
            prefix_cols += 4;
        } else {
            for &has_rail in ancestors.iter() {
                if has_rail {
                    prefix.push_str(if unicode { "│ " } else { "| " });
                } else {
                    prefix.push_str("  ");
                }
                prefix_cols += 2;
            }
            let has_children = !node.children.is_empty();
            let conn = match (unicode, sibling_idx == 0, has_children) {
                (true, true, false) => "┌── ",
                (true, true, true) => "┌─┴ ",
                (true, false, false) => "├── ",
                (true, false, true) => "├─┴ ",
                (false, true, false) => "+-- ",
                (false, true, true) => "+-+ ",
                (false, false, false) => "|-- ",
                (false, false, true) => "|-+ ",
            };
            prefix.push_str(conn);
            prefix_cols += 4;
        }

        let size_str = fmt_dust_size_in(node.bytes, alloc);
        let name_cols = node.name.as_str().chars().count();
        rows.push(RenderedRow {
            node,
            depth,
            parent_bytes,
            size_str,
            prefix,
            prefix_cols,
            name_cols,
        });
    }

    walk(&tree.root, 0, 0, tree.root.bytes, &mut ancestors, unicode, alloc, &mut rows);

    // 2. Compute exact responsive column widths so NO row ever overflows `total_width`.
    // Row geometry:
    //   [size_col] ' ' [tree_col] " │" [bar_col] "│ " [pct: 4 cols "100%"]
    // Fixed chrome = 1 + 2 + 2 + 4 = 9 cols.
    const FIXED_CHROME: usize = 9;
    let size_col_w = rows
        .iter()
        .map(|r| r.size_str.len())
        .max()
        .unwrap_or(4)
        .max(4);
    let natural_tree_w = rows
        .iter()
        .map(|r| r.prefix_cols + r.name_cols)
        .max()
        .unwrap_or(12);
    let min_bar_w = if total_width >= 56 { 14 } else { 6 };
    let max_tree_w = total_width
        .saturating_sub(size_col_w + FIXED_CHROME + min_bar_w)
        .max(12);
    let tree_col_w = natural_tree_w.min(max_tree_w);
    let bar_w = total_width.saturating_sub(size_col_w + FIXED_CHROME + tree_col_w);

    let rail = if unicode { "│" } else { "|" };
    let ch_live = if unicode { '█' } else { '#' };
    let ch_reclaim = if unicode { '▓' } else { '=' };

    let mut out = String::with_capacity_in(rows.len() * (total_width + 32), alloc);

    for row in rows.iter() {
        let is_root = row.depth == 0;
        let pct = calc_pct(row.node.bytes, total_bytes, is_root);

        // Left column: right-aligned size with warm semantic accent.
        let size_pad = size_col_w.saturating_sub(row.size_str.len());
        for _ in 0..size_pad {
            out.push(' ');
        }
        let size_token = if row.node.node_kind == NodeKind::Reclaimable || pct >= 10 {
            Token::Warning
        } else if pct >= 1 {
            Token::Code
        } else {
            Token::Dim
        };
        paint.push_styled(&mut out, size_token, row.size_str.as_str());
        out.push(' ');

        // Middle-left column: inverted tree connector + styled label (clamped to `tree_col_w`).
        if row.prefix_cols >= tree_col_w {
            let (shown_prefix, shown_prefix_cols) =
                truncate_cols(row.prefix.as_str(), tree_col_w, unicode, alloc);
            paint.push_styled(&mut out, Token::Dim, shown_prefix.as_str());
            let tree_pad = tree_col_w.saturating_sub(shown_prefix_cols);
            for _ in 0..tree_pad {
                out.push(' ');
            }
        } else {
            paint.push_styled(&mut out, Token::Dim, row.prefix.as_str());
            let avail_name = tree_col_w.saturating_sub(row.prefix_cols);
            let (shown_name, shown_cols) =
                truncate_cols(row.node.name.as_str(), avail_name, unicode, alloc);
            let name_token = match row.node.node_kind {
                NodeKind::Root | NodeKind::Store => Some(Token::Emphasis),
                NodeKind::Dir => Some(Token::Path),
                NodeKind::RecordKind => Some(Token::Running),
                NodeKind::Reclaimable => Some(Token::Warning),
                NodeKind::Other => Some(Token::Dim),
                NodeKind::File => None,
            };
            if let Some(tok) = name_token {
                paint.push_styled(&mut out, tok, shown_name.as_str());
            } else {
                out.push_str(shown_name.as_str());
            }
            let tree_pad = tree_col_w.saturating_sub(row.prefix_cols + shown_cols);
            for _ in 0..tree_pad {
                out.push(' ');
            }
        }

        // Middle-right column: `│` + nested shaded bar chart (`█` live, `▓` reclaimable, `▒`/`░` parent).
        out.push(' ');
        paint.push_styled(&mut out, Token::Dim, rail);

        if bar_w > 0 {
            let own_cols = proportional_cols(row.node.bytes, total_bytes, bar_w, is_root);
            let parent_cols = if is_root {
                own_cols
            } else {
                proportional_cols(row.parent_bytes, total_bytes, bar_w, false).max(own_cols)
            };

            if row.node.node_kind == NodeKind::Reclaimable {
                paint.push_repeated_styled(&mut out, Token::Warning, ch_reclaim, own_cols);
            } else if row.node.reclaimable_bytes > 0 && row.node.bytes > 0 && own_cols > 0 {
                let mut reclaim_cols =
                    proportional_cols(row.node.reclaimable_bytes, total_bytes, bar_w, false)
                        .min(own_cols);
                if reclaim_cols == 0 {
                    reclaim_cols = 1;
                }
                let live_cols = own_cols.saturating_sub(reclaim_cols);
                paint.push_repeated_styled(&mut out, Token::Path, ch_live, live_cols);
                paint.push_repeated_styled(&mut out, Token::Warning, ch_reclaim, reclaim_cols);
            } else {
                let bar_tok = match row.node.node_kind {
                    NodeKind::Other => Token::Dim,
                    NodeKind::RecordKind => Token::Running,
                    NodeKind::Root | NodeKind::Dir | NodeKind::Store | NodeKind::Reclaimable | NodeKind::File => Token::Path,
                };
                paint.push_repeated_styled(&mut out, bar_tok, ch_live, own_cols);
            }

            let shade_cols = parent_cols.saturating_sub(own_cols);
            let shade_ch = match (unicode, row.depth) {
                (true, 0..=2) => '▒',
                (true, _) => '░',
                (false, 0..=2) => '-',
                (false, _) => '.',
            };
            paint.push_repeated_styled(&mut out, Token::Dim, shade_ch, shade_cols);

            let empty_cols = bar_w.saturating_sub(parent_cols);
            for _ in 0..empty_cols {
                out.push(' ');
            }
        }

        // Right column: `│` + right-aligned percentage.
        paint.push_styled(&mut out, Token::Dim, rail);
        out.push(' ');
        let mut pct_buf = String::with_capacity_in(5, alloc);
        let _ = write!(pct_buf, "{pct:>3}%");
        let pct_tok = if is_root || pct >= 25 {
            Some(Token::Emphasis)
        } else if pct < 5 {
            Some(Token::Dim)
        } else {
            None
        };
        if let Some(tok) = pct_tok {
            paint.push_styled(&mut out, tok, pct_buf.as_str());
        } else {
            out.push_str(pct_buf.as_str());
        }
        out.push('\n');
    }

    // Subtle footer hint when reclaimable bytes exist (zero raw backticks in colored TTY).
    if tree.root.reclaimable_bytes > 0 {
        let rec_human = fmt_dust_size_in(tree.root.reclaimable_bytes, alloc);
        out.push_str("  ");
        paint.push_styled(&mut out, Token::Warning, rec_human.as_str());
        paint.push_styled(&mut out, Token::Dim, " reclaimable");
        if tree.retired_segments > 0 {
            let mut seg_note = String::new_in(alloc);
            let _ = write!(seg_note, " ({} retired segments)", tree.retired_segments);
            paint.push_styled(&mut out, Token::Dim, seg_note.as_str());
        }
        paint.push_styled(&mut out, Token::Dim, " · run ");
        paint.push_styled(&mut out, Token::Command, "blaze gc");
        paint.push_styled(&mut out, Token::Dim, " to compact\n");
    }

    out
}

fn proportional_cols(bytes: u64, total: u64, bar_w: usize, is_root: bool) -> usize {
    if bar_w == 0 {
        return 0;
    }
    if total == 0 {
        return if is_root { bar_w } else { 0 };
    }
    if bytes == 0 {
        return 0;
    }
    let num = u128::from(bytes).saturating_mul(Cast::<usize, u128>::widen(bar_w));
    let den = u128::from(total);
    usize::try_from(num.saturating_add(den / 2) / den).unwrap_or(bar_w).min(bar_w)
}

// ---------------------------------------------------------------------------
// Flattened Typed Rows, `blaze-tab`, `--json`, and `blaze-repl::TableValue`
// ---------------------------------------------------------------------------

/// Flatten visible nodes of `tree` into typed rows sorted root-first, then descending by `(bytes, path)`.
fn flatten_rows<'a>(tree: &UsageTree<'a>, alloc: Alloc<'a>) -> GuardedVec<'a, UsageRow<'a>> {
    let total = tree.root.bytes;
    let mut rows = GuardedVec::new_in(alloc);

    fn visit<'a>(
        node: &UsageNode<'a>,
        total: u64,
        is_root: bool,
        alloc: Alloc<'a>,
        out: &mut GuardedVec<'a, UsageRow<'a>>,
    ) {
        out.push(UsageRow {
            path: String::from_str_in(node.path.as_str(), alloc),
            kind: String::from_str_in(node.kind_label.as_str(), alloc),
            bytes: node.bytes,
            human: fmt_dust_size_in(node.bytes, alloc),
            pct: calc_pct(node.bytes, total, is_root),
            records: node.records,
            reclaimable_bytes: node.reclaimable_bytes,
        });
        for child in node.children.iter() {
            visit(child, total, false, alloc, out);
        }
    }

    visit(&tree.root, total, true, alloc, &mut rows);
    if let Some((_, rest)) = rows.split_first_mut() {
        // Keep root at index 0; sort remaining rows descending by bytes, then path ascending.
        rest.sort_unstable_by(|a, b| {
            b.bytes
                .cmp(&a.bytes)
                .then_with(|| a.path.as_str().cmp(b.path.as_str()))
        });
    }
    rows
}

fn rows_to_data_value<'a>(rows: &[UsageRow<'_>], alloc: Alloc<'a>) -> Value<Alloc<'a>> {
    let mut list = Vec::with_capacity_in(rows.len(), alloc);
    for r in rows {
        let mut map = Map::with_capacity_in(7, alloc);
        let _ = map.insert(String::from_str_in("path", alloc), Value::Text(String::from_str_in(r.path.as_str(), alloc)));
        let _ = map.insert(String::from_str_in("kind", alloc), Value::Text(String::from_str_in(r.kind.as_str(), alloc)));
        let _ = map.insert(String::from_str_in("bytes", alloc), Value::Int(Int::from_u64(r.bytes)));
        let _ = map.insert(String::from_str_in("human", alloc), Value::Text(String::from_str_in(r.human.as_str(), alloc)));
        let _ = map.insert(String::from_str_in("pct", alloc), Value::Int(Int::from_u64(r.pct)));
        let _ = map.insert(String::from_str_in("records", alloc), Value::Int(Int::from_u64(r.records)));
        let _ = map.insert(
            String::from_str_in("reclaimable_bytes", alloc),
            Value::Int(Int::from_u64(r.reclaimable_bytes)),
        );
        list.push(Value::Map(map));
    }
    Value::List(list)
}

/// Render `tree` as pure compact `blaze-tab` (ZERO ANSI escapes, ZERO box-drawing chrome).
pub(crate) fn render_tab<'a>(tree: &UsageTree<'a>, alloc: Alloc<'a>) -> Result<String<Alloc<'a>>, CliError> {
    let rows = flatten_rows(tree, alloc);
    let val = rows_to_data_value(rows.as_slice(), alloc);
    let opts = bstd::tab::WriteOptions {
        keys: bstd::tab::KeyOrder::Insertion,
        ..bstd::tab::WriteOptions::COMPACT
    };
    bstd::tab::write_with(&val, opts, alloc)
        .map_err(|_| CliError::Text { what: "blaze store: could not encode blaze-tab output" })
}

/// Render `tree` as deterministic compact JSON (`blaze store --json`).
pub(crate) fn render_json<'a>(
    tree: &UsageTree<'a>,
    opts: UsageOptions,
    alloc: Alloc<'a>,
) -> Result<String<Alloc<'a>>, CliError> {
    let rows = flatten_rows(tree, alloc);
    let mut root_map = Map::with_capacity_in(10, alloc);
    let _ = root_map.insert(
        String::from_str_in("root", alloc),
        Value::Text(String::from_str_in(tree.root.path.as_str(), alloc)),
    );
    let _ = root_map.insert(
        String::from_str_in("total_bytes", alloc),
        Value::Int(Int::from_u64(tree.root.bytes)),
    );
    let _ = root_map.insert(
        String::from_str_in("total_human", alloc),
        Value::Text(fmt_dust_size_in(tree.root.bytes, alloc)),
    );
    let _ = root_map.insert(
        String::from_str_in("reclaimable_bytes", alloc),
        Value::Int(Int::from_u64(tree.root.reclaimable_bytes)),
    );
    let _ = root_map.insert(
        String::from_str_in("active_store_format", alloc),
        match &tree.active_store_format {
            Some(fmt) => Value::Text(String::from_str_in(fmt.as_str(), alloc)),
            None => Value::Null,
        },
    );
    let _ = root_map.insert(
        String::from_str_in("active_segments", alloc),
        Value::Int(Int::from_u64(tree.active_segments)),
    );
    let _ = root_map.insert(
        String::from_str_in("retired_segments", alloc),
        Value::Int(Int::from_u64(tree.retired_segments)),
    );
    let _ = root_map.insert(
        String::from_str_in("by", alloc),
        Value::Text(String::from_str_in(opts.by.as_str(), alloc)),
    );
    let _ = root_map.insert(
        String::from_str_in("depth", alloc),
        Value::Int(Int::from_u64(Cast::<usize, u64>::widen(opts.depth))),
    );
    let _ = root_map.insert(
        String::from_str_in("rows", alloc),
        rows_to_data_value(rows.as_slice(), alloc),
    );
    bstd::json::to_string_in(&Value::Map(root_map), bstd::json::WriteOptions::COMPACT, alloc)
        .map_err(|_| CliError::Text { what: "blaze store: could not encode JSON output" })
}

// ---------------------------------------------------------------------------
// Read-Only `$BLAZE_HOME` & current-format Plain Store Scanner
// ---------------------------------------------------------------------------

/// Semantic record kind buckets inside the active plain store.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum RecordBucket {
    CodeRecord,
    Air,
    Zir,
    Checked,
    Outline,
    Names,
    Pgo,
    NativeLib,
    Index,
    Other,
}

impl RecordBucket {
    const COUNT: usize = 10;
    const ALL: [RecordBucket; Self::COUNT] = [
        Self::CodeRecord,
        Self::Air,
        Self::Zir,
        Self::Checked,
        Self::Outline,
        Self::Names,
        Self::Pgo,
        Self::NativeLib,
        Self::Index,
        Self::Other,
    ];

    const fn index(self) -> usize {
        match self {
            Self::CodeRecord => 0,
            Self::Air => 1,
            Self::Zir => 2,
            Self::Checked => 3,
            Self::Outline => 4,
            Self::Names => 5,
            Self::Pgo => 6,
            Self::NativeLib => 7,
            Self::Index => 8,
            Self::Other => 9,
        }
    }

    const fn label(self) -> &'static str {
        match self {
            Self::CodeRecord => "CodeRecord",
            Self::Air => "AIR",
            Self::Zir => "ZIR",
            Self::Checked => "Checked",
            Self::Outline => "Outline",
            Self::Names => "Names",
            Self::Pgo => "PGO",
            Self::NativeLib => "NativeLib",
            Self::Index => "Index",
            Self::Other => "Other",
        }
    }
}

#[derive(Clone, Copy, Default)]
struct BucketStats {
    bytes: u64,
    records: u64,
}

/// Classify a plain-store segment entry tag (without touching payload bytes).
/// Returns `None` for `ReservedTag::Drive` so the caller can optionally peek its 8-byte header.
fn classify_tag_direct(tag: KeyedTag) -> Option<RecordBucket> {
    if let Some(res) = ReservedTag::of(tag) {
        return match res {
            ReservedTag::Code | ReservedTag::Image | ReservedTag::StartList => {
                Some(RecordBucket::CodeRecord)
            }
            ReservedTag::Expansion => Some(RecordBucket::Names),
            ReservedTag::Root
            | ReservedTag::IndexedRoot
            | ReservedTag::Index
            | ReservedTag::Pointer
            | ReservedTag::Floor => Some(RecordBucket::Index),
            ReservedTag::Drive => None,
        };
    }

    if tag == keyed_kind::CodeRecord::TAG
        || tag == keyed_kind::PlanRecord::TAG
        || tag == keyed_kind::InstancePlan::TAG
        || tag == keyed_kind::ProgramChunk::TAG
        || tag == keyed_kind::SpanTable::TAG
    {
        Some(RecordBucket::CodeRecord)
    } else if tag == keyed_kind::Body::TAG
        || tag == keyed_kind::Instance::TAG
        || tag == keyed_kind::MemoEntry::TAG
        || tag == keyed_kind::ActionResult::TAG
    {
        Some(RecordBucket::Air)
    } else if tag == keyed_kind::UnitChunk::TAG
        || tag == keyed_kind::ItemRows::TAG
        || tag == keyed_kind::Shape::TAG
        || tag == keyed_kind::Mark::TAG
    {
        Some(RecordBucket::Zir)
    } else if tag == keyed_kind::FileImage::TAG
        || tag == keyed_kind::Surface::TAG
        || tag == keyed_kind::UnitManifest::TAG
        || tag == keyed_kind::ProgramManifest::TAG
    {
        Some(RecordBucket::Outline)
    } else if tag == keyed_kind::Certificate::TAG
        || tag == keyed_kind::BodyFindings::TAG
        || tag == keyed_kind::FoldFindings::TAG
        || tag == keyed_kind::DeferredFindings::TAG
        || tag == keyed_kind::EffectSummary::TAG
        || tag == keyed_kind::TestRun::TAG
        || tag == keyed_kind::TestIndex::TAG
        || tag == keyed_kind::TestPostings::TAG
        || tag == keyed_kind::MutantVerdict::TAG
    {
        Some(RecordBucket::Checked)
    } else if tag == keyed_kind::Expansion::TAG || tag == keyed_kind::ExpanderModule::TAG {
        Some(RecordBucket::Names)
    } else if tag == keyed_kind::ScriptRun::TAG {
        Some(RecordBucket::NativeLib)
    } else {
        Some(RecordBucket::Other)
    }
}

/// Classify a `ReservedTag::Drive` payload from its first 8 bytes (magic + `blaze_drive::Kind`).
fn classify_drive_magic(magic: &[u8]) -> RecordBucket {
    if magic.len() >= 6 && &magic[..4] == b"BDR4" {
        if let Some(dk) = DriveKind::from_u8(magic[5]) {
            return match dk {
                DriveKind::Code => RecordBucket::CodeRecord,
                DriveKind::BodyCheck | DriveKind::Test | DriveKind::Lint => RecordBucket::Checked,
                DriveKind::FileItems
                | DriveKind::Surface
                | DriveKind::Units
                | DriveKind::UnitGraph
                | DriveKind::Fetch => RecordBucket::Outline,
                DriveKind::ModuleScope
                | DriveKind::Group
                | DriveKind::Expansion
                | DriveKind::Signature
                | DriveKind::ImplBucket
                | DriveKind::CrateScope
                | DriveKind::MacroModule
                | DriveKind::Owners => RecordBucket::Names,
                DriveKind::Script | DriveKind::Links | DriveKind::Native => RecordBucket::NativeLib,
                DriveKind::Given => RecordBucket::Other,
            };
        }
    }
    if magic.starts_with(b"BZAIR") {
        return RecordBucket::Air;
    }
    if magic.starts_with(b"BPG1") {
        return RecordBucket::Pgo;
    }
    if magic.starts_with(b"BNL2") {
        return RecordBucket::NativeLib;
    }
    if magic.starts_with(b"BZR1") || magic.starts_with(&blaze_typeck::checked_record::CHECKED_RECORD_MAGIC) {
        return RecordBucket::Checked;
    }
    if magic.starts_with(b"BZZ") || magic.starts_with(b"ZIR") {
        return RecordBucket::Zir;
    }
    RecordBucket::Other
}

/// Both diagnostics read only the ranges requested by the store's replay engine.
/// A missing log may be a torn commit. A failed confined read must stop inspection.
struct ManifestLogs<'a> {
    cx: &'a Cx,
    home: &'a Dir<ReadOnly>,
    entries: &'a Entries,
    bytes: Bytes<'a>,
}

impl plain::ManifestReader for ManifestLogs<'_> {
    fn read(&mut self, log: u64, at: u64, len: usize) -> Option<&[u8]> {
        let name = bstd::mem::format_in!(self.cx.frame(), "manifests-{log:016x}");
        let Some(index) = self.entries.find(name.as_str()) else { return Some(&[]) };
        if self.entries.kind(index) != EntryKind::File {
            return None;
        }
        if at.checked_add(Cast::<usize, u64>::widen(len))? > self.entries.len_of(index) {
            return Some(&[]);
        }
        let path = self.entries.path(index).ok()?;
        self.bytes.clear();
        match self.home.read_range_confined(self.cx, &path, at, len, &mut self.bytes) {
            Ok(_) => Some(self.bytes.as_slice()),
            Err(error) if error.kind == FsKind::NotFound => Some(&[]),
            Err(_) => None,
        }
    }
}

pub(crate) fn inspect_store_head(
    cx: &Cx,
    home: &Dir<ReadOnly>,
    entries: &Entries,
    index: usize,
) -> Option<plain::HeadInspection> {
    if entries.kind(index) != EntryKind::File || entries.len_of(index) > Cast::<usize, u64>::widen(plain::HEAD_LEN) {
        return None;
    }
    let path = entries.path(index).ok()?;
    let mut head = Bytes::new_in(cx.frame(), "store head");
    // A cut second slot can leave the first slot and its entire chain intact.
    // Read one extra byte so CAS also rejects a head that grew past its limit.
    home.read_range_confined(cx, &path, 0, plain::HEAD_LEN + 1, &mut head).ok()?;
    let mut logs = ManifestLogs { cx, home, entries, bytes: Bytes::new_in(cx.frame(), "store manifest") };
    plain::inspect_head(head.as_slice(), &mut logs)
}

struct StoreScan<'a> {
    total_bytes: u64,
    total_records: u64,
    reclaimable_bytes: u64,
    active_segments: u64,
    retired_segments: u64,
    other_form_bytes: u64,
    buckets: [BucketStats; RecordBucket::COUNT],
    other_forms: GuardedVec<'a, (String<Alloc<'a>>, u64, u64)>,
}

/// Read-only inspection of `$BLAZE_HOME/store`:
/// - Active current-format segments: header + footer + 48 B index entries -> semantic record buckets.
/// - Retired/orphaned current-format segments, stale manifests/tmp files, and other-format stores (`f6s3`,
///   legacy <=4 files) -> accounted explicitly under `reclaimable_bytes`.
fn scan_store_dir<'a>(
    cx: &Cx,
    home: &Dir<ReadOnly>,
    visited: &mut usize,
    alloc: Alloc<'a>,
) -> Result<Option<StoreScan<'a>>, CliError> {
    let store_root = Path::new(STORE_ROOT)?;
    let Some(root_entries) = home.entries_confined(cx, &store_root)? else { return Ok(None) };

    let mut scan = StoreScan {
        total_bytes: 0,
        total_records: 0,
        reclaimable_bytes: 0,
        active_segments: 0,
        retired_segments: 0,
        other_form_bytes: 0,
        buckets: [BucketStats::default(); RecordBucket::COUNT],
        other_forms: GuardedVec::new_in(alloc),
    };

    let this_place = PlaceName::THIS.as_str();
    let mut legacy_bytes = 0u64;
    let mut legacy_files = 0u64;
    let mut probes_left = MAX_DRIVE_PROBES;

    for i in 0..root_entries.len() {
        if *visited >= MAX_SCAN_ENTRIES {
            return Err(CliError::Text { what: "store usage exceeds the entry limit" });
        }
        *visited += 1;
        let name = root_entries.name(i);
        let kind = root_entries.kind(i);
        match kind {
            EntryKind::File => {
                let len = root_entries.len_of(i);
                scan.total_bytes = scan.total_bytes.saturating_add(len);
                if plain::store_leaf(name) {
                    legacy_bytes = legacy_bytes.saturating_add(len);
                    legacy_files += 1;
                } else {
                    let index = &mut scan.buckets[RecordBucket::Index.index()];
                    index.bytes = index.bytes.saturating_add(len);
                }
            }
            EntryKind::Dir => {
                if name == this_place {
                    scan_active_format_dir(cx, home, &mut scan, &mut probes_left, visited, alloc)?;
                } else {
                    let sub_path = root_entries.path(i)?;
                    let (dir_bytes, dir_files) = sum_dir_confined(cx, home, &sub_path, 1, visited)?;
                    scan.total_bytes = scan.total_bytes.saturating_add(dir_bytes);
                    scan.total_records = scan.total_records.saturating_add(dir_files);
                    if PlaceName::parse(name).is_some() {
                        // Superseded / other-version store folder (e.g. `f6s3` beside `PlaceName::THIS`).
                        scan.reclaimable_bytes = scan.reclaimable_bytes.saturating_add(dir_bytes);
                        scan.other_form_bytes = scan.other_form_bytes.saturating_add(dir_bytes);
                        scan.other_forms.push((String::from_str_in(name, alloc), dir_bytes, dir_files));
                    } else {
                        let other = &mut scan.buckets[RecordBucket::Other.index()];
                        other.bytes = other.bytes.saturating_add(dir_bytes);
                        other.records = other.records.saturating_add(dir_files);
                    }
                }
            }
            EntryKind::Link | EntryKind::Other | EntryKind::Gone | EntryKind::Unknown => {}
        }
    }

    if legacy_bytes > 0 {
        scan.reclaimable_bytes = scan.reclaimable_bytes.saturating_add(legacy_bytes);
        scan.other_form_bytes = scan.other_form_bytes.saturating_add(legacy_bytes);
        scan.other_forms.push((String::from_str_in("legacy-v4", alloc), legacy_bytes, legacy_files));
    }

    Ok(Some(scan))
}

fn scan_active_format_dir(
    cx: &Cx,
    home: &Dir<ReadOnly>,
    scan: &mut StoreScan<'_>,
    probes_left: &mut usize,
    visited: &mut usize,
    alloc: Alloc<'_>,
) -> Result<(), CliError> {
    let dir_path = Path::new(STORE_DIR)?;
    let Some(entries) = home.entries_confined(cx, &dir_path)? else { return Ok(()) };
    let manifest = entries.find("head")
        .and_then(|index| inspect_store_head(cx, home, &entries, index))
        .and_then(|head| head.committed)
        .map(|summary| {
            let mut active = GuardedVec::with_capacity_in(summary.segment_count(), alloc);
            active.extend_from_iter(summary.active_segments());
            active.sort_unstable();
            (summary.log, active)
        });

    let mut head_buf = Bytes::new_in(cx.frame(), "store usage seg head");
    let mut foot_buf = Bytes::new_in(cx.frame(), "store usage seg foot");
    let mut idx_buf = Bytes::new_in(cx.frame(), "store usage seg index");
    let mut peek_buf = Bytes::new_in(cx.frame(), "store usage drive peek");

    for i in 0..entries.len() {
        if *visited >= MAX_SCAN_ENTRIES {
            return Err(CliError::Text { what: "store usage exceeds the entry limit" });
        }
        *visited += 1;
        let name = entries.name(i);
        let kind = entries.kind(i);
        if kind != EntryKind::File {
            if kind == EntryKind::Dir {
                let sub = entries.path(i)?;
                let (b, f) = sum_dir_confined(cx, home, &sub, 2, visited)?;
                scan.total_bytes = scan.total_bytes.saturating_add(b);
                let other = &mut scan.buckets[RecordBucket::Other.index()];
                other.bytes = other.bytes.saturating_add(b);
                other.records = other.records.saturating_add(f);
            }
            continue;
        }

        let len = entries.len_of(i);
        scan.total_bytes = scan.total_bytes.saturating_add(len);

        // Stale temporary ribbon/staging files are immediately reclaimable.
        if name.starts_with("ribbon-tmp-") || name.ends_with(".tmp") {
            scan.reclaimable_bytes = scan.reclaimable_bytes.saturating_add(len);
            continue;
        }

        // Retired manifest logs (any `manifests-<hex>` other than the active slot's log).
        if let Some(log_id) = name.strip_prefix("manifests-").and_then(|hex| u64::from_str_radix(hex, 16).ok()) {
            if manifest.as_ref().map_or(false, |(log, _)| *log != log_id) {
                scan.reclaimable_bytes = scan.reclaimable_bytes.saturating_add(len);
            } else {
                let index = &mut scan.buckets[RecordBucket::Index.index()];
                index.bytes = index.bytes.saturating_add(len);
            }
            continue;
        }

        // Plain store segments `seg-<id:016x>`.
        if let Some(seg_id) = name.strip_prefix("seg-").filter(|_| plain::store_leaf(name))
            .and_then(|hex| u64::from_str_radix(hex, 16).ok())
        {
            let is_retired = manifest.as_ref().map_or(false, |(_, active)| active.binary_search(&seg_id).is_err());
            if is_retired {
                scan.retired_segments += 1;
                scan.reclaimable_bytes = scan.reclaimable_bytes.saturating_add(len);
                continue;
            }
            scan.active_segments += 1;
            let seg_path = entries.path(i)?;
            inspect_segment_index(
                cx,
                home,
                &seg_path,
                len,
                scan,
                probes_left,
                &mut head_buf,
                &mut foot_buf,
                &mut idx_buf,
                &mut peek_buf,
                alloc,
            );
            continue;
        }

        // Auxiliary index files (`head`, `flip`, `bloom`, `ribbon`, `CACHEDIR.TAG`).
        let index = &mut scan.buckets[RecordBucket::Index.index()];
        index.bytes = index.bytes.saturating_add(len);
    }
    Ok(())
}

#[expect(clippy::too_many_arguments, reason = "reusable scratch buffers for zero-copy segment index scan")]
fn inspect_segment_index(
    cx: &Cx,
    home: &Dir<ReadOnly>,
    seg_path: &Path,
    file_len: u64,
    scan: &mut StoreScan<'_>,
    probes_left: &mut usize,
    head_buf: &mut Bytes<'_>,
    foot_buf: &mut Bytes<'_>,
    idx_buf: &mut Bytes<'_>,
    peek_buf: &mut Bytes<'_>,
    alloc: Alloc<'_>,
) {
    if file_len < Cast::<usize, u64>::widen(HEADER + FOOTER) || file_len > plain::SEGMENT_MOST {
        let other = &mut scan.buckets[RecordBucket::Other.index()];
        other.bytes = other.bytes.saturating_add(file_len);
        return;
    }

    head_buf.clear();
    foot_buf.clear();
    let head_ok = home
        .read_range_confined(cx, seg_path, 0, HEADER, head_buf)
        .is_ok_and(|n| n == HEADER);
    let foot_ok = home
        .read_range_confined(cx, seg_path, file_len - Cast::<usize, u64>::widen(FOOTER), FOOTER, foot_buf)
        .is_ok_and(|n| n == FOOTER);
    if !head_ok || !foot_ok {
        let other = &mut scan.buckets[RecordBucket::Other.index()];
        other.bytes = other.bytes.saturating_add(file_len);
        return;
    }

    let Some(desc) = plain::describe(head_buf.as_slice(), foot_buf.as_slice(), file_len) else {
        let other = &mut scan.buckets[RecordBucket::Other.index()];
        other.bytes = other.bytes.saturating_add(file_len);
        return;
    };

    let mut payload_total = 0u64;
    let mut drive_entries = GuardedVec::new_in(alloc);

    // Stream compact 48-byte index entries in 64 KiB chunks (aligned to ENTRY = 48 bytes).
    const CHUNK_ENTRIES: usize = 1024;
    let total_entries = bstd::int::idx(desc.count);
    let mut done_entries = 0usize;

    while done_entries < total_entries {
        let batch = (total_entries - done_entries).min(CHUNK_ENTRIES);
        let want_bytes = batch * ENTRY;
        let offset = desc.index_at + Cast::<usize, u64>::widen(done_entries) * Cast::<usize, u64>::widen(ENTRY);
        idx_buf.clear();
        let read_ok = home
            .read_range_confined(cx, seg_path, offset, want_bytes, idx_buf)
            .is_ok_and(|n| n == want_bytes);
        if !read_ok {
            break;
        }
        for raw in idx_buf.as_slice().chunks_exact(ENTRY) {
            let Ok(entry) = Entry::decode(raw) else { continue };
            let rec_len = u64::from(entry.len);
            payload_total = payload_total.saturating_add(rec_len);
            scan.total_records += 1;
            if let Some(bucket) = classify_tag_direct(entry.tag) {
                let stats = &mut scan.buckets[bucket.index()];
                stats.bytes = stats.bytes.saturating_add(rec_len);
                stats.records += 1;
            } else {
                drive_entries.push((entry.at, entry.len));
            }
        }
        done_entries += batch;
    }

    // Classify `ReservedTag::Drive` records via bounded 8-byte header peeks.
    if !drive_entries.is_empty() {
        let seg_budget = (*probes_left).min(MAX_DRIVE_PROBES_PER_SEGMENT);
        if seg_budget == 0 {
            let sum_bytes: u64 = drive_entries.iter().map(|&(_, l)| u64::from(l)).sum();
            let checked = &mut scan.buckets[RecordBucket::Checked.index()];
            checked.bytes = checked.bytes.saturating_add(sum_bytes);
            checked.records += Cast::<usize, u64>::widen(drive_entries.len());
        } else if drive_entries.len() <= seg_budget {
            // Exact classification for every drive entry!
            for &(at, len) in drive_entries.iter() {
                let bucket = peek_drive_bucket(cx, home, seg_path, at, len, peek_buf);
                let stats = &mut scan.buckets[bucket.index()];
                stats.bytes = stats.bytes.saturating_add(u64::from(len));
                stats.records += 1;
            }
            *probes_left = probes_left.saturating_sub(drive_entries.len());
        } else {
            // Evenly-spaced deterministic stride sample, scaling bytes & counts cleanly.
            let mut sample_bytes = [0u64; RecordBucket::COUNT];
            let mut sample_counts = [0u64; RecordBucket::COUNT];
            let mut total_sample_bytes = 0u64;
            let mut total_sample_count = 0u64;
            let total_drive_bytes: u64 = drive_entries.iter().map(|&(_, l)| u64::from(l)).sum();
            let total_drive_count = Cast::<usize, u64>::widen(drive_entries.len());

            // Divide first so s * len cannot overflow. Both s and the
            // remainder are smaller than the 64-probe budget.
            let stride = drive_entries.len() / seg_budget;
            let remainder = drive_entries.len() % seg_budget;
            for s in 0..seg_budget {
                let idx = s * stride + s * remainder / seg_budget;
                let Some(&(at, len)) = drive_entries.get(idx) else { break };
                let bucket = peek_drive_bucket(cx, home, seg_path, at, len, peek_buf);
                sample_bytes[bucket.index()] += u64::from(len);
                sample_counts[bucket.index()] += 1;
                total_sample_bytes += u64::from(len);
                total_sample_count += 1;
            }
            *probes_left = probes_left.saturating_sub(seg_budget);

            let mut assigned_bytes = 0u64;
            let mut assigned_counts = 0u64;
            let mut largest_bucket = RecordBucket::Other.index();
            let mut largest_sample = 0u64;
            for b in 0..RecordBucket::COUNT {
                if sample_bytes[b] > largest_sample {
                    largest_sample = sample_bytes[b];
                    largest_bucket = b;
                }
                if total_sample_bytes > 0 && sample_bytes[b] > 0 {
                    let est_b = u64::try_from(u128::from(total_drive_bytes) * u128::from(sample_bytes[b])
                        / u128::from(total_sample_bytes)).unwrap_or(total_drive_bytes);
                    let est_c = u64::try_from(u128::from(total_drive_count) * u128::from(sample_counts[b])
                        / u128::from(total_sample_count)).unwrap_or(total_drive_count);
                    scan.buckets[b].bytes = scan.buckets[b].bytes.saturating_add(est_b);
                    scan.buckets[b].records = scan.buckets[b].records.saturating_add(est_c);
                    assigned_bytes += est_b;
                    assigned_counts += est_c;
                }
            }
            // Assign rounding remainder to the dominant sampled bucket for exact conservation.
            scan.buckets[largest_bucket].bytes = scan.buckets[largest_bucket]
                .bytes
                .saturating_add(total_drive_bytes.saturating_sub(assigned_bytes));
            scan.buckets[largest_bucket].records = scan.buckets[largest_bucket]
                .records
                .saturating_add(total_drive_count.saturating_sub(assigned_counts));
        }
    }

    // Account for segment header + 16-byte alignment padding + index entries + footer cleanly.
    let framing = file_len.saturating_sub(payload_total);
    let index = &mut scan.buckets[RecordBucket::Index.index()];
    index.bytes = index.bytes.saturating_add(framing);
}

fn peek_drive_bucket(
    cx: &Cx,
    home: &Dir<ReadOnly>,
    seg_path: &Path,
    at: u64,
    len: u32,
    peek_buf: &mut Bytes<'_>,
) -> RecordBucket {
    let want = usize::try_from(len).unwrap_or(8).min(8);
    if want < 4 {
        return RecordBucket::Other;
    }
    peek_buf.clear();
    if home
        .read_range_confined(cx, seg_path, at, want, peek_buf)
        .is_ok_and(|n| n >= 4)
    {
        classify_drive_magic(peek_buf.as_slice())
    } else {
        RecordBucket::Other
    }
}

/// Recursively sum file bytes and file counts under `dir_path` without following symlinks.
fn sum_dir_confined(
    cx: &Cx,
    home: &Dir<ReadOnly>,
    dir_path: &Path,
    depth: usize,
    visited: &mut usize,
) -> Result<(u64, u64), CliError> {
    if depth > MAX_SCAN_DEPTH {
        return Err(CliError::Text { what: "store usage exceeds the directory depth limit" });
    }
    let Some(entries) = home.entries_confined(cx, dir_path)? else {
        return Ok((0, 0));
    };
    let mut total_bytes = 0u64;
    let mut total_files = 0u64;
    for i in 0..entries.len() {
        if *visited >= MAX_SCAN_ENTRIES {
            return Err(CliError::Text { what: "store usage exceeds the entry limit" });
        }
        *visited += 1;
        match entries.kind(i) {
            EntryKind::File => {
                total_bytes = total_bytes.saturating_add(entries.len_of(i));
                total_files += 1;
            }
            EntryKind::Dir => {
                let (b, f) = sum_dir_confined(cx, home, &entries.path(i)?, depth + 1, visited)?;
                total_bytes = total_bytes.saturating_add(b);
                total_files = total_files.saturating_add(f);
            }
            // Never follow symlinks (prevents double-counting `bins/current` or escaping `$BLAZE_HOME`).
            EntryKind::Link | EntryKind::Other | EntryKind::Gone | EntryKind::Unknown => {}
        }
    }
    Ok((total_bytes, total_files))
}

/// Build a directory hierarchy node up to `expand_depth`, rolling up deeper subtrees into leaf
/// directory totals without losing any bytes.
fn build_dir_tree<'a>(
    cx: &Cx,
    home: &Dir<ReadOnly>,
    name: &str,
    rel_path: &str,
    dir_path: &Path,
    expand_depth: usize,
    visited: &mut usize,
    alloc: Alloc<'a>,
) -> Result<UsageNode<'a>, CliError> {
    if expand_depth == 0 {
        let depth = rel_path.matches('/').count();
        let (bytes, files) = sum_dir_confined(cx, home, dir_path, depth, visited)?;
        return Ok(UsageNode::new(name, rel_path, "dir", NodeKind::Dir, bytes, files, 0, alloc));
    }
    let mut node = UsageNode::new(name, rel_path, "dir", NodeKind::Dir, 0, 0, 0, alloc);
    let Some(entries) = home.entries_confined(cx, dir_path)? else {
        return Ok(node);
    };
    for i in 0..entries.len() {
        if *visited >= MAX_SCAN_ENTRIES {
            return Err(CliError::Text { what: "store usage exceeds the entry limit" });
        }
        *visited += 1;
        let child_name = entries.name(i);
        let mut child_rel = String::with_capacity_in(rel_path.len() + 1 + child_name.len(), alloc);
        child_rel.push_str(rel_path);
        child_rel.push('/');
        child_rel.push_str(child_name);
        match entries.kind(i) {
            EntryKind::File => {
                let len = entries.len_of(i);
                node.push_child(UsageNode::new(
                    child_name,
                    child_rel.as_str(),
                    "file",
                    NodeKind::File,
                    len,
                    1,
                    0,
                    alloc,
                ));
            }
            EntryKind::Dir => {
                let sub = entries.path(i)?;
                let child = build_dir_tree(
                    cx,
                    home,
                    child_name,
                    child_rel.as_str(),
                    &sub,
                    expand_depth - 1,
                    visited,
                    alloc,
                )?;
                node.push_child(child);
            }
            EntryKind::Link | EntryKind::Other | EntryKind::Gone | EntryKind::Unknown => {}
        }
    }
    node.rollup();
    Ok(node)
}

fn home_bucket_semantic_kind(top_name: &str) -> RecordBucket {
    match top_name {
        "pgo" | "profiles" => RecordBucket::Pgo,
        "native-code-v1" | "native-sysroot-v1" | "native-work" | "native" | "c-cache"
        | "build-script" | "sdk-answers" => RecordBucket::NativeLib,
        "run" | "slots" | "bin" | "bins" | "self-host" | "versions" => RecordBucket::CodeRecord,
        "proc-macro" => RecordBucket::Names,
        _ => RecordBucket::Other,
    }
}

/// Scan `$BLAZE_HOME` read-only and build the finalized [`UsageTree`] according to `opts`.
pub(crate) fn scan_blaze_home<'a>(
    cx: &Cx,
    home: &Dir<ReadOnly>,
    root_label: &str,
    opts: UsageOptions,
    alloc: Alloc<'a>,
) -> Result<UsageTree<'a>, CliError> {
    let mut tree = UsageTree {
        root: UsageNode::new(root_label, root_label, "home", NodeKind::Root, 0, 0, 0, alloc),
        active_store_format: None,
        active_segments: 0,
        retired_segments: 0,
        other_form_bytes: 0,
    };

    let Some(top_entries) = home.own_entries_if_there(cx)? else {
        tree.finalize(opts, alloc);
        return Ok(tree);
    };

    let mut visited = 0usize;
    let store_scan = scan_store_dir(cx, home, &mut visited, alloc)?;
    // Path mode walks the store again as part of the full tree. Count its entries once.
    if opts.by == StoreUsageBy::Path {
        visited = 0;
    }
    if let Some(ref s) = store_scan {
        tree.active_segments = s.active_segments;
        tree.retired_segments = s.retired_segments;
        tree.other_form_bytes = s.other_form_bytes;
        if s.active_segments > 0 || s.retired_segments > 0 {
            tree.active_store_format = Some(String::from_str_in(PlaceName::THIS.as_str(), alloc));
        }
    }

    match opts.by {
        StoreUsageBy::Hybrid => {
            for i in 0..top_entries.len() {
                if visited >= MAX_SCAN_ENTRIES {
                    return Err(CliError::Text { what: "store usage exceeds the entry limit" });
                }
                visited += 1;
                let name = top_entries.name(i);
                let kind = top_entries.kind(i);
                match kind {
                    EntryKind::File => {
                        let len = top_entries.len_of(i);
                        tree.root.push_child(UsageNode::new(
                            name,
                            name,
                            "file",
                            NodeKind::File,
                            len,
                            1,
                            0,
                            alloc,
                        ));
                    }
                    EntryKind::Dir => {
                        if name == STORE_ROOT {
                            if let Some(ref s) = store_scan {
                                tree.root.push_child(build_store_semantic_node(s, alloc));
                            }
                        } else {
                            let sub = top_entries.path(i)?;
                            let child_expand = opts.depth.saturating_sub(1);
                            let child = build_dir_tree(
                                cx,
                                home,
                                name,
                                name,
                                &sub,
                                child_expand,
                                &mut visited,
                                alloc,
                            )?;
                            tree.root.push_child(child);
                        }
                    }
                    EntryKind::Link | EntryKind::Other | EntryKind::Gone | EntryKind::Unknown => {}
                }
            }
        }
        StoreUsageBy::Crate => {
            // Crate/artifact view: expand crate-oriented shelves (`sources`, `pgo`, `build-script`,
            // `proc-macro`, `bin`, `bins`) while summarizing content-addressed `store/` by kind.
            for i in 0..top_entries.len() {
                if visited >= MAX_SCAN_ENTRIES {
                    return Err(CliError::Text { what: "store usage exceeds the entry limit" });
                }
                visited += 1;
                let name = top_entries.name(i);
                match top_entries.kind(i) {
                    EntryKind::File => {
                        let len = top_entries.len_of(i);
                        tree.root.push_child(UsageNode::new(
                            name,
                            name,
                            "file",
                            NodeKind::File,
                            len,
                            1,
                            0,
                            alloc,
                        ));
                    }
                    EntryKind::Dir => {
                        if name == STORE_ROOT {
                            if let Some(ref s) = store_scan {
                                tree.root.push_child(build_store_semantic_node(s, alloc));
                            }
                        } else {
                            let sub = top_entries.path(i)?;
                            let is_crate_shelf = matches!(
                                name,
                                "sources" | "pgo" | "build-script" | "proc-macro" | "bin" | "bins" | "toolchain"
                            );
                            let child_expand = if is_crate_shelf {
                                opts.depth.max(1).saturating_sub(1).max(1)
                            } else {
                                opts.depth.saturating_sub(1)
                            };
                            let mut child = build_dir_tree(
                                cx,
                                home,
                                name,
                                name,
                                &sub,
                                child_expand,
                                &mut visited,
                                alloc,
                            )?;
                            if is_crate_shelf {
                                child.kind_label = String::from_str_in("crate-shelf", alloc);
                            }
                            tree.root.push_child(child);
                        }
                    }
                    EntryKind::Link | EntryKind::Other | EntryKind::Gone | EntryKind::Unknown => {}
                }
            }
        }
        StoreUsageBy::Path => {
            for i in 0..top_entries.len() {
                if visited >= MAX_SCAN_ENTRIES {
                    return Err(CliError::Text { what: "store usage exceeds the entry limit" });
                }
                visited += 1;
                let name = top_entries.name(i);
                match top_entries.kind(i) {
                    EntryKind::File => {
                        let len = top_entries.len_of(i);
                        tree.root.push_child(UsageNode::new(
                            name,
                            name,
                            "file",
                            NodeKind::File,
                            len,
                            1,
                            0,
                            alloc,
                        ));
                    }
                    EntryKind::Dir => {
                        let sub = top_entries.path(i)?;
                        let child_expand = opts.depth.saturating_sub(1);
                        let mut child = build_dir_tree(
                            cx,
                            home,
                            name,
                            name,
                            &sub,
                            child_expand,
                            &mut visited,
                            alloc,
                        )?;
                        if let Some(s) = store_scan.as_ref().filter(|_| name == STORE_ROOT) {
                            child.node_kind = NodeKind::Store;
                            child.kind_label = String::from_str_in("store", alloc);
                            child.reclaimable_bytes = s.reclaimable_bytes;
                            child.records = s.total_records.max(child.records);
                        }
                        tree.root.push_child(child);
                    }
                    EntryKind::Link | EntryKind::Other | EntryKind::Gone | EntryKind::Unknown => {}
                }
            }
        }
        StoreUsageBy::Kind => {
            let mut kind_nodes = GuardedVec::with_capacity_in(RecordBucket::COUNT, alloc);
            for bucket in RecordBucket::ALL {
                let label = bucket.label();
                let mut n = UsageNode::new(label, label, label, NodeKind::RecordKind, 0, 0, 0, alloc);
                if let Some(ref s) = store_scan {
                    let st = s.buckets[bucket.index()];
                    if st.bytes > 0 || st.records > 0 {
                        let mut p = String::from_str_in("store/", alloc);
                        p.push_str(label);
                        n.push_child(UsageNode::new(
                            "store",
                            p.as_str(),
                            label,
                            NodeKind::Store,
                            st.bytes,
                            st.records,
                            0,
                            alloc,
                        ));
                    }
                }
                kind_nodes.push(n);
            }

            let mut reclaim_node = UsageNode::new(
                "reclaimable",
                "reclaimable",
                "reclaimable",
                NodeKind::Reclaimable,
                0,
                0,
                0,
                alloc,
            );
            if let Some(ref s) = store_scan {
                let retired_only = s.reclaimable_bytes.saturating_sub(s.other_form_bytes);
                if retired_only > 0 {
                    reclaim_node.push_child(UsageNode::new(
                        "retired-segments",
                        "store/retired-segments",
                        "reclaimable",
                        NodeKind::Reclaimable,
                        retired_only,
                        s.retired_segments,
                        retired_only,
                        alloc,
                    ));
                }
                for (fname, fbytes, ffiles) in s.other_forms.iter() {
                    let mut p = String::from_str_in("store/", alloc);
                    p.push_str(fname.as_str());
                    reclaim_node.push_child(UsageNode::new(
                        fname.as_str(),
                        p.as_str(),
                        "reclaimable",
                        NodeKind::Reclaimable,
                        *fbytes,
                        *ffiles,
                        *fbytes,
                        alloc,
                    ));
                }
            }

            for i in 0..top_entries.len() {
                if visited >= MAX_SCAN_ENTRIES {
                    return Err(CliError::Text { what: "store usage exceeds the entry limit" });
                }
                visited += 1;
                let name = top_entries.name(i);
                if name == STORE_ROOT {
                    continue;
                }
                let (bytes, files) = match top_entries.kind(i) {
                    EntryKind::File => (top_entries.len_of(i), 1),
                    EntryKind::Dir => sum_dir_confined(cx, home, &top_entries.path(i)?, 0, &mut visited)?,
                    EntryKind::Link | EntryKind::Other | EntryKind::Gone | EntryKind::Unknown => (0, 0),
                };
                if bytes == 0 && files == 0 {
                    continue;
                }
                let bucket = home_bucket_semantic_kind(name);
                kind_nodes[bucket.index()].push_child(UsageNode::new(
                    name,
                    name,
                    bucket.label(),
                    NodeKind::Dir,
                    bytes,
                    files,
                    0,
                    alloc,
                ));
            }

            for mut kn in kind_nodes {
                kn.rollup();
                if kn.bytes > 0 || kn.records > 0 {
                    tree.root.push_child(kn);
                }
            }
            reclaim_node.rollup();
            if reclaim_node.bytes > 0 {
                tree.root.push_child(reclaim_node);
            }
        }
    }

    tree.root.rollup();
    tree.finalize(opts, alloc);
    Ok(tree)
}

fn build_store_semantic_node<'a>(scan: &StoreScan<'a>, alloc: Alloc<'a>) -> UsageNode<'a> {
    let mut store = UsageNode::new(
        STORE_ROOT,
        STORE_ROOT,
        "store",
        NodeKind::Store,
        scan.total_bytes,
        scan.total_records,
        scan.reclaimable_bytes,
        alloc,
    );

    for bucket in RecordBucket::ALL {
        let st = scan.buckets[bucket.index()];
        if st.bytes == 0 && st.records == 0 {
            continue;
        }
        let label = bucket.label();
        let mut rel = String::with_capacity_in(STORE_ROOT.len() + 1 + label.len(), alloc);
        rel.push_str(STORE_ROOT);
        rel.push('/');
        rel.push_str(label);
        store.push_child(UsageNode::new(
            label,
            rel.as_str(),
            label,
            NodeKind::RecordKind,
            st.bytes,
            st.records,
            0,
            alloc,
        ));
    }

    if scan.reclaimable_bytes > 0 {
        let mut reclaim = UsageNode::new(
            "reclaimable",
            "store/reclaimable",
            "reclaimable",
            NodeKind::Reclaimable,
            scan.reclaimable_bytes,
            scan.retired_segments,
            scan.reclaimable_bytes,
            alloc,
        );
        let retired_only = scan.reclaimable_bytes.saturating_sub(scan.other_form_bytes);
        if retired_only > 0 {
            reclaim.push_child(UsageNode::new(
                "retired-segments",
                "store/reclaimable/retired-segments",
                "reclaimable",
                NodeKind::Reclaimable,
                retired_only,
                scan.retired_segments,
                retired_only,
                alloc,
            ));
        }
        for (fname, fbytes, ffiles) in scan.other_forms.iter() {
            let mut rel = String::from_str_in("store/reclaimable/", alloc);
            rel.push_str(fname.as_str());
            reclaim.push_child(UsageNode::new(
                fname.as_str(),
                rel.as_str(),
                "reclaimable",
                NodeKind::Reclaimable,
                *fbytes,
                *ffiles,
                *fbytes,
                alloc,
            ));
        }
        reclaim.rollup();
        store.push_child(reclaim);
    }

    store.rollup();
    store
}

// ---------------------------------------------------------------------------
// Home Directory Opening & CLI / REPL Entrypoints
// ---------------------------------------------------------------------------

fn open_home_ro<'a>(
    cx: &Cx,
    fs: &Fs,
    env: Option<&Env>,
    alloc: Alloc<'a>,
) -> Result<(Dir<ReadOnly>, String<Alloc<'a>>), CliError> {
    let Some(home) = HomeRoot::from_env(env)? else {
        return Err(CliError::Store(crate::store::StoreFailure::NoHome));
    };
    let label = match home {
        HomeRoot::UserHome(_) => String::from_str_in("~/.blaze", alloc),
        HomeRoot::BlazeHome(raw) => String::from_str_in(raw.trim_end_matches(['/', '\\']), alloc),
    };
    let opened = home.open_dir(cx, fs)
        .map_err(|error| CliError::Store(crate::store::StoreFailure::Home(error)))?
        .read_only();
    Ok((opened, label))
}

/// CLI entrypoint for `blaze store [-d <N>] [--top <N>] [--by hybrid|kind|path|crate] [--json] [--tab]`.
pub(crate) fn run(
    cx: &Cx,
    args: &Args,
    fs: &Fs,
    env: Option<&Env>,
    out: &Out,
    heap: &Heap,
) -> Result<Status, CliError> {
    let alloc = heap.alloc();
    let mut argv = GuardedVec::with_capacity_in(args.len().saturating_sub(1), alloc);
    argv.extend_from_iter(args.each().skip(1));
    let ParseOutcome::Matched(parsed) =
        parse_in(&BLAZE_APP, &argv, alloc).map_err(crate::parse_error_to_cli)?
    else {
        return crate::print_help(cx, Some("store"), out);
    };

    if parsed.positional(0).map_or(false, |action| action != "usage") {
        return Err(CliError::Usage(
            "`blaze store` supports usage visualization (`blaze store [-d N] [--by hybrid|kind|path|crate] [--json]`) or `blaze store publish <folder> --signer <key file>`",
        ));
    }
    if parsed.positional(1).is_some() || parsed.opt("signer").is_some() {
        return Err(CliError::Usage(
            "`--signer` and `<folder>` are only valid with `blaze store publish <folder> --signer <key file>`",
        ));
    }

    let depth = match parsed.opt("depth") {
        Some(raw) => match raw.parse::<usize>().ok().filter(|&d| d <= 16) {
            Some(depth) => depth,
            None => return Err(CliError::Usage("`--depth` / `-d` must be an integer in 0..=16")),
        },
        None => DEFAULT_DEPTH,
    };
    let top = match parsed.opt("top") {
        Some(raw) => match raw.parse::<usize>().ok().filter(|&t| (1..=256).contains(&t)) {
            Some(top) => top,
            None => return Err(CliError::Usage("`--top` must be an integer in 1..=256")),
        },
        None => DEFAULT_TOP,
    };
    let by = match parsed.opt("by") {
        Some(raw) => match StoreUsageBy::parse(raw) {
            Some(by) => by,
            None => return Err(CliError::Usage("`--by` must be `hybrid`, `kind`, `path`, or `crate`")),
        },
        None => StoreUsageBy::Hybrid,
    };
    let json_mode = parsed.flag("json");
    let tab_mode = parsed.flag("tab");
    if json_mode && tab_mode {
        return Err(CliError::Usage("`blaze store` cannot combine `--json` and `--tab`"));
    }

    let opts = UsageOptions { depth, top, by };
    let (home, label) = open_home_ro(cx, fs, env, alloc)?;
    let tree = scan_blaze_home(cx, &home, label.as_str(), opts, alloc)?;

    let rendered = if json_mode {
        render_json(&tree, opts, alloc)?
    } else if tab_mode || !out.is_terminal() {
        render_tab(&tree, alloc)?
    } else {
        let caps = crate::print::report_caps(env, out, Choice::Auto)?;
        render_dust_tree(&tree, caps, alloc)
    };

    out.write_all(cx, rendered.as_bytes())?;
    if !rendered.ends_with('\n') {
        out.write_all(cx, b"\n")?;
    }
    Ok(Status::OK)
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_cas::plain::{Namespace, seal_segment};
    use blaze_ids::ContentId;
    use blaze_keyed::exec::RecordRef;
    use bstd::fs::{Content, Durable};
    use bstd::io::{Io, Limits, SimWorld};
    use bstd::mem::{Frame, TASK_FRAME, Tag};
    use bstd::test::BUDGET;

    fn sample_tree<'a>(alloc: Alloc<'a>) -> UsageTree<'a> {
        let mut root = UsageNode::new("~/.blaze", "~/.blaze", "home", NodeKind::Root, 0, 0, 0, alloc);

        let mut store = UsageNode::new("store", "store", "store", NodeKind::Store, 0, 0, 0, alloc);
        store.push_child(UsageNode::new(
            "CodeRecord",
            "store/CodeRecord",
            "CodeRecord",
            NodeKind::RecordKind,
            600 * 1024 * 1024,
            1200,
            0,
            alloc,
        ));
        store.push_child(UsageNode::new(
            "AIR",
            "store/AIR",
            "AIR",
            NodeKind::RecordKind,
            250 * 1024 * 1024,
            800,
            0,
            alloc,
        ));
        store.push_child(UsageNode::new(
            "reclaimable",
            "store/reclaimable",
            "reclaimable",
            NodeKind::Reclaimable,
            100 * 1024 * 1024,
            3,
            100 * 1024 * 1024,
            alloc,
        ));

        let mut bin = UsageNode::new("bin", "bin", "dir", NodeKind::Dir, 0, 0, 0, alloc);
        bin.push_child(UsageNode::new(
            "blaze",
            "bin/blaze",
            "file",
            NodeKind::File,
            40 * 1024 * 1024,
            1,
            0,
            alloc,
        ));
        bin.push_child(UsageNode::new(
            "blaze-launcher",
            "bin/blaze-launcher",
            "file",
            NodeKind::File,
            8 * 1024 * 1024,
            1,
            0,
            alloc,
        ));

        let repl = UsageNode::new("repl", "repl", "dir", NodeKind::Dir, 2 * 1024 * 1024, 2, 0, alloc);

        root.push_child(store);
        root.push_child(bin);
        root.push_child(repl);
        root.rollup();

        UsageTree {
            root,
            active_store_format: Some(String::from_str_in(PlaceName::THIS.as_str(), alloc)),
            active_segments: 4,
            retired_segments: 1,
            other_form_bytes: 0,
        }
    }

    #[test]
    fn dust_inverted_layout_bars_depth_narrow_clamp_and_zero_ansi() {
        let frame = Frame::with_reserve(1 << 20, Tag::Other).expect("frame");
        let erased = Erased::new(&frame);
        let alloc = erased.handle();

        // Depth 2 plain (Unicode, zero ANSI)
        let mut tree = sample_tree(alloc);
        tree.finalize(UsageOptions { depth: 2, top: 24, by: StoreUsageBy::Hybrid }, alloc);
        let plain_caps = Caps { colour: Colour::None, unicode: true, width: 100, ..Caps::FRAMES };
        let rendered = render_dust_tree(&tree, plain_caps, alloc);
        let text = rendered.as_str();

        assert!(!text.contains('\x1b'), "plain caps must emit zero ANSI escapes:\n{text}");
        let lines: Vec<&str, Alloc<'_>> = {
            let mut v = Vec::new_in(alloc);
            for l in text.lines() {
                v.push(l);
            }
            v
        };
        // Last tree line (before optional reclaimable footer) must be root `~/.blaze` at 100%.
        let tree_lines: Vec<&str, Alloc<'_>> = {
            let mut v = Vec::new_in(alloc);
            for &l in lines.iter() {
                if l.contains('│') {
                    v.push(l);
                }
            }
            v
        };
        let last = *tree_lines.last().expect("root line");
        assert!(last.contains("└── ~/.blaze") && last.ends_with("100%"), "root must be last at 100%:\n{text}");

        // Inverted order: `repl` (2.0M) above `bin` (48M) above `store` (950M) above `~/.blaze`.
        let pos_repl = text.find("┌── repl").expect("topmost child uses ┌──");
        let pos_bin = text.find("├─┴ bin").expect("expanded middle child uses ├─┴");
        let pos_store = text.find("├─┴ store").expect("expanded largest child uses ├─┴");
        let pos_root = text.find("└── ~/.blaze").expect("root uses └──");
        assert!(pos_repl < pos_bin && pos_bin < pos_store && pos_store < pos_root, "wrong bottom-up order:\n{text}");

        // Nested bar chart: `CodeRecord` has both own `█` and parent shade `▒` out to `store`'s bar!
        let code_line = tree_lines.iter().copied().find(|l| l.contains("CodeRecord")).expect("CodeRecord line");
        assert!(code_line.contains('█') && code_line.contains('▒'), "expected nested █ + ▒ bars:\n{code_line}");

        // Every tree line aligns identically and never exceeds 100 columns.
        let expected_cols = last.chars().count();
        assert!(expected_cols <= 100, "width overflow: {expected_cols}");
        for &l in tree_lines.iter() {
            assert_eq!(l.chars().count(), expected_cols, "misaligned row:\n{text}");
        }

        // Narrow-terminal clamp (width = 48): zero lines exceed 48 columns.
        let narrow_caps = Caps { colour: Colour::None, unicode: true, width: 48, ..Caps::FRAMES };
        let narrow = render_dust_tree(&tree, narrow_caps, alloc);
        for line in narrow.as_str().lines() {
            if line.contains('│') {
                assert!(line.chars().count() <= 48, "narrow clamp overflow ({} > 48): {line}", line.chars().count());
            }
        }

        // Depth 1 collapses children (`CodeRecord`, `blaze-launcher`) cleanly into `store` / `bin`.
        let mut d1 = sample_tree(alloc);
        d1.finalize(UsageOptions { depth: 1, top: 24, by: StoreUsageBy::Hybrid }, alloc);
        let d1_text = render_dust_tree(&d1, plain_caps, alloc);
        assert!(d1_text.as_str().contains("store") && d1_text.as_str().contains("bin"));
        assert!(!d1_text.as_str().contains("CodeRecord"));
        assert!(!d1_text.as_str().contains("blaze-launcher"));

        // Machine views (`blaze-tab` and `--json`): ZERO ANSI escapes and ZERO box-drawing chrome!
        let tab = render_tab(&tree, alloc).expect("render_tab");
        assert!(!tab.as_str().contains('\x1b'));
        assert!(!tab.as_str().contains('│') && !tab.as_str().contains('█') && !tab.as_str().contains('└'));
        assert!(tab.as_str().contains("CodeRecord") && tab.as_str().contains("reclaimable_bytes"));
        let parsed_tab = bstd::tab::read(tab.as_bytes(), bstd::tab::Limits::SHIPPED, alloc)
            .expect("blaze-tab output must round-trip via bstd::tab::read");
        assert!(parsed_tab.as_list().is_some_and(|rows| rows.len() >= 7));

        let json = render_json(&tree, UsageOptions::default(), alloc).expect("render_json");
        assert!(!json.as_str().contains('\x1b'));
        assert!(!json.as_str().contains('│') && !json.as_str().contains('█'));
        let parsed_json = bstd::json::read_in(json.as_bytes(), bstd::json::Limits::SHIPPED, alloc)
            .expect("JSON output must parse cleanly");
        assert_eq!(parsed_json.as_map().and_then(|m| m.get("total_bytes")).and_then(|v| v.as_u64()), Some(1_000 * 1024 * 1024));
    }

    #[test]
    fn scan_synthetic_blaze_home_with_current_segment_other_form_and_buckets() {
        let io = Io::simulated(SimWorld::new(42, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).expect("cx");
        let fs = io.need_fs().expect("fs");
        let frame = Frame::with_reserve(2 << 20, Tag::Other).expect("frame");
        let erased = Erased::new(&frame);
        let alloc = erased.handle();

        // Populate a synthetic `$BLAZE_HOME` at `/home/u/.blaze`.
        let home_rw = fs
            .home(&cx, "/home/u", &Path::new(".blaze").expect("path"))
            .expect("open synthetic home");

        // 1. Build a real current-format segment via `blaze_cas::plain::seal_segment` containing a
        //    `CodeRecord` entry and an `AIR` (`Body`) entry!
        let code_payload = [0xABu8; 4096];
        let air_payload = [0xCDu8; 2048];
        let mut seg_bytes = std::vec::Vec::new();
        let records = [
            (RecordRef { key: ContentId([1u8; 32]), tag: ReservedTag::Code.tag() }, code_payload.as_slice()),
            (RecordRef { key: ContentId([2u8; 32]), tag: keyed_kind::Body::TAG }, air_payload.as_slice()),
        ];
        let desc = seal_segment(Namespace::LOCAL, &records, &mut seg_bytes).expect("seal segment");
        let seg_id = u64::from_le_bytes(desc.digest.0[0..8].try_into().expect("8 bytes"));
        let seg_rel = bstd::mem::format_in!(&frame, "{STORE_DIR}/seg-{seg_id:016x}");
        home_rw
            .publish(&cx, &Path::new(seg_rel.as_str()).expect("seg path"), Content::bytes(&seg_bytes), Durable::No)
            .expect("write current segment");

        // 2. Plant an older-format store directory `store/f6s3/seg-old` (must show as reclaimable!).
        let old_payload = [0x11u8; 3072];
        home_rw
            .publish(&cx, &Path::new("store/f6s3/seg-0000000000000001").expect("old seg"), Content::bytes(&old_payload), Durable::No)
            .expect("write old form store");

        // 3. Plant `bin/`, `cache/`, and `repl/` entries.
        let bin_payload = [0x22u8; 8192];
        let cache_payload = [0x33u8; 1024];
        let repl_payload = [0x44u8; 512];
        home_rw
            .publish(&cx, &Path::new("bin/blaze").expect("bin"), Content::bytes(&bin_payload), Durable::No)
            .expect("write bin");
        home_rw
            .publish(&cx, &Path::new("cache/bundle-native/libfoo.a").expect("cache"), Content::bytes(&cache_payload), Durable::No)
            .expect("write cache");
        home_rw
            .publish(&cx, &Path::new("repl/ws-dev.blzrepl").expect("repl"), Content::bytes(&repl_payload), Durable::No)
            .expect("write repl");

        let home_ro = home_rw.read_only();
        let tree = scan_blaze_home(
            &cx,
            &home_ro,
            "~/.blaze",
            UsageOptions { depth: 2, top: 24, by: StoreUsageBy::Hybrid },
            alloc,
        ).expect("scan home");

        let expected_total = bstd::int::Cast::<usize, u64>::widen(seg_bytes.len())
            + bstd::int::Cast::<usize, u64>::widen(old_payload.len())
            + bstd::int::Cast::<usize, u64>::widen(bin_payload.len())
            + bstd::int::Cast::<usize, u64>::widen(cache_payload.len())
            + bstd::int::Cast::<usize, u64>::widen(repl_payload.len());
        assert_eq!(tree.root.bytes, expected_total, "exact total bytes must match disk");
        assert_eq!(tree.root.reclaimable_bytes, bstd::int::Cast::<usize, u64>::widen(old_payload.len()), "old f6s3 store must be reclaimable");
        assert_eq!(tree.active_segments, 1);

        let rows = flatten_rows(&tree, alloc);
        let find_row = |p: &str| rows.iter().find(|r| r.path.as_str() == p);
        assert_eq!(find_row("store/CodeRecord").map(|r| (r.bytes, r.records)), Some((4096, 1)));
        assert_eq!(find_row("store/AIR").map(|r| (r.bytes, r.records)), Some((2048, 1)));
        assert_eq!(find_row("store/reclaimable").map(|r| r.reclaimable_bytes), Some(3072));
        assert_eq!(find_row("bin").map(|r| r.bytes), Some(8192));
        assert_eq!(find_row("cache").map(|r| r.bytes), Some(1024));
        assert_eq!(find_row("repl").map(|r| r.bytes), Some(512));

        // Graceful handling of an empty/missing `$BLAZE_HOME`.
        let empty_home = fs
            .home(&cx, "/home/empty", &Path::new(".blaze").expect("path"))
            .expect("empty home")
            .read_only();
        let empty_tree = scan_blaze_home(&cx, &empty_home, "~/.blaze", UsageOptions::default(), alloc).expect("scan home");
        assert_eq!(empty_tree.root.bytes, 0);
        let empty_dust = render_dust_tree(&empty_tree, Caps::LINES, alloc);
        assert!(empty_dust.as_str().contains("~/.blaze") && empty_dust.as_str().contains("100%"));

        // Verify `--by kind`, `--by path`, `--by crate`, and `prune_to_top` byte conservation.
        let kind_tree = scan_blaze_home(
            &cx,
            &home_ro,
            "~/.blaze",
            UsageOptions { depth: 2, top: 24, by: StoreUsageBy::Kind },
            alloc,
        ).expect("scan home");
        assert_eq!(kind_tree.root.bytes, expected_total);

        let path_tree = scan_blaze_home(
            &cx,
            &home_ro,
            "~/.blaze",
            UsageOptions { depth: 2, top: 24, by: StoreUsageBy::Path },
            alloc,
        ).expect("scan home");
        assert_eq!(path_tree.root.bytes, expected_total);

        let crate_tree = scan_blaze_home(
            &cx,
            &home_ro,
            "~/.blaze",
            UsageOptions { depth: 2, top: 24, by: StoreUsageBy::Crate },
            alloc,
        ).expect("scan home");
        assert_eq!(crate_tree.root.bytes, expected_total);

        // `prune_to_top` respects row budget and preserves exact root + folded `(other)` bytes.
        let mut pruned = sample_tree(alloc);
        pruned.finalize(UsageOptions { depth: 2, top: 4, by: StoreUsageBy::Hybrid }, alloc);
        assert!(pruned.root.node_count() <= 4, "row budget exceeded: {}", pruned.root.node_count());
        let child_sum: u64 = pruned.root.children.iter().map(|c| c.bytes).sum();
        assert_eq!(child_sum, pruned.root.bytes, "pruning must conserve total bytes exactly");
    }
}
