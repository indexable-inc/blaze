//! Zero-recursion iterative writer for `blaze-tab`.
//!
//! Serializes any [`blaze_data::Value`] losslessly into `blaze-tab` text using an explicit
//! allocator-backed stack (`cap::Vec<WriteFrame>`). Lists of maps automatically compress
//! into homogeneous or sparse union-schema tables (`[[col1 col2]; [v1 v2] [v3 _]]`) according
//! to [`TableMode`].

use core::alloc::Allocator;
use core::fmt;

use blaze_data::{Map, Step, Value};
use blaze_own::{Alloc, DropWith, Erased, LinearGuard, String, cap, replace_linear};

use crate::{Limits, append_path_step, is_bare_key, is_bare_value};

/// Whitespace layout for written `blaze-tab` output.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Style {
    /// Minimal whitespace for maximum LLM token density: `{a:1 b:2}`, `[[k v];[a 1] [b 2]]`.
    Compact,
    /// Human-readable indented layout with one row per line in tables and `indent` spaces per level.
    Pretty { indent: u8 },
}

/// Deterministic ordering for map keys and table columns.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum KeyOrder {
    /// Lexicographic by key UTF-8 bytes (canonical deterministic output regardless of build order).
    Sorted,
    /// Map insertion order (and first-seen order across rows for union-schema tables).
    Insertion,
}

/// Policy for automatic tabular compression of lists of maps.
/// Emit ordinary lists of maps when tables could exceed the reader's dimension or key budgets.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TableMode {
    /// Emit a table for homogeneous lists of `>= 1` non-empty maps, AND for sparse-schema lists
    /// of `>= 2` maps with at least one shared key whose average key coverage across rows is at
    /// least `min_coverage_pct` (0..=100, default 50), emitting `_` for absent keys.
    Auto { min_coverage_pct: u8 },
    /// Emit a table only when every row map has the exact same set of keys (NUON-compatible).
    HomogeneousOnly,
    /// Never emit tables; always write lists of maps as `[{...} {...}]`.
    Off,
}

/// Configuration for [`write_with`] and [`write_into`].
///
/// Writers fall back to ordinary maps when a table would exceed the reader's
/// dimension limits. They enforce depth but do not cap the total output bytes
/// or value count. Keep those within [`Limits`] for a subsequent read.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct WriteOptions {
    pub style: Style,
    pub keys: KeyOrder,
    pub tables: TableMode,
    /// Maximum container nesting depth permitted while writing ([`WriteWhat::TooDeep`] past it).
    pub most_depth: usize,
}

impl WriteOptions {
    /// Compact output, sorted keys, automatic homogeneous + sparse tables (>= 50% coverage).
    pub const COMPACT: WriteOptions = WriteOptions {
        style: Style::Compact,
        keys: KeyOrder::Sorted,
        tables: TableMode::Auto { min_coverage_pct: 50 },
        most_depth: Limits::MOST_DEPTH,
    };

    /// Pretty 2-space indented output, sorted keys, automatic homogeneous + sparse tables (>= 50%).
    pub const PRETTY: WriteOptions = WriteOptions {
        style: Style::Pretty { indent: 2 },
        keys: KeyOrder::Sorted,
        tables: TableMode::Auto { min_coverage_pct: 50 },
        most_depth: Limits::MOST_DEPTH,
    };
}

/// Why a write failed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum WriteWhat {
    /// Value nesting exceeded [`WriteOptions::most_depth`].
    TooDeep { most: usize },
}

/// Error returned while writing a [`Value`] to `blaze-tab`, naming the structural path and reason.
pub struct WriteError<A: Allocator> {
    path: cap::String,
    storage: A,
    pub what: WriteWhat,
}

impl<A: Allocator> WriteError<A> {
    /// The value's structural path, empty at the root.
    pub fn path(&self) -> &str {
        self.path.as_str()
    }
}

impl<A: Allocator> Drop for WriteError<A> {
    #[blaze::consumes]
    fn drop(&mut self) {
        let storage = Erased::new(&self.storage);
        replace_linear(&mut self.path, cap::String::new()).drop_with(storage.handle());
    }
}

impl<A: Allocator> PartialEq for WriteError<A> {
    fn eq(&self, other: &Self) -> bool {
        self.path.as_str() == other.path.as_str() && self.what == other.what
    }
}

impl<A: Allocator> Eq for WriteError<A> {}

impl<A: Allocator> fmt::Display for WriteError<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let path = match self.path.is_empty() {
            true => "the value",
            false => self.path.as_str(),
        };
        match self.what {
            WriteWhat::TooDeep { most } => write!(f, "{path}: nesting exceeds write limit of {most} containers"),
        }
    }
}

impl<A: Allocator> fmt::Debug for WriteError<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "WriteError({self})")
    }
}

impl<A: Allocator> core::error::Error for WriteError<A> {}

/// Writes `value` as compact `blaze-tab` text in `alloc` ([`WriteOptions::COMPACT`]).
pub fn write<'a, A: Allocator>(value: &Value<A>, alloc: Alloc<'a>) -> Result<String<Alloc<'a>>, WriteError<Alloc<'a>>> {
    write_with(value, WriteOptions::COMPACT, alloc)
}

/// Writes `value` as pretty-indented `blaze-tab` text in `alloc` ([`WriteOptions::PRETTY`]).
pub fn write_pretty<'a, A: Allocator>(
    value: &Value<A>,
    alloc: Alloc<'a>,
) -> Result<String<Alloc<'a>>, WriteError<Alloc<'a>>> {
    write_with(value, WriteOptions::PRETTY, alloc)
}

/// Writes `value` as `blaze-tab` text in `alloc` with explicit `options`.
pub fn write_with<'a, A: Allocator>(
    value: &Value<A>,
    options: WriteOptions,
    alloc: Alloc<'a>,
) -> Result<String<Alloc<'a>>, WriteError<Alloc<'a>>> {
    let mut out = String::new_in(alloc);
    with alloc = alloc { render(value, &mut out, options) }?;
    Ok(out)
}

struct Columns<'v, 'a, A: Allocator> {
    alloc: Alloc<'a>,
    positions: cap::BTreeMap<&'v str, usize>,
    cells: cap::Vec<(&'v str, Option<&'v Value<A>>)>,
}

impl<A: Allocator> Drop for Columns<'_, '_, A> {
    #[blaze::consumes]
    fn drop(&mut self) {
        replace_linear(&mut self.positions, cap::BTreeMap::new()).drop_with(self.alloc);
        replace_linear(&mut self.cells, cap::Vec::new()).drop_with_fn(&self.alloc, drop);
    }
}

enum WriteFrame<'v, 'a, A: Allocator> {
    List {
        items: &'v [Value<A>],
        next: usize,
    },
    Map {
        map: &'v Map<A>,
        next: usize,
    },
    Table {
        rows: core::iter::Enumerate<core::slice::Iter<'v, Value<A>>>,
        cols: Columns<'v, 'a, A>,
        row: usize,
        col: u16,
        in_row: bool,
    },
}

// Table uses seven words for Columns, three for Enumerate, one for the current row
// and one for the column, row flag and padding.
#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<WriteFrame<'static, 'static, Alloc<'static>>>() == 96);

// Both public output families share the same traversal without copying the rendered text.
pub(super) trait Output: fmt::Write {
    fn is_empty(&self) -> bool;
    fn push(&mut self, ch: char);
    fn push_str(&mut self, text: &str);
    fn push_hex(&mut self, bytes: &[u8]);
}

impl Output for String<Alloc<'_>> {
    fn is_empty(&self) -> bool {
        self.as_str().is_empty()
    }

    fn push(&mut self, ch: char) {
        String::push(self, ch);
    }

    fn push_str(&mut self, text: &str) {
        String::push_str(self, text);
    }

    fn push_hex(&mut self, bytes: &[u8]) {
        blaze_hex::encode_append(bytes, self);
    }
}

struct CapOutput<'o, 'a> {
    text: &'o mut cap::String,
    alloc: Alloc<'a>,
}

impl fmt::Write for CapOutput<'_, '_> {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        self.push_str(text);
        Ok(())
    }
}

impl Output for CapOutput<'_, '_> {
    fn is_empty(&self) -> bool {
        self.text.is_empty()
    }

    fn push(&mut self, ch: char) {
        with alloc = self.alloc { self.text.push(ch) };
    }

    fn push_str(&mut self, text: &str) {
        with alloc = self.alloc { self.text.push_str(text) };
    }

    fn push_hex(&mut self, bytes: &[u8]) {
        blaze_own::text::format_into(self, core::format_args!("{}", blaze_hex::Hex(bytes)));
    }
}

/// Appends `value` without recursion. Supply the allocator that owns `out`.
pub fn write_into<'a, A: Allocator>(
    value: &Value<A>,
    out: &mut cap::String,
    options: WriteOptions,
) -> Result<(), WriteError<Alloc<'a>>> using alloc: Alloc<'a> {
    render(value, &mut CapOutput { text: out, alloc }, options)
}

fn render<'a, A: Allocator>(
    value: &Value<A>,
    out: &mut impl Output,
    options: WriteOptions,
) -> Result<(), WriteError<Alloc<'a>>> using alloc: Alloc<'a> {
    let mut frames = LinearGuard::new(cap::Vec::<WriteFrame<'_, 'a, A>>::new(), move |frames| {
        frames.drop_with_fn(alloc, drop)
    });
    let stack = &mut *frames;
    let mut pending: Option<&Value<A>> = Some(value);
    let mut depth: usize = 0;
    let mut tables = TableSizes::default();

    loop {
        if let Some(current) = pending.take() {
            match current {
                Value::Null => out.push_str("null"),
                Value::Bool(true) => out.push_str("true"),
                Value::Bool(false) => out.push_str("false"),
                Value::Int(n) => blaze_own::text::format_into(out, core::format_args!("{n}")),
                Value::Float(x) => write_float(*x, out),
                Value::Text(text) => write_text_value(text.as_str(), out),
                Value::Bytes(bytes) => write_bytes(bytes.as_slice(), out),
                Value::List(list) => {
                    if depth >= options.most_depth {
                        return Err(too_deep(stack.as_slice(), options));
                    }
                    let items = list.as_slice();
                    if items.is_empty() {
                        out.push_str("[]");
                    } else if let Some(cols) = detect_table(items, options, &mut tables) {
                        if depth + 1 >= options.most_depth {
                            let mut error = too_deep(stack.as_slice(), options);
                            error.path.push_str("[0]");
                            return Err(error);
                        }
                        out.push_str("[[");
                        for (i, &(col, _)) in cols.cells.as_slice().iter().enumerate() {
                            if i > 0 {
                                out.push(' ');
                            }
                            write_key(col, out);
                        }
                        out.push_str("];");
                        stack.push(WriteFrame::Table {
                            rows: items.iter().enumerate(), cols, row: 0, col: 0, in_row: false,
                        });
                        depth += 1;
                    } else {
                        out.push('[');
                        stack.push(WriteFrame::List { items, next: 0 });
                        depth += 1;
                    }
                }
                Value::Map(map) => {
                    if depth >= options.most_depth {
                        return Err(too_deep(stack.as_slice(), options));
                    }
                    if map.is_empty() {
                        out.push_str("{}");
                    } else {
                        out.push('{');
                        stack.push(WriteFrame::Map { map, next: 0 });
                        depth += 1;
                    }
                }
            }
            continue;
        }

        let top = stack.len().saturating_sub(1);
        let Some(frame) = stack.get_mut_at(top) else {
            return Ok(());
        };

        match frame {
            WriteFrame::List { items, next } => {
                let idx = *next;
                if let Some((item, after)) = items.get(idx).zip(idx.checked_add(1)) {
                    *next = after;
                    match options.style {
                        Style::Compact => {
                            if idx > 0 {
                                out.push(' ');
                            }
                        }
                        Style::Pretty { indent } => write_indent(out, indent, depth),
                    }
                    pending = Some(item);
                } else {
                    depth = depth.saturating_sub(1);
                    drop(stack.pop());
                    if let Style::Pretty { indent } = options.style {
                        write_indent(out, indent, depth);
                    }
                    out.push(']');
                }
            }
            WriteFrame::Map { map, next } => {
                let idx = *next;
                let entry = match options.keys {
                    KeyOrder::Sorted => map.sorted_at(idx),
                    KeyOrder::Insertion => map.entry_at(idx),
                };
                if let Some(((key, val), after)) = entry.zip(idx.checked_add(1)) {
                    *next = after;
                    match options.style {
                        Style::Compact => {
                            if idx > 0 {
                                out.push(' ');
                            }
                        }
                        Style::Pretty { indent } => write_indent(out, indent, depth),
                    }
                    write_key(key, out);
                    out.push(':');
                    if matches!(options.style, Style::Pretty { .. }) {
                        out.push(' ');
                    }
                    pending = Some(val);
                } else {
                    depth = depth.saturating_sub(1);
                    drop(stack.pop());
                    if let Style::Pretty { indent } = options.style {
                        write_indent(out, indent, depth);
                    }
                    out.push('}');
                }
            }
            WriteFrame::Table { rows, cols, row, col, in_row } => {
                if !*in_row {
                    let next = rows.next().and_then(|(i, item)| item.as_map().map(|map| (i, map)));
                    if let Some((row_idx, map)) = next {
                        if depth >= options.most_depth {
                            return Err(too_deep(stack.as_slice(), options));
                        }
                        *row = row_idx;
                        // Charge comparisons to present keys. Looking up every absent
                        // header in every row can rescan long common prefixes.
                        for (key, value) in map.iter() {
                            if let Some(&index) = cols.positions.get(key) {
                                if let Some((_, cell)) = cols.cells.get_mut_at(index) {
                                    *cell = Some(value);
                                }
                            }
                        }
                        match options.style {
                            Style::Compact => {
                                if row_idx > 0 {
                                    out.push(' ');
                                }
                            }
                            Style::Pretty { indent } => write_indent(out, indent, depth),
                        }
                        out.push('[');
                        *in_row = true;
                        *col = 0;
                        depth += 1;
                    } else {
                        depth = depth.saturating_sub(1);
                        drop(stack.pop());
                        out.push(']');
                    }
                } else {
                    let col_idx = usize::from(*col);
                    if let Some(((_, cell), after)) = cols.cells.get_mut_at(col_idx).zip(col.checked_add(1)) {
                        *col = after;
                        if col_idx > 0 {
                            out.push(' ');
                        }
                        // Consuming each slot leaves it empty for the next row.
                        match cell.take() {
                            Some(cell) => pending = Some(cell),
                            None => out.push('_'),
                        }
                    } else {
                        out.push(']');
                        *in_row = false;
                        depth = depth.saturating_sub(1);
                    }
                }
            }
        }
    }
}

#[derive(Default)]
struct TableSizes {
    copied_keys: usize,
    min_bytes: usize,
}

fn detect_table<'v, 'a, A: Allocator>(
    items: &'v [Value<A>],
    options: WriteOptions,
    tables: &mut TableSizes,
) -> Option<Columns<'v, 'a, A>> using alloc: Alloc<'a> {
    let min_coverage_pct = match options.tables {
        TableMode::Off => return None,
        TableMode::HomogeneousOnly => 100u8,
        TableMode::Auto { min_coverage_pct } => min_coverage_pct,
    };
    if items.is_empty() || items.len() > Limits::MOST_ROWS {
        return None;
    }

    // Own both buffers before the first fallible step, including table rejection.
    let mut cols = Columns { alloc, positions: cap::BTreeMap::new(), cells: cap::Vec::new() };
    let mut total_present: usize = 0;
    let mut header_bytes = 0usize;
    let mut copied_keys = tables.copied_keys;
    let mut min_bytes = tables.min_bytes;

    for item in items {
        let map = item.as_map()?;
        total_present = total_present.checked_add(map.len())?;
        for (k, _) in map.iter() {
            copied_keys = copied_keys.checked_add(k.len())?;
            let next = cols.positions.len();
            if !cols.positions.contains_key(k) {
                if next >= Limits::MOST_COLUMNS {
                    return None;
                }
                // Include a separator, quotes and at most six bytes per escaped byte.
                header_bytes = header_bytes.checked_add(k.len().checked_mul(6)?)?.checked_add(3)?;
                if header_bytes > Limits::MOST_HEADER_BYTES {
                    return None;
                }
                let _ = cols.positions.insert(k, next);
                min_bytes = min_bytes.checked_add(k.len())?;
            }
        }
    }

    let col_count = cols.positions.len();
    if col_count == 0 {
        return None;
    }

    let Ok(total_cells) = Limits::table_cells(items.len(), col_count) else {
        return None;
    };
    let is_homogeneous = total_present == total_cells;

    let qualify = match options.tables {
        TableMode::Off => false,
        TableMode::HomogeneousOnly => is_homogeneous,
        TableMode::Auto { .. } => {
            if items.len() == 1 {
                true
            } else {
                // Require at least one shared key across rows (`total_present > col_count` by
                // pigeonhole) and coverage >= `min_coverage_pct`.
                total_present > col_count && meets_coverage(total_present, total_cells, min_coverage_pct)
            }
        }
    };

    if !qualify {
        return None;
    }

    // Besides the header names, count a separator (or row opener) and one value byte per cell.
    // Nested tables contribute their own rows, disjoint from their opening '['.
    min_bytes = min_bytes.checked_add(total_cells.checked_mul(2)?)?;
    if copied_keys > Limits::copied_key_budget(min_bytes) {
        return None;
    }
    cols.cells.reserve(col_count.min(256));
    for _ in 0..col_count {
        cols.cells.push(("", None));
    }
    for (sorted, (&name, position)) in cols.positions.iter_mut().enumerate() {
        if options.keys == KeyOrder::Sorted {
            *position = sorted;
        }
        cols.cells.get_mut_at(*position)?.0 = name;
    }
    *tables = TableSizes { copied_keys, min_bytes };
    Some(cols)
}

pub(super) fn meets_coverage(total_present: usize, total_cells: usize, min_coverage_pct: u8) -> bool {
    // Compare both words of each cross product, even for usize::MAX cells.
    let (present, present_hi) = total_present.carrying_mul(100, 0);
    let (required, required_hi) = total_cells.carrying_mul(usize::from(min_coverage_pct.min(100)), 0);
    (present_hi, present) >= (required_hi, required)
}

fn too_deep<'v, 'a, A: Allocator>(
    stack: &[WriteFrame<'v, 'a, A>],
    options: WriteOptions,
) -> WriteError<Alloc<'a>> using alloc: Alloc<'a> {
    WriteError {
        path: format_write_path(stack, options.keys),
        storage: alloc,
        what: WriteWhat::TooDeep { most: options.most_depth },
    }
}

fn format_write_path<'v, 'a, A: Allocator>(
    stack: &[WriteFrame<'v, 'a, A>],
    keys: KeyOrder,
) -> cap::String using alloc: Alloc<'a> {
    let mut path = cap::String::new();
    let mut out = CapOutput { text: &mut path, alloc };
    for frame in stack.iter() {
        match frame {
            WriteFrame::List { next, .. } => {
                if let Some(previous) = next.checked_sub(1) {
                    append_path_step(&mut out, Step::Index(previous));
                }
            }
            WriteFrame::Map { map, next } => {
                let Some(previous) = next.checked_sub(1) else { continue };
                let entry = match keys {
                    KeyOrder::Sorted => map.sorted_at(previous),
                    KeyOrder::Insertion => map.entry_at(previous),
                };
                if let Some((key, _)) = entry {
                    append_path_step(&mut out, Step::Key(key));
                }
            }
            WriteFrame::Table { cols, row, col, in_row, .. } => {
                if *in_row {
                    append_path_step(&mut out, Step::Index(*row));
                    if let Some(previous) = col.checked_sub(1) {
                        if let Some(&(col_name, _)) = cols.cells.as_slice().get(usize::from(previous)) {
                            append_path_step(&mut out, Step::Key(col_name));
                        }
                    }
                }
            }
        }
    }
    path
}

const SPACES: &str = "                                ";

fn write_indent(out: &mut impl Output, indent: u8, depth: usize) {
    out.push('\n');
    let mut spaces = depth.saturating_mul(usize::from(indent));
    while spaces >= SPACES.len() {
        out.push_str(SPACES);
        spaces = spaces.saturating_sub(SPACES.len());
    }
    if let Some(tail) = SPACES.get(..spaces) {
        out.push_str(tail);
    }
}

fn write_float(x: f64, out: &mut impl Output) {
    if x.is_nan() {
        out.push_str("nan");
    } else if x.is_infinite() {
        match x.is_sign_negative() {
            true => out.push_str("-inf"),
            false => out.push_str("inf"),
        }
    } else {
        blaze_own::text::format_into(out, core::format_args!("{x:?}"));
    }
}

fn write_bytes(bytes: &[u8], out: &mut impl Output) {
    out.push_str("0x[");
    out.push_hex(bytes);
    out.push(']');
}

fn write_text_value(text: &str, out: &mut impl Output) {
    if is_bare_value(text) {
        out.push_str(text);
    } else {
        write_quoted(text, out);
    }
}

fn write_key(key: &str, out: &mut impl Output) {
    if is_bare_key(key) {
        out.push_str(key);
    } else {
        write_quoted(key, out);
    }
}

fn write_quoted(text: &str, out: &mut impl Output) {
    out.push('"');
    let bytes = text.as_bytes();
    let mut run = 0usize;
    for ((i, &b), end) in bytes.iter().enumerate().zip(1usize..) {
        let short = match b {
            b'"' => "\\\"",
            b'\\' => "\\\\",
            b'\n' => "\\n",
            b'\r' => "\\r",
            b'\t' => "\\t",
            b'\0' => "\\0",
            0x08 => "\\b",
            0x0C => "\\f",
            0x00..=0x1F | 0x7F => "",
            _ => continue,
        };
        // Each run starts at zero or just after an escaped ASCII byte.
        // The match above stops only at ASCII, so both ends are scalar boundaries.
        if let Some(prefix) = text.get(run..i) {
            out.push_str(prefix);
        }
        match short.is_empty() {
            true => blaze_own::text::format_into(out, core::format_args!("\\u{{{b:x}}}")),
            false => out.push_str(short),
        }
        run = end;
    }
    if let Some(tail) = text.get(run..) {
        out.push_str(tail);
    }
    out.push('"');
}
