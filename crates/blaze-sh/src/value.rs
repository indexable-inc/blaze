//! Structured runtime values of `blaze-sh`: every composite value shares structure via
//! [`ARc`], [`PVec`], and [`PMap`] so cloning or passing a large table down a pipeline is O(1).

use core::cmp::Ordering;
use core::fmt;

use blaze_own::{ARc, Alloc, Rc, Share};
use blaze_own::cap::{String, Vec};

use crate::{MAX_BYTES, MAX_ITEMS, Scoped};
use crate::ast::Block;
use crate::error::{ErrorKind, ShellError};
use crate::persist::{PMap, PVec};
use crate::span::Span;

/// Newtype for byte sizes (`10kb`, `3MiB`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub struct Bytes(pub i64);

/// Newtype for durations in nanoseconds (`5sec`, `200ms`, `2hr`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub struct Nanos(pub i64);

/// UTC timestamp in nanoseconds since Unix epoch plus display timezone offset in seconds.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub struct DateTime {
    pub utc_ns: i64,
    pub offset_secs: i32,
}

/// Numeric range (`1..10`, `1..<10`, `1..2..10`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct RangeVal {
    pub start: i64,
    pub step: i64,
    pub end: Option<i64>,
    pub inclusive: bool,
}

impl RangeVal {
    /// Materialize bounded range into at most `cap` integers (rule 18).
    pub fn collect_bounded<'a>(&self, cap: usize, alloc: Alloc<'a>) -> Result<PVec<'a, Value<'a>>, ShellError<'a>> {
        let Some(end) = self.end else {
            return Err(ShellError::new(
                ErrorKind::Budget,
                Span::ZERO,
                "cannot materialize unbounded range without `take`",
                alloc,
            ));
        };
        if self.step == 0 {
            return Err(ShellError::new(ErrorKind::Type, Span::ZERO, "range step cannot be 0", alloc));
        }
        let mut out = PVec::new(alloc);
        let mut cur = self.start;
        let mut count = 0usize;
        loop {
            let in_bounds = if self.step > 0 {
                if self.inclusive { cur <= end } else { cur < end }
            } else if self.inclusive {
                cur >= end
            } else {
                cur > end
            };
            if !in_bounds {
                break;
            }
            if count >= cap.min(MAX_ITEMS) {
                return Err(ShellError::new(
                    ErrorKind::Budget,
                    Span::ZERO,
                    "range exceeds element budget",
                    alloc,
                ));
            }
            out.push(Value::Int(cur));
            count += 1;
            match cur.checked_add(self.step) {
                Some(next) => cur = next,
                None => break,
            }
        }
        Ok(out)
    }
}

/// Ordered persistent record (preserves key order, O(1) fork/clone, O(log_32 N) lookup).
#[derive(Clone, Debug)]
pub struct Record<'a> {
    pub keys: PVec<'a, ARc<'a, str>>,
    pub values: PVec<'a, Value<'a>>,
    pub index: PMap<'a, ARc<'a, str>, usize>,
}

impl<'a> Share for Record<'a> {}

impl<'a> Record<'a> {
    pub fn new(alloc: Alloc<'a>) -> Record<'a> {
        Record {
            keys: PVec::new(alloc),
            values: PVec::new(alloc),
            index: PMap::new(alloc),
        }
    }

    #[inline]
    pub fn alloc(&self) -> Alloc<'a> {
        self.keys.alloc()
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.keys.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.keys.is_empty()
    }

    pub fn get(&self, key: &str) -> Option<&Value<'a>> {
        let &idx = self.index.get(key)?;
        self.values.get(idx)
    }

    pub fn contains_key(&self, key: &str) -> bool {
        self.index.contains_key(key)
    }

    /// Insert or update `key` in place (CoW). Preserves existing column order on update.
    pub fn insert(&mut self, key: ARc<'a, str>, val: Value<'a>) {
        if let Some(&idx) = self.index.get(key.as_ref()) {
            self.values.set(idx, val);
        } else {
            let idx = self.keys.len();
            self.keys.push(key.share());
            self.values.push(val);
            self.index.insert(key, idx);
        }
    }

    pub fn insert_str(&mut self, key: &str, val: Value<'a>) {
        let k = Rc::from_str_in(key, self.alloc());
        self.insert(k, val);
    }

    /// Return a new record with `key` removed (preserves order of remaining keys).
    pub fn without(&self, key: &str) -> Record<'a> {
        debug_assert_eq!(self.keys.len(), self.values.len());
        if !self.contains_key(key) {
            return self.share();
        }
        let mut out = Record::new(self.alloc());
        for (k, v) in self.keys.iter().zip(self.values.iter()) {
            if k.as_ref() != key {
                out.insert(k.share(), v.share());
            }
        }
        out
    }

    pub fn iter(&self) -> impl Iterator<Item = (&str, &Value<'a>)> {
        debug_assert_eq!(self.keys.len(), self.values.len());
        self.keys.iter().map(|key| key.as_ref()).zip(self.values.iter())
    }
}

impl PartialEq for Record<'_> {
    fn eq(&self, other: &Self) -> bool {
        if self.len() != other.len() {
            return false;
        }
        for i in 0..self.len() {
            if self.keys.get(i) != other.keys.get(i) || self.values.get(i) != other.values.get(i) {
                return false;
            }
        }
        true
    }
}

/// Semantic display type for a dataframe [`Table`] column so renderers draw
/// rich custom representations (file/folder icons, proportional size bars, human
/// relative timestamps, process status dots, crate badges) without losing raw values.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub enum ColDisplay {
    #[default]
    Auto,
    /// File or directory entry (renders with file-type / folder icon).
    FileEntry,
    /// Hierarchical tree entry with box-drawing branch prefix + file/folder icon.
    TreeEntry,
    /// Byte size with proportional bar.
    FileSize,
    /// Duration column.
    Duration,
    /// Timestamp rendered as human relative time (`3m ago`, `2h ago`, `Nov 24`).
    HumanTime,
    /// Live status / boolean indicator dot.
    Status,
    /// OS process name.
    Process,
    /// Percentage with proportional bar.
    Percent,
    /// Rust crate / package name.
    Crate,
    /// Git commit author (renders with circular GitHub avatar / monogram badge + exact hover).
    GitAuthor,
    /// Git commit SHA / summary (renders monospace SHA + subject + full commit hover).
    GitCommit,
}

/// Columnar persistent table: a list of records sharing column headers, stored column-wise
/// so `select`, `reject`, `sort-by`, `where`, and rendering touch only needed columns and
/// O(1) cloning shares every column vector.
#[derive(Clone, Debug)]
pub struct Table<'a> {
    pub columns: PVec<'a, ARc<'a, str>>,
    pub cols: PVec<'a, PVec<'a, Value<'a>>>,
    pub col_display: PVec<'a, ColDisplay>,
    pub nrows: usize,
    /// When true (e.g. plain `ls`), renderers default to a dense multi-column `eza`-style
    /// icon grid; `ls -l` or piped transforms (`sort-by`, `where`, `select`) show the full table.
    pub default_grid: bool,
    /// Bitmask of column indices hidden by default in table views (e.g. `type` in `ls` where
    /// the file icon already communicates it); pipelines (`where`, `select`) still see all columns.
    pub hidden_mask: u64,
    /// Optional active sort `(col_idx, descending)` produced by `sort-by <col>` so table renderers
    /// display the sort indicator immediately and keep progressive values (`blaze-dust`) sorted.
    pub initial_sort: Option<(usize, bool)>,
}

impl<'a> Share for Table<'a> {}

impl<'a> Table<'a> {
    pub fn new(columns: PVec<'a, ARc<'a, str>>, alloc: Alloc<'a>) -> Table<'a> {
        let mut cols = PVec::new(alloc);
        let mut col_display = PVec::new(alloc);
        for _ in 0..columns.len() {
            cols.push(PVec::new(alloc));
            col_display.push(ColDisplay::Auto);
        }
        Table {
            columns,
            cols,
            col_display,
            nrows: 0,
            default_grid: false,
            hidden_mask: 0,
            initial_sort: None,
        }
    }

    /// Create an empty table with identical columns, [`ColDisplay`] metadata, and hidden-column defaults.
    pub fn empty_like(&self) -> Table<'a> {
        let alloc = self.alloc();
        let mut cols = PVec::new(alloc);
        for _ in 0..self.columns.len() {
            cols.push(PVec::new(alloc));
        }
        Table {
            columns: self.columns.share(),
            cols,
            col_display: self.col_display.share(),
            nrows: 0,
            default_grid: false,
            hidden_mask: self.hidden_mask,
            initial_sort: None,
        }
    }

    /// Mark column `col` as hidden by default in GUI table views.
    #[inline]
    pub fn hide_col(&mut self, col: usize) {
        if col < 64 {
            self.hidden_mask |= 1u64 << col;
        }
    }

    /// Mark column `name` as hidden by default in GUI table views.
    pub fn hide_col_by_name(&mut self, name: &str) {
        if let Some(ci) = self.col_index(name) {
            self.hide_col(ci);
        }
    }

    /// True when column `col` is hidden by default in GUI table views.
    #[inline]
    pub fn is_col_hidden(&self, col: usize) -> bool {
        col < 64 && ((self.hidden_mask >> col) & 1) != 0
    }

    /// Number of columns currently marked hidden by default.
    #[inline]
    pub fn hidden_col_count(&self) -> usize {
        let valid_bits = if self.columns.len() >= 64 {
            u64::MAX
        } else {
            (1u64 << self.columns.len()) - 1
        };
        usize::try_from((self.hidden_mask & valid_bits).count_ones()).unwrap_or(64)
    }

    /// Tag column `name` with a custom [`ColDisplay`] type.
    pub fn set_col_display(&mut self, name: &str, display: ColDisplay) {
        if let Some(ci) = self.col_index(name) {
            self.col_display.set(ci, display);
        }
    }

    #[inline]
    pub fn col_display(&self, col: usize) -> ColDisplay {
        self.col_display.get(col).copied().unwrap_or(ColDisplay::Auto)
    }

    pub fn from_col_names(names: &[&str], alloc: Alloc<'a>) -> Table<'a> {
        let mut columns = PVec::new(alloc);
        for &n in names {
            columns.push(Rc::from_str_in(n, alloc));
        }
        Table::new(columns, alloc)
    }

    #[inline]
    pub fn alloc(&self) -> Alloc<'a> {
        self.columns.alloc()
    }

    #[inline]
    pub fn ncols(&self) -> usize {
        self.columns.len()
    }

    #[inline]
    pub fn nrows(&self) -> usize {
        self.nrows
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.nrows == 0
    }

    pub fn col_index(&self, name: &str) -> Option<usize> {
        for i in 0..self.columns.len() {
            if self.columns.get(i).map(|s| s.as_ref()) == Some(name) {
                return Some(i);
            }
        }
        None
    }

    pub fn cell(&self, row: usize, col: usize) -> Option<&Value<'a>> {
        self.cols.get(col)?.get(row)
    }

    pub fn get_by_name(&self, row: usize, col_name: &str) -> Option<&Value<'a>> {
        let ci = self.col_index(col_name)?;
        self.cell(row, ci)
    }

    fn push_cells(&mut self, mut cell: impl FnMut(usize, &str) -> Value<'a>) {
        let alloc = self.alloc();
        for (c, name) in self.columns.iter().enumerate() {
            let mut col = self.cols.get(c).map(Share::share).unwrap_or_else(|| PVec::new(alloc));
            while col.len() < self.nrows {
                col.push(Value::Nothing);
            }
            let val = cell(c, name.as_ref());
            col.push(val);
            if c == self.cols.len() {
                self.cols.push(col);
            } else {
                self.cols.set(c, col);
            }
        }
        self.nrows = self.nrows.saturating_add(1);
    }

    /// Push a row of values aligned with `self.columns` (missing cells padded with `Nothing`).
    pub fn push_row_values(&mut self, row: &[Value<'a>]) {
        self.push_cells(|c, _| row.get(c).map(Share::share).unwrap_or(Value::Nothing));
    }

    /// Push a record as a row, extending columns if the record introduces new keys.
    pub fn push_record(&mut self, rec: &Record<'a>) {
        self.append_record(rec, usize::MAX);
    }

    /// Charge the entire rectangle, including padding for columns introduced by this row.
    pub(crate) fn try_push_record(&mut self, rec: &Record<'a>, span: Span) -> Result<(), ShellError<'a>> {
        let rows = self.nrows.saturating_add(1);
        let max_cols = MAX_ITEMS / rows;
        if rows > MAX_ITEMS || !self.append_record(rec, max_cols) {
            return Err(ShellError::new(ErrorKind::Budget, span, "table cell limit exceeded", self.alloc()));
        }
        Ok(())
    }

    fn append_record(&mut self, rec: &Record<'a>, max_cols: usize) -> bool {
        if self.ncols() > max_cols || rec.len() > max_cols {
            return false;
        }
        if self.columns != rec.keys {
            // Subtract existing columns from the persistent index once. Looking
            // up each new key in the growing header is quadratic for wide rows.
            let mut missing = rec.index.share();
            for key in self.columns.iter() {
                let _removed_column = missing.remove(key.as_ref());
            }
            if missing.len() > max_cols - self.ncols() {
                return false;
            }
            for key in rec.keys.iter() {
                if missing.contains_key(key.as_ref()) {
                    self.columns.push(key.share());
                    self.col_display.push(ColDisplay::Auto);
                }
            }
        }
        self.push_cells(|_, name| rec.get(name).map(Share::share).unwrap_or(Value::Nothing));
        true
    }

    /// Materialize row `row` as a [`Record`].
    pub fn row_record(&self, row: usize) -> Option<Record<'a>> {
        if row >= self.nrows {
            return None;
        }
        let mut rec = Record::new(self.alloc());
        for (c, name) in self.columns.iter().enumerate() {
            let v = self.cell(row, c).map(Share::share).unwrap_or(Value::Nothing);
            rec.insert(name.share(), v);
        }
        Some(rec)
    }

    pub(crate) fn require_row(&self, index: usize, span: Span) -> Result<Record<'a>, ShellError<'a>> {
        self.row_record(index).ok_or_else(|| ShellError::formatted(
            ErrorKind::IndexOutOfBounds,
            span,
            format_args!("row index {index} out of bounds for table with {} rows", self.nrows),
            self.alloc(),
        ))
    }

    /// Project a subset of columns in O(k) (shares each column's persistent vector!).
    pub fn select_columns(&self, names: &[&str]) -> Result<Table<'a>, ShellError<'a>> {
        let alloc = self.alloc();
        if names.len().saturating_mul(self.nrows.max(1)) > MAX_ITEMS {
            return Err(ShellError::new(ErrorKind::Budget, Span::ZERO, "table cell limit exceeded", alloc));
        }
        let mut columns = PVec::new(alloc);
        let mut cols = PVec::new(alloc);
        let mut col_display = PVec::new(alloc);
        for &n in names {
            let Some((ci, name, col)) = self.col_index(n).and_then(|ci| {
                Some((ci, self.columns.get(ci)?, self.cols.get(ci)?))
            }) else {
                return Err(ShellError::formatted(
                    ErrorKind::MissingColumn,
                    Span::ZERO,
                    format_args!("table has no column `{n}`"),
                    alloc,
                ));
            };
            columns.push(name.share());
            cols.push(col.share());
            col_display.push(self.col_display(ci));
        }
        Ok(Table {
            columns,
            cols,
            col_display,
            nrows: self.nrows,
            default_grid: false,
            hidden_mask: 0,
            initial_sort: None,
        })
    }

    /// Drop named columns in O(ncols), sharing every surviving column's persistent vector.
    pub fn reject_columns(&self, names: &[&str]) -> Table<'a> {
        let alloc = self.alloc();
        let mut columns = PVec::new(alloc);
        let mut cols = PVec::new(alloc);
        let mut col_display = PVec::new(alloc);
        let mut hidden_mask = 0u64;
        for (c, cname) in self.columns.iter().enumerate() {
            if !names.iter().any(|&drop| drop == cname.as_ref()) {
                let new_idx = columns.len();
                columns.push(cname.share());
                cols.push(self.cols.get(c).map(Share::share).unwrap_or_else(|| PVec::new(alloc)));
                col_display.push(self.col_display(c));
                if self.is_col_hidden(c) && new_idx < 64 {
                    hidden_mask |= 1u64 << new_idx;
                }
            }
        }
        Table {
            columns,
            cols,
            col_display,
            nrows: self.nrows,
            default_grid: false,
            hidden_mask,
            initial_sort: None,
        }
    }

    /// Lift records only when padding missing cells costs at most 16x the input fields.
    /// Otherwise preserve the sparse list instead of allocating a quadratic table.
    pub fn try_from_list(list: &PVec<'a, Value<'a>>, alloc: Alloc<'a>) -> Option<Table<'a>> {
        let mut budget = MAX_BYTES;
        Self::lift_records(list, alloc, &mut budget)
    }

    fn lift_records(list: &PVec<'a, Value<'a>>, alloc: Alloc<'a>, budget: &mut usize) -> Option<Table<'a>> {
        if list.is_empty() || list.len() > MAX_ITEMS {
            return None;
        }
        let mut fields = 0usize;
        let mut field_key_bytes = 0usize;
        let mut column_key_bytes = 0usize;
        let mut seen: PMap<'a, ARc<'a, str>, ()> = PMap::new(alloc);
        let mut columns = PVec::new(alloc);
        for item in list.iter() {
            let Value::Record(record) = item else { return None };
            fields = fields.checked_add(record.len())?;
            if fields > MAX_ITEMS {
                return None;
            }
            for key in record.keys.iter() {
                field_key_bytes = field_key_bytes.checked_add(key.len())?;
                if seen.insert(key.share(), ()).is_none() {
                    column_key_bytes = column_key_bytes.checked_add(key.len())?;
                    columns.push(key.share());
                }
            }
        }
        let cells = columns.len().checked_mul(list.len())?;
        if cells > fields.saturating_mul(16).min(MAX_ITEMS) {
            return None;
        }
        // The decoder already paid for fields. Additional sparse padding shares
        // the same allowance across all nested tables in the document.
        // Re-encoding emits a key even for each padded Nothing cell.
        let padding_keys = column_key_bytes.checked_mul(list.len())?.checked_sub(field_key_bytes)?;
        let left = budget.checked_sub(cells.checked_sub(fields)?.checked_mul(VALUE_SLOT)?)?
            .checked_sub(padding_keys)?;
        let mut table = Table::new(columns, alloc);
        for c in 0..table.ncols() {
            let name = table.columns.get(c)?.as_ref();
            let mut col = PVec::new(alloc);
            for item in list.iter() {
                let Value::Record(record) = item else { return None };
                col.push(record.get(name).map(Share::share).unwrap_or(Value::Nothing));
            }
            table.cols.set(c, col)?;
        }
        table.nrows = list.len();
        *budget = left;
        Some(table)
    }
}

impl PartialEq for Table<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.nrows == other.nrows && self.columns == other.columns && self.cols == other.cols
    }
}

/// One step in a runtime cell-path value (`$.a.0?.b`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PathMember<'a> {
    Field { name: ARc<'a, str>, optional: bool },
    Index { index: usize, optional: bool },
}

/// Captured closure: holds parameter names, AST body, and an **O(1) forked snapshot**
/// of the lexical bindings in scope where the closure was created.
#[derive(Clone, Debug)]
pub struct ClosureData<'a> {
    pub params: Scoped<'a, Vec<ARc<'a, str>>>,
    pub body: ARc<'a, Block<'a>>,
    pub captured: PMap<'a, ARc<'a, str>, Value<'a>>,
    pub span: Span,
}

/// A first-class structured value flowing through `blaze-sh` pipelines.
/// Filesystem entry classification carried by a first-class [`Value::Path`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub enum PathKind {
    #[default]
    Unknown,
    Dir,
    File,
    Symlink,
}

/// Which stream a timed external-command chunk arrived on.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum OutputStream {
    Stdout,
    Stderr,
}

impl OutputStream {
    pub const fn as_str(self) -> &'static str {
        match self {
            OutputStream::Stdout => "stdout",
            OutputStream::Stderr => "stderr",
        }
    }
}

/// One timestamped chunk emitted by an external command on `stdout` or `stderr`.
#[derive(Clone, Debug)]
pub struct OutputChunk<'a> {
    /// Monotonic nanoseconds elapsed since the command started.
    pub at: Nanos,
    /// Source stream (`Stdout` or `Stderr`).
    pub stream: OutputStream,
    /// Raw bytes received in this read.
    pub bytes: ARc<'a, [u8]>,
}

impl<'a> Share for OutputChunk<'a> {}

impl PartialEq for OutputChunk<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.at == other.at
            && self.stream == other.stream
            && self.bytes.as_ref() == other.bytes.as_ref()
    }
}

/// Structured, time-ordered output of an external command: preserves exact interleaved
/// `(at, stream, bytes)` arrival order alongside `exit_code` and total `duration`.
#[derive(Clone, Debug)]
pub struct CommandOutput<'a> {
    pub exit_code: i32,
    pub duration: Nanos,
    pub chunks: PVec<'a, OutputChunk<'a>>,
}

impl<'a> CommandOutput<'a> {
    pub(crate) fn fits_capture(&self) -> bool {
        self.chunks.len() <= MAX_ITEMS
            && self.chunks.iter().try_fold(MAX_BYTES, |left, ch| left.checked_sub(ch.bytes.len())).is_some()
    }

    /// Oversized host-constructed output has no byte representation. Shell paths
    /// reject it as a budget error before handing any bytes to consumers.
    pub fn stream_bytes(&self, stream: OutputStream, alloc: Alloc<'a>) -> Scoped<'a, Vec<u8>> {
        let mut out = Scoped::new(Vec::new(), alloc);
        if !self.fits_capture() {
            return out;
        }
        with alloc = alloc {
            for ch in self.chunks.iter() {
                if ch.stream == stream {
                    out.inner_mut().extend_from_slice(ch.bytes.as_ref());
                }
            }
        }
        out
    }

    pub fn stdout_bytes(&self, alloc: Alloc<'a>) -> Scoped<'a, Vec<u8>> {
        self.stream_bytes(OutputStream::Stdout, alloc)
    }

    pub fn stderr_bytes(&self, alloc: Alloc<'a>) -> Scoped<'a, Vec<u8>> {
        self.stream_bytes(OutputStream::Stderr, alloc)
    }

    fn write_stream(&self, stream: OutputStream, out: &mut impl fmt::Write, alloc: Alloc<'a>) -> fmt::Result {
        if !self.fits_capture() {
            return out.write_str("<output limit exceeded>");
        }
        let raw = self.stream_bytes(stream, alloc);
        match core::str::from_utf8(raw.as_slice()) {
            Ok(s) => out.write_str(s),
            Err(_) => write!(out, "<binary {} B>", raw.as_slice().len()),
        }
    }

    /// Decode the whole stream before passing it to a text consumer. Display
    /// placeholders for binary output must never become data or arguments.
    pub(crate) fn try_stdout_string(
        &self,
        span: Span,
        alloc: Alloc<'a>,
    ) -> Result<Scoped<'a, String>, ShellError<'a>> {
        if !self.fits_capture() {
            return Err(ShellError::new(ErrorKind::Budget, span, "output limit exceeded", alloc));
        }
        let raw = self.stdout_bytes(alloc);
        let text = core::str::from_utf8(raw.as_slice()).map_err(|err| {
            ShellError::formatted(ErrorKind::Format, span, format_args!("invalid stdout UTF-8: {err}"), alloc)
        })?;
        Ok(Scoped::new(with alloc = alloc { String::from_str(text) }, alloc))
    }

    pub fn stdout_string(&self, alloc: Alloc<'a>) -> Scoped<'a, String> {
        let mut out = Scoped::new(String::new(), alloc);
        if self.write_stream(OutputStream::Stdout, &mut out, alloc).is_err() {
            return Scoped::new(with alloc = alloc { String::from_str("<stdout formatting failed>") }, alloc);
        }
        out
    }

    pub fn stderr_string(&self, alloc: Alloc<'a>) -> Scoped<'a, String> {
        let mut out = Scoped::new(String::new(), alloc);
        if self.write_stream(OutputStream::Stderr, &mut out, alloc).is_err() {
            return Scoped::new(with alloc = alloc { String::from_str("<stderr formatting failed>") }, alloc);
        }
        out
    }

    pub fn stdout_value(&self, alloc: Alloc<'a>) -> Value<'a> {
        if !self.fits_capture() {
            return Value::error(ShellError::new(ErrorKind::Budget, Span::ZERO, "output limit exceeded", alloc), alloc);
        }
        let raw = self.stdout_bytes(alloc);
        match core::str::from_utf8(raw.as_slice()) {
            Ok(s) => Value::string(s, alloc),
            Err(_) => Value::binary(raw.as_slice(), alloc),
        }
    }

    pub fn stderr_value(&self, alloc: Alloc<'a>) -> Value<'a> {
        if !self.fits_capture() {
            return Value::error(ShellError::new(ErrorKind::Budget, Span::ZERO, "output limit exceeded", alloc), alloc);
        }
        let raw = self.stderr_bytes(alloc);
        match core::str::from_utf8(raw.as_slice()) {
            Ok(s) => Value::string(s, alloc),
            Err(_) => Value::binary(raw.as_slice(), alloc),
        }
    }

    /// Materialize the timed interleaved stream as a typed `Table` (`at`, `stream`, `text`).
    pub fn events_table(&self, alloc: Alloc<'a>) -> Table<'a> {
        let mut tbl = Table::from_col_names(&["at", "stream", "text"], alloc);
        tbl.set_col_display("at", ColDisplay::Duration);
        tbl.set_col_display("stream", ColDisplay::Status);
        if self.chunks.len() > MAX_ITEMS / 3 || !self.fits_capture() {
            return tbl;
        }
        for ch in self.chunks.iter() {
            let text_val = match core::str::from_utf8(ch.bytes.as_ref()) {
                Ok(s) => Value::string(s, alloc),
                Err(_) => Value::binary(ch.bytes.as_ref(), alloc),
            };
            tbl.push_row_values(&[
                Value::Duration(ch.at),
                Value::string(ch.stream.as_str(), alloc),
                text_val,
            ]);
        }
        tbl
    }

    pub fn stdout_len(&self) -> usize {
        self.chunks
            .iter()
            .filter(|c| c.stream == OutputStream::Stdout)
            .map(|c| c.bytes.len())
            .fold(0usize, usize::saturating_add)
    }

    pub fn stderr_len(&self) -> usize {
        self.chunks
            .iter()
            .filter(|c| c.stream == OutputStream::Stderr)
            .map(|c| c.bytes.len())
            .fold(0usize, usize::saturating_add)
    }
}

impl PartialEq for CommandOutput<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.exit_code == other.exit_code
            && self.duration == other.duration
            && self.chunks == other.chunks
    }
}

#[derive(Clone)]
pub enum Value<'a> {
    Nothing,
    Bool(bool),
    Int(i64),
    Float(f64),
    String(ARc<'a, str>),
    Path { path: ARc<'a, str>, kind: PathKind },
    Size(Bytes),
    Duration(Nanos),
    Date(DateTime),
    Range(RangeVal),
    Binary(ARc<'a, [u8]>),
    /// Structured external command output with time-ordered `stdout`/`stderr` chunks + exit code.
    Output(ARc<'a, CommandOutput<'a>>),
    List(PVec<'a, Value<'a>>),
    Record(Record<'a>),
    Table(Table<'a>),
    Closure(ARc<'a, ClosureData<'a>>),
    CellPath(ARc<'a, [PathMember<'a>]>),
    Error(ARc<'a, ShellError<'a>>),
}

impl<'a> Share for Value<'a> {}

// Debugging shared values must not recursively print closure captures or
// expand a shared list once for every path through it.
impl fmt::Debug for Value<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Value::Nothing => f.write_str("Nothing"),
            Value::Output(o) => f.debug_struct("Output")
                .field("exit_code", &o.exit_code).field("chunks", &o.chunks.len()).finish(),
            Value::Bool(_) | Value::Int(_) | Value::Float(_) | Value::String(_) | Value::Path { .. }
            | Value::Size(_) | Value::Duration(_) | Value::Date(_) | Value::Range(_) | Value::Binary(_)
            | Value::List(_) | Value::Record(_) | Value::Table(_) | Value::Closure(_)
            | Value::CellPath(_) | Value::Error(_) => self.format_cell(f),
        }
    }
}

// Reserving a slot per occurrence bounds even a tree of empty containers.
// The root is already owned and does not consume a child slot.
pub(crate) const VALUE_SLOT: usize = MAX_BYTES / MAX_ITEMS;
const VALUE_BUDGET: usize = MAX_BYTES + VALUE_SLOT;

// Compare against the truncated float, inspecting the fraction only on a tie,
// when the integer is exactly representable.
fn compare_int_float(n: i64, f: f64) -> Option<Ordering> {
    if f.is_nan() {
        return None;
    }
    let Some(integer) = crate::builtins::checked_integer(f) else {
        return Some(if f.is_sign_negative() { Ordering::Greater } else { Ordering::Less });
    };
    match n.cmp(&integer) {
        Ordering::Equal => crate::int_float(n).partial_cmp(&f),
        Ordering::Less => Some(Ordering::Less),
        Ordering::Greater => Some(Ordering::Greater),
    }
}

impl<'a> Value<'a> {
    pub fn string(s: &str, alloc: Alloc<'a>) -> Value<'a> {
        Value::String(Rc::from_str_in(s, alloc))
    }

    pub fn path(s: &str, kind: PathKind, alloc: Alloc<'a>) -> Value<'a> {
        Value::Path { path: Rc::from_str_in(s, alloc), kind }
    }

    pub fn binary(b: &[u8], alloc: Alloc<'a>) -> Value<'a> {
        Value::Binary(Rc::from_slice_in(b, alloc))
    }

    pub fn error(err: ShellError<'a>, alloc: Alloc<'a>) -> Value<'a> {
        Value::Error(Rc::new_in(err, alloc))
    }

    pub fn type_name(&self) -> &'static str {
        match self {
            Value::Nothing => "nothing",
            Value::Bool(_) => "bool",
            Value::Int(_) => "int",
            Value::Float(_) => "float",
            Value::String(_) => "string",
            Value::Path { .. } => "path",
            Value::Size(_) => "size",
            Value::Duration(_) => "duration",
            Value::Date(_) => "date",
            Value::Range(_) => "range",
            Value::Binary(_) => "binary",
            Value::Output(_) => "output",
            Value::List(_) => "list",
            Value::Record(_) => "record",
            Value::Table(_) => "table",
            Value::Closure(_) => "closure",
            Value::CellPath(_) => "cell-path",
            Value::Error(_) => "error",
        }
    }

    pub fn is_truthy(&self) -> bool {
        match self {
            Value::Nothing | Value::Bool(false) | Value::Error(_) => false,
            Value::Bool(true) => true,
            Value::Int(n) => *n != 0,
            Value::Float(f) => *f != 0.0 && !f.is_nan(),
            Value::String(s) => !s.is_empty(),
            Value::Path { path, .. } => !path.is_empty(),
            Value::Size(Bytes(n)) => *n != 0,
            Value::Duration(Nanos(n)) => *n != 0,
            Value::List(v) => !v.is_empty(),
            Value::Record(r) => !r.is_empty(),
            Value::Table(t) => !t.is_empty(),
            Value::Binary(b) => !b.is_empty(),
            Value::Output(o) => o.exit_code == 0,
            Value::Date(_) | Value::Range(_) | Value::Closure(_) | Value::CellPath(_) => true,
        }
    }

    pub fn as_str(&self) -> Option<&str> {
        match self {
            Value::String(s) => Some(s.as_ref()),
            Value::Path { path, .. } => Some(path.as_ref()),
            Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
            | Value::Size(_) | Value::Duration(_) | Value::Date(_) | Value::Range(_)
            | Value::Binary(_) | Value::Output(_) | Value::List(_) | Value::Record(_)
            | Value::Table(_) | Value::Closure(_) | Value::CellPath(_) | Value::Error(_) => None,
        }
    }

    pub fn as_int(&self) -> Option<i64> {
        match self {
            Value::Int(n) => Some(*n),
            Value::Nothing | Value::Bool(_) | Value::Float(_) | Value::String(_)
            | Value::Path { .. } | Value::Size(_) | Value::Duration(_) | Value::Date(_)
            | Value::Range(_) | Value::Binary(_) | Value::Output(_) | Value::List(_)
            | Value::Record(_) | Value::Table(_) | Value::Closure(_) | Value::CellPath(_)
            | Value::Error(_) => None,
        }
    }

    pub fn as_float(&self) -> Option<f64> {
        match self {
            Value::Float(f) => Some(*f),
            Value::Int(n) => Some(crate::int_float(*n)),
            Value::Nothing | Value::Bool(_) | Value::String(_) | Value::Path { .. }
            | Value::Size(_) | Value::Duration(_) | Value::Date(_) | Value::Range(_)
            | Value::Binary(_) | Value::Output(_) | Value::List(_) | Value::Record(_)
            | Value::Table(_) | Value::Closure(_) | Value::CellPath(_) | Value::Error(_) => None,
        }
    }

    /// Follow a single path member (`.name` or `.0`), returning `Nothing` when optional.
    pub fn follow_member(&self, member: &PathMember<'a>, span: Span, alloc: Alloc<'a>) -> Result<Value<'a>, ShellError<'a>> {
        match member {
            PathMember::Field { name, optional } => match self {
                Value::Record(r) => match r.get(name.as_ref()) {
                    Some(v) => Ok(v.share()),
                    None if *optional => Ok(Value::Nothing),
                    None => {
                        Err(ShellError::formatted(
                            ErrorKind::MissingColumn,
                            span,
                            format_args!("record has no field `{}`", name.as_ref()),
                            alloc,
                        ))
                    }
                },
                Value::Table(t) => match t.col_index(name.as_ref()).and_then(|ci| t.cols.get(ci)) {
                    Some(col) => Ok(Value::List(col.share())),
                    None if *optional => Ok(Value::Nothing),
                    None => {
                        Err(ShellError::formatted(
                            ErrorKind::MissingColumn,
                            span,
                            format_args!("table has no column `{}`", name.as_ref()),
                            alloc,
                        ))
                    }
                },
                Value::Output(o) if !o.fits_capture() => {
                    Err(ShellError::new(ErrorKind::Budget, span, "output limit exceeded", alloc))
                }
                Value::Output(o) => match name.as_ref() {
                    "stdout" => Ok(o.stdout_value(alloc)),
                    "stderr" => Ok(o.stderr_value(alloc)),
                    "exit_code" | "status" => Ok(Value::Int(i64::from(o.exit_code))),
                    "duration" => Ok(Value::Duration(o.duration)),
                    "events" | "chunks" | "streams" if o.chunks.len() > MAX_ITEMS / 3 => {
                        Err(ShellError::new(ErrorKind::Budget, span, "event table cell limit exceeded", alloc))
                    }
                    "events" | "chunks" | "streams" => Ok(Value::Table(o.events_table(alloc))),
                    _ if *optional => Ok(Value::Nothing),
                    other => {
                        Err(ShellError::formatted(
                            ErrorKind::MissingColumn,
                            span,
                            format_args!("output has no field `{other}` (expected stdout, stderr, exit_code, duration, or events)"),
                            alloc,
                        ))
                    }
                },
                Value::List(items) => {
                    // Column extraction across a list of records.
                    if items.len() > MAX_ITEMS {
                        return Err(ShellError::new(ErrorKind::Budget, span, "column limit exceeded", alloc));
                    }
                    let mut out = PVec::new(alloc);
                    for item in items.iter() {
                        match item {
                            Value::Record(r) => match r.get(name.as_ref()) {
                                Some(v) => out.push(v.share()),
                                None if *optional => out.push(Value::Nothing),
                                None => {
                                    return Err(ShellError::formatted(
                                        ErrorKind::MissingColumn,
                                        span,
                                        format_args!("record has no field `{}`", name.as_ref()),
                                        alloc,
                                    ));
                                }
                            },
                            other @ (Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
                            | Value::String(_) | Value::Path { .. } | Value::Size(_) | Value::Duration(_)
                            | Value::Date(_) | Value::Range(_) | Value::Binary(_) | Value::Output(_)
                            | Value::List(_) | Value::Table(_) | Value::Closure(_)
                            | Value::CellPath(_) | Value::Error(_)) => {
                                if *optional {
                                    out.push(Value::Nothing);
                                    continue;
                                }
                                return Err(ShellError::formatted(
                                    ErrorKind::Type,
                                    span,
                                    format_args!("cannot access field `{}` on {}", name.as_ref(), other.type_name()),
                                    alloc,
                                ));
                            }
                        }
                    }
                    Ok(Value::List(out))
                }
                Value::Nothing if *optional => Ok(Value::Nothing),
                other @ (Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
                | Value::String(_) | Value::Path { .. } | Value::Size(_) | Value::Duration(_)
                | Value::Date(_) | Value::Range(_) | Value::Binary(_) | Value::Closure(_)
                | Value::CellPath(_) | Value::Error(_)) => {
                    Err(ShellError::formatted(
                        ErrorKind::Type,
                        span,
                        format_args!("cannot access field `{}` on {}", name.as_ref(), other.type_name()),
                        alloc,
                    ))
                }
            },
            PathMember::Index { index, optional } => match self {
                Value::List(items) => match items.get(*index) {
                    Some(v) => Ok(v.share()),
                    None if *optional => Ok(Value::Nothing),
                    None => {
                        Err(ShellError::formatted(
                            ErrorKind::IndexOutOfBounds,
                            span,
                            format_args!("index {} out of bounds for list of length {}", index, items.len()),
                            alloc,
                        ))
                    }
                },
                Value::Table(t) => match t.row_record(*index) {
                    Some(r) => Ok(Value::Record(r)),
                    None if *optional => Ok(Value::Nothing),
                    None => {
                        Err(ShellError::formatted(
                            ErrorKind::IndexOutOfBounds,
                            span,
                            format_args!("row index {} out of bounds for table with {} rows", index, t.nrows()),
                            alloc,
                        ))
                    }
                },
                Value::Nothing if *optional => Ok(Value::Nothing),
                other @ (Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
                | Value::String(_) | Value::Path { .. } | Value::Size(_) | Value::Duration(_)
                | Value::Date(_) | Value::Range(_) | Value::Binary(_) | Value::Output(_)
                | Value::Record(_) | Value::Closure(_) | Value::CellPath(_) | Value::Error(_)) => {
                    Err(ShellError::formatted(
                        ErrorKind::Type,
                        span,
                        format_args!("cannot index {} by {}", other.type_name(), index),
                        alloc,
                    ))
                }
            },
        }
    }

    /// Total ordering suitable for `sort-by` and comparison operators.
    pub fn compare(&self, other: &Value<'a>) -> Option<Ordering> {
        match (self, other) {
            (Value::Nothing, Value::Nothing) => Some(Ordering::Equal),
            (Value::Bool(a), Value::Bool(b)) => Some(a.cmp(b)),
            (Value::Int(a), Value::Int(b)) => Some(a.cmp(b)),
            (Value::Float(a), Value::Float(b)) => a.partial_cmp(b),
            (Value::Int(a), Value::Float(b)) => compare_int_float(*a, *b),
            (Value::Float(a), Value::Int(b)) => compare_int_float(*b, *a).map(Ordering::reverse),
            (Value::String(a), Value::String(b)) => Some(a.as_ref().cmp(b.as_ref())),
            (Value::Path { path: a, .. }, Value::Path { path: b, .. }) => Some(a.as_ref().cmp(b.as_ref())),
            (Value::Path { path: a, .. }, Value::String(b)) => Some(a.as_ref().cmp(b.as_ref())),
            (Value::String(a), Value::Path { path: b, .. }) => Some(a.as_ref().cmp(b.as_ref())),
            (Value::Size(a), Value::Size(b)) => Some(a.cmp(b)),
            (Value::Duration(a), Value::Duration(b)) => Some(a.cmp(b)),
            (Value::Date(a), Value::Date(b)) => Some(a.cmp(b)),
            (Value::Binary(a), Value::Binary(b)) => Some(a.as_ref().cmp(b.as_ref())),
            (Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
            | Value::String(_) | Value::Path { .. } | Value::Size(_) | Value::Duration(_)
            | Value::Date(_) | Value::Range(_) | Value::Binary(_) | Value::Output(_)
            | Value::List(_) | Value::Record(_) | Value::Table(_) | Value::Closure(_)
            | Value::CellPath(_) | Value::Error(_),
            Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
            | Value::String(_) | Value::Path { .. } | Value::Size(_) | Value::Duration(_)
            | Value::Date(_) | Value::Range(_) | Value::Binary(_) | Value::Output(_)
            | Value::List(_) | Value::Record(_) | Value::Table(_) | Value::Closure(_)
            | Value::CellPath(_) | Value::Error(_)) => None,
        }
    }

    /// Compact single-cell display string (for table cells, string interpolation, `to text`).
    pub fn format_cell(&self, out: &mut impl fmt::Write) -> fmt::Result {
        if !self.fits_display() {
            return out.write_str("<display limit exceeded>");
        }
        self.write_cell(out)
    }

    fn fits_display(&self) -> bool {
        !matches!(self, Value::String(_) | Value::Path { .. } | Value::CellPath(_) | Value::Error(_))
            || self.measure(1, VALUE_BUDGET, &mut None).is_some()
    }

    fn write_cell(&self, out: &mut impl fmt::Write) -> fmt::Result {
        match self {
            Value::Nothing => Ok(()),
            Value::Bool(b) => write!(out, "{b}"),
            Value::Int(n) => write!(out, "{n}"),
            Value::Float(f) => write!(out, "{f}"),
            Value::String(s) => out.write_str(s.as_ref()),
            Value::Path { path, .. } => out.write_str(path.as_ref()),
            Value::Size(b) => format_size(*b, out),
            Value::Duration(d) => format_duration(*d, out),
            Value::Date(dt) => format_date(*dt, out),
            Value::Range(r) => {
                write!(out, "{}", r.start)?;
                if r.step != 1 {
                    write!(out, "..{}", r.start.saturating_add(r.step))?;
                }
                if r.inclusive {
                    out.write_str("..")?;
                } else {
                    out.write_str("..<")?;
                }
                if let Some(end) = r.end {
                    write!(out, "{end}")?;
                }
                Ok(())
            }
            Value::Binary(b) => write!(out, "<binary {} B>", b.len()),
            Value::Output(o) => o.write_stream(OutputStream::Stdout, out, o.chunks.alloc()),
            Value::List(l) => write!(out, "[list {} items]", l.len()),
            Value::Record(r) => write!(out, "{{record {} fields}}", r.len()),
            Value::Table(t) => write!(out, "[table {}x{}]", t.nrows(), t.ncols()),
            Value::Closure(_) => out.write_str("<closure>"),
            Value::CellPath(p) => {
                out.write_str("$")?;
                for m in p.iter() {
                    match m {
                        PathMember::Field { name, optional } => {
                            out.write_str(if *optional { "?." } else { "." })?;
                            out.write_str(name.as_ref())?;
                        }
                        PathMember::Index { index, optional } => {
                            out.write_str(if *optional { "?." } else { "." })?;
                            write!(out, "{index}")?;
                        }
                    }
                }
                Ok(())
            }
            Value::Error(e) => write!(out, "{}", &**e),
        }
    }

    pub(crate) fn try_display_string(
        &self,
        span: Span,
        alloc: Alloc<'a>,
    ) -> Result<Scoped<'a, String>, ShellError<'a>> {
        if let Value::Output(o) = self {
            return o.try_stdout_string(span, alloc);
        }
        if let Value::Binary(bytes) = self {
            if bytes.len() > MAX_BYTES {
                return Err(ShellError::new(ErrorKind::Budget, span, "binary exceeds byte limit", alloc));
            }
            let text = core::str::from_utf8(bytes.as_ref()).map_err(|err| {
                ShellError::formatted(ErrorKind::Format, span, format_args!("invalid binary UTF-8: {err}"), alloc)
            })?;
            return Ok(Scoped::new(with alloc = alloc { String::from_str(text) }, alloc));
        }
        if !self.fits_display() {
            return Err(ShellError::new(ErrorKind::Budget, span, "display limit exceeded", alloc));
        }
        let mut text = Scoped::new(String::new(), alloc);
        self.write_cell(&mut text).map_err(|fmt::Error| {
            ShellError::new(ErrorKind::Format, span, "value formatting failed", alloc)
        })?;
        if text.as_str().len() > MAX_BYTES {
            return Err(ShellError::new(ErrorKind::Budget, span, "display limit exceeded", alloc));
        }
        Ok(text)
    }

    pub fn to_display_string(&self, alloc: Alloc<'a>) -> Scoped<'a, String> {
        let mut s = Scoped::new(String::new(), alloc);
        if self.format_cell(&mut s).is_err() {
            return Scoped::new(with alloc = alloc { String::from_str("<value formatting failed>") }, alloc);
        }
        s
    }

    /// Convert to data, representing a failed conversion like any other shell error.
    /// Use `try_to_blaze_data` to distinguish failure from an error-valued input.
    pub fn to_blaze_data(&self, alloc: Alloc<'a>) -> blaze_data::Value<Alloc<'a>> {
        match self.try_to_blaze_data(Span::ZERO, alloc) {
            Ok(data) => data,
            Err(error) => Self::encode_error(&error, alloc),
        }
    }

    pub fn try_to_blaze_data(
        &self,
        span: Span,
        alloc: Alloc<'a>,
    ) -> Result<blaze_data::Value<Alloc<'a>>, ShellError<'a>> {
        // A closure serializes as a scalar. Its captured environment stays local.
        self.check_expansion(span, alloc, None)?;
        self.encode_data(alloc).map_err(|fmt::Error| {
            ShellError::new(ErrorKind::Format, span, "formatting a data value failed", alloc)
        })
    }

    pub(crate) fn check_structure(&self, span: Span, alloc: Alloc<'a>) -> Result<(), ShellError<'a>> {
        self.structure_bytes(span, alloc).map(|_| ())
    }

    pub(crate) fn structure_bytes(&self, span: Span, alloc: Alloc<'a>) -> Result<usize, ShellError<'a>> {
        self.check_expansion(span, alloc, Some(PMap::new(alloc)))
    }

    fn check_expansion(
        &self,
        span: Span,
        alloc: Alloc<'a>,
        mut captures: Option<PMap<'a, *const ClosureData<'a>, usize>>,
    ) -> Result<usize, ShellError<'a>> {
        let depth = if captures.is_some() { 64 } else { blaze_json::Limits::SHIPPED.most_depth };
        self.measure(depth, VALUE_BUDGET, &mut captures)
            .map(|left| VALUE_BUDGET - left)
            .ok_or_else(|| ShellError::new(ErrorKind::Budget, span, "value nesting or expansion limit exceeded", alloc))
    }

    // Charge each occurrence before allocating. Persistent sharing can otherwise turn
    // a few dozen list nodes into billions of output elements. Return unused bytes.
    fn measure(
        &self,
        depth: usize,
        bytes: usize,
        captures: &mut Option<PMap<'a, *const ClosureData<'a>, usize>>,
    ) -> Option<usize> {
        let slot = VALUE_SLOT;
        let mut left = bytes.checked_sub(slot)?;
        match self {
            Value::List(items) => {
                let child = depth.checked_sub(1)?;
                for item in items.iter() {
                    left = item.measure(child, left, captures)?;
                }
            }
            Value::Record(record) => {
                let child = depth.checked_sub(1)?;
                if record.keys.len() != record.values.len() {
                    return None;
                }
                for (key, value) in record.iter() {
                    left = value.measure(child, left.checked_sub(key.len())?, captures)?;
                }
            }
            Value::Table(table) => {
                let row_depth = depth.checked_sub(1)?;
                if table.ncols() > MAX_ITEMS || table.nrows() > MAX_ITEMS {
                    return None;
                }
                if table.cols.len() != table.ncols() || table.cols.iter().any(|col| col.len() != table.nrows()) {
                    return None;
                }
                left = left.checked_sub(table.nrows().checked_mul(slot)?)?;
                if table.is_empty() {
                    for key in table.columns.iter() {
                        left = left.checked_sub(slot)?.checked_sub(key.len())?;
                    }
                } else {
                    let cell_depth = row_depth.checked_sub(1)?;
                    for (c, key) in table.columns.iter().enumerate() {
                        left = left.checked_sub(table.nrows().checked_mul(key.len())?)?;
                        for r in 0..table.nrows() {
                            left = table.cell(r, c)?.measure(cell_depth, left, captures)?;
                        }
                    }
                }
            }
            Value::Closure(closure) => {
                if let Some(seen) = captures {
                    let id = Rc::as_ptr(closure);
                    // A previous walk with less depth available proves this path too.
                    if seen.get(&id).is_some_and(|&prior| prior <= depth) {
                        return Some(left);
                    }
                    let child = depth.checked_sub(1)?;
                    let _previous_depth = seen.insert(id, depth);
                    let mut remaining = Some(left);
                    closure.captured.for_each(&mut |_, value| {
                        remaining = remaining.and_then(|n| value.measure(child, n, captures));
                    });
                    return remaining;
                }
            }
            Value::String(s) | Value::Path { path: s, .. } => left = left.checked_sub(s.len())?,
            Value::Binary(data) => left = left.checked_sub(data.len())?,
            Value::Output(output) => {
                depth.checked_sub(1)?;
                left = left.checked_sub(output.chunks.len().checked_mul(core::mem::size_of::<OutputChunk<'a>>())?)?;
                if output.chunks.len() > MAX_ITEMS {
                    return None;
                }
                for chunk in output.chunks.iter() {
                    left = left.checked_sub(chunk.bytes.len())?;
                }
            }
            Value::Error(error) => {
                depth.checked_sub(1)?;
                left = left.checked_sub(error.message.as_str().len())?;
            }
            Value::CellPath(path) => {
                if path.len() > MAX_ITEMS {
                    return None;
                }
                for member in path.iter() {
                    let len = match member {
                        PathMember::Field { name, .. } => name.len(),
                        PathMember::Index { .. } => 20,
                    };
                    left = left.checked_sub(2)?.checked_sub(len)?;
                }
            }
            Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
            | Value::Size(_) | Value::Duration(_) | Value::Date(_) | Value::Range(_) => {}
        }
        Some(left)
    }

    fn encode_error(error: &ShellError<'a>, alloc: Alloc<'a>) -> blaze_data::Value<Alloc<'a>> {
        blaze_data::Value::record(alloc)
            .field("kind", error.kind.as_str())
            .field("message", error.message.as_str())
            .build()
    }

    fn encode_data(&self, alloc: Alloc<'a>) -> Result<blaze_data::Value<Alloc<'a>>, fmt::Error> {
        // The data format owns map keys and payloads in its allocator-parameterized containers.
        use blaze_data::ToValue;
        use blaze_own::{String as DataString, Vec as DataVec};

        Ok(match self {
            Value::Nothing => blaze_data::Value::Null,
            Value::Bool(b) => blaze_data::Value::Bool(*b),
            Value::Int(n) => blaze_data::Value::Int(blaze_data::Int::from_i64(*n)),
            Value::Float(f) => blaze_data::Value::Float(*f),
            Value::String(s) => s.as_ref().to_value(alloc),
            Value::Path { path, .. } => path.as_ref().to_value(alloc),
            Value::Size(Bytes(n)) => blaze_data::Value::Int(blaze_data::Int::from_i64(*n)),
            Value::Duration(Nanos(n)) => blaze_data::Value::Int(blaze_data::Int::from_i64(*n)),
            Value::Date(_) | Value::Range(_) | Value::Closure(_) | Value::CellPath(_) => {
                let mut text = DataString::new_in(alloc);
                self.format_cell(&mut text)?;
                blaze_data::Value::Text(text)
            }
            Value::Binary(b) => blaze_data::Value::Bytes(DataVec::from_slice_in(b.as_ref(), alloc)),
            Value::Output(o) => {
                let mut map = blaze_data::Map::new_in(alloc);
                map.insert(DataString::from_str_in("exit_code", alloc), o.exit_code.to_value(alloc));
                map.insert(DataString::from_str_in("duration_ns", alloc), o.duration.0.to_value(alloc));
                for (key, stream) in [("stdout", OutputStream::Stdout), ("stderr", OutputStream::Stderr)] {
                    let mut text = DataString::new_in(alloc);
                    o.write_stream(stream, &mut text, alloc)?;
                    map.insert(DataString::from_str_in(key, alloc), blaze_data::Value::Text(text));
                }
                blaze_data::Value::Map(map)
            }
            Value::List(items) => {
                let mut out = DataVec::with_capacity_in(items.len().min(MAX_ITEMS), alloc);
                for item in items.iter() {
                    out.push(item.encode_data(alloc)?);
                }
                blaze_data::Value::List(out)
            }
            Value::Record(rec) => {
                let mut map = blaze_data::Map::new_in(alloc);
                for (k, v) in rec.iter() {
                    map.insert(DataString::from_str_in(k, alloc), v.encode_data(alloc)?);
                }
                blaze_data::Value::Map(map)
            }
            Value::Table(t) => {
                let mut out = DataVec::with_capacity_in(t.nrows().min(MAX_ITEMS), alloc);
                for r in 0..t.nrows() {
                    let mut map = blaze_data::Map::new_in(alloc);
                    for (c, name) in t.columns.iter().enumerate() {
                        let data = match t.cell(r, c) {
                            Some(v) => v.encode_data(alloc)?,
                            None => blaze_data::Value::Null,
                        };
                        map.insert(DataString::from_str_in(name.as_ref(), alloc), data);
                    }
                    out.push(blaze_data::Value::Map(map));
                }
                blaze_data::Value::List(out)
            }
            Value::Error(e) => Self::encode_error(e, alloc),
        })
    }

    /// Convert a `blaze_data::Value` (from `blaze-json` or `blaze-toml`) into a `blaze-sh` Value,
    /// automatically lifting uniform lists of maps into columnar [`Table`]s!
    pub fn from_blaze_data(v: &blaze_data::Value<Alloc<'a>>, alloc: Alloc<'a>) -> Value<'a> {
        match Self::try_from_blaze_data(v, Span::ZERO, alloc) {
            Ok(value) => value,
            Err(err) => Value::error(err, alloc),
        }
    }

    pub(crate) fn try_from_blaze_data(
        v: &blaze_data::Value<Alloc<'a>>,
        span: Span,
        alloc: Alloc<'a>,
    ) -> Result<Value<'a>, ShellError<'a>> {
        // Direct callers can supply deeper trees than the structured readers accept.
        let mut budget = VALUE_BUDGET;
        Self::decode_data(v, span, alloc, blaze_json::Limits::SHIPPED.most_depth, &mut budget)
    }

    fn decode_data(
        v: &blaze_data::Value<Alloc<'a>>,
        span: Span,
        alloc: Alloc<'a>,
        remaining: usize,
        budget: &mut usize,
    ) -> Result<Value<'a>, ShellError<'a>> {
        if remaining == 0 && matches!(v, blaze_data::Value::List(_) | blaze_data::Value::Map(_)) {
            return Err(ShellError::new(ErrorKind::Budget, span, "data nesting limit exceeded", alloc));
        }
        let exhausted = || ShellError::new(ErrorKind::Budget, span, "data expansion limit exceeded", alloc);
        *budget = budget.checked_sub(VALUE_SLOT).ok_or_else(exhausted)?;
        Ok(match v {
            blaze_data::Value::Null => Value::Nothing,
            blaze_data::Value::Bool(b) => Value::Bool(*b),
            blaze_data::Value::Int(n) => {
                if let Some(i) = n.as_i64() {
                    Value::Int(i)
                } else {
                    return Err(ShellError::new(ErrorKind::Overflow, span, "integer outside i64 range", alloc));
                }
            }
            blaze_data::Value::Float(f) => Value::Float(*f),
            blaze_data::Value::Text(s) => {
                *budget = budget.checked_sub(s.len()).ok_or_else(exhausted)?;
                Value::string(s.as_str(), alloc)
            }
            blaze_data::Value::Bytes(b) => {
                *budget = budget.checked_sub(b.len()).ok_or_else(exhausted)?;
                Value::binary(b.as_slice(), alloc)
            }
            blaze_data::Value::List(items) => {
                let mut list = PVec::new(alloc);
                for item in items.iter() {
                    list.push(Self::decode_data(item, span, alloc, remaining - 1, budget)?);
                }
                match Table::lift_records(&list, alloc, budget) {
                    Some(table) => Value::Table(table),
                    None => Value::List(list),
                }
            }
            blaze_data::Value::Map(map) => {
                let mut rec = Record::new(alloc);
                for (k, val) in map.iter() {
                    *budget = budget.checked_sub(k.len()).ok_or_else(exhausted)?;
                    rec.insert_str(k, Self::decode_data(val, span, alloc, remaining - 1, budget)?);
                }
                Value::Record(rec)
            }
        })
    }
}

impl PartialEq for Value<'_> {
    fn eq(&self, other: &Self) -> bool {
        let mut remaining = MAX_ITEMS + 1;
        self.eq_bounded(other, blaze_json::Limits::SHIPPED.most_depth + 1, &mut remaining)
    }
}

impl<'a> Value<'a> {
    // Do not re-enter PartialEq through PVec for nested values. Shared children
    // can otherwise multiply comparison work at every level.
    fn eq_bounded(&self, other: &Self, depth: usize, remaining: &mut usize) -> bool {
        let Some(child) = depth.checked_sub(1) else { return false };
        let Some(left) = remaining.checked_sub(1) else { return false };
        *remaining = left;
        match (self, other) {
            (Value::Nothing, Value::Nothing) => true,
            (Value::Bool(a), Value::Bool(b)) => a == b,
            (Value::Int(a), Value::Int(b)) => a == b,
            (Value::Float(a), Value::Float(b)) => a == b,
            (Value::Int(a), Value::Float(b)) => compare_int_float(*a, *b) == Some(Ordering::Equal),
            (Value::Float(a), Value::Int(b)) => compare_int_float(*b, *a) == Some(Ordering::Equal),
            (Value::String(a), Value::String(b)) => a.as_ref() == b.as_ref(),
            (Value::Path { path: a, .. }, Value::Path { path: b, .. }) => a.as_ref() == b.as_ref(),
            (Value::Path { path: a, .. }, Value::String(b)) => a.as_ref() == b.as_ref(),
            (Value::String(a), Value::Path { path: b, .. }) => a.as_ref() == b.as_ref(),
            (Value::Size(a), Value::Size(b)) => a == b,
            (Value::Duration(a), Value::Duration(b)) => a == b,
            (Value::Date(a), Value::Date(b)) => a == b,
            (Value::Range(a), Value::Range(b)) => a == b,
            (Value::Binary(a), Value::Binary(b)) => a.as_ref() == b.as_ref(),
            (Value::Output(a), Value::Output(b)) => a.as_ref() == b.as_ref(),
            (Value::List(a), Value::List(b)) => {
                a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| x.eq_bounded(y, child, remaining))
            }
            (Value::Record(a), Value::Record(b)) => {
                a.keys == b.keys && a.values.len() == b.values.len()
                    && a.values.iter().zip(b.values.iter()).all(|(x, y)| x.eq_bounded(y, child, remaining))
            }
            (Value::Table(a), Value::Table(b)) => {
                a.nrows == b.nrows && a.columns == b.columns && a.cols.len() == b.cols.len()
                    && a.cols.iter().zip(b.cols.iter()).all(|(ac, bc)| {
                        ac.len() == bc.len()
                            && ac.iter().zip(bc.iter()).all(|(x, y)| x.eq_bounded(y, child, remaining))
                    })
            }
            (Value::CellPath(a), Value::CellPath(b)) => a.as_ref() == b.as_ref(),
            (Value::Error(a), Value::Error(b)) => a.as_ref() == b.as_ref(),
            (Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
            | Value::String(_) | Value::Path { .. } | Value::Size(_) | Value::Duration(_)
            | Value::Date(_) | Value::Range(_) | Value::Binary(_) | Value::Output(_)
            | Value::List(_) | Value::Record(_) | Value::Table(_) | Value::Closure(_)
            | Value::CellPath(_) | Value::Error(_),
            Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
            | Value::String(_) | Value::Path { .. } | Value::Size(_) | Value::Duration(_)
            | Value::Date(_) | Value::Range(_) | Value::Binary(_) | Value::Output(_)
            | Value::List(_) | Value::Record(_) | Value::Table(_) | Value::Closure(_)
            | Value::CellPath(_) | Value::Error(_)) => false,
        }
    }
}

/// Format `n` with ASCII thousands separators (`94,208`, `46,032,896`) with zero allocation.
pub fn format_u64_commas(n: u64, out: &mut impl fmt::Write) -> fmt::Result {
    let mut buf = [0u8; 27];
    let mut len = 0usize;
    let mut x = n;
    let mut group = 0usize;
    loop {
        if group == 3 {
            *buf.get_mut(len).ok_or(fmt::Error)? = b',';
            len += 1;
            group = 0;
        }
        let Ok(digit) = u8::try_from(x % 10) else { return Err(fmt::Error); };
        *buf.get_mut(len).ok_or(fmt::Error)? = b'0' + digit;
        len += 1;
        group += 1;
        x /= 10;
        if x == 0 {
            break;
        }
    }
    for &byte in buf.iter().take(len).rev() {
        out.write_char(char::from(byte))?;
    }
    Ok(())
}

/// Format an exact elapsed duration in seconds (`1h 11m 04s ago`, `13d 04h 22m ago`, `42s ago`).
pub fn format_exact_elapsed(age_secs: u64, out: &mut impl fmt::Write) -> fmt::Result {
    if age_secs < 60 {
        return write!(out, "{age_secs}s ago");
    }
    let mins = age_secs / 60;
    let secs = age_secs % 60;
    if mins < 60 {
        return write!(out, "{mins}m {secs:02}s ago");
    }
    let hrs = mins / 60;
    let rem_m = mins % 60;
    if hrs < 24 {
        return write!(out, "{hrs}h {rem_m:02}m {secs:02}s ago");
    }
    let days = hrs / 24;
    let rem_h = hrs % 24;
    write!(out, "{days}d {rem_h:02}h {rem_m:02}m ago")
}

/// Human-friendly IEC binary byte-size formatting (`512 B`, `14.2 KiB`, `3.1 MiB`, `1.4 GiB`).
pub fn format_size(Bytes(b): Bytes, out: &mut impl fmt::Write) -> fmt::Result {
    let neg = b < 0;
    let abs = b.unsigned_abs();
    if neg {
        out.write_char('-')?;
    }
    const KIB: u64 = 1024;
    const MIB: u64 = 1024 * 1024;
    const GIB: u64 = 1024 * 1024 * 1024;
    const TIB: u64 = 1024 * 1024 * 1024 * 1024;
    if abs < KIB {
        write!(out, "{abs} B")
    } else if abs < MIB {
        write_scaled(abs, KIB, "KiB", out)
    } else if abs < GIB {
        write_scaled(abs, MIB, "MiB", out)
    } else if abs < TIB {
        write_scaled(abs, GIB, "GiB", out)
    } else {
        write_scaled(abs, TIB, "TiB", out)
    }
}

fn write_scaled(val: u64, unit: u64, suffix: &str, out: &mut impl fmt::Write) -> fmt::Result {
    let whole = val / unit;
    let frac = ((val % unit) * 10) / unit;
    if frac == 0 {
        write!(out, "{whole} {suffix}")
    } else {
        write!(out, "{whole}.{frac} {suffix}")
    }
}

fn write_scaled_tight(val: u64, unit: u64, suffix: &str, out: &mut impl fmt::Write) -> fmt::Result {
    let whole = val / unit;
    let frac = ((val % unit) * 10) / unit;
    if frac == 0 {
        write!(out, "{whole}{suffix}")
    } else {
        write!(out, "{whole}.{frac}{suffix}")
    }
}

/// Human-friendly Nushell-style duration formatting (`420ns`, `12.4ms`, `15sec`, `4min 12sec`).
pub fn format_duration(Nanos(ns): Nanos, out: &mut impl fmt::Write) -> fmt::Result {
    let neg = ns < 0;
    let abs = ns.unsigned_abs();
    if neg {
        out.write_char('-')?;
    }
    const US: u64 = 1_000;
    const MS: u64 = 1_000_000;
    const SEC: u64 = 1_000_000_000;
    const MIN: u64 = 60 * SEC;
    const HR: u64 = 60 * MIN;
    const DAY: u64 = 24 * HR;
    if abs < US {
        write!(out, "{abs}ns")
    } else if abs < MS {
        write_scaled_tight(abs, US, "us", out)
    } else if abs < SEC {
        write_scaled_tight(abs, MS, "ms", out)
    } else if abs < MIN {
        write_scaled_tight(abs, SEC, "sec", out)
    } else if abs < HR {
        let m = abs / MIN;
        let s = (abs % MIN) / SEC;
        if s == 0 { write!(out, "{m}min") } else { write!(out, "{m}min {s}sec") }
    } else if abs < DAY {
        let h = abs / HR;
        let m = (abs % HR) / MIN;
        if m == 0 { write!(out, "{h}hr") } else { write!(out, "{h}hr {m}min") }
    } else {
        let d = abs / DAY;
        let h = (abs % DAY) / HR;
        if h == 0 { write!(out, "{d}day") } else { write!(out, "{d}day {h}hr") }
    }
}

/// Format UTC nanoseconds + offset as ISO 8601 (`YYYY-MM-DD HH:MM:SS±HH:MM`, civil calendar).
pub fn format_date(dt: DateTime, out: &mut impl fmt::Write) -> fmt::Result {
    let local_secs = dt.utc_ns.div_euclid(1_000_000_000) + i64::from(dt.offset_secs);
    let days = local_secs.div_euclid(86_400);
    let sec_of_day = local_secs.rem_euclid(86_400);
    let hour = sec_of_day / 3600;
    let minute = (sec_of_day % 3600) / 60;
    let second = sec_of_day % 60;
    let (year, month, day) = civil_from_days(days);
    write!(out, "{year:04}-{month:02}-{day:02} {hour:02}:{minute:02}:{second:02}")?;
    if dt.offset_secs == 0 {
        out.write_char('Z')
    } else {
        let sign = if dt.offset_secs < 0 { '-' } else { '+' };
        let abs = dt.offset_secs.unsigned_abs();
        write!(out, "{sign}{:02}:{:02}", abs / 3600, (abs % 3600) / 60)
    }
}

/// Format a [`DateTime`] as concise human relative time against `now_ns` (UTC nanoseconds,
/// passed in explicitly — never reads an ambient clock).
pub fn format_relative_time(dt: DateTime, now_ns: i64, out: &mut impl fmt::Write) -> fmt::Result {
    let s = now_ns.abs_diff(dt.utc_ns) / 1_000_000_000;
    if now_ns < dt.utc_ns && s != 0 {
        let ahead = s;
        return if ahead < 60 {
            write!(out, "in {ahead}s")
        } else if ahead < 3_600 {
            write!(out, "in {}m", ahead / 60)
        } else if ahead < 86_400 {
            write!(out, "in {}h", ahead / 3_600)
        } else {
            write!(out, "in {}d", ahead / 86_400)
        };
    }
    if s < 10 {
        out.write_str("just now")
    } else if s < 60 {
        write!(out, "{s}s ago")
    } else if s < 3_600 {
        write!(out, "{}m ago", s / 60)
    } else if s < 86_400 {
        write!(out, "{}h ago", s / 3_600)
    } else if s < 172_800 {
        out.write_str("yesterday")
    } else if s < 14 * 86_400 {
        write!(out, "{}d ago", s / 86_400)
    } else {
        let local_secs = dt.utc_ns.div_euclid(1_000_000_000) + i64::from(dt.offset_secs);
        let days = local_secs.div_euclid(86_400);
        let (year, month, day) = civil_from_days(days);
        let now_local = now_ns.div_euclid(1_000_000_000) + i64::from(dt.offset_secs);
        let (now_year, _, _) = civil_from_days(now_local.div_euclid(86_400));
        const MONTHS: [&str; 12] = [
            "Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec",
        ];
        let Ok(idx) = usize::try_from(month - 1) else { return Err(fmt::Error); };
        let mon = MONTHS.get(idx).ok_or(fmt::Error)?;
        if year == now_year {
            write!(out, "{mon} {day}")
        } else {
            write!(out, "{mon} {day}, {year}")
        }
    }
}

/// Howard Hinnant's civil-from-days algorithm (exact for all proleptic Gregorian dates).
fn civil_from_days(days_since_epoch: i64) -> (i64, i64, i64) {
    let z = days_since_epoch + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z.rem_euclid(146_097);
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let y = yoe + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = if m <= 2 { y + 1 } else { y };
    (year, m, d)
}
