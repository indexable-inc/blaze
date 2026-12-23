//! Zero-recursion iterative parser for `blaze-tab`.
//!
//! Reads UTF-8 bytes into a [`blaze_data::Value`] using [`blaze_data::Build`] and an explicit
//! allocator-backed stack of open containers (`cap::Vec<Frame>`). No function recurses,
//! no unchecked index or stop macro is used, and every error reports byte offset, `line:col`,
//! and structural path.

use core::ops::Range;

use blaze_data::{Build, Int, Step, Value};
use blaze_own::{Alloc, DropWith, Int as _, LinearGuard, String, cap, replace_linear};

use crate::{
    Duplicates, Expected, Limits, ReadError, What, append_path_step, is_bare_key_cont, is_bare_start, is_bare_value_cont,
    is_reserved_word, line_col,
};

/// Open container frame on the parser's explicit stack.
enum Frame {
    List { next_index: u32 },
    Map { need_sep: bool },
    MapValue { key: Range<usize> },
    // The innermost table owns the tail of headers. Its first column also
    // records the offset to restore in names, even for an empty column name.
    Table {
        first_col: usize,
        row_index: u32,
    },
    TableRow { col_index: u16 },
}

const _: () = assert!(Limits::MOST_VALUES <= 0xffff_ffff);
const _: () = assert!(Limits::MOST_ROWS <= 0xffff_ffff);
const _: () = assert!(Limits::MOST_COLUMNS <= 0xffff);

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<Frame>() == 24);

/// Result of checking separator / closing delimiter inside a container.
enum SepResult {
    Close,
    Continue,
}

struct Parser<'t, 'a> {
    text: &'t str,
    at: usize,
    most_depth: usize,
    most_number_len: usize,
    frames: cap::Vec<Frame>,
    // Map keys and table headers nest in parse order. Each boundary is the
    // length of a complete UTF-8 string, so popping a frame can reuse the tail.
    names: cap::String,
    headers: cap::Vec<Range<usize>>,
    build: Build<Alloc<'a>, Alloc<'a>>,
    copied_key_bytes: usize,
    values_left: usize,
    duplicates: Duplicates,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<Parser<'static, 'static>>() == 240);

impl Drop for Parser<'_, '_> {
    #[blaze::consumes]
    fn drop(&mut self) {
        let alloc = *self.build.alloc();
        replace_linear(&mut self.names, cap::String::new()).drop_with(alloc);
        replace_linear(&mut self.headers, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.frames, cap::Vec::new()).drop_with(alloc);
    }
}

/// Parses `bytes` as one `blaze-tab` [`Value`] in `alloc` under `limits`.
///
/// Enforces UTF-8, byte-length, nesting-depth, and number-length limits, rejects trailing tokens,
/// duplicate keys (under [`Duplicates::Refuse`]), duplicate table columns, and table row arity
/// mismatches.
pub fn read<'a>(bytes: &[u8], limits: Limits, alloc: Alloc<'a>) -> Result<Value<Alloc<'a>>, ReadError<Alloc<'a>>> {
    if bytes.len() > limits.most_bytes {
        return Err(ReadError {
            at: 0,
            line: 1,
            col: 1,
            path: String::new_in(alloc),
            what: What::TooLarge { len: bytes.len(), most: limits.most_bytes },
        });
    }
    let text = match core::str::from_utf8(bytes) {
        Ok(text) => text,
        Err(error) => {
            let at = error.valid_up_to();
            let (line, col) = line_col(bytes, at);
            return Err(ReadError { at, line, col, path: String::new_in(alloc), what: What::Utf8 });
        }
    };

    let parser = Parser {
        text,
        at: 0,
        most_depth: limits.most_depth,
        most_number_len: limits.most_number_len,
        frames: cap::Vec::new(),
        names: cap::String::new(),
        headers: cap::Vec::new(),
        build: Build::new_in(alloc, alloc),
        copied_key_bytes: 0,
        values_left: Limits::MOST_VALUES,
        duplicates: limits.duplicates,
    };

    parser.parse_document()
}

impl<'t, 'a> Parser<'t, 'a> {
    fn bytes(&self) -> &'t [u8] {
        self.text.as_bytes()
    }

    fn peek(&self) -> Option<u8> {
        self.bytes().get(self.at).copied()
    }

    fn peek_at(&self, pos: usize) -> Option<u8> {
        self.bytes().get(pos).copied()
    }

    fn current_path(&self, extra_key: Option<&str>) -> String<Alloc<'a>> {
        let mut out = String::new_in(*self.build.alloc());
        let mut frames = self.frames.as_slice().iter();
        while let Some(frame) = frames.next() {
            match frame {
                Frame::List { next_index } => {
                    append_path_step(&mut out, Step::Index(next_index.widen_to::<usize>()));
                }
                Frame::MapValue { key } => {
                    if let Some(name) = self.names.as_str().get(key.clone()) {
                        append_path_step(&mut out, Step::Key(name));
                    }
                }
                Frame::Table { first_col, row_index } => {
                    append_path_step(&mut out, Step::Index(row_index.widen_to::<usize>()));
                    if let Some(Frame::TableRow { col_index }) = frames.as_slice().first() {
                        if let Some(col_name) = self.column_name(*first_col, usize::from(*col_index)) {
                            append_path_step(&mut out, Step::Key(col_name));
                        }
                    }
                }
                Frame::Map { .. } | Frame::TableRow { .. } => {}
            }
        }
        if let Some(key) = extra_key {
            append_path_step(&mut out, Step::Key(key));
        }
        out
    }

    fn err(&self, at: usize, what: What) -> ReadError<Alloc<'a>> {
        let (line, col) = line_col(self.bytes(), at);
        ReadError { at, line, col, path: self.current_path(None), what }
    }

    fn err_with_key(&self, at: usize, key: &str, what: What) -> ReadError<Alloc<'a>> {
        let (line, col) = line_col(self.bytes(), at);
        ReadError { at, line, col, path: self.current_path(Some(key)), what }
    }

    fn unexpected(&self, at: usize, expected: Expected) -> ReadError<Alloc<'a>> {
        match self.text.get(at..).and_then(|s| s.chars().next()) {
            None => self.err(at, What::End { expected }),
            Some(found) => self.err(at, What::Unexpected { found, expected }),
        }
    }

    fn after(&self, at: usize, count: usize, expected: Expected) -> Result<usize, ReadError<Alloc<'a>>> {
        at.checked_add(count).ok_or_else(|| self.err(self.text.len(), What::End { expected }))
    }

    fn skip_ws_and_comments_from(&self, mut pos: usize) -> usize {
        let bytes = self.bytes();
        let mut comment = false;
        while pos < bytes.len() {
            let Some(&b) = bytes.get(pos) else { break };
            if comment {
                if b.is_ascii_control() && !is_layout(bytes, pos) {
                    break;
                }
                comment = b != b'\n';
            } else if b == b'#' {
                comment = true;
            } else if !is_layout(bytes, pos) {
                break;
            }
            pos += 1;
        }
        pos
    }

    fn skip_ws_and_comments(&mut self) {
        self.at = self.skip_ws_and_comments_from(self.at);
    }

    /// Consumes whitespace/comments, an optional comma if `need_sep`, and detects closing byte `close`.
    fn container_sep(&mut self, close: u8, need_sep: bool, sep_expected: Expected) -> Result<SepResult, ReadError<Alloc<'a>>> {
        let before = self.at;
        self.skip_ws_and_comments();
        if self.peek() == Some(close) {
            return Ok(SepResult::Close);
        }
        if !need_sep {
            return Ok(SepResult::Continue);
        }
        let had_ws = self.at > before;
        if self.peek() == Some(b',') {
            self.at = self.after(self.at, 1, sep_expected)?;
            self.skip_ws_and_comments();
            if self.peek() == Some(close) {
                return Ok(SepResult::Close);
            }
            return Ok(SepResult::Continue);
        }
        if had_ws {
            return Ok(SepResult::Continue);
        }
        Err(self.unexpected(self.at, sep_expected))
    }

    /// Updates the enclosing frame after a complete value (scalar or closed container) was produced.
    fn finish_value(&mut self) -> Result<(), ReadError<Alloc<'a>>> {
        let Some(frame) = self.frames.as_mut_slice().last_mut() else {
            return Ok(());
        };
        match frame {
            Frame::List { next_index } => {
                let Some(next) = next_index.checked_add(1) else {
                    return Err(self.err(self.at, What::TooMany { kind: "values", most: Limits::MOST_VALUES }));
                };
                *next_index = next;
            }
            Frame::MapValue { key } => {
                self.names.truncate(key.start);
                *frame = Frame::Map { need_sep: true };
            }
            Frame::TableRow { col_index } => {
                let Some(next) = col_index.checked_add(1) else {
                    return Err(self.err(self.at, What::TooMany { kind: "table columns", most: Limits::MOST_COLUMNS }));
                };
                *col_index = next;
            }
            Frame::Map { .. } | Frame::Table { .. } => {}
        }
        Ok(())
    }

    fn parse_document(mut self) -> Result<Value<Alloc<'a>>, ReadError<Alloc<'a>>> {
        self.skip_ws_and_comments();
        self.parse_value(Expected::Value)?;

        loop {
            match self.frames.as_slice().last() {
                None => break,
                Some(Frame::List { next_index }) => {
                    let need_sep = *next_index != 0;
                    match self.container_sep(b']', need_sep, Expected::SeparatorOrEndList)? {
                        SepResult::Close => {
                            self.at = self.after(self.at, 1, Expected::SeparatorOrEndList)?;
                            self.build.end();
                            drop(self.frames.pop());
                            self.finish_value()?;
                        }
                        SepResult::Continue => {
                            let expected = match need_sep {
                                true => Expected::Value,
                                false => Expected::ValueOrEndList,
                            };
                            self.parse_value(expected)?;
                        }
                    }
                }
                Some(Frame::MapValue { .. }) => return Err(self.unexpected(self.at, Expected::Value)),
                Some(Frame::Map { need_sep }) => {
                    let need_sep = *need_sep;
                    match self.container_sep(b'}', need_sep, Expected::SeparatorOrEndMap)? {
                        SepResult::Close => {
                            self.at = self.after(self.at, 1, Expected::SeparatorOrEndMap)?;
                            self.build.end();
                            drop(self.frames.pop());
                            self.finish_value()?;
                        }
                        SepResult::Continue => {
                            let expected = match need_sep {
                                true => Expected::Key,
                                false => Expected::KeyOrEndMap,
                            };
                            let key_at = self.at;
                            let key = self.parse_key(expected)?;
                            self.skip_ws_and_comments();
                            if self.peek() != Some(b':') {
                                return Err(self.unexpected(self.at, Expected::Colon));
                            }
                            self.at = self.after(self.at, 1, Expected::Colon)?;
                            let start = self.names.len();
                            with alloc = *self.build.alloc() { self.names.push_str(key.as_str()) };
                            if let Some(frame) = self.frames.as_mut_slice().last_mut() {
                                *frame = Frame::MapValue { key: start..self.names.len() };
                            }
                            match self.duplicates {
                                Duplicates::Refuse => {
                                    if self.build.key(key).is_err() {
                                        return Err(self.err(key_at, What::DuplicateKey));
                                    }
                                }
                                Duplicates::LastWins => self.build.key_last_wins(key),
                            }
                            self.skip_ws_and_comments();
                            self.parse_value(Expected::Value)?;
                        }
                    }
                }
                Some(Frame::Table { first_col, row_index }) => {
                    let start = *first_col;
                    let row = row_index.widen_to::<usize>();
                    match self.container_sep(b']', row != 0, Expected::SeparatorOrEndTable)? {
                        SepResult::Close => {
                            let Some(first) = self.headers.as_slice().get(start) else {
                                return Err(self.err(self.at, What::EmptyTableHeader));
                            };
                            self.names.truncate(first.start);
                            self.headers.truncate(start);
                            self.at = self.after(self.at, 1, Expected::SeparatorOrEndTable)?;
                            self.build.end();
                            drop(self.frames.pop());
                            self.finish_value()?;
                        }
                        SepResult::Continue => {
                            if self.peek() != Some(b'[') {
                                return Err(self.unexpected(self.at, Expected::RowOrEndTable));
                            }
                            if self.frames.len() >= self.most_depth {
                                return Err(self.err(self.at, What::TooDeep { most: self.most_depth }));
                            }
                            // The preceding row passed this same bound before it was opened.
                            let Some(columns) = self.headers.as_slice().get(start..) else {
                                return Err(self.err(self.at, What::EmptyTableHeader));
                            };
                            let rows = row.checked_add(1).ok_or_else(|| {
                                self.err(self.at, What::TooMany { kind: "table rows", most: Limits::MOST_ROWS })
                            })?;
                            let _ = Limits::table_cells(rows, columns.len())
                                .map_err(|what| self.err(self.at, what))?;
                            self.charge_value()?;
                            self.at = self.after(self.at, 1, Expected::RowOrEndTable)?;
                            self.build.start_map(0);
                            with alloc = *self.build.alloc() { self.frames.push(Frame::TableRow { col_index: 0 }) };
                        }
                    }
                }
                Some(Frame::TableRow { col_index }) => {
                    let col_index = usize::from(*col_index);
                    let (row_index, col_count) = self.enclosing_table_info()?;
                    match self.container_sep(b']', col_index != 0, Expected::SeparatorOrEndRow)? {
                        SepResult::Close => {
                            if col_index < col_count {
                                return Err(self.err(
                                    self.at,
                                    What::RowArity { row: row_index, expected: col_count, found: col_index },
                                ));
                            }
                            self.at = self.after(self.at, 1, Expected::SeparatorOrEndRow)?;
                            self.build.end();
                            drop(self.frames.pop());
                            if let Some(Frame::Table { row_index, .. }) = self.frames.as_mut_slice().last_mut() {
                                let Some(next) = row_index.checked_add(1) else {
                                    return Err(self.err(self.at, What::TooMany { kind: "table rows", most: Limits::MOST_ROWS }));
                                };
                                *row_index = next;
                            }
                        }
                        SepResult::Continue => {
                            if col_index >= col_count {
                                let found = col_index.checked_add(1).ok_or_else(|| {
                                    self.err(self.at, What::TooMany { kind: "table columns", most: Limits::MOST_COLUMNS })
                                })?;
                                return Err(self.err(self.at, What::RowArity { row: row_index, expected: col_count, found }));
                            }
                            if self.try_consume_absent()? {
                                self.finish_value()?;
                            } else {
                                let key = self.copy_table_col(col_index)?;
                                self.build.key_last_wins(key);
                                self.parse_value(Expected::CellOrEndRow)?;
                            }
                        }
                    }
                }
            }
        }

        self.skip_ws_and_comments();
        if self.peek().is_some() {
            return Err(self.unexpected(self.at, Expected::End));
        }

        let at = self.at;
        let bytes = self.bytes();
        let alloc = *self.build.alloc();
        match core::mem::replace(&mut self.build, Build::new_in(alloc, alloc)).finish() {
            Some(value) => Ok(value),
            None => {
                let (line, col) = line_col(bytes, at);
                Err(ReadError { at, line, col, path: String::new_in(alloc), what: What::End { expected: Expected::Value } })
            }
        }
    }

    fn enclosing_table_info(&self) -> Result<(usize, usize), ReadError<Alloc<'a>>> {
        let idx = self.frames.len().saturating_sub(2);
        let Some(Frame::Table { first_col, row_index }) = self.frames.as_slice().get(idx) else {
            return Err(self.unexpected(self.at, Expected::RowOrEndTable));
        };
        let columns = self.headers.as_slice().get(*first_col..).ok_or_else(|| self.err(self.at, What::EmptyTableHeader))?;
        Ok((row_index.widen_to::<usize>(), columns.len()))
    }

    fn column_name(&self, first_col: usize, index: usize) -> Option<&str> {
        let range = self.headers.as_slice().get(first_col..)?.get(index)?;
        self.names.as_str().get(range.clone())
    }

    // A single long header can otherwise be duplicated once per tiny cell.
    // Charge only present cells, across all tables, before allocating the key.
    fn copy_table_col(&mut self, index: usize) -> Result<String<Alloc<'a>>, ReadError<Alloc<'a>>> {
        let idx = self.frames.len().saturating_sub(2);
        let Some(Frame::Table { first_col, .. }) = self.frames.as_slice().get(idx) else {
            return Err(self.unexpected(self.at, Expected::RowOrEndTable));
        };
        let Some(key) = self.column_name(*first_col, index) else {
            return Err(self.unexpected(self.at, Expected::ColumnName));
        };
        let most = Limits::copied_key_budget(self.text.len());
        let len = self.copied_key_bytes.saturating_add(key.len());
        if len > most {
            return Err(self.err(self.at, What::TooLarge { len, most }));
        }
        let owned = String::from_str_in(key, *self.build.alloc());
        self.copied_key_bytes = len;
        Ok(owned)
    }

    /// Returns `true` and advances past `_` if the cursor stands at the exact absent sentinel `_`.
    fn try_consume_absent(&mut self) -> Result<bool, ReadError<Alloc<'a>>> {
        if self.peek() != Some(b'_') {
            return Ok(false);
        }
        let next = self.after(self.at, 1, Expected::CellOrEndRow)?;
        if self.peek_at(next).is_some_and(is_bare_value_cont) {
            return Ok(false);
        }
        self.at = next;
        Ok(true)
    }

    // Each ordinary value and each implicit table-row map consumes a slot.
    // Never reserve rows or fields from a claimed dimension.
    fn charge_value(&mut self) -> Result<(), ReadError<Alloc<'a>>> {
        self.values_left = self.values_left.checked_sub(1).ok_or_else(|| {
            self.err(self.at, What::TooMany { kind: "values", most: Limits::MOST_VALUES })
        })?;
        Ok(())
    }

    /// Parses one value at the cursor: either pushes a scalar to `build` and calls `finish_value`,
    /// or opens a container (`List`, `Map`, or `Table`) onto `frames`.
    fn parse_value(&mut self, expected: Expected) -> Result<(), ReadError<Alloc<'a>>> {
        self.charge_value()?;
        let at = self.at;
        match self.peek() {
            Some(b'{') => {
                if self.frames.len() >= self.most_depth {
                    return Err(self.err(at, What::TooDeep { most: self.most_depth }));
                }
                self.at = self.after(self.at, 1, expected)?;
                self.build.start_map(0);
                with alloc = *self.build.alloc() { self.frames.push(Frame::Map { need_sep: false }) };
                Ok(())
            }
            Some(b'[') => {
                if self.frames.len() >= self.most_depth {
                    return Err(self.err(at, What::TooDeep { most: self.most_depth }));
                }
                let start = self.after(at, 1, expected)?;
                let inner_pos = self.skip_ws_and_comments_from(start);
                if let Some(len) = self.table_header_len(inner_pos) {
                    if len > Limits::MOST_HEADER_BYTES {
                        return Err(self.err(inner_pos, What::TooLarge { len, most: Limits::MOST_HEADER_BYTES }));
                    }
                    with alloc = *self.build.alloc() { self.open_table(inner_pos) }
                } else {
                    self.at = start;
                    self.build.start_list(0);
                    with alloc = *self.build.alloc() { self.frames.push(Frame::List { next_index: 0 }) };
                    Ok(())
                }
            }
            Some(b'"') => {
                let s = self.parse_string()?;
                self.build.value(Value::Text(s));
                self.finish_value()?;
                Ok(())
            }
            Some(b'0') if self.bytes().get(at..).is_some_and(|tail| tail.starts_with(b"0x[")) => {
                let value = self.parse_hex_bytes()?;
                self.build.value(value);
                self.finish_value()?;
                Ok(())
            }
            Some(b'-') => {
                if self.bytes().get(at..).is_some_and(|tail| {
                    tail.starts_with(b"-inf") && !tail.get(4).copied().is_some_and(is_bare_value_cont)
                }) {
                    if self.most_number_len < 4 {
                        return Err(self.err(at, What::NumberTooLong { most: self.most_number_len }));
                    }
                    self.at = self.after(at, 4, expected)?;
                    self.build.value(Value::Float(f64::NEG_INFINITY));
                    self.finish_value()?;
                    Ok(())
                } else {
                    let val = self.parse_number()?;
                    self.build.value(val);
                    self.finish_value()?;
                    Ok(())
                }
            }
            Some(b'0'..=b'9') => {
                let val = self.parse_number()?;
                self.build.value(val);
                self.finish_value()?;
                Ok(())
            }
            Some(b) if is_bare_start(b) => {
                let word = self.scan_bare_value()?;
                if matches!(word, "inf" | "nan") && word.len() > self.most_number_len {
                    return Err(self.err(at, What::NumberTooLong { most: self.most_number_len }));
                }
                match word {
                    "null" => self.build.value(Value::Null),
                    "true" => self.build.value(Value::Bool(true)),
                    "false" => self.build.value(Value::Bool(false)),
                    "inf" => self.build.value(Value::Float(f64::INFINITY)),
                    "nan" => self.build.value(Value::Float(f64::NAN)),
                    "_" => return Err(self.err(at, What::AbsentOutsideTable)),
                    text => self.build.value(Value::Text(String::from_str_in(text, *self.build.alloc()))),
                }
                self.finish_value()?;
                Ok(())
            }
            Some(_) | None => Err(self.unexpected(at, expected)),
        }
    }

    /// Bounded lookahead: checks whether the `[` at `inner_lbracket` is a flat list of column
    /// names followed by `];`. Every byte of the document is visited at most once across all
    /// calls because any nested `[` stops immediately on byte 1.
    fn table_header_len(&self, inner_lbracket: usize) -> Option<usize> {
        let bytes = self.bytes();
        if bytes.get(inner_lbracket) != Some(&b'[') {
            return None;
        }
        let start = inner_lbracket.checked_add(1)?;
        let mut pos = start;
        let mut need_sep = false;
        loop {
            let before = pos;
            pos = self.skip_ws_and_comments_from(pos);
            if need_sep && bytes.get(pos) != Some(&b']') {
                let had_ws = pos > before;
                if bytes.get(pos) == Some(&b',') {
                    pos = self.skip_ws_and_comments_from(pos.checked_add(1)?);
                } else if !had_ws {
                    return None;
                }
            }
            match bytes.get(pos).copied() {
                Some(b']') => {
                    let after = self.skip_ws_and_comments_from(pos.checked_add(1)?);
                    return (bytes.get(after) == Some(&b';')).then_some(bytes.get(start..pos)?.len());
                }
                Some(b'"') => pos = self.skip_quoted_lookahead(pos)?,
                Some(b) if is_bare_start(b) => {
                    pos = pos.checked_add(1)?;
                    while bytes.get(pos).copied().is_some_and(is_bare_key_cont) {
                        pos = pos.checked_add(1)?;
                    }
                }
                Some(_) | None => return None,
            }
            need_sep = true;
        }
    }

    fn skip_quoted_lookahead(&self, start: usize) -> Option<usize> {
        let bytes = self.bytes();
        if bytes.get(start..)?.starts_with(b"\"\"\"") {
            let mut i = start.checked_add(3)?;
            while let Some(&b) = bytes.get(i) {
                if b == b'\\' {
                    i = i.checked_add(2)?;
                    continue;
                }
                if bytes.get(i..)?.starts_with(b"\"\"\"") {
                    let mut end = i.checked_add(3)?;
                    while bytes.get(end) == Some(&b'"') {
                        end = end.checked_add(1)?;
                    }
                    return Some(end);
                }
                i = i.checked_add(1)?;
            }
            None
        } else {
            let mut i = start.checked_add(1)?;
            while let Some(&b) = bytes.get(i) {
                match b {
                    b'"' => return i.checked_add(1),
                    b'\\' => i = i.checked_add(2)?,
                    _ => i = i.checked_add(1)?,
                }
            }
            None
        }
    }

    fn open_table(&mut self, inner_lbracket: usize) -> Result<(), ReadError<Alloc<'a>>> using alloc: Alloc<'a> {
        self.at = self.after(inner_lbracket, 1, Expected::ColumnName)?;
        let mut keys = LinearGuard::new(cap::BTreeSet::new(), move |set| set.drop_with(alloc));
        let seen = &mut *keys;
        let start = self.headers.len();

        loop {
            match self.container_sep(b']', !seen.is_empty(), Expected::SeparatorOrEndHeader)? {
                SepResult::Close => {
                    self.at = self.after(self.at, 1, Expected::SeparatorOrEndHeader)?;
                    break;
                }
                SepResult::Continue => {
                    let col_at = self.at;
                    if seen.len() >= Limits::MOST_COLUMNS {
                        return Err(self.err(col_at, What::TooMany { kind: "table columns", most: Limits::MOST_COLUMNS }));
                    }
                    let col = self.parse_key(Expected::ColumnName)?;
                    let offset = self.names.len();
                    self.names.push_str(col.as_str());
                    let inserted = seen.insert(col);
                    if !inserted {
                        let name = self.names.as_str().get(offset..).ok_or_else(|| self.err(col_at, What::Utf8))?;
                        return Err(self.err_with_key(col_at, name, What::DuplicateColumn));
                    }
                    self.headers.push(offset..self.names.len());
                }
            }
        }

        if seen.is_empty() {
            return Err(self.err(inner_lbracket, What::EmptyTableHeader));
        }

        self.skip_ws_and_comments();
        if self.peek() != Some(b';') {
            return Err(self.unexpected(self.at, Expected::Semicolon));
        }
        self.at = self.after(self.at, 1, Expected::Semicolon)?;

        self.build.start_list(0);
        self.frames.push(Frame::Table { first_col: start, row_index: 0 });
        Ok(())
    }

    fn parse_key(&mut self, expected: Expected) -> Result<String<Alloc<'a>>, ReadError<Alloc<'a>>> {
        let at = self.at;
        match self.peek() {
            Some(b'"') => self.parse_string(),
            Some(b) if is_bare_start(b) => {
                let mut end = at;
                while self.peek_at(end).is_some_and(is_bare_key_cont) {
                    end = self.after(end, 1, Expected::Key)?;
                }
                let word = self.text.get(at..end).ok_or_else(|| self.err(at, What::Utf8))?;
                if is_reserved_word(word) {
                    return Err(self.err(at, What::ReservedKey));
                }
                self.at = end;
                Ok(String::from_str_in(word, *self.build.alloc()))
            }
            Some(_) | None => Err(self.unexpected(at, expected)),
        }
    }

    fn scan_bare_value(&mut self) -> Result<&'t str, ReadError<Alloc<'a>>> {
        let start = self.at;
        let mut end = start;
        while self.peek_at(end).is_some_and(is_bare_value_cont) {
            end = self.after(end, 1, Expected::Value)?;
        }
        self.at = end;
        self.text.get(start..end).ok_or_else(|| self.err(start, What::Utf8))
    }

    /// Parses `0x[...]` hex byte literal; optional spaces, tabs, newlines, and `_` allowed inside.
    fn parse_hex_bytes(&mut self) -> Result<Value<Alloc<'a>>, ReadError<Alloc<'a>>> {
        let start = self.at;
        self.at = self.after(start, 3, Expected::HexDigit)?; // consume `0x[`
        let alloc = *self.build.alloc();
        let mut high: Option<u8> = None;
        // Leave the first non-hex byte in place for the delimiter check.
        let bytes = core::iter::from_fn(|| loop {
            let b = self.peek()?;
            if b == b'_' || is_layout(self.bytes(), self.at) {
                self.at = self.at.checked_add(1)?;
                continue;
            }
            let nibble = blaze_hex::nibble(b)?;
            self.at = self.at.checked_add(1)?;
            match high.take() {
                None => high = Some(nibble),
                Some(hi) => return Some((hi << 4) | nibble),
            }
        });
        let value = Value::bytes_from(bytes, alloc);
        match self.peek() {
            None => Err(self.err(self.at, What::End { expected: Expected::EndBytes })),
            Some(b']') if high.is_some() => Err(self.err(start, What::OddHexBytes)),
            Some(b']') => {
                self.at = self.after(self.at, 1, Expected::EndBytes)?;
                Ok(value)
            }
            Some(_) => Err(self.unexpected(self.at, Expected::HexDigit)),
        }
    }

    /// Parses a double-quoted `"..."` or triple-quoted `"""..."""` string.
    fn parse_string(&mut self) -> Result<String<Alloc<'a>>, ReadError<Alloc<'a>>> {
        if self.bytes().get(self.at..).is_some_and(|tail| tail.starts_with(b"\"\"\"")) {
            self.parse_multiline_string()
        } else {
            self.parse_basic_string()
        }
    }

    fn parse_basic_string(&mut self) -> Result<String<Alloc<'a>>, ReadError<Alloc<'a>>> {
        let bytes = self.bytes();
        let mut i = self.after(self.at, 1, Expected::Quote)?;
        let mut out = String::new_in(*self.build.alloc());
        let mut run = i;

        loop {
            match bytes.get(i).copied() {
                None => return Err(self.err(i, What::End { expected: Expected::Quote })),
                Some(b'"') => {
                    out.push_str(self.text.get(run..i).ok_or_else(|| self.err(run, What::Utf8))?);
                    self.at = self.after(i, 1, Expected::Quote)?;
                    return Ok(out);
                }
                Some(b'\\') => {
                    out.push_str(self.text.get(run..i).ok_or_else(|| self.err(run, What::Utf8))?);
                    i = self.parse_escape(i, &mut out, Expected::Quote)?;
                    run = i;
                }
                Some(byte) if byte.is_ascii_control() => return Err(self.err(i, What::Control { byte })),
                Some(_) => i = self.after(i, 1, Expected::Quote)?,
            }
        }
    }

    fn parse_multiline_string(&mut self) -> Result<String<Alloc<'a>>, ReadError<Alloc<'a>>> {
        let bytes = self.bytes();
        let mut i = self.after(self.at, 3, Expected::TripleQuote)?;
        // Trim one immediate leading newline after `"""`.
        if bytes.get(i..).is_some_and(|tail| tail.starts_with(b"\r\n")) {
            i = self.after(i, 2, Expected::TripleQuote)?;
        } else if bytes.get(i) == Some(&b'\n') {
            i = self.after(i, 1, Expected::TripleQuote)?;
        }

        let mut out = String::new_in(*self.build.alloc());
        let mut run = i;

        loop {
            match bytes.get(i).copied() {
                None => return Err(self.err(i, What::End { expected: Expected::TripleQuote })),
                Some(b'"') if bytes.get(i..).is_some_and(|tail| tail.starts_with(b"\"\"\"")) => {
                    out.push_str(self.text.get(run..i).ok_or_else(|| self.err(run, What::Utf8))?);
                    // A fourth or fifth quote belongs to the content.
                    self.at = self.after(i, 3, Expected::TripleQuote)?;
                    for _ in 0..2 {
                        if self.peek() != Some(b'"') {
                            break;
                        }
                        out.push('"');
                        self.at = self.after(self.at, 1, Expected::TripleQuote)?;
                    }
                    return Ok(out);
                }
                Some(b'\\') => {
                    out.push_str(self.text.get(run..i).ok_or_else(|| self.err(run, What::Utf8))?);
                    i = self.parse_escape(i, &mut out, Expected::TripleQuote)?;
                    run = i;
                }
                Some(byte) if byte.is_ascii_control() && !is_layout(bytes, i) => {
                    return Err(self.err(i, What::Control { byte }));
                }
                Some(_) => i = self.after(i, 1, Expected::TripleQuote)?,
            }
        }
    }

    /// Decodes one escape sequence whose `\` is at `i`, appending to `out`, returning the index past it.
    fn parse_escape(
        &self,
        i: usize,
        out: &mut String<Alloc<'a>>,
        end_expected: Expected,
    ) -> Result<usize, ReadError<Alloc<'a>>> {
        let bytes = self.bytes();
        let escaped = self.after(i, 1, end_expected)?;
        let ch = match bytes.get(escaped).copied() {
            None => return Err(self.err(escaped, What::End { expected: end_expected })),
            Some(b'"') => '"',
            Some(b'\\') => '\\',
            Some(b'/') => '/',
            Some(b'b') => '\u{08}',
            Some(b'f') => '\u{0C}',
            Some(b'n') => '\n',
            Some(b'r') => '\r',
            Some(b't') => '\t',
            Some(b'0') => '\0',
            // Line-continuation escape: `\` followed by optional spaces/tabs then newline skips leading ws.
            Some(first @ (b' ' | b'\t' | b'\n' | b'\r')) => {
                let mut next = escaped;
                while matches!(bytes.get(next), Some(b' ' | b'\t')) {
                    next = self.after(next, 1, end_expected)?;
                }
                if bytes.get(next) == Some(&b'\r') {
                    next = self.after(next, 1, end_expected)?;
                }
                if bytes.get(next) != Some(&b'\n') {
                    return Err(self.err(escaped, What::BadEscape { found: char::from(first) }));
                }
                next = self.after(next, 1, end_expected)?;
                while is_layout(bytes, next) {
                    next = self.after(next, 1, end_expected)?;
                }
                return Ok(next);
            }
            Some(b'u') => {
                if bytes.get(self.after(i, 2, end_expected)?) == Some(&b'{') {
                    return self.parse_braced_unicode_escape(i, out);
                } else {
                    return self.parse_json_unicode_escape(i, out);
                }
            }
            Some(_) => {
                let found = self.text.get(escaped..).and_then(|s| s.chars().next()).ok_or_else(|| self.err(escaped, What::Utf8))?;
                return Err(self.err(escaped, What::BadEscape { found }));
            }
        };
        out.push(ch);
        self.after(i, 2, end_expected)
    }

    fn parse_braced_unicode_escape(
        &self,
        backslash_at: usize,
        out: &mut String<Alloc<'a>>,
    ) -> Result<usize, ReadError<Alloc<'a>>> {
        let bytes = self.bytes();
        let mut pos = self.after(backslash_at, 3, Expected::HexDigit)?; // after `\u{`
        let mut value: u32 = 0;
        let mut digits: usize = 0;

        while let Some(&b) = bytes.get(pos) {
            if b == b'}' {
                if digits == 0 {
                    return Err(self.err(backslash_at, What::InvalidUnicodeEscape));
                }
                let Some(ch) = char::from_u32(value) else {
                    return Err(self.err(backslash_at, What::InvalidUnicodeEscape));
                };
                out.push(ch);
                return self.after(pos, 1, Expected::HexEscapeBrace);
            }
            let Some(nibble) = blaze_hex::nibble(b) else {
                return Err(self.unexpected(pos, Expected::HexDigit));
            };
            if digits >= 6 {
                return Err(self.err(backslash_at, What::InvalidUnicodeEscape));
            }
            digits += 1;
            value = (value << 4) | u32::from(nibble);
            pos = self.after(pos, 1, Expected::HexEscapeBrace)?;
        }
        Err(self.err(pos, What::End { expected: Expected::HexEscapeBrace }))
    }

    fn parse_json_unicode_escape(
        &self,
        backslash_at: usize,
        out: &mut String<Alloc<'a>>,
    ) -> Result<usize, ReadError<Alloc<'a>>> {
        let bytes = self.bytes();
        let digits = self.after(backslash_at, 2, Expected::HexDigit)?;
        let (unit, end) = hex4(bytes, digits).map_err(|at| self.unexpected(at, Expected::HexDigit))?;
        match unit {
            0xD800..=0xDBFF => {
                if !bytes.get(end..).is_some_and(|tail| tail.starts_with(b"\\u")) {
                    return Err(self.err(backslash_at, What::LoneSurrogate));
                }
                let low_digits = self.after(end, 2, Expected::HexDigit)?;
                let (low, pair_end) = hex4(bytes, low_digits).map_err(|at| self.unexpected(at, Expected::HexDigit))?;
                match low {
                    0xDC00..=0xDFFF => {
                        let payload = ((unit & 0x3ff) << 10) | (low & 0x3ff);
                        let cp = 0x10000 + payload;
                        let Some(ch) = char::from_u32(cp) else {
                            return Err(self.err(backslash_at, What::InvalidUnicodeEscape));
                        };
                        out.push(ch);
                        Ok(pair_end)
                    }
                    _ => Err(self.err(backslash_at, What::LoneSurrogate)),
                }
            }
            0xDC00..=0xDFFF => Err(self.err(backslash_at, What::LoneSurrogate)),
            _ => {
                let Some(ch) = char::from_u32(unit) else {
                    return Err(self.err(backslash_at, What::InvalidUnicodeEscape));
                };
                out.push(ch);
                Ok(end)
            }
        }
    }

    /// Scans a digit run starting at `start` (`[0-9]([0-9_]*[0-9])?`, disallowing trailing/adjacent `_`).
    /// Returns `(end_offset, has_underscore)`.
    fn scan_digit_run(&self, start: usize) -> Result<(usize, bool), ReadError<Alloc<'a>>> {
        let bytes = self.bytes();
        if !bytes.get(start).is_some_and(u8::is_ascii_digit) {
            return Err(self.unexpected(start, Expected::Digit));
        }
        let mut i = self.after(start, 1, Expected::Digit)?;
        let mut has_underscore = false;
        while let Some(&b) = bytes.get(i) {
            if !b.is_ascii_digit() && b != b'_' {
                break;
            }
            if i.abs_diff(self.at) >= self.most_number_len {
                return Err(self.err(self.at, What::NumberTooLong { most: self.most_number_len }));
            }
            i = self.after(i, 1, Expected::Digit)?;
            if b == b'_' {
                has_underscore = true;
                if !bytes.get(i).is_some_and(u8::is_ascii_digit) {
                    return Err(self.unexpected(i, Expected::Digit));
                }
            }
        }
        Ok((i, has_underscore))
    }

    /// Parses an exact `i64`/`u64` integer or finite `f64` float, with optional `_` digit separators.
    fn parse_number(&mut self) -> Result<Value<Alloc<'a>>, ReadError<Alloc<'a>>> {
        let bytes = self.bytes();
        let start = self.at;
        let mut i = start;
        let negative = bytes.get(i) == Some(&b'-');
        if negative {
            i = self.after(i, 1, Expected::Digit)?;
        }

        let int_start = i;
        let (int_end, mut has_underscore) = self.scan_digit_run(int_start)?;
        if bytes.get(int_start) == Some(&b'0') && int_end.abs_diff(int_start) > 1 {
            return Err(self.err(int_start, What::LeadingZero));
        }
        i = int_end;

        let mut is_float = false;
        if bytes.get(i) == Some(&b'.') {
            is_float = true;
            i = self.after(i, 1, Expected::Digit)?;
            let (frac_end, frac_u) = self.scan_digit_run(i)?;
            has_underscore |= frac_u;
            i = frac_end;
        }
        if matches!(bytes.get(i), Some(b'e' | b'E')) {
            is_float = true;
            i = self.after(i, 1, Expected::Digit)?;
            if matches!(bytes.get(i), Some(b'+' | b'-')) {
                i = self.after(i, 1, Expected::Digit)?;
            }
            let (exp_end, exp_u) = self.scan_digit_run(i)?;
            has_underscore |= exp_u;
            i = exp_end;
        }

        if i.abs_diff(start) > self.most_number_len {
            return Err(self.err(start, What::NumberTooLong { most: self.most_number_len }));
        }
        self.at = i;

        if is_float {
            let raw = self.text.get(start..i).ok_or_else(|| self.err(start, What::Utf8))?;
            let parsed = if has_underscore {
                with alloc = *self.build.alloc() {
                    let mut clean = cap::String::with_capacity(raw.len().min(4096));
                    for ch in raw.chars() {
                        if ch != '_' {
                            clean.push(ch);
                        }
                    }
                    let result = clean.as_str().parse::<f64>();
                    clean.free();
                    result
                }
            } else {
                raw.parse::<f64>()
            };
            return match parsed {
                Ok(f) if f.is_finite() => Ok(Value::Float(f)),
                Ok(_) | Err(_) => Err(self.err(start, What::FloatOutOfRange)),
            };
        }

        let mut magnitude: u64 = 0;
        let int_bytes = bytes.get(int_start..int_end).ok_or_else(|| self.unexpected(int_start, Expected::Digit))?;
        for &b in int_bytes {
            if b == b'_' {
                continue;
            }
            let digit = u64::from(b & 0x0f); // scan_digit_run accepted only ASCII digits and separators.
            magnitude = match magnitude.checked_mul(10).and_then(|m| m.checked_add(digit)) {
                Some(m) => m,
                None => return Err(self.err(start, What::IntegerOutOfRange)),
            };
        }

        match negative {
            false => Ok(Value::Int(Int::from_u64(magnitude))),
            true => match 0i64.checked_sub_unsigned(magnitude) {
                Some(n) => Ok(Value::Int(Int::from_i64(n))),
                None => Err(self.err(start, What::IntegerOutOfRange)),
            },
        }
    }
}

// A lone CR cannot silently extend a comment or a continuation over another line.
fn is_layout(bytes: &[u8], at: usize) -> bool {
    match bytes.get(at) {
        Some(b' ' | b'\t' | b'\n') => true,
        Some(b'\r') => bytes.get(at..).is_some_and(|tail| tail.starts_with(b"\r\n")),
        Some(_) | None => false,
    }
}

fn hex4(bytes: &[u8], mut at: usize) -> Result<(u32, usize), usize> {
    let mut value: u32 = 0;
    for _ in 0..4 {
        let nibble = bytes.get(at).copied().and_then(blaze_hex::nibble).ok_or(at)?;
        at = at.checked_add(1).ok_or(at)?;
        value = (value << 4) | u32::from(nibble);
    }
    Ok((value, at))
}

#[cfg(test)]
#[test]
fn hex4_checks_each_position_and_returns_the_next_offset() {
    assert_eq!(hex4(b"xD800y", 1), Ok((0xd800, 5)));
    assert_eq!(hex4(b"xABC", 1), Err(4));
    assert_eq!(hex4(b"", usize::MAX), Err(usize::MAX));
}

#[cfg(test)]
#[test]
fn truncated_surrogate_after_absent_cell_keeps_path_and_offset() {
    let bytes = br#"{rows:[[a b]; [0 1] # row
        [_ "\uD800\uDC0"#;
    let Err(error) = read(bytes, Limits::SHIPPED, blaze_own::testing::heap().alloc()) else {
        panic!("accepted truncated surrogate");
    };
    assert_eq!(error.at, bytes.len());
    assert_eq!(error.path.as_str(), "rows[1].b");
    assert_eq!(error.what, What::End { expected: Expected::HexDigit });
}
