//! The source map: every file parsed in a session, laid out in one address space as
//! `compiler/rustc_span/src/source_map.rs` at rust-lang/rust 12433c307 (MIT or Apache-2.0) lays
//! them out, and the lookups rustfmt makes from a position or span to a file, line or text.

use core::cell::RefCell;
use std::collections::HashMap;
use std::fs;
use std::io;
use std::path::Path;
use std::sync::Arc;

use super::{BytePos, CharPos, FileName, Pos, Span};

pub struct SourceFile {
    pub name: FileName,
    /// The text, with a UTF-8 BOM removed and `\r\n` made `\n`, as rustc keeps it.
    pub src: Option<Arc<String>>,
    /// Retain the input for emission only when normalization changed it.
    original: Option<Arc<String>>,
    pub start_pos: BytePos,
    pub source_len: u32,
    /// The start of each line, relative to `start_pos`.
    lines: Vec<u32>,
    /// Cumulative UTF-8 continuation bytes at each block boundary.
    continuations: Vec<u32>,
}

impl core::fmt::Debug for SourceFile {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "SourceFile({})", self.name)
    }
}

impl SourceFile {
    const BLOCK: usize = 256;

    fn unavailable(name: FileName) -> Arc<Self> {
        Arc::new(Self {
            name,
            src: None,
            original: None,
            source_len: 0,
            start_pos: BytePos(0),
            lines: vec![0],
            continuations: vec![0],
        })
    }

    fn new(
        name: FileName,
        src: String,
        original: Option<Arc<String>>,
        start_pos: BytePos,
        source_len: u32,
    ) -> SourceFile {
        let mut lines = vec![0];
        let mut continuations = vec![0];
        let mut extra = 0;
        for (end, b) in (1..=source_len).zip(src.bytes()) {
            if b == b'\n' {
                lines.push(end);
            }
            extra += u32::from(b & 0xc0 == 0x80);
            if BytePos(end).to_usize() % Self::BLOCK == 0 {
                continuations.push(extra);
            }
        }
        SourceFile {
            name,
            source_len,
            src: Some(Arc::new(src)),
            original,
            start_pos,
            lines,
            continuations,
        }
    }

    pub(crate) fn original_src(&self) -> Option<Arc<String>> {
        self.original.as_ref().or(self.src.as_ref()).cloned()
    }

    pub(crate) fn snippet(&self, span: Span) -> Result<&str, SpanSnippetError> {
        let src = self.src.as_ref().ok_or(SpanSnippetError::SourceNotAvailable)?;
        if !self.contains(span.lo()) {
            return Err(SpanSnippetError::MalformedForSourcemap);
        }
        if !self.contains(span.hi()) {
            return Err(SpanSnippetError::DistinctSources);
        }
        let lo = (span.lo() - self.start_pos).to_usize();
        let hi = (span.hi() - self.start_pos).to_usize();
        src.get(lo..hi).ok_or(SpanSnippetError::MalformedForSourcemap)
    }

    pub fn end_position(&self) -> BytePos {
        self.start_pos + BytePos(self.source_len)
    }

    pub fn contains(&self, pos: BytePos) -> bool {
        self.src.is_some() && self.start_pos <= pos && pos <= self.end_position()
    }

    pub fn count_lines(&self) -> usize {
        self.lines.len()
    }

    /// The 0-based line `pos` is on, if it is in this file.
    pub fn lookup_line(&self, pos: BytePos) -> Option<usize> {
        if !self.contains(pos) {
            return None;
        }
        let rel = pos.0 - self.start_pos.0;
        Some(self.lines.partition_point(|&start| start <= rel) - 1)
    }

    pub fn line_bounds(&self, line_index: usize) -> core::ops::Range<BytePos> {
        let Some(&start) = self.lines.get(line_index) else {
            return self.end_position()..self.end_position();
        };
        let end = self
            .lines
            .get(line_index + 1)
            .copied()
            .unwrap_or(self.source_len);
        (self.start_pos + BytePos(start))..(self.start_pos + BytePos(end))
    }

    /// The text of line `line_number` (0-based), without its newline.
    pub fn get_line(&self, line_number: usize) -> Option<std::borrow::Cow<'_, str>> {
        let src = self.src.as_ref()?;
        let start = BytePos(*self.lines.get(line_number)?).to_usize();
        let end = self.lines.get(line_number + 1)
            .map_or(src.len(), |&next| BytePos(next).to_usize() - 1);
        src.get(start..end).map(std::borrow::Cow::Borrowed)
    }

    fn char_col(&self, pos: BytePos, line: usize) -> CharPos {
        let Some(src) = &self.src else {
            return CharPos(0);
        };
        let Some(&start) = self.lines.get(line) else {
            return CharPos(0);
        };
        let mut rel = pos.to_usize().saturating_sub(self.start_pos.to_usize()).min(src.len());
        // Diagnostics can point into a scalar. Report its starting column.
        while !src.is_char_boundary(rel) {
            rel -= 1;
        }
        let char_index = |offset: usize| -> Option<usize> {
            let block = offset / Self::BLOCK;
            let tail = src.as_bytes().get(block * Self::BLOCK..offset)?;
            let extra = BytePos(*self.continuations.get(block)?).to_usize()
                + tail.iter().filter(|&&b| b & 0xc0 == 0x80).count();
            offset.checked_sub(extra)
        };
        let column = char_index(rel).zip(char_index(BytePos(start).to_usize()))
            .and_then(|(end, begin)| end.checked_sub(begin));
        CharPos(column.unwrap_or(0))
    }
}

/// rustc's `normalize_src`: drops a UTF-8 BOM and makes each `\r\n` a `\n`, leaving a lone `\r`.
fn normalize_src(src: String) -> (String, Option<Arc<String>>) {
    if src.starts_with('\u{feff}') || src.contains("\r\n") {
        let normalized = src.strip_prefix('\u{feff}').unwrap_or(&src).replace("\r\n", "\n");
        (normalized, Some(Arc::new(src)))
    } else {
        (src, None)
    }
}

#[derive(Debug, Clone)]
pub struct Loc {
    pub file: Arc<SourceFile>,
    /// 1-based.
    pub line: usize,
    /// 0-based, in chars.
    pub col: CharPos,
}

#[derive(Debug)]
pub struct SourceFileAndLine {
    pub sf: Arc<SourceFile>,
    /// 0-based.
    pub line: usize,
}

#[derive(Debug, Clone, Copy)]
pub struct LineInfo {
    /// 0-based.
    pub line_index: usize,
    pub start_col: CharPos,
    pub end_col: CharPos,
}

pub struct FileLines {
    pub file: Arc<SourceFile>,
    pub lines: Vec<LineInfo>,
}

#[derive(Debug)]
pub enum SpanSnippetError {
    DistinctSources,
    MalformedForSourcemap,
    SourceNotAvailable,
}

#[derive(Default)]
pub struct SourceMap {
    files: RefCell<Vec<Arc<SourceFile>>>,
    by_name: RefCell<HashMap<FileName, Arc<SourceFile>>>,
    used_address_space: core::cell::Cell<u32>,
}

pub(crate) fn share_arc<T: ?Sized>(x: &Arc<T>) -> Arc<T> { Arc::clone(x) }

impl SourceMap {
    pub fn new() -> SourceMap {
        SourceMap::default()
    }

    pub fn files(&self) -> core::cell::Ref<'_, Vec<Arc<SourceFile>>> {
        self.files.borrow()
    }

    pub fn load_file(&self, path: &Path) -> io::Result<Arc<SourceFile>> {
        let src = fs::read_to_string(path)?;
        let name = FileName::Real(super::RealFileName::from_path(path));
        self.try_new_source_file(name, src)
    }

    /// Returns an unregistered file with no source if registration fails.
    /// Parsers use `try_new_source_file` to propagate the error instead.
    pub fn new_source_file(&self, name: FileName, src: String) -> Arc<SourceFile> {
        match self.try_new_source_file(name, src) {
            Ok(file) => file,
            Err(error) => SourceFile::unavailable(FileName::Custom(error.to_string())),
        }
    }

    pub fn try_new_source_file(&self, name: FileName, src: String) -> io::Result<Arc<SourceFile>> {
        if let Some(file) = self.get_source_file(&name) {
            return Ok(file);
        }
        let (src, original) = normalize_src(src);
        let start_pos = BytePos(self.used_address_space.get());
        let exhausted = || {
            io::Error::new(
                io::ErrorKind::InvalidData,
                format!("source map address space exhausted adding {name}"),
            )
        };
        let size = u32::try_from(src.len()).map_err(|err| {
            io::Error::new(
                io::ErrorKind::InvalidData,
                format!("source map cannot represent {} bytes for {name}: {err}", src.len()),
            )
        })?;
        let next = start_pos.0.checked_add(size)
            .and_then(|end| end.checked_add(1))
            .ok_or_else(exhausted)?;
        let mut files = self.files.try_borrow_mut().map_err(|err| {
            io::Error::other(format!("cannot register {name} while source files are borrowed: {err}"))
        })?;
        let file = Arc::new(SourceFile::new(name, src, original, start_pos, size));
        files.push(share_arc(&file));
        self.by_name.borrow_mut().insert(file.name.clone(), share_arc(&file));
        self.used_address_space.set(next);
        Ok(file)
    }

    pub fn get_source_file(&self, name: &FileName) -> Option<Arc<SourceFile>> {
        self.by_name.borrow().get(name).cloned()
    }

    pub fn lookup_source_file(&self, pos: BytePos) -> Arc<SourceFile> {
        let files = self.files.borrow();
        let i = files
            .partition_point(|f| f.start_pos <= pos)
            .saturating_sub(1);
        match files.get(i) {
            Some(file) => share_arc(file),
            None => SourceFile::unavailable(FileName::Real(
                super::RealFileName::from_path("<no source loaded>"),
            )),
        }
    }

    pub fn lookup_char_pos(&self, pos: BytePos) -> Loc {
        let file = self.lookup_source_file(pos);
        let pos = pos.clamp(file.start_pos, file.end_position());
        let line = file.lookup_line(pos).unwrap_or(0);
        let col = file.char_col(pos, line);
        Loc {
            file,
            line: line + 1,
            col,
        }
    }

    pub fn lookup_line(&self, pos: BytePos) -> Result<SourceFileAndLine, Arc<SourceFile>> {
        let sf = self.lookup_source_file(pos);
        match sf.lookup_line(pos) {
            Some(line) => Ok(SourceFileAndLine { sf, line }),
            None => Err(sf),
        }
    }

    pub fn span_to_filename(&self, span: Span) -> FileName {
        self.lookup_source_file(span.lo()).name.clone()
    }

    pub fn span_to_snippet(&self, span: Span) -> Result<String, SpanSnippetError> {
        self.lookup_source_file(span.lo()).snippet(span).map(str::to_owned)
    }

    pub fn span_to_lines(&self, span: Span) -> Result<FileLines, SpanSnippetError> {
        let lo = self.lookup_char_pos(span.lo());
        let hi = self.lookup_char_pos(span.hi());
        if !Arc::ptr_eq(&lo.file, &hi.file) {
            return Err(SpanSnippetError::DistinctSources);
        }
        lo.file.snippet(span)?;
        let mut lines = Vec::new();
        let mut start_col = lo.col;
        for line_index in lo.line - 1..hi.line - 1 {
            let end = lo.file.line_bounds(line_index).end - BytePos(1);
            lines.push(LineInfo {
                line_index,
                start_col,
                end_col: lo.file.char_col(end, line_index),
            });
            start_col = CharPos(0);
        }
        lines.push(LineInfo {
            line_index: hi.line - 1,
            start_col,
            end_col: hi.col,
        });
        Ok(FileLines {
            file: lo.file,
            lines,
        })
    }

    /// `file:line:col: line:col`, as rustc writes a span in a diagnostic's text.
    pub fn span_to_diagnostic_string(&self, span: Span) -> String {
        let lo = self.lookup_char_pos(span.lo());
        let hi = self.lookup_char_pos(span.hi());
        format!(
            "{}:{}:{}: {}:{}",
            lo.file.name,
            lo.line,
            lo.col.to_usize() + 1,
            hi.line,
            hi.col.to_usize() + 1
        )
    }
}
