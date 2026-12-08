//! Literal and exact Rust identifier search over workspace sources.

use core::{alloc::Allocator, ops::ControlFlow};

use blaze_code_db::fm_index::{FmError, FmIndex, FmMatch};
use blaze_lex::{Cpu, FrontmatterAllowed, TokenKind, tokenize};
use blaze_own::{Alloc, DropWith, Erased, LinearGuard, Vec};

use crate::SourceFile;

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct FmQueryStats {
    /// Occurrences found by FM backward search, before semantic filtering.
    pub fm_index_hits: u64,
    /// Number of nonempty search intervals sent to streaming locate.
    pub patterns_located: u64,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SubstringHit<'a> {
    pub krate: &'a str,
    pub path: &'a str,
    pub file_id: u32,
    pub byte_offset: u32,
    pub line: u32,
    pub snippet: &'a str,
}

/// A substring hit confirmed to be a complete Rust identifier token.
pub type SymbolSearchHit<'a> = SubstringHit<'a>;

pub(crate) fn build_index(files: &[SourceFile<'_>]) -> Result<FmIndex, FmError>
using alloc: Alloc<'_> {
    let mut sources =
        Vec::try_with_capacity_in(files.len(), alloc).map_err(|_| FmError::Allocation)?;
    sources.extend(files.iter().map(|file| file.text.as_bytes()));
    FmIndex::build(sources.as_slice())
}

/// Find all overlapping, case-sensitive byte occurrences of a UTF-8 literal.
pub fn search_substrings<'a, A: Allocator + Copy>(
    files: &[SourceFile<'a>],
    pattern: &str,
    alloc: A,
) -> Result<(Vec<SubstringHit<'a>, A>, FmQueryStats), FmError> {
    search(files, pattern, false, alloc)
}

/// Find exact Rust identifier tokens, including raw identifiers. The byte
/// offset of a raw identifier points at its `r#` prefix.
pub fn search_symbols<'a, A: Allocator + Copy>(
    files: &[SourceFile<'a>],
    symbol: &str,
    alloc: A,
) -> Result<(Vec<SymbolSearchHit<'a>, A>, FmQueryStats), FmError> {
    search(files, symbol.strip_prefix("r#").unwrap_or(symbol), true, alloc)
}

fn search<'a, A: Allocator + Copy>(
    files: &[SourceFile<'a>],
    pattern: &str,
    symbols: bool,
    alloc: A,
) -> Result<(Vec<SubstringHit<'a>, A>, FmQueryStats), FmError> {
    let mut stats = FmQueryStats::default();
    let mut hits = Vec::new_in(alloc);
    if files.is_empty() || pattern.is_empty() {
        return Ok((hits, stats));
    }

    let erased = Erased::new(alloc);
    let handle = erased.handle();
    let index = LinearGuard::new(
        with alloc = handle { build_index(files) }?,
        |index: FmIndex| index.drop_with(handle),
    );
    let view = index.view();
    let count = view.count(pattern.as_bytes());
    stats.fm_index_hits = count as u64;
    if count == 0 {
        return Ok((hits, stats));
    }
    stats.patterns_located = 1;
    let mut positions = Vec::try_with_capacity_in(count, alloc).map_err(|_| FmError::Allocation)?;
    let flow = view.for_each_match(pattern.as_bytes(), |hit| {
        positions.push(hit);
        ControlFlow::Continue(())
    });
    debug_assert!(flow.is_continue());
    positions.as_mut_slice().sort_unstable();
    hits.try_reserve(count).map_err(|_| FmError::Allocation)?;

    for matches in positions.as_slice().chunk_by(|a, b| a.file_id == b.file_id) {
        let file_id = matches[0].file_id;
        let file = files[file_id as usize];
        let mut line = Lines::new(file);
        if symbols {
            for_symbol(file.text, pattern, matches, |offset| {
                hits.push(line.hit(file_id, offset));
            });
        } else {
            for position in matches {
                hits.push(line.hit(file_id, position.byte_offset));
            }
        }
    }
    Ok((hits, stats))
}

fn for_symbol(src: &str, symbol: &str, mut positions: &[FmMatch], mut hit: impl FnMut(u32)) {
    let mut start = 0;
    for token in tokenize(src, FrontmatterAllowed::No, Cpu::BASELINE) {
        let end = start + token.len;
        let next = positions.partition_point(|p| p.byte_offset < end);
        let prefix = match token.kind {
            TokenKind::Ident | TokenKind::ForcedKeywordIdent => Some(0),
            TokenKind::RawIdent => Some(2),
            _ => None,
        };
        if let Some(prefix) = prefix {
            let offset = start + prefix;
            // A whole-token match is the last candidate in the token. For
            // example, searching for `r` in `r#r` also finds the raw prefix.
            if positions[..next].last().is_some_and(|p| p.byte_offset == offset)
                && &src[offset as usize..end as usize] == symbol
            {
                hit(start);
            }
        }
        positions = &positions[next..];
        if positions.is_empty() {
            break;
        }
        start = end;
    }
}

struct Lines<'a> {
    file: SourceFile<'a>,
    start: usize,
    end: usize,
    line: u32,
}

impl<'a> Lines<'a> {
    fn new(file: SourceFile<'a>) -> Self {
        let end = file.text.find('\n').unwrap_or(file.text.len());
        Self { file, start: 0, end, line: 1 }
    }

    fn hit(&mut self, file_id: u32, byte_offset: u32) -> SubstringHit<'a> {
        while byte_offset as usize > self.end {
            self.start = self.end + 1;
            self.end = self.file.text[self.start..]
                .find('\n')
                .map_or(self.file.text.len(), |offset| self.start + offset);
            self.line += 1;
        }
        SubstringHit {
            krate: self.file.krate,
            path: self.file.path,
            file_id,
            byte_offset,
            line: self.line,
            snippet: self.file.text[self.start..self.end].trim(),
        }
    }
}
