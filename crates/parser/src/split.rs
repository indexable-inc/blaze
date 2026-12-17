//! Source partitions. Byte ranges are for scheduling source work. The parser
//! independently certifies token cuts against the grammar on the original input.

mod lexical;
#[cfg(test)]
mod tests;

pub use lexical::split_top_level_chunks;

use crate::{
    SyntaxKind::{self, EOF, LAZY_BODY, SOURCE_FILE},
    Tokens,
    event::EventDrive,
    grammar::entry::top::{source_header, source_items},
    parser::{Parser, closed_curlies},
    sink::EventSink,
};

/// Runs parser chunks serially or in parallel on borrowed input.
pub trait ChunkPar {
    /// Call `f` exactly once for each index in `0..count`, in any order.
    /// Wait for all calls to finish and return their results in index order.
    fn map_chunks<T: Send>(&self, count: usize, f: &(dyn Fn(usize) -> T + Sync)) -> Vec<T>;
}

/// Indexed execution on the calling thread, including on bootstrap hosts.
pub struct SerialChunkPar;

impl ChunkPar for SerialChunkPar {
    fn map_chunks<T: Send>(&self, count: usize, f: &(dyn Fn(usize) -> T + Sync)) -> Vec<T> {
        let mut results = Vec::with_capacity(count);
        for i in 0..count {
            results.push(f(i));
        }
        results
    }
}

// Roughly 100 KiB of events at the usual 3.1 events per input token.
pub(super) const TARGET: usize = 4096;

// Empty means a single chunk. Its two endpoints live on the caller's stack.
fn cuts(input: Tokens<'_>, start: usize, target: usize) -> Vec<usize> {
    let mut cuts = Vec::new();
    // An interior cut must be at least target tokens away and strictly before EOF.
    if input.len().saturating_sub(start) <= target {
        return cuts;
    }
    let mut last = start;
    let mut depth = 0usize;
    for at in start..input.len() {
        let kind = input.kind(at);
        if kind == EOF {
            break;
        }
        let lazy = kind == SyntaxKind::L_CURLY && input.contextual_kind(at) == LAZY_BODY;
        if !lazy {
            if matches!(kind, SyntaxKind::L_PAREN | SyntaxKind::L_BRACK | SyntaxKind::L_CURLY) {
                depth += 1;
            } else if matches!(kind, SyntaxKind::R_PAREN | SyntaxKind::R_BRACK | SyntaxKind::R_CURLY) {
                depth = depth.saturating_sub(1);
            }
            if !matches!(kind, SyntaxKind::R_CURLY | SyntaxKind::SEMICOLON) {
                continue;
            }
        }
        let next = at + 1;
        if depth == 0 && next - last >= target && next < input.len() {
            if cuts.is_empty() {
                cuts.push(start);
            }
            cuts.push(next);
            last = next;
            if input.len() - last <= target {
                break;
            }
        }
    }
    if !cuts.is_empty() {
        cuts.push(input.len());
    }
    cuts
}

pub(super) fn source<P: ChunkPar>(
    input: Tokens<'_>,
    outline: bool,
    target: usize,
    par: Option<&P>,
    drive: &mut impl EventDrive,
) {
    let target = target.max(1);
    let closed = par.map(|_| closed_curlies(input));
    let sink = EventSink::for_tokens(target.min(input.len()));
    let mut parser = Parser::chunk(input, outline, 0, sink, closed.as_deref());
    // SOURCE_FILE is a list that can never be preceded or abandoned. Its
    // children therefore have no forward-parent edges across these batches.
    drive.enter_node(SOURCE_FILE);
    source_header(&mut parser);
    if let (Some(par), Some(closed)) = (par, closed.as_deref()) {
        indexed(input, outline, target, par, closed, parser, drive);
    } else {
        // With no executor, observe real boundaries as we go. Reuse the same
        // cursor, recovery cache and event allocation across all batches.
        loop {
            let goal = parser.token_index().saturating_add(target);
            source_items(&mut parser, goal);
            parser.flush(drive);
            if parser.at(EOF) {
                break;
            }
        }
    }
    drive.leave_node();
}

fn parse_chunk(
    input: Tokens<'_>,
    outline: bool,
    closed: &[u64],
    start: usize,
    goal: usize,
    previous: Option<SyntaxKind>,
) -> (usize, EventSink) {
    let mut sink = EventSink::for_tokens(goal - start);
    sink.previous = previous;
    let mut p = Parser::chunk(input, outline, start, sink, Some(closed));
    source_items(&mut p, goal);
    (p.token_index(), p.into_sink())
}

fn indexed(
    input: Tokens<'_>,
    outline: bool,
    target: usize,
    par: &impl ChunkPar,
    closed: &[u64],
    header: Parser<'_>,
    drive: &mut impl EventDrive,
) {
    let mut cursor = header.token_index();
    let mut prefix = header.into_sink();
    prefix.flush(drive);
    let mut previous = prefix.previous;
    drop(prefix);
    if input.kind(cursor) == EOF {
        return;
    }
    let single = [cursor, input.len()];
    let boundaries = cuts(input, cursor, target);
    let cuts = if boundaries.is_empty() { single.as_slice() } else { boundaries.as_slice() };
    let count = cuts.len() - 1;
    // Store in reverse so iteration releases each event buffer in source order.
    let mut chunks = par.map_chunks::<(usize, EventSink)>(count, &|index: usize| {
        let i = count - 1 - index;
        let start = cuts[i];
        let prior = if i == 0 {
            previous
        } else if input.contextual_kind(start - 1) == LAZY_BODY {
            Some(SyntaxKind::R_CURLY)
        } else {
            Some(input.kind(start - 1))
        };
        parse_chunk(input, outline, closed, start, cuts[i + 1], prior)
    });
    assert_eq!(chunks.len(), count, "ChunkPar must return one result per index");
    for bounds in cuts.windows(2) {
        let mut chunk = chunks.pop().expect("one parser chunk per cut interval");
        let goal = bounds[1];
        if cursor >= goal || input.kind(cursor) == EOF {
            continue;
        }
        // Inductive certificate: only commit a run from the known next
        // item with the actual last emitted token (including remaps).
        if bounds[0] != cursor || chunk.1.previous != previous {
            chunk = parse_chunk(input, outline, closed, cursor, goal, previous);
        }
        chunk.1.flush(drive);
        previous = chunk.1.previous;
        cursor = chunk.0;
    }
    debug_assert_eq!(input.kind(cursor), EOF);
}
