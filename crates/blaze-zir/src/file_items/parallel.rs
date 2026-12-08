use blaze_own::{AVec, Alloc, SharedAlloc, Vec};
use blaze_surface::{Edition, Range};

use super::{Assembled, Bodies, ByTokens, Extensions, Outline, OutlineScratch, SideBySide, walk};
use crate::parallel::{OutlinePar, SharedResult};
use crate::{parser_edition, split_top_level_par};

/// [`super::outline_with_extensions`] using the caller's scoped parallel driver.
/// A file with just one part is parsed as a whole. If a part needs syntax
/// recovery or could interpret its prefix as a new file, the whole-file grammar
/// determines the result, including diagnostic positions and order.
pub fn outline_parallel<'a>(
    text: &str,
    edition: Edition,
    bodies: Bodies,
    extensions: Extensions,
    chunks: usize,
    par: &impl OutlinePar,
    alloc: Alloc<'a>,
) -> Outline<'a> {
    if chunks <= 1 {
        return super::outline_with_extensions(text, edition, bodies, extensions, alloc);
    }
    let shared = par.shared_alloc();
    let ranges = split_top_level_par(text, chunks, par, shared.local());
    outline_parts(text, edition, bodies, extensions, chunks, par, &ranges, alloc)
}

/// [`outline_parallel`] plus the exact split ranges for hashing or incremental
/// reuse. The ranges cover the input in source order, including on malformed files.
pub fn outline_parallel_with_ranges<'a>(
    text: &str,
    edition: Edition,
    bodies: Bodies,
    extensions: Extensions,
    chunks: usize,
    par: &impl OutlinePar,
    alloc: Alloc<'a>,
) -> (Outline<'a>, AVec<'a, Range>) {
    let ranges = split_top_level_par(text, chunks, par, alloc);
    let outline = outline_parts(text, edition, bodies, extensions, chunks, par, &ranges, alloc);
    (outline, ranges)
}

struct Job<'r, 'a> {
    ranges: &'r [Range],
    outlines: Vec<SharedResult<Outline<'a>>, SharedAlloc<'a>>,
}

/// Divide contiguous parts near the remaining byte budget per job. Cap any one
/// part's weight at the initial budget, since a large item is indivisible and
/// should not starve the surrounding items of workers.
fn batches<'r, 'a>(
    mut ranges: &'r [Range],
    len: usize,
    count: usize,
    shared: SharedAlloc<'a>,
) -> AVec<'a, Job<'r, 'a>> {
    let cap = len.div_ceil(count).max(1);
    let weight = |range: Range| range.to_usize().len().clamp(1, cap);
    let mut remaining = ranges.iter().copied().map(weight).sum::<usize>();
    let mut jobs = Vec::with_capacity_in(count, shared.local());
    for jobs_left in (1..=count).rev() {
        let target = remaining.div_ceil(jobs_left);
        let mut end = 1;
        let mut bytes = weight(ranges[0]);
        while end <= ranges.len() - jobs_left && bytes < target {
            let next = weight(ranges[end]);
            let short = target - bytes;
            if jobs_left > 1 && next.saturating_sub(short) > short {
                break;
            }
            bytes += next;
            end += 1;
        }
        let (batch, rest) = ranges.split_at(end);
        jobs.push(Job { ranges: batch, outlines: Vec::new_in(shared) });
        ranges = rest;
        remaining -= bytes;
    }
    jobs
}

#[expect(clippy::too_many_arguments, reason = "parallel parse and allocation inputs")]
fn outline_parts<'a>(
    text: &str,
    edition: Edition,
    bodies: Bodies,
    extensions: Extensions,
    chunks: usize,
    par: &impl OutlinePar,
    ranges: &[Range],
    alloc: Alloc<'a>,
) -> Outline<'a> {
    let count = chunks.min(ranges.len());
    if count > 1
        && let Some(outline) =
            try_outline_parts(text, edition, bodies, extensions, count, par, ranges, alloc)
    {
        return outline;
    }
    super::outline_with_extensions(text, edition, bodies, extensions, alloc)
}

#[expect(clippy::too_many_arguments, reason = "parallel parse and allocation inputs")]
fn try_outline_parts<'a>(
    text: &str,
    edition: Edition,
    bodies: Bodies,
    extensions: Extensions,
    count: usize,
    par: &impl OutlinePar,
    ranges: &[Range],
    alloc: Alloc<'a>,
) -> Option<Outline<'a>> {
    let shared = par.shared_alloc();
    let mut jobs = batches(ranges, text.len(), count, shared);
    let edition = parser_edition(edition);
    par.for_each_mut(&mut jobs, |job, scratch| {
        let mut scratch = OutlineScratch::new_in(scratch);
        job.outlines.reserve_exact(job.ranges.len());
        for &range in job.ranges {
            let bytes = range.to_usize();
            let first = bytes.start == 0;
            let last = bytes.end == text.len();
            let part = &text[bytes];
            let Some(token_end) = walk::rows::outline_source_part::<SideBySide, ByTokens>(
                part,
                edition,
                bodies,
                extensions,
                first,
                &mut scratch,
            ) else {
                break;
            };
            let out = &scratch.out;
            // A nonfinal cut must end a complete item. A parser recovering at
            // synthetic EOF or treating a late inner attribute as file-level
            // has not established a boundary the file parser can resume from.
            if !out.errors.is_empty()
                || (!first && (!out.file_attrs().is_empty() || !out.own_flags.is_empty()))
                || (!last
                    && !out
                        .keys
                        .last()
                        .is_some_and(|(at, _)| out.items[at.at()].range.end == token_end))
            {
                break;
            }
            // SAFETY: only owned rows and scalar metadata travel between threads.
            // Each column was copied into the shared allocator; topology is built
            // once during assembly.
            let out = unsafe { SharedResult::new(out.copy_rows_in(shared.local())) };
            job.outlines.push(out);
        }
    });

    if jobs.iter().any(|job| job.outlines.len() != job.ranges.len()) {
        return None;
    }
    let parts = jobs.iter().flat_map(|job| {
        job.ranges.iter().zip(&job.outlines).map(|(range, out)| (range.start, out.get()))
    });
    Some(Assembled::new(parts, shared.local()).to_outline(alloc))
}

#[cfg(test)]
mod tests;
