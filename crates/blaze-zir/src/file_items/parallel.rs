use blaze_own::{AVec, Alloc, cap::Vec};
use blaze_surface::{Edition, Range};

use super::{Assembled, Bodies, ByTokens, Extensions, Outline, OutlineScratch, SideBySide, walk};
use crate::parallel::{OutlinePar, SharedResult};
use crate::scratch::{Guarded, guard};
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
) -> Outline<'a> using alloc: Alloc<'a> {
    if chunks <= 1 {
        return super::outline_with_extensions(text, edition, bodies, extensions, alloc);
    }
    let shared = par.shared_alloc();
    let ranges = with alloc = shared.local() { split_top_level_par(text, chunks, par) };
    outline_parts(text, edition, bodies, extensions, chunks, par, &ranges)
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
    // The CLI retains these ranges alongside its outline through this boundary.
    let ranges = match crate::split::parallel_cuts(text, chunks, par) {
        Some(cuts) => AVec::from_iter_in(crate::split::ranges(&cuts, text.len()), alloc),
        None => crate::split_top_level(text, alloc),
    };
    let outline = with alloc = alloc {
        outline_parts(text, edition, bodies, extensions, chunks, par, &ranges)
    };
    (outline, ranges)
}

struct Job<'r, 'a> {
    ranges: &'r [Range],
    outlines: Option<SharedResult<Guarded<'a, Vec<Outline<'a>>>>>,
}

/// Divide contiguous parts near the remaining byte budget per job. Cap any one
/// part's weight at the initial budget, since a large item is indivisible and
/// should not starve the surrounding items of workers.
fn batches<'r, 'a>(
    mut ranges: &'r [Range],
    len: usize,
    count: usize,
) -> Guarded<'a, Vec<Job<'r, 'a>>> using alloc: Alloc<'a> {
    let cap = len.div_ceil(count).max(1);
    let weight = |range: Range| range.to_usize().len().clamp(1, cap);
    let mut remaining = ranges.iter().copied().map(weight).sum::<usize>();
    let mut jobs = guard(Vec::<Job<'r, 'a>>::with_capacity(count), alloc);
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
        jobs.push(Job { ranges: batch, outlines: None });
        ranges = rest;
        remaining -= bytes;
    }
    jobs
}

fn outline_parts<'a>(
    text: &str,
    edition: Edition,
    bodies: Bodies,
    extensions: Extensions,
    chunks: usize,
    par: &impl OutlinePar,
    ranges: &[Range],
) -> Outline<'a> using alloc: Alloc<'a> {
    let count = chunks.min(ranges.len());
    if count > 1 {
        if let Some(outline) =
            try_outline_parts(text, edition, bodies, extensions, count, par, ranges)
        {
            return outline;
        }
    }
    super::outline_with_extensions(text, edition, bodies, extensions, alloc)
}

fn try_outline_parts<'a>(
    text: &str,
    edition: Edition,
    bodies: Bodies,
    extensions: Extensions,
    count: usize,
    par: &impl OutlinePar,
    ranges: &[Range],
) -> Option<Outline<'a>> using alloc: Alloc<'a> {
    let shared = par.shared_alloc();
    let mut jobs = with alloc = shared.local() { batches(ranges, text.len(), count) };
    let edition = parser_edition(edition);
    par.for_each_mut(jobs.as_mut_slice(), |job, scratch| {
        let mut scratch = OutlineScratch::new_in(scratch);
        let output = shared.local();
        let mut outlines = with alloc = output {
            guard(Vec::<Outline<'_>>::with_capacity(job.ranges.len()), output)
        };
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
                return;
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
                return;
            }
            with alloc = output {
                outlines.push(out.copy_rows());
            }
        }
        // SAFETY: the vector, its guarded rows and all cleanup grants use the
        // shared allocator. No worker scratch storage crosses the join.
        job.outlines = Some(unsafe { SharedResult::new(outlines) });
    });

    if jobs.iter().any(|job| job.outlines.is_none()) {
        return None;
    }
    let parts = jobs.iter().flat_map(|job| {
        let outlines = job.outlines.as_ref().expect("all batches completed").get();
        job.ranges.iter().zip(outlines.iter()).map(|(range, out)| (range.start, out))
    });
    let assembled = with alloc = shared.local() { Assembled::new(parts) };
    Some(assembled.to_outline())
}

#[cfg(test)]
mod tests;
