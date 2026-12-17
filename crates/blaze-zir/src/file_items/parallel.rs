use blaze_ids::ContentId;
use blaze_own::{Alloc, SharedAlloc, cap::Vec};
use blaze_surface::{Attr, AttrSpan, Edition, Item, ItemFlags, ItemIndex, Range, SyntaxError};

use super::{Assembled, Bodies, ByTokens, Extensions, Outline, OutlineScratch, SideBySide, walk};
use crate::parallel::OutlinePar;
use crate::scratch::{Guarded, SharedVec, guard, vector};
use crate::{parser_edition, skip_options, split_top_level_par_with};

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
    let ranges = with alloc = shared.local() {
        split_top_level_par_with(text, chunks, skip_options(edition), par)
    };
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
) -> (Outline<'a>, crate::Guarded<'a, Vec<Range>>) using alloc: Alloc<'a> {
    // The CLI retains these ranges alongside its outline through this boundary.
    let ranges = split_top_level_par_with(text, chunks, skip_options(edition), par);
    let outline = outline_parts(text, edition, bodies, extensions, chunks, par, &ranges);
    (outline, ranges)
}

/// Scratch rows have no topology. Guard each column as soon as it is
/// copied so an allocation failure in a later column releases earlier ones.
struct SharedRows<'a> {
    items: SharedVec<'a, Item>,
    attrs: SharedVec<'a, Attr>,
    file_attrs: AttrSpan,
    errors: SharedVec<'a, SyntaxError>,
    messages: SharedVec<'a, u8>,
    keys: SharedVec<'a, (ItemIndex, ContentId)>,
    names: SharedVec<'a, ContentId>,
    file_names: ContentId,
    own_flags: ItemFlags,
    flags: ItemFlags,
    extensions: Extensions,
    verification: parser::VerificationEnabled,
}

impl<'a> SharedRows<'a> {
    fn copy_from(out: &Outline<'_>, shared: SharedAlloc<'a>) -> Self {
        Self {
            items: SharedVec::copy_from(&out.items, shared),
            attrs: SharedVec::copy_from(&out.attrs, shared),
            file_attrs: out.file_attrs,
            errors: SharedVec::copy_from(&out.errors, shared),
            messages: SharedVec::copy_from(&out.messages, shared),
            keys: SharedVec::copy_from(&out.keys, shared),
            names: SharedVec::copy_from(&out.names, shared),
            file_names: out.file_names,
            own_flags: out.own_flags,
            flags: out.flags,
            extensions: out.extensions,
            verification: out.verification,
        }
    }

    fn into_outline(self) -> Outline<'a> {
        Outline {
            items: self.items.into_local(),
            topology: None,
            attrs: self.attrs.into_local(),
            file_attrs: self.file_attrs,
            errors: self.errors.into_local(),
            messages: self.messages.into_local(),
            keys: self.keys.into_local(),
            names: self.names.into_local(),
            file_names: self.file_names,
            own_flags: self.own_flags,
            flags: self.flags,
            extensions: self.extensions,
            verification: self.verification,
        }
    }
}

struct Job<'r, 'a> {
    ranges: &'r [Range],
    rows: &'r mut [Option<SharedRows<'a>>],
}

/// Divide contiguous parts near the remaining byte budget per job. Cap any one
/// part's weight at the initial budget, since a large item is indivisible and
/// should not starve the surrounding items of workers.
fn batches<'r, 'a>(
    mut ranges: &'r [Range],
    mut rows: &'r mut [Option<SharedRows<'a>>],
    len: usize,
    count: usize,
) -> Option<Guarded<'a, Vec<Job<'r, 'a>>>> using alloc: Alloc<'a> {
    if count == 0 || count > ranges.len() || ranges.len() != rows.len() {
        return None;
    }
    let cap = (len / count + usize::from(len % count != 0)).max(1);
    let weight = |range: Range| range.to_usize().len().clamp(1, cap);
    let mut remaining = 0usize;
    for &range in ranges {
        remaining = remaining.checked_add(weight(range))?;
    }
    let mut jobs = guard(Vec::<Job<'r, 'a>>::with_capacity(count.min(super::INITIAL_ROWS)), alloc);
    for jobs_left in (1..=count).rev() {
        let target = remaining / jobs_left + usize::from(remaining % jobs_left != 0);
        let mut end = 1;
        let mut bytes = weight(*ranges.first()?);
        while end <= ranges.len().checked_sub(jobs_left)? && bytes < target {
            let next = weight(*ranges.get(end)?);
            let short = target - bytes;
            if jobs_left > 1 && next.saturating_sub(short) > short {
                break;
            }
            bytes = bytes.checked_add(next)?;
            end += 1;
        }
        if end > ranges.len() || end > rows.len() {
            return None;
        }
        let (batch, rest) = ranges.split_at(end);
        let (slots, tail) = rows.split_at_mut(end);
        jobs.push(Job { ranges: batch, rows: slots });
        rows = tail;
        ranges = rest;
        remaining = remaining.checked_sub(bytes)?;
    }
    Some(jobs)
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
    let mut rows = vector::<Option<SharedRows<'_>>>(shared.local());
    let mut jobs = with alloc = shared.local() {
        rows.extend_from_iter(ranges.iter().map(|_| None));
        batches(ranges, rows.as_mut_slice(), text.len(), count)?
    };
    let edition = parser_edition(edition);
    let verification = crate::detect_verification_enabled(text);
    par.for_each_mut(jobs.as_mut_slice(), |job, scratch| {
        let mut scratch = OutlineScratch::new_in(scratch);
        for (&range, slot) in job.ranges.iter().zip(job.rows.iter_mut()) {
            let bytes = range.to_usize();
            let first = bytes.start == 0;
            let last = bytes.end == text.len();
            let Some(part) = text.get(bytes) else { return };
            let Some(token_end) = walk::rows::outline_source_part::<SideBySide, ByTokens>(
                part,
                edition,
                bodies,
                extensions,
                verification,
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
                        .and_then(|(at, _)| out.items.get(at.at()))
                        .is_some_and(|item| item.range.end == token_end))
            {
                return;
            }
            *slot = Some(SharedRows::copy_from(out, shared));
        }
    });
    drop(jobs);
    let mut outlines = vector::<Outline<'_>>(shared.local());
    with alloc = shared.local() {
        outlines.reserve_exact(rows.len().min(super::INITIAL_ROWS));
        for slot in rows.iter_mut() {
            let part = blaze_own::take_option(slot)?;
            outlines.push(part.into_outline());
        }
    }
    drop(rows);
    let parts = ranges.iter().zip(outlines.iter()).map(|(range, out)| (range.start, out));
    let assembled = with alloc = shared.local() { Assembled::new(parts) };
    Some(assembled.to_outline())
}

#[cfg(test)]
mod tests;
