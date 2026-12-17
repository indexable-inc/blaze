//! Whole-file partitioning and deterministic merge of head task results.

use blaze_own::{SharedAlloc, Vec};

/// Explicit job controls can request cuts smaller than the command's fixed item budget.
const LARGE_FILE_MIN_TASKS: usize = 64;
const LARGE_FILE_CHUNK: usize = 32;

/// Greedily take the longest prefix of whole files within `limit`. A file larger than
/// `target` stands alone unless it reaches `LARGE_FILE_MIN_TASKS` and exceeds `target` (with
/// `split_large` enabled), in which case it is cut into balanced chunks of `target.max(LARGE_FILE_CHUNK)`.
pub fn greedy_file_splits(files: &[usize], target: usize, limit: usize, split_large: bool) -> impl Iterator<Item = core::ops::Range<usize>> + '_ {
    let mut files = files.iter().copied().peekable();
    let mut end = 0usize;
    let mut pending: Option<(usize, usize, usize)> = None;
    core::iter::from_fn(move || {
        if let Some((cur, file_end, chunk)) = pending {
            let next_end = cur.saturating_add(chunk).min(file_end);
            pending = (next_end < file_end).then_some((next_end, file_end, chunk));
            return Some(cur..next_end);
        }
        let start = end;
        let first = files.next()?;
        end = end.saturating_add(first);
        if split_large && first >= LARGE_FILE_MIN_TASKS && first > target {
            let chunk = target.max(LARGE_FILE_CHUNK);
            let pieces = first / chunk + usize::from(first % chunk != 0);
            let balanced = first / pieces + usize::from(first % pieces != 0);
            let first_end = start.saturating_add(balanced).min(end);
            pending = (first_end < end).then_some((first_end, end, balanced));
            return Some(start..first_end);
        }
        if first <= target {
            while let Some(next) = files.next_if(|&next| next <= target && (end - start).saturating_add(next) <= limit) {
                end = end.saturating_add(next);
            }
        }
        Some(start..end)
    })
}

/// Fill toward the target, `ceil(tasks / requested)`, in sorted file order. Whole files stay whole
/// unless a single oversized file reaches `LARGE_FILE_MIN_TASKS` and exceeds `target` with
/// `requested > 1`, unlocking 128-core parallelism on mega-files.
pub fn file_splits(files: &[usize], tasks: usize, requested: usize) -> impl Iterator<Item = core::ops::Range<usize>> + '_ {
    let count = requested.max(1);
    let target = tasks / count + usize::from(tasks % count != 0);
    let split_large = requested > 1;
    let runs = |limit| greedy_file_splits(files, target, limit, split_large);
    let mut limit = target;
    if files.len() > requested && runs(limit).count() > requested {
        let mut upper = target.saturating_add(files.iter().copied().max().unwrap_or(0)).min(tasks);
        let budget = requested.max(runs(upper).count());
        while limit < upper {
            let mid = limit + (upper - limit) / 2;
            if runs(mid).count() <= budget {
                upper = mid;
            } else {
                limit = mid + 1;
            }
        }
    }
    runs(limit)
}

/// How the split jobs' results are merged ([`in_split_order`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MergePlant {
    /// The rule: each in its split's place, whatever finished first.
    Rule,
    /// As they arrived: the control of the merge's test (rule 23).
    Arrival,
}

/// Why the split jobs' results could not be put in split order ([`in_split_order`]): the
/// merge's own inconsistency, named (rule 3).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MergeError {
    /// A split's result came twice.
    Twice { split: u32 },
    /// A split's result is past the splits made.
    Past { split: u32, splits: u32 },
    /// A split's result never came.
    Missing { split: u32 },
}

impl core::fmt::Display for MergeError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            MergeError::Twice { split } => write!(f, "head split job {split}'s result came twice (head_shards.rs `in_split_order`)"),
            MergeError::Past { split, splits } => write!(f, "head split job {split}'s result is past the {splits} split jobs made (head_shards.rs `in_split_order`)"),
            MergeError::Missing { split } => write!(f, "head split job {split}'s result never came (head_shards.rs `in_split_order`)"),
        }
    }
}

/// The split jobs' results (`arrived`: (split, result) in completion order) in split order, which
/// is task order: what the merge reads, so no order of completion shows in a row (rule 25).
/// Each split exactly once, or a typed refusal. Under [`MergePlant::Arrival`], in arrival order.
pub fn in_split_order<'a, T>(arrived: Vec<(u32, T), SharedAlloc<'a>>, splits: usize, plant: MergePlant, alloc: SharedAlloc<'a>) -> Result<Vec<T, SharedAlloc<'a>>, MergeError> {
    let count = u32::try_from(splits).unwrap_or(u32::MAX);
    let mut slots: Vec<Option<T>, SharedAlloc<'a>> = Vec::with_capacity_in(splits, alloc);
    slots.extend((0..splits).map(|_| None));
    let mut order: Vec<u32, SharedAlloc<'a>> = Vec::with_capacity_in(arrived.len(), alloc);
    for (split, one) in arrived.into_iter() {
        let Some(slot) = slots.get_mut(bstd::int::idx(split)) else {
            return Err(MergeError::Past { split, splits: count });
        };
        if slot.is_some() {
            return Err(MergeError::Twice { split });
        }
        *slot = Some(one);
        order.push(split);
    }
    if let Some(split) = slots.iter().position(Option::is_none) {
        return Err(MergeError::Missing { split: u32::try_from(split).unwrap_or(u32::MAX) });
    }
    if plant == MergePlant::Arrival {
        let mut out: Vec<T, SharedAlloc<'a>> = Vec::with_capacity_in(splits, alloc);
        for split in order.iter() {
            if let Some(one) = slots.get_mut(bstd::int::idx(*split)).and_then(Option::take) {
                out.push(one);
            }
        }
        return Ok(out);
    }
    let mut out: Vec<T, SharedAlloc<'a>> = Vec::with_capacity_in(splits, alloc);
    out.extend(slots.into_iter().flatten());
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::{file_splits, greedy_file_splits};

    #[test]
    fn cumulative_file_sizes_saturate_within_and_across_splits() {
        assert!(file_splits(&[usize::MAX, 1], usize::MAX, 1).eq(core::iter::once(0..usize::MAX)));
        assert!(greedy_file_splits(&[1, usize::MAX], 1, 1, false).eq([0..1, 1..usize::MAX]));
    }

    #[test]
    fn whole_file_cuts_fit_the_job_budget_when_possible() {
        // Raising the limit from 9 to 12 fits two jobs.
        assert!(file_splits(&[6, 6, 6], 18, 2).eq([0..12, 12..18]));
        // Both boundaries of the eight-task file are compulsory.
        assert!(file_splits(&[1, 8, 1], 10, 2).eq([0..1, 1..9, 9..10]));
    }

    #[test]
    fn large_single_file_splits_across_workers_for_128_cores() {
        let chunks = |count: usize| (0..count).map(|i| i * 32..(i + 1) * 32);
        assert!(file_splits(&[256], 256, 16).eq(chunks(8)));
        assert!(file_splits(&[4096], 4096, 512).eq(chunks(128)));
        assert!(file_splits(&[256], 256, 1).eq(core::iter::once(0..256)));
    }
}
