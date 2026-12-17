//! Partition exporter storage before dispatch so workers own disjoint ranges.

use blaze_bootstrap::guarded::Buffer;
use blaze_export::{ExportRunner, RunnerError, RunnerErrorKind, SequentialExportRunner};
use blaze_own::HeapArena;

pub struct BootstrapExportRunner {
    pub jobs: usize,
}

struct Chunk<'a, T> {
    start: usize,
    items: &'a mut [T],
}

struct Parts<'a, T, R> {
    first: usize,
    start: usize,
    ends: &'a [usize],
    items: &'a mut [T],
    results: &'a mut [Option<R>],
}

impl ExportRunner for BootstrapExportRunner {
    fn for_each_chunk_mut<T: Send, F>(&self, out: &mut [T], min_chunk: usize, f: F)
    where
        F: Fn(usize, &mut [T]) + Sync,
    {
        let count = self.jobs.min(out.len() / min_chunk.max(1));
        if count <= 1 {
            SequentialExportRunner.for_each_chunk_mut(out, min_chunk, f);
            return;
        }
        // mblaze's host Vec does not release its backing allocation. Keep the
        // descriptors on the caller's arena until dispatch joins every lane.
        let arena = HeapArena::with_chunk(0);
        let mut chunks: Buffer<'_, Chunk<'_, T>> = Buffer::with_capacity_in(count, arena.alloc());
        let mut rest = out;
        let mut start = 0usize;
        // Divide the remainder evenly to avoid a final chunk below the floor.
        for lane in 0..count {
            let len = rest.len() / (count - lane);
            let (items, tail) = rest.split_at_mut(len);
            chunks.push(Chunk { start, items });
            start += len;
            rest = tail;
        }
        super::dispatch(chunks.as_mut_slice(), |chunk| f(chunk.start, chunk.items));
    }

    fn map_splits_mut<T: Send, R: Send, F>(
        &self,
        buf: &mut [T],
        splits: &[usize],
        results: &mut [Option<R>],
        f: F,
    ) where
        F: Fn(usize, &mut [T]) -> R + Sync,
    {
        if let Err(err) = self.map_parts(buf, splits, results, f) {
            // This trait entry has no error channel. Leave output untouched.
            drop(super::super::write_err(&format!("blaze-bootstrap: invalid export splits ({err:?})\n")));
        }
    }

    fn try_map_splits_mut<T: Send, R: Send, F>(
        &self,
        buf: &mut [T],
        splits: &[usize],
        results: &mut [Option<R>],
        f: F,
    ) -> Result<(), RunnerError>
    where
        F: Fn(usize, &mut [T]) -> R + Sync,
    {
        // The fallible API requires an output slot for every part.
        if results.len() < splits.len().saturating_sub(1) {
            return Err(RunnerError {
                scope: "blaze-bootstrap", task: "export result slots", kind: RunnerErrorKind::Failed,
            });
        }
        self.map_parts(buf, splits, results, f)
    }
}

impl BootstrapExportRunner {
    fn map_parts<T: Send, R: Send, F>(
        &self,
        buf: &mut [T],
        splits: &[usize],
        results: &mut [Option<R>],
        f: F,
    ) -> Result<(), RunnerError>
    where
        F: Fn(usize, &mut [T]) -> R + Sync,
    {
        // Validate the partition before handing out any mutable slices.
        // Each group and each part then consumes at most the remaining tail.
        let invalid = RunnerError {
            scope: "blaze-bootstrap", task: "export split offsets", kind: RunnerErrorKind::Failed,
        };
        if splits.first().copied() != Some(0) || splits.last().copied() != Some(buf.len()) {
            return Err(invalid);
        }
        let mut previous = 0usize;
        for &offset in splits {
            if offset < previous { return Err(invalid); }
            previous = offset;
        }
        let parts = splits.len() - 1;
        let count = self.jobs.min(parts);
        if count <= 1 {
            SequentialExportRunner.map_splits_mut(buf, splits, results, f);
            return Ok(());
        }
        let arena = HeapArena::with_chunk(0);
        let mut groups: Buffer<'_, Parts<'_, T, R>> = Buffer::with_capacity_in(count, arena.alloc());
        let mut rest = buf;
        let mut slots = results;
        let mut first = 0usize;
        let mut start = 0usize;
        for lane in 0..count {
            let end = first + (parts - first) / (count - lane);
            let ends = splits.get(first + 1..end + 1).ok_or(invalid)?;
            let limit = *ends.last().ok_or(invalid)?;
            let (items, tail) = rest.split_at_mut(limit - start);
            let (results, next) = slots.split_at_mut(slots.len().min(end - first));
            groups.push(Parts { first, start, ends, items, results });
            rest = tail;
            slots = next;
            first = end;
            start = limit;
        }
        super::dispatch(groups.as_mut_slice(), |group| {
            // Drive iteration by part, including adjacent identical offsets.
            let mut remaining = &mut *group.items;
            let mut previous = group.start;
            for (offset, &end) in group.ends.iter().enumerate() {
                let (slice, tail) = remaining.split_at_mut(end - previous);
                // As in SequentialExportRunner, a short result buffer still
                // visits every part, including parts with no output slot.
                let value = f(group.first + offset, slice);
                if let Some(result) = group.results.get_mut(offset) {
                    *result = Some(value);
                }
                remaining = tail;
                previous = end;
            }
        });
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::{BootstrapExportRunner, ExportRunner};

    #[test]
    fn short_results_still_visit_the_entire_buffer() {
        for jobs in [1usize, 4, 8] {
            let runner = BootstrapExportRunner { jobs };
            let mut out = [0usize; 5];
            let mut results = [None; 2];
            runner.map_splits_mut(&mut out, &[0, 0, 2, 2, 2, 3, 5, 5], &mut results, |part, slice| {
                slice.fill(part);
                slice.len()
            });
            assert_eq!(out, [1, 1, 4, 5, 5]);
            assert_eq!(results, [Some(0), Some(2)]);
        }
    }

    #[test]
    fn chunks_cover_absolute_indices_once() {
        for jobs in [1usize, 4, 8] {
            let runner = BootstrapExportRunner { jobs };
            let mut out = [0usize; 23];
            runner.for_each_chunk_mut(&mut out, 4, |start, chunk| {
                assert!(chunk.len() >= 4);
                for (i, slot) in chunk.iter_mut().enumerate() {
                    *slot += start + i + 1;
                }
            });
            for (i, value) in out.iter().enumerate() {
                assert_eq!(*value, i + 1);
            }
            runner.for_each_chunk_mut(&mut out[..0], 1, |_, _| panic!("empty chunk"));
        }
    }

    #[test]
    fn empty_parts_keep_their_original_indices() {
        for jobs in [1usize, 4, 8] {
            let runner = BootstrapExportRunner { jobs };
            let mut out = [0usize; 5];
            let mut results = [None; 7];
            runner.map_splits_mut(&mut out, &[0, 0, 2, 2, 2, 3, 5, 5], &mut results, |part, slice| {
                slice.fill(part);
                (part, slice.len())
            });
            assert_eq!(out, [1, 1, 4, 5, 5]);
            for (part, len) in [0usize, 2, 0, 0, 1, 2, 0].into_iter().enumerate() {
                assert_eq!(results[part], Some((part, len)));
            }
        }
    }
}
