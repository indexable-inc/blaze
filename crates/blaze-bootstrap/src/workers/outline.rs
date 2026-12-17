//! Only immutable source texts and heap-backed outlines cross the thread boundary.

use blaze_bootstrap::guarded::Buffer;
use blaze_export::ExportRunner;
use blaze_own::{Alloc, Arena, Heap, HeapArena};
use blaze_scope::GuardedVec;
use blaze_scope::resolve::{NamesError, SharedOutline};
use blaze_scope::task::{Par, Scratch, Serial};
use blaze_surface::Edition;
use blaze_zir::{Extensions, file_items::Outline};

use super::BootstrapExportRunner;

pub struct BootstrapPar<'h> {
    pub heap: &'h Heap,
    pub jobs: usize,
}

impl Par for BootstrapPar<'_> {
    // Both output buffers belong to the scope caller and must match Par's concrete types.
    fn map<T, F: Fn(usize) -> T>(&self, n: usize, f: F, out: &mut GuardedVec<'_, T>) {
        Serial.map(n, f, out);
    }

    // Keep temporary macro and solver allocations out of the build arena. Each nested
    // call owns its scratch, independent of the number of active outline workers.
    fn call_scratch(&self, work: &mut dyn FnMut(Arena<'_>)) -> Scratch {
        let scratch = HeapArena::new();
        work(scratch.arena());
        Scratch::Reset
    }

    fn solve_scratch(&self, work: &mut dyn FnMut(Alloc<'_>)) -> Scratch {
        let scratch = HeapArena::new();
        work(scratch.alloc());
        Scratch::Reset
    }

    fn outline_files<'a>(
        &self,
        krate: &'a str,
        files: &[(&'a str, &'a str)],
        edition: Edition,
        defaults: Extensions,
        alloc: Alloc<'a>,
        out: &mut GuardedVec<'a, Outline<'a>>,
    ) -> Result<(), NamesError<'a>> {
        if files.len() < 2 || self.jobs <= 1 {
            return Serial.outline_files(krate, files, edition, defaults, alloc, out);
        }
        let heap = self.heap.shared();
        let mut slots: Buffer<'_, Option<SharedOutline<'_>>> =
            Buffer::with_capacity_in(files.len(), self.heap.alloc());
        for _ in files {
            slots.push(None);
        }
        let runner = BootstrapExportRunner { jobs: self.jobs };
        runner.for_each_chunk_mut(slots.as_mut_slice(), 1, |start, chunk| {
            // A missing input leaves the corresponding slot empty, diagnosed below.
            let Some(inputs) = files.get(start..) else { return };
            for (slot, &(path, text)) in chunk.iter_mut().zip(inputs.iter()) {
                let file_defaults = edition::default_extensions_for_path(path, defaults);
                *slot = Some(SharedOutline::parse_with_defaults(text, edition, file_defaults, heap));
            }
        });
        // Only the caller touches the crate frame, in module discovery order.
        // Keep the buffer owner live through the loop. mblaze does not drop
        // the implicit owning iterator produced by a by-value for loop.
        for (slot, &(path, _)) in slots.iter_mut().zip(files.iter()) {
            let outline = slot.take().ok_or(NamesError::OutlineWorker {
                krate, path, why: "bootstrap worker skipped a file",
            })?;
            out.push(outline.into_frame(alloc));
        }
        Ok(())
    }
}
