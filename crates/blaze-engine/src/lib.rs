//! The execution engine (docs/plan/design/end-state.md, decisions D157 and D131) as a sans-IO core: phases
//! over shared tables in place of a machine stepped per task event.
//!
//! | module | what |
//! |---|---|
//! | [`engine`] | the plan, phases, the bulk merge, an edit's dirtying by cell, the answer |
//! | [`last`] | the seam to the last answer, in any stored form |
//! | [`overlay`] | this request's writes over the last answer: every table question |
//! | `last_mem` | the in-memory [`Answer`] behind the seam: `Engine<Answer>` |
//! | [`ready`] | the ready-set driver (D157): the single-threaded core over the engine |
//! | [`shell`] | the core on a host's threads: batches, panics as faults, the deadline |
//!
//! A request is: [`Engine::new_in`] with the last answer (an [`Answer`], or any [`LastAnswer`] form,
//! [`Fold`] for the end) and the [`Edit`] (every planned task
//! of each changed file, made from its text before anything runs); then, phase by phase,
//! [`Engine::next_phase`] names the tasks to enter, a [`Pool`] runs them into per-worker
//! [`Buffer`]s, and [`Engine::merge`] takes the buffers in bulk, sorted by name (rule 25);
//! [`Engine::finish`] gives the new answer. [`drive`] is that loop.
//!
//! Nothing here touches the system, keeps a clock or picks an allocator (rule 75).

#![no_std]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![forbid(unsafe_code)]

// Test oracles use alloc for collections and formatting. The host tests also need
// std for real threads, synchronization, the machine clock and panic recovery.
#[cfg(test)]
extern crate alloc;
#[cfg(test)]
extern crate std;

#[cfg(test)]
mod test_support {
    pub(crate) trait Require<#[blaze::linear] T>: Sized {
        #[track_caller]
        fn require(#[blaze::consumes] self, message: &str) -> T;

        #[track_caller]
        fn checked_value(#[blaze::consumes] self) -> T {
            self.require("expected a value")
        }
    }

    impl<#[blaze::linear] T, E: core::fmt::Debug> Require<T> for Result<T, E> {
        fn require(#[blaze::consumes] self, message: &str) -> T {
            match self {
                Ok(value) => value,
                Err(error) => panic!("{message}: {error:?}"),
            }
        }
    }

    impl<#[blaze::linear] T> Require<T> for Option<T> {
        fn require(#[blaze::consumes] self, message: &str) -> T {
            match self {
                Some(value) => value,
                None => panic!("{message}: got None"),
            }
        }
    }
}

pub mod action_sched;
pub mod cell_table;
pub mod code_pool;
pub mod delta_answer;
pub mod engine;
pub mod kinds;
pub mod last;
mod last_mem;
pub mod overlay;
pub mod pages;
pub mod project;
pub mod readers;
pub mod ready;
pub mod runs;
pub mod shell;
pub mod task_table;

#[cfg(test)]
mod finish_scale_sim;
#[cfg(test)]
mod headers_sim;
#[cfg(test)]
mod last_gen_sim;
#[cfg(test)]
mod last_sim;
#[cfg(test)]
mod owed_by_generation_sim;
#[cfg(test)]
mod owed_rows_sim;
#[cfg(test)]
mod pages_sim;
#[cfg(test)]
mod plan_file_sim;
#[cfg(test)]
mod readers_sim;
#[cfg(test)]
mod ready_sim;
#[cfg(test)]
mod shell_sim;
#[cfg(test)]
mod sim;

pub use crate::delta_answer::{
    AnswerCommitMode, AnswerCommitStats, CommitDecision, DELTA_FORMAT_VERSION, DELTA_MAGIC,
    DELTA_RATIO_DEN, DELTA_RATIO_NUM, DELTA_ROW_THRESHOLD, DeltaAnswerView, DeltaCell,
    DeltaCodecError, DeltaCommitOutcome, DeltaDefines, DeltaEdit, DeltaJournal, DeltaOwedCellEdit,
    DeltaReaderEdge, DeltaReads, DeltaRecord, DeltaRow, DeltaSeen, FoldedDelta, FullCommitReason,
    MAX_DELTA_DEPTH, decide_commit_mode,
};
pub use crate::engine::{
    Answer, Buffer, Cause, CellDigests, CellId, Done, Edit, Engine, EngineError, Entered, Everything, Finished, Gen, Made, Phase, Plant,
    Planned, Pool, Report, Row, SMap, SSet, STAGES, SVec, Scope, Settle, Stage, StageCount, Stands, Task, Tools, View, by_cell, drive, drive_growing, GROWN_CAP,
    READS_CAP, WAVE_CAP,
};
pub use crate::last::{Found, LastAnswer, LastError, LastRow, ReadOf, Touched, search};
pub use crate::last_mem::{Ask, MemDefines, MemReads, MemSeen, StoredPages};
pub use crate::overlay::{CellDelta, Fold, Generations, ModBloom, Overlay, RowFacts, Taken, Work};
pub use crate::project::{PROJECT_MIN_RETIRED_FILES, ProjectStats, ProjectedBase, project_kept_base, should_project_kept_base};
pub use crate::readers::{Edits, EditsIter, FLOOR_BYTES_PER_EDGE, IndexCost, Mapped, Paired, ReaderEdits, ReaderEditsIter, ReaderIndex, ReaderIndexOverflow};
pub use crate::runs::{Runs, RunsCost};
pub use crate::task_table::{CELL_CHUNK_SIZE, CellNo, TASK_CHUNK_MAGIC, TASK_CHUNK_SIZE, TaskChunk, TaskId, TaskTable, TaskTablePlant};
