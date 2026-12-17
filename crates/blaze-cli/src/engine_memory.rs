//! Where `blaze engine-check`'s memory goes, stage by stage (rules 16, 50): the profile's
//! `memory (Stage)` lines, so a peak is named by its holder from the profile, never guessed.
//!
//! Before, the profile had one line for the whole command (phases.rs `held_line`): 9.0 GB
//! committed in frames and 3.9 GB in the global heap at most on a 1,100-crate workspace, and no
//! way to say which frames, held by what, in which stage. Now each stage's line says, from
//! counters read where the memory is held:
//!
//! - the process at the stage's end (blaze-mem's regions committed less what is purged, and the
//!   global heap's live bytes), and the process's high waters as they stood then, with which of
//!   them the stage raised (a high water is the process's since it began: a stage that raised
//!   none peaked at most where an earlier one did);
//! - the stage's records put and the bytes copied on the way (engine_store.rs `Ledger`), and
//!   the records it read of earlier stages and the bytes copied reading them
//!   (engine_records.rs `ReadCounts`);
//! - for `Names`: the most one wave's frame committed (its jobs and what they share), the most
//!   its tasks' scratch frames could commit at once (the `workers` largest of one wave, summed),
//!   the ten largest tasks by scratch with their crates, and what the command's names world
//!   keeps of the crates it resolved to the command's end (names.rs `Names::held`).
//!
//! Every number varies by run and machine: it is in the profile alone, never in a key or a
//! record (rule 25).

use blaze_drive::Name;
use blaze_engine::{STAGES, Stage};

pub(crate) use blaze_driver::memory_frames::{AtEnd, BodyFrames, InStretch, LARGEST};

use crate::engine_names::NamesStage;
use crate::engine_store::Ledger;
use crate::names::metered::ScopeBytes;

#[cfg(test)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct UpstreamConstruction {
    pub(crate) names: bool,
    pub(crate) heads_once: bool,
    pub(crate) heads: bool,
}

#[cfg(test)]
pub(crate) fn upstream_construction(
    names: Option<&NamesStage<'_>>,
    once: Option<&crate::engine_heads_once::HeadsOnce>,
    heads: &crate::engine_heads::HeadsStage,
) -> UpstreamConstruction {
    UpstreamConstruction {
        names: names.is_some_and(NamesStage::construction_live),
        heads_once: once.is_some(),
        heads: heads.construction_live(),
    }
}

#[cfg(test)]
#[derive(Clone, Copy, Debug)]
pub(crate) struct UpstreamRelease {
    pub(crate) before: UpstreamConstruction,
    pub(crate) after: UpstreamConstruction,
    pub(crate) bodies_pending: bool,
}

#[cfg(test)]
std::thread_local! {
    pub(crate) static PLANT_KEEP_UPSTREAM: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
    pub(crate) static UPSTREAM_RELEASE: core::cell::Cell<Option<UpstreamRelease>> = const { core::cell::Cell::new(None) };
}

pub(crate) fn keep_upstream_construction() -> bool {
    #[cfg(test)]
    return PLANT_KEEP_UPSTREAM.get();
    #[cfg(not(test))]
    false
}

/// How the names stage reads its dependencies' exports sections (engine_names.rs
/// `ReadExports`): in place in every command; copied, and each copy counted, only in a test that
/// asks ([`with_copying_route`]), the control that the in-place route's 0 is a count.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum ExportsRoute {
    InPlace,
    #[cfg(test)]
    Copying,
}

/// The route of the names phase starting now.
pub(crate) fn route_now() -> ExportsRoute {
    #[cfg(test)]
    {
        if COPYING.with(core::cell::Cell::get) {
            return ExportsRoute::Copying;
        }
    }
    ExportsRoute::InPlace
}

#[cfg(test)]
std::thread_local! {
    /// Set by [`with_copying_route`] on the test's thread, which runs the command's names
    /// phases (their preparation is on the coordinator's thread, engine_names.rs `run_phase`).
    static COPYING: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
}

/// `run` with the names stage reading its dependencies' exports by the copying route (the
/// names stage's route before the in-place reader), each copy counted: the tests' control.
#[cfg(test)]
pub(crate) fn with_copying_route<R>(run: impl FnOnce() -> R) -> R {
    struct Back;
    impl Drop for Back {
        fn drop(&mut self) {
            COPYING.with(|copying| copying.set(false));
        }
    }
    COPYING.with(|copying| copying.set(true));
    let _back = Back;
    run()
}

/// Each stage's [`AtEnd`], sampled at each phase's merge (engine_store.rs `Ledger::merged`).
pub(crate) struct Memory {
    pub(crate) stages: [AtEnd; STAGES],
    /// The high waters at the last merge, whichever stage's.
    last: [u64; 3],
}

impl Memory {
    pub(crate) fn new() -> Memory {
        Memory { stages: [AtEnd::default(); STAGES], last: [0; 3] }
    }

    /// A phase of `stage` merged and put: the counters now.
    pub(crate) fn merged(&mut self, stage: Stage) {
        let s = blaze_mem::tag::snapshot();
        let most = [s.committed_high_water, s.get(blaze_mem::Tag::Frames).high_water, blaze_mem::tag::heap_outside_high_water()];
        self.stages[stage.index()].record(
            s.resident_committed(),
            s.heap_outside.saturating_add(s.heap()),
            most,
            self.last,
        );
        self.last = most;
    }
}

pub(crate) type NamesMemory = blaze_driver::memory_frames::NamesMemory<Name, ScopeBytes>;

impl blaze_driver::memory_frames::ScopePeak for ScopeBytes {
    fn peak(&self) -> u64 {
        ScopeBytes::peak(self)
    }
}

pub(crate) fn at_end_row(stage: Stage, at: &AtEnd, into: &mut impl core::fmt::Write) -> core::fmt::Result {
    blaze_driver::memory_frames::at_end_row(stage, at, into)
}

pub(crate) fn profile(ledger: &Ledger, names: Option<&NamesStage<'_>>, into: &mut impl core::fmt::Write) {
    // A report: a full frame cuts it short where it stood (engine_check.rs `profile_text`).
    let world = names.and_then(|stage| stage.names.as_ref());
    let label = |name: Name, into: &mut dyn core::fmt::Write| {
        let _ = match world.and_then(|world| world.crate_at(name.subject).map(|at| world.crate_label(at).0)) {
            Some(shown) => write!(into, "crate `{shown}`"),
            None => write!(into, "{name:?}"),
        };
    };
    for stage in Stage::ALL {
        let at = ledger.memory.stages[stage.index()];
        if !at.seen {
            continue;
        }
        let put = ledger.lines[stage.index()];
        let read = ledger.reads[stage.index()];
        let _ = at_end_row(stage, &at, into);
        let _ = write!(into, " · records put {} (copied {}) · records read {} (copied {})", put.bytes, put.copy_bytes, read.bytes, read.copied);
        if let (Stage::Names, Some(stage)) = (stage, names) {
            let m = &stage.memory;
            let _ = write!(
                into,
                " · the wave's frame most {} (wave {}) · task scratch at once at most {} ({} tasks, wave {}) · {} tasks' scratch {} in {} waves",
                m.wave_frame.0, m.wave_frame.1, m.at_once.0, m.at_once.1, m.at_once.2, m.tasks, m.scratch, m.waves
            );
            if let Some((bytes, name)) = m.largest[0] {
                let _ = write!(into, " · the largest {bytes} (");
                label(name, into);
                let _ = write!(into, ")");
            }
        }
        let _ = writeln!(into);
        if let (Stage::Names, Some(stage)) = (stage, names) {
            let _ = write!(into, "memory (Names) task scratch, the {LARGEST} largest (bytes):");
            for (bytes, name) in stage.memory.largest.iter().flatten() {
                let _ = write!(into, " · ");
                label(*name, into);
                let _ = write!(into, " {bytes}");
            }
            let _ = writeln!(into);
            for sb in &stage.memory.largest_scope {
                if sb.peak() > 0 {
                    let _ = write!(into, "{sb}");
                }
            }
            if let Some(world) = world {
                let (crates, lists, payloads) = world.held();
                let (used, committed) = world.frame_held();
                let _ = writeln!(
                    into,
                    "memory (Names) kept to the command's end (bytes): {crates} crates' read lists and findings {lists} · their payloads not yet put {payloads} · the names world's frame {used} used, {committed} committed"
                );
            }
        }
    }
}
