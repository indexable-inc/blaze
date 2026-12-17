//! Aggregate observed frame growth and format memory profiles without sampling the host.

/// The process's memory at the end of one stage (its last phase's merge and put), as blaze-mem
/// counts it.
#[derive(Clone, Copy, Default, Debug)]
pub struct AtEnd {
    /// A phase of the stage ran.
    pub seen: bool,
    /// blaze-mem's regions committed less what is purged (its part of the footprint), and the
    /// global heap's live bytes.
    pub regions: u64,
    pub heap: u64,
    /// The process's high waters then: regions committed, the frames' regions (`Tag::Frames`:
    /// every frame's blocks), the global heap outside any tag.
    pub regions_most: u64,
    pub frames_most: u64,
    pub heap_most: u64,
    /// Which of them rose during one of the stage's phases.
    pub raised: [bool; 3],
}

impl AtEnd {
    /// Keep the latest sample and remember peaks raised by any phase of this stage.
    pub fn record(&mut self, regions: u64, heap: u64, most: [u64; 3], last: [u64; 3]) {
        self.seen = true;
        self.regions = regions;
        self.heap = heap;
        for ((raised, now), before) in self.raised.iter_mut().zip(most).zip(last) {
            *raised |= now > before;
        }
        [self.regions_most, self.frames_most, self.heap_most] = most;
    }
}

/// A stage's row at its end, no line's end: the profile's and the status's (engine_status.rs
/// `write_status`) one form of it.
pub fn at_end_row(stage: impl Copy + core::fmt::Debug, at: &AtEnd, into: &mut impl core::fmt::Write) -> core::fmt::Result {
    const RAISED: [&str; 3] = ["regions", "frames", "heap"];
    write!(
        into,
        "memory ({stage:?}) (bytes): at its end regions {} heap {} · the process's most so far regions {} frames {} heap {} (raised in this stage:",
        at.regions, at.heap, at.regions_most, at.frames_most, at.heap_most
    )?;
    let mut any = false;
    for (raised, what) in at.raised.iter().zip(RAISED) {
        if *raised {
            write!(into, " {what}")?;
            any = true;
        }
    }
    if !any {
        write!(into, " none")?;
    }
    write!(into, ")")
}

/// How many names tasks the profile lists by their scratch.
pub const LARGEST: usize = 10;

/// Peak committed bytes of one crate's scope frame.
pub trait ScopePeak {
    fn peak(&self) -> u64;
}

/// What the names phases' frames held: counted at each phase's end (engine_names.rs
/// `run_phase`).
#[derive(Clone, Copy, Debug)]
pub struct NamesMemory<Name, Scope> {
    pub waves: u32,
    /// Tasks resolved, and their scratch committed, summed over every wave.
    pub tasks: u64,
    pub scratch: u64,
    /// The most one wave's frame committed, and its wave.
    pub wave_frame: (u64, u16),
    /// The wave whose `workers` largest tasks' scratch summed is the most: that sum (the most its
    /// tasks' frames could commit at once), how many tasks it sums, its wave.
    pub at_once: (u64, u32, u16),
    /// The largest tasks by scratch committed, the largest first (ties by name; rule 25).
    pub largest: [Option<(u64, Name)>; LARGEST],
    /// The two largest crates' per-stretch scope frame breakdowns (`names::metered::ScopeBytes`).
    pub largest_scope: [Scope; 2],
}

impl<Name: Copy + Ord, Scope: Copy + Default + ScopePeak> NamesMemory<Name, Scope> {
    pub fn new() -> Self {
        Self {
            waves: 0,
            tasks: 0,
            scratch: 0,
            wave_frame: (0, 0),
            at_once: (0, 0, 0),
            largest: [None; LARGEST],
            largest_scope: [Scope::default(); 2],
        }
    }

    pub fn scope_bytes(&mut self, bytes: Scope) {
        let [first, second] = &mut self.largest_scope;
        if bytes.peak() == 0 {
            return;
        }
        if bytes.peak() > first.peak() {
            *second = *first;
            *first = bytes;
        } else if bytes.peak() > second.peak() {
            *second = bytes;
        }
    }

    /// One names phase ended: its wave, what its frame committed, each resolved task's scratch
    /// (bytes, task; sorted here, the largest first), on `workers` workers.
    pub fn wave(&mut self, wave: u16, frame: u64, scratch: &mut [(u64, Name)], workers: u32) {
        self.waves += 1;
        if frame > self.wave_frame.0 {
            self.wave_frame = (frame, wave);
        }
        scratch.sort_unstable_by(|a, b| b.0.cmp(&a.0).then(a.1.cmp(&b.1)));
        let at_once = scratch.len().min(bstd::int::idx(workers));
        let sum = scratch.iter().take(at_once).fold(0u64, |sum, (bytes, _)| sum.saturating_add(*bytes));
        if sum > self.at_once.0 {
            self.at_once = (sum, u32::try_from(at_once).unwrap_or(workers), wave);
        }
        self.tasks += bstd::int::Cast::<usize, u64>::widen(scratch.len());
        self.scratch = scratch.iter().fold(self.scratch, |sum, (bytes, _)| sum.saturating_add(*bytes));
        for &(bytes, name) in scratch.iter().take(LARGEST) {
            self.keep(bytes, name);
        }
    }

    /// `name`'s scratch among the largest kept, if it is.
    fn keep(&mut self, bytes: u64, name: Name) {
        let Some(at) = self.largest.iter().position(|kept| kept.map_or(true, |(most, other)| bytes > most || (bytes == most && name < other))) else { return };
        if let Some(tail) = self.largest.get_mut(at..) {
            tail.rotate_right(1);
            if let Some(first) = tail.first_mut() {
                *first = Some((bytes, name));
            }
        }
    }
}

/// Where a body's check stood in its stretch (engine_bodies.rs `run_stretch`): under which part
/// of [`BodyFrames`] its growth of the stretch's frame is counted.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum InStretch {
    /// Not checked in a stretch: refused before its check (no frame, no records, no group).
    No,
    /// Its stretch's first body: its growth holds what a stretch makes once on first use (a
    /// head frozen on its first read, a list the records make once) beside its own.
    First,
    /// A later body of its stretch: its growth is the guard's (rule 54, the class "a per-item
    /// allocation into a longer-lived frame"): what a question copied into the stretch's frame
    /// and kept past its body, or what the body keeps there (its local items' rows).
    Later,
}

/// How much body checking grew the stretches' frames, body by body (engine_bodies.rs `Ran`'s
/// `bytes`, one load of the frame's `used` before and after each check): the profile's
/// `bodies: the stretch frames grew` line. A stretch's frame is never reset under its records,
/// so what a body leaves there stays to the stretch's end: before the per-question copies went
/// (front2 source.rs `Records::kept`, `variants`), every path a body resolved and every enum it
/// matched on was copied there and kept, and tempo's workers used their 1 GiB frames up
/// (2026-11-17, ten workers panicked at source.rs `kept`).
#[derive(Clone, Copy, Default, Debug)]
pub struct BodyFrames<'l> {
    /// Bytes summed over every body checked in a stretch, and how many.
    pub grew: u64,
    pub bodies: u64,
    /// The most one body grew its frame by, and its label (the first in the rows' order of
    /// the most: rule 25).
    pub most: Option<(u64, &'l str)>,
    /// The same sum over the bodies past each stretch's first ([`InStretch::Later`]), and how
    /// many: 0 bytes is the floor for bodies with no local items.
    pub later_grew: u64,
    pub later: u64,
}

impl<'l> BodyFrames<'l> {
    /// Each body's (growth in bytes, where it stood, label), in the stage's order.
    pub fn of(rows: impl IntoIterator<Item = (u64, InStretch, &'l str)>) -> BodyFrames<'l> {
        let mut sum = BodyFrames::default();
        for (bytes, at, label) in rows {
            if at == InStretch::No {
                continue;
            }
            sum.grew = sum.grew.saturating_add(bytes);
            sum.bodies += 1;
            if sum.most.map_or(true, |(most, _)| bytes > most) {
                sum.most = Some((bytes, label));
            }
            if at == InStretch::Later {
                sum.later_grew = sum.later_grew.saturating_add(bytes);
                sum.later += 1;
            }
        }
        sum
    }

    /// The profile's line (nothing when no body was checked in a stretch).
    pub fn line(&self, into: &mut impl core::fmt::Write) {
        let Some((most, label)) = self.most else { return };
        let _ = writeln!(
            into,
            "bodies: the stretch frames grew {} bytes over {} bodies (most by one body {most}, body `{label}`); past each stretch's first body {} bytes over {} bodies (engine_memory.rs `BodyFrames`: 0 is the floor for bodies with no local items)",
            self.grew, self.bodies, self.later_grew, self.later
        );
    }
}

#[cfg(test)]
mod tests {
    use super::{AtEnd, BodyFrames, InStretch, NamesMemory, ScopePeak, at_end_row};

    #[test]
    fn skipped_bodies_leave_no_line_and_equal_peaks_keep_the_first_label() {
        let mut text = blaze_own::String::new_in(blaze_own::testing::heap().alloc());
        BodyFrames::of([(17, InStretch::No, "skipped")]).line(&mut text);
        assert_eq!(text.as_str(), "");

        let frames = BodyFrames::of([
            (17, InStretch::No, "skipped"),
            (8, InStretch::First, "a"),
            (8, InStretch::Later, "b"),
            (0, InStretch::Later, "c"),
        ]);
        assert_eq!((frames.grew, frames.bodies, frames.most), (16, 3, Some((8, "a"))));
        assert_eq!((frames.later_grew, frames.later), (8, 2));
        frames.line(&mut text);
        assert!(text.as_str().contains("past each stretch's first body 8 bytes over 2 bodies"));
    }

    #[test]
    fn stage_remembers_earlier_peaks() -> core::fmt::Result {
        let mut at = AtEnd::default();
        at.record(1, 2, [1, 0, 3], [0; 3]);
        at.record(2, 1, [1, 0, 3], [1, 0, 3]);
        let mut text = blaze_own::String::new_in(blaze_own::testing::heap().alloc());
        at_end_row(1, &at, &mut text)?;
        assert!(text.as_str().ends_with("(raised in this stage: regions heap)"));
        Ok(())
    }

    #[derive(Clone, Copy, Default)]
    struct Scope(u64);

    impl ScopePeak for Scope {
        fn peak(&self) -> u64 {
            self.0
        }
    }

    #[test]
    fn wave_caps_concurrent_scratch_and_ranks_ties_by_task() {
        let mut memory = NamesMemory::<u8, Scope>::new();
        memory.wave(1, 4, &mut [(8, 2), (3, 1), (8, 0)], 2);
        memory.wave(2, 9, &mut [(10, 3)], 2);
        assert_eq!(memory.at_once, (16, 2, 1));
        assert_eq!(memory.wave_frame, (9, 2));
        assert_eq!((memory.tasks, memory.scratch), (4, 29));
        assert!(memory.largest.into_iter().take(3).eq([Some((10, 3)), Some((8, 0)), Some((8, 2))]));
        for bytes in [4, 2, 7] {
            memory.scope_bytes(Scope(bytes));
        }
        assert_eq!(memory.largest_scope.map(|scope| scope.0), [7, 4]);
    }
}
