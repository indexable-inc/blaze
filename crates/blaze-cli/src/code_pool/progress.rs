//! Lock-free per-worker active-item progress slots and throttled coordinator progress reporting
//! for `code_pool` batch walks (Rules 11, 14, 18, 30).

use core::fmt::Write as _;
use core::sync::atomic::{AtomicU64, AtomicUsize, Ordering};

use blaze_ladder::front2::source::{NamesSource as _, Records};
use blaze_own::{CachePadded, SharedAlloc, Vec};
use blaze_screen::{
    ActiveGroupRef, ActiveItemRef, Activity, MAX_GROUP_ITEMS, RUN_EVERY_MS, Step, Watch, WorkKind,
};
use blaze_typeck::ItemKey;
use bstd::clock::{Clock, Instant};

use super::sched::MAX_WORKERS;
use crate::engine_status::{Label, SlotHandle};

/// One worker's active-item state: `row_plus_one == 0` means idle, `row_plus_one == row + 1`
/// means compiling `row` since `started_ms` (relative to the walk's start instant).
struct WorkerSlotAtomics {
    row_plus_one: AtomicUsize,
    started_ms: AtomicU64,
}

impl WorkerSlotAtomics {
    const fn idle() -> Self {
        Self { row_plus_one: AtomicUsize::new(0), started_ms: AtomicU64::new(0) }
    }
}

/// Lock-free per-worker active-item slots, cache-line padded to eliminate false sharing
/// across up to 256 workers.
///
/// When `enabled == false` (unwatched run), [`Self::begin`] and [`Self::end`] return after a
/// single predictable branch with zero atomic writes, zero locks, and zero allocations.
pub(crate) struct ActiveWorkerSlots {
    enabled: bool,
    slots: Vec<CachePadded<WorkerSlotAtomics>, SharedAlloc<'static>>,
}

impl ActiveWorkerSlots {
    pub(crate) fn new_in(workers: usize, enabled: bool, alloc: SharedAlloc<'static>) -> Self {
        let cap = if enabled { workers.min(MAX_WORKERS) } else { 0 };
        let mut slots = Vec::with_capacity_in(cap, alloc);
        for _ in 0..cap {
            slots.push(CachePadded::new(WorkerSlotAtomics::idle()));
        }
        Self { enabled, slots }
    }

    #[inline]
    pub(crate) fn is_enabled(&self) -> bool {
        self.enabled
    }

    #[inline]
    pub(crate) fn capacity(&self) -> usize {
        self.slots.len()
    }

    #[inline]
    pub(crate) fn begin(&self, worker: usize, row: usize, now_ms: u64) {
        if !self.enabled {
            return;
        }
        if let Some(slot) = self.slots.get(worker) {
            slot.started_ms.store(now_ms, Ordering::Relaxed);
            slot.row_plus_one.store(row.saturating_add(1), Ordering::Release);
        }
    }

    #[inline]
    pub(crate) fn end(&self, worker: usize) {
        if !self.enabled {
            return;
        }
        if let Some(slot) = self.slots.get(worker) {
            slot.row_plus_one.store(0, Ordering::Release);
        }
    }

    /// Samples up to [`MAX_GROUP_ITEMS`] slowest currently active `(row, elapsed_ms)` entries
    /// (descending by `elapsed_ms`, ties broken deterministically by lowest worker index) plus
    /// the total count of active slots.
    pub(crate) fn sample_top(&self, now_ms: u64) -> ([Option<(usize, u64)>; MAX_GROUP_ITEMS], usize) {
        const { assert!(MAX_GROUP_ITEMS <= 64); }
        let mut top: [Option<(usize, u64)>; MAX_GROUP_ITEMS] = [None; MAX_GROUP_ITEMS];
        if !self.enabled {
            return (top, 0);
        }
        let mut active = 0usize;
        for slot in self.slots.iter() {
            let raw = slot.row_plus_one.load(Ordering::Acquire);
            if raw == 0 {
                continue;
            }
            let row = raw - 1;
            let started = slot.started_ms.load(Ordering::Relaxed);
            let elapsed = now_ms.saturating_sub(started);
            active = active.saturating_add(1);
            if let Some(at) = top.iter().position(|existing| existing.map_or(true, |(_, e)| elapsed > e)) {
                top.copy_within(at..MAX_GROUP_ITEMS - 1, at + 1);
                if let Some(cell) = top.get_mut(at) {
                    *cell = Some((row, elapsed));
                }
            }
        }
        (top, active)
    }
}

/// Unified live progress sink for any closure walk (native AOT, proc-macro, `build.rs`).
pub(crate) enum WalkProgress<'a> {
    /// Unwatched: zero atomics, zero formatting, zero locks.
    None,
    /// Updates one `Board` slot in place (`<prefix> · <phase> <done>/<total> · <slowest_item>`).
    /// Used by `native_module_compile.rs` (`proc-macro` and `build.rs` inside `engine_scripts.rs`).
    Slot {
        handle: SlotHandle<'a>,
        prefix: &'a str,
        phase: &'static str,
    },
    /// Emits multi-item [`Step::Activity`] snapshots to [`Watch`] (up to 3 active items with
    /// per-item `elapsed_ms`, `+N` extra, `(done, total)` progress bar, active worker count).
    /// Used by `build/walk.rs` (`blaze build --release` / `--standalone`).
    Screen {
        watch: &'a dyn Watch,
        verb: &'static str,
        hint: &'static str,
        bin: &'a str,
    },
}

impl WalkProgress<'_> {
    #[inline]
    pub(crate) fn is_active(&self) -> bool {
        match self {
            WalkProgress::None => false,
            WalkProgress::Slot { handle, .. } => handle.is_watched(),
            WalkProgress::Screen { watch, .. } => watch.paths(),
        }
    }
}

/// Formats `<prefix> · <phase> <done>/<total>[ · <active_item>]` into a stack [`Label`] with zero
/// heap allocation.
pub(crate) fn format_slot_label(
    prefix: &str,
    phase: &str,
    done: usize,
    total: usize,
    active_item: Option<&str>,
) -> Label {
    let mut label = Label::EMPTY;
    match active_item.filter(|s| !s.is_empty()) {
        Some(item) => {
            let _ = write!(label, "{prefix} · {phase} {done}/{total} · {item}");
        }
        None => {
            let _ = write!(label, "{prefix} · {phase} {done}/{total}");
        }
    }
    label
}

/// Writes a concise item path into `out` while preferring to keep the leaf `name` intact within
/// `max_bytes` (zero heap allocation).
pub(crate) fn write_short_path(mod_path: Option<&str>, name: Option<&str>, max_bytes: usize, out: &mut Label) {
    let m = mod_path.filter(|s| !s.is_empty());
    let n = name.filter(|s| !s.is_empty());
    match (m, n) {
        (Some(m), Some(n)) => {
            if m.len().saturating_add(2).saturating_add(n.len()) <= max_bytes {
                let _ = write!(out, "{m}::{n}");
            } else if let Some(last) = m.rsplit("::").next().filter(|last| {
                !last.is_empty() && last.len().saturating_add(2).saturating_add(n.len()) <= max_bytes
            }) {
                let _ = write!(out, "{last}::{n}");
            } else {
                let _ = out.write_str(n);
            }
        }
        (None, Some(n)) => {
            let _ = out.write_str(n);
        }
        (Some(m), None) => {
            if m.len() <= max_bytes {
                let _ = out.write_str(m);
            } else if let Some(last) = m.rsplit("::").next() {
                let _ = out.write_str(last);
            } else {
                let _ = out.write_str(m);
            }
        }
        (None, None) => {}
    }
}

/// Zero-alloc short item name lookup for live progress formatting from `Records`.
pub(crate) fn format_item_short_label<'n>(
    records: &'n Records<'n>,
    tabled: ItemKey,
    max_bytes: usize,
    out: &mut Label,
) {
    let Some(lib) = records.key_beginning(tabled.0.to_be_bytes()) else {
        return;
    };
    let name = records.name_of(lib);
    let mod_path = records.home_of(lib).and_then(|m| records.module_path(m));
    write_short_path(mod_path, name, max_bytes, out);
}

/// Throttled coordinator-side live progress reporter (emits at most every [`RUN_EVERY_MS`] ms).
pub(crate) struct ProgressReporter<'a> {
    progress: WalkProgress<'a>,
    started: Instant,
    last_emit_ms: Option<u64>,
}

impl<'a> ProgressReporter<'a> {
    pub(crate) fn new(progress: WalkProgress<'a>, clock: &Clock) -> Self {
        Self { progress, started: clock.now(), last_emit_ms: None }
    }

    #[inline]
    pub(crate) fn is_active(&self) -> bool {
        self.progress.is_active()
    }

    #[inline]
    pub(crate) fn now_ms(&self, clock: &Clock) -> u64 {
        elapsed_ms_since(self.started, clock)
    }

    pub(crate) fn maybe_report(
        &mut self,
        clock: &Clock,
        slots: &ActiveWorkerSlots,
        done: usize,
        total: usize,
        in_flight: usize,
        format_row: impl FnMut(usize, &mut Label),
    ) {
        if !self.is_active() {
            return;
        }
        let now_ms = self.now_ms(clock);
        self.maybe_report_at(now_ms, slots, done, total, in_flight, format_row);
    }

    pub(crate) fn maybe_report_at(
        &mut self,
        now_ms: u64,
        slots: &ActiveWorkerSlots,
        done: usize,
        total: usize,
        in_flight: usize,
        format_row: impl FnMut(usize, &mut Label),
    ) {
        if !self.is_active() {
            return;
        }
        if self.last_emit_ms.map_or(false, |last| now_ms.saturating_sub(last) < RUN_EVERY_MS) {
            return;
        }
        self.last_emit_ms = Some(now_ms);
        self.report_at(now_ms, slots, done, total, in_flight, format_row);
    }

    pub(crate) fn report_at(
        &self,
        now_ms: u64,
        slots: &ActiveWorkerSlots,
        done: usize,
        total: usize,
        in_flight: usize,
        mut format_row: impl FnMut(usize, &mut Label),
    ) {
        let (top, active_slots) = slots.sample_top(now_ms);
        match &self.progress {
            WalkProgress::None => {}
            WalkProgress::Slot { handle, prefix, phase } => {
                let mut item_label = Label::EMPTY;
                if let Some((row, _)) = top[0] {
                    format_row(row, &mut item_label);
                }
                let active_str = (!item_label.as_str().is_empty()).then_some(item_label.as_str());
                let built = format_slot_label(prefix, phase, done, total, active_str);
                let done_u32 = u32::try_from(done).unwrap_or(u32::MAX);
                let total_u32 = u32::try_from(total).unwrap_or(u32::MAX);
                handle.set_label_and_progress(
                    |dst| {
                        *dst = built;
                    },
                    done_u32,
                    total_u32,
                );
            }
            WalkProgress::Screen { watch, verb, hint, bin } => {
                let mut labels = [Label::EMPTY; MAX_GROUP_ITEMS];
                let mut elapsed = [0u64; MAX_GROUP_ITEMS];
                let mut count = 0usize;
                for entry in top.iter().flatten() {
                    let (row, ms) = *entry;
                    if count >= MAX_GROUP_ITEMS {
                        break;
                    }
                    let Some(lbl) = labels.get_mut(count) else {
                        break;
                    };
                    format_row(row, lbl);
                    if lbl.as_str().is_empty() {
                        *lbl = Label::of(bin);
                    }
                    if let Some(slot_ms) = elapsed.get_mut(count) {
                        *slot_ms = ms;
                    }
                    count += 1;
                }
                let progress = Some((
                    u32::try_from(done).unwrap_or(u32::MAX),
                    u32::try_from(total).unwrap_or(u32::MAX),
                ));
                let active_cap = slots.capacity().max(1);
                let active_total = u32::try_from(active_slots.max(in_flight.min(active_cap)).max(1)).unwrap_or(u32::MAX);
                if count == 0 {
                    let items = [ActiveItemRef { label: bin, elapsed_ms: now_ms }];
                    let groups = [ActiveGroupRef { kind: WorkKind::Blaze, items: &items, extra: 0 }];
                    watch.see(Step::Activity(Activity {
                        verb,
                        progress,
                        active: active_total,
                        hint: Some(hint),
                        groups: &groups,
                    }));
                } else {
                    let mut item_refs = [ActiveItemRef { label: "", elapsed_ms: 0 }; MAX_GROUP_ITEMS];
                    for i in 0..count {
                        if let (Some(dst), Some(lbl), Some(&ms)) =
                            (item_refs.get_mut(i), labels.get(i), elapsed.get(i))
                        {
                            *dst = ActiveItemRef { label: lbl.as_str(), elapsed_ms: ms };
                        }
                    }
                    let extra = u16::try_from(active_slots.saturating_sub(count)).unwrap_or(u16::MAX);
                    let groups = [ActiveGroupRef {
                        kind: WorkKind::Blaze,
                        items: item_refs.get(..count).unwrap_or(&[]),
                        extra,
                    }];
                    watch.see(Step::Activity(Activity {
                        verb,
                        progress,
                        active: active_total,
                        hint: Some(hint),
                        groups: &groups,
                    }));
                }
            }
        }
    }
}

#[inline]
fn elapsed_ms_since(started: Instant, clock: &Clock) -> u64 {
    u64::try_from(clock.now().since(started).unwrap_or_default().as_millis()).unwrap_or(u64::MAX)
}

#[cfg(test)]
mod tests {
    use core::cell::RefCell;
    use core::fmt::Write as _;
    use core::time::Duration;

    use blaze_engine::Stage;
    use blaze_own::testing::heap;
    use blaze_screen::{Activity, MAX_GROUP_ITEMS, RUN_EVERY_MS, Step, Watch, WorkKind};

    use super::{ActiveWorkerSlots, ProgressReporter, WalkProgress, format_slot_label, write_short_path};
    use crate::engine_status::{Asking, Board, Heading, Label, write_status};

    #[test]
    fn active_worker_slots_ranks_slowest_three_and_noop_when_disabled() {
        let shared = heap().shared();

        // Enabled slots rank slowest-first with deterministic lowest-worker tie-breaking.
        let slots = ActiveWorkerSlots::new_in(6, true, shared);
        assert!(slots.is_enabled());
        slots.begin(0, 10, 50); // elapsed at 200ms = 150
        slots.begin(1, 11, 20); // elapsed = 180
        slots.begin(2, 12, 100); // elapsed = 100
        slots.begin(3, 13, 20); // elapsed = 180 (tie with worker 1 -> worker 1 stays ahead)
        slots.begin(4, 14, 10); // elapsed = 190 (slowest)
        slots.begin(5, 15, 180); // elapsed = 20

        let (top, active) = slots.sample_top(200);
        assert_eq!(active, 6);
        assert_eq!(top, [Some((14, 190)), Some((11, 180)), Some((13, 180))]);

        // Clearing worker 4 promotes row 10 into top 3 and decrements active count.
        slots.end(4);
        let (top2, active2) = slots.sample_top(200);
        assert_eq!(active2, 5);
        assert_eq!(top2, [Some((11, 180)), Some((13, 180)), Some((10, 150))]);

        // Control: disabled slots record nothing and allocate zero slots.
        let off = ActiveWorkerSlots::new_in(6, false, shared);
        assert!(!off.is_enabled());
        off.begin(0, 10, 50);
        let (top_off, active_off) = off.sample_top(200);
        assert_eq!(active_off, 0);
        assert_eq!(top_off, [None; MAX_GROUP_ITEMS]);
    }

    #[test]
    fn format_slot_label_and_write_short_path_fit_within_96_bytes() {
        let with_item = format_slot_label("serde_derive", "compiling", 42, 318, Some("deserialize_struct"));
        assert_eq!(with_item.as_str(), "serde_derive · compiling 42/318 · deserialize_struct");

        let without_item = format_slot_label("serde_derive", "compiling", 0, 12, None);
        assert_eq!(without_item.as_str(), "serde_derive · compiling 0/12");

        // Short path fits whole.
        let mut lbl = Label::EMPTY;
        write_short_path(Some("serde_derive::de"), Some("deserialize_struct"), 48, &mut lbl);
        assert_eq!(lbl.as_str(), "serde_derive::de::deserialize_struct");

        // Long module path collapses to `<last_mod>::<name>` so the function name is never clipped.
        let mut lbl2 = Label::EMPTY;
        write_short_path(
            Some("regex_automata::hybrid::dfa::internal::deeply::nested"),
            Some("try_search_fwd"),
            32,
            &mut lbl2,
        );
        assert_eq!(lbl2.as_str(), "nested::try_search_fwd");

        // Very tight budget falls back to bare function name.
        let mut lbl3 = Label::EMPTY;
        write_short_path(Some("very_long_module_segment_name"), Some("build_dfa"), 12, &mut lbl3);
        assert_eq!(lbl3.as_str(), "build_dfa");
    }

    #[test]
    fn walk_progress_slot_updates_board_in_place_and_preserves_start_time() {
        let shared = heap().shared();
        let board = Board::new(&Asking::NONE, Duration::ZERO);
        let running = board.show_kind(
            Stage::Scripts,
            WorkKind::ProcMacro,
            Label::of("serde_derive"),
            0,
            1_000_000_000,
        );
        let handle = running.handle();
        assert!(handle.is_watched());

        let slots = ActiveWorkerSlots::new_in(2, true, shared);
        slots.begin(0, 7, 100);
        slots.begin(1, 3, 20); // slower -> should be picked for Slot label

        let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(1, bstd::io::Limits::USUAL));
        let clock = io.need_clock().expect("clock");
        let reporter = ProgressReporter::new(
            WalkProgress::Slot { handle, prefix: "serde_derive", phase: "compiling" },
            &clock,
        );
        reporter.report_at(250, &slots, 42, 318, 2, |row, out| {
            let name = if row == 3 { "deserialize_struct" } else { "helper" };
            let _ = out.write_str(name);
        });

        let mut text = std::string::String::new();
        write_status(&board, Heading::End, 6_000_000_000, &mut text).expect("write_status");
        assert!(
            text.contains("`serde_derive · compiling 42/318 · deserialize_struct`"),
            "slot label should reflect live progress and slowest item, got:\n{text}"
        );
        assert!(
            text.contains("5.0 s"),
            "SlotHandle::set_label must preserve original from_ns (6s - 1s = 5.0 s), got:\n{text}"
        );
        running.end(6_000_000_000);
    }

    struct CaptureWatch {
        want_paths: bool,
        events: RefCell<std::vec::Vec<(std::string::String, Option<(u32, u32)>, u32, u16, std::vec::Vec<(std::string::String, u64)>)>>,
    }

    impl Watch for CaptureWatch {
        fn see(&self, step: Step<'_>) {
            if let Step::Activity(Activity { verb, progress, active, groups, .. }) = step {
                let mut items = std::vec::Vec::new();
                let mut extra = 0u16;
                if let Some(g) = groups.first() {
                    extra = g.extra;
                    for it in g.items {
                        items.push((std::string::String::from(it.label), it.elapsed_ms));
                    }
                }
                self.events.borrow_mut().push((std::string::String::from(verb), progress, active, extra, items));
            }
        }

        fn paths(&self) -> bool {
            self.want_paths
        }
    }

    #[test]
    fn walk_progress_screen_emits_top_three_with_extra_and_throttles_to_run_every_ms() {
        let shared = heap().shared();
        let watch = CaptureWatch { want_paths: true, events: RefCell::new(std::vec::Vec::new()) };
        let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(1, bstd::io::Limits::USUAL));
        let clock = io.need_clock().expect("clock");
        let slots = ActiveWorkerSlots::new_in(5, true, shared);
        slots.begin(0, 0, 0);
        slots.begin(1, 1, 10);
        slots.begin(2, 2, 20);
        slots.begin(3, 3, 30);
        slots.begin(4, 4, 40);

        let mut reporter = ProgressReporter::new(
            WalkProgress::Screen { watch: &watch, verb: "building", hint: "compiling", bin: "rg" },
            &clock,
        );
        assert!(reporter.is_active());

        // First call at t=100ms emits immediately.
        reporter.maybe_report_at(100, &slots, 12, 100, 5, |row, out| {
            let _ = write!(out, "fn_{row}");
        });
        // Call 20ms later (< RUN_EVERY_MS = 50ms) is throttled.
        reporter.maybe_report_at(120, &slots, 15, 100, 5, |row, out| {
            let _ = write!(out, "fn_{row}");
        });
        assert_eq!(watch.events.borrow().len(), 1);

        // Advancing past RUN_EVERY_MS emits again.
        reporter.maybe_report_at(120 + RUN_EVERY_MS, &slots, 20, 100, 5, |row, out| {
            let _ = write!(out, "fn_{row}");
        });
        let events = watch.events.borrow();
        assert_eq!(events.len(), 2);
        let (verb, progress, active, extra, items) = &events[0];
        assert_eq!(verb, "building");
        assert_eq!(*progress, Some((12, 100)));
        assert_eq!(*active, 5);
        assert_eq!(*extra, 2);
        assert_eq!(
            items.as_slice(),
            &[
                (std::string::String::from("fn_0"), 100),
                (std::string::String::from("fn_1"), 90),
                (std::string::String::from("fn_2"), 80),
            ]
        );

        // Control: unwatched Screen (`paths() == false`) is inactive and emits nothing.
        let silent = CaptureWatch { want_paths: false, events: RefCell::new(std::vec::Vec::new()) };
        let mut silent_rep = ProgressReporter::new(
            WalkProgress::Screen { watch: &silent, verb: "building", hint: "compiling", bin: "rg" },
            &clock,
        );
        assert!(!silent_rep.is_active());
        silent_rep.maybe_report_at(200, &slots, 20, 100, 5, |_, _| {});
        assert!(silent.events.borrow().is_empty());
    }

    #[test]
    fn walk_progress_screen_caps_in_flight_to_worker_slots_capacity() {
        let shared = heap().shared();
        let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(2, bstd::io::Limits::USUAL));
        let clock = io.need_clock().expect("clock");

        // 4-vCPU Linux runner: 3 walk workers with PER_WORKER_IN_FLIGHT = 4 -> 12 in-flight jobs
        // must report at most 3 active workers (never 12).
        let watch_linux = CaptureWatch { want_paths: true, events: RefCell::new(std::vec::Vec::new()) };
        let slots_linux = ActiveWorkerSlots::new_in(3, true, shared);
        slots_linux.begin(0, 1, 0);
        slots_linux.begin(1, 2, 0);
        let mut rep_linux = ProgressReporter::new(
            WalkProgress::Screen { watch: &watch_linux, verb: "compiling", hint: "lowering", bin: "blaze" },
            &clock,
        );
        rep_linux.maybe_report_at(100, &slots_linux, 10, 100, 12, |row, out| {
            let _ = write!(out, "fn_{row}");
        });
        assert_eq!(watch_linux.events.borrow()[0].2, 3, "must cap reported workers to slots capacity (3), not in_flight (12)");

        // 3-vCPU macOS runner: 2 walk workers with PER_WORKER_IN_FLIGHT = 4 -> 8 in-flight jobs
        // must report at most 2 active workers (never 8).
        let watch_mac = CaptureWatch { want_paths: true, events: RefCell::new(std::vec::Vec::new()) };
        let slots_mac = ActiveWorkerSlots::new_in(2, true, shared);
        slots_mac.begin(0, 1, 0);
        let mut rep_mac = ProgressReporter::new(
            WalkProgress::Screen { watch: &watch_mac, verb: "compiling", hint: "lowering", bin: "blaze" },
            &clock,
        );
        rep_mac.maybe_report_at(100, &slots_mac, 5, 100, 8, |row, out| {
            let _ = write!(out, "fn_{row}");
        });
        assert_eq!(watch_mac.events.borrow()[0].2, 2, "must cap reported workers to slots capacity (2), not in_flight (8)");
    }
}
