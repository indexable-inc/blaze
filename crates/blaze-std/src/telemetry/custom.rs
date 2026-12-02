//! Explicit user instrumentation and dynamic runtime profiling toggles.
//!
//! Pure `#![no_std]`, zero-`unsafe`, sans-IO, and bounded (rule 18): works in any Rust program
//! (standalone AOT, JIT, or `bstd::Workers`) with an explicit allocator and explicit timestamps.

use core::{
    alloc::Allocator,
    sync::atomic::{AtomicBool, AtomicU8, AtomicU64, Ordering},
};

use blaze_own::{String, Vec};

use super::{Dist, Level};

/// Maximum distinct custom metrics retained by a [`CustomRecorder`].
pub const MAX_CUSTOM_METRICS: usize = 256;

/// Maximum timestamped timeline marks retained by a [`CustomRecorder`]'s ring buffer.
pub const MAX_MARKS: usize = 256;

/// Maximum UTF-8 byte length of a metric name or mark tag.
pub const MAX_NAME_BYTES: usize = 96;

/// Maximum UTF-8 byte length of a mark note.
pub const MAX_NOTE_BYTES: usize = 160;

/// Maximum UTF-8 byte length of a metric unit string.
pub const MAX_UNIT_BYTES: usize = 32;

/// Truncate `text` to at most `max_bytes` on a valid UTF-8 character boundary.
pub(crate) fn truncate_utf8(text: &str, max_bytes: usize) -> &str {
    if text.len() <= max_bytes {
        return text;
    }
    let mut end = max_bytes;
    while end > 0 && !text.is_char_boundary(end) {
        end -= 1;
    }
    &text[..end]
}

fn truncate_string<A: Allocator>(text: &mut String<A>, max_bytes: usize) {
    let keep = truncate_utf8(text.as_str(), max_bytes).len();
    text.truncate(keep);
}

/// Kind of user-recorded custom metric.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum MetricKind {
    Counter,
    Gauge,
    Hist,
    Ratio,
    Timer,
}

impl MetricKind {
    /// Wire discriminant used by deterministic CBOR encoding.
    pub const fn code(self) -> u64 {
        match self {
            MetricKind::Counter => 0,
            MetricKind::Gauge => 1,
            MetricKind::Hist => 2,
            MetricKind::Ratio => 3,
            MetricKind::Timer => 4,
        }
    }

    /// Decode a wire discriminant back into a [`MetricKind`].
    pub const fn from_code(code: u64) -> Option<MetricKind> {
        match code {
            0 => Some(MetricKind::Counter),
            1 => Some(MetricKind::Gauge),
            2 => Some(MetricKind::Hist),
            3 => Some(MetricKind::Ratio),
            4 => Some(MetricKind::Timer),
            _ => None,
        }
    }

    /// Stable lowercase name for text and JSON formatting.
    pub const fn name(self) -> &'static str {
        match self {
            MetricKind::Counter => "counter",
            MetricKind::Gauge => "gauge",
            MetricKind::Hist => "hist",
            MetricKind::Ratio => "ratio",
            MetricKind::Timer => "timer",
        }
    }
}

/// One aggregated user-defined metric.
#[derive(Clone, Debug)]
pub struct CustomMetric<A: Allocator> {
    pub name: String<A>,
    pub unit: String<A>,
    pub kind: MetricKind,
    pub count: u64,
    pub sum: u64,
    pub min: u64,
    pub max: u64,
    pub last: i64,
    pub hits: u64,
    pub total: u64,
    pub dist: Option<Dist>,
}

impl<A: Allocator, B: Allocator> PartialEq<CustomMetric<B>> for CustomMetric<A> {
    fn eq(&self, other: &CustomMetric<B>) -> bool {
        self.name == other.name
            && self.unit == other.unit
            && self.kind == other.kind
            && self.count == other.count
            && self.sum == other.sum
            && self.min == other.min
            && self.max == other.max
            && self.last == other.last
            && self.hits == other.hits
            && self.total == other.total
            && self.dist == other.dist
    }
}

impl<A: Allocator> Eq for CustomMetric<A> {}

impl<A: Allocator> CustomMetric<A> {
    /// Mean value for counters, histograms, and timers (`None` when `count == 0`).
    pub const fn avg(&self) -> Option<u64> {
        if self.count == 0 { None } else { Some(self.sum / self.count) }
    }

    /// Integer hit percentage `0..=100` for ratio metrics (`None` when `total == 0`).
    pub const fn hit_rate_pct(&self) -> Option<u8> {
        if self.total == 0 {
            return None;
        }
        let pct = (self.hits as u128 * 100) / (self.total as u128);
        Some(if pct > 100 { 100 } else { pct as u8 })
    }

    /// Deep copy into `alloc`.
    pub fn clone_in<B: Allocator + Copy>(&self, alloc: B) -> CustomMetric<B> {
        CustomMetric {
            name: self.name.clone_in(alloc),
            unit: self.unit.clone_in(alloc),
            kind: self.kind,
            count: self.count,
            sum: self.sum,
            min: self.min,
            max: self.max,
            last: self.last,
            hits: self.hits,
            total: self.total,
            dist: self.dist,
        }
    }
}

/// One timestamped timeline annotation.
#[derive(Clone, Debug)]
pub struct Mark<A: Allocator> {
    pub at_ns: u64,
    pub tag: String<A>,
    pub note: String<A>,
}

impl<A: Allocator, B: Allocator> PartialEq<Mark<B>> for Mark<A> {
    fn eq(&self, other: &Mark<B>) -> bool {
        self.at_ns == other.at_ns && self.tag == other.tag && self.note == other.note
    }
}

impl<A: Allocator> Eq for Mark<A> {}

impl<A: Allocator> Mark<A> {
    /// Deep copy into `alloc`.
    pub fn clone_in<B: Allocator + Copy>(&self, alloc: B) -> Mark<B> {
        Mark { at_ns: self.at_ns, tag: self.tag.clone_in(alloc), note: self.note.clone_in(alloc) }
    }
}

/// Optional JIT compilation & code-cache statistics attached to a run.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct JitStats {
    pub compiled_fns: u64,
    pub compile_ns: u64,
    pub tier2_fns: u64,
    pub tier2_ns: u64,
    pub exec_ns: u64,
    pub cache_hits: u64,
    pub cache_misses: u64,
}

/// Portable, deterministic snapshot of a [`CustomRecorder`].
#[derive(Clone, Debug)]
pub struct CustomSnapshot<A: Allocator> {
    pub metrics: Vec<CustomMetric<A>, A>,
    pub marks: Vec<Mark<A>, A>,
    pub dropped_marks: u64,
    pub overflow_metrics: u64,
    pub jit: Option<JitStats>,
}

impl<A: Allocator, B: Allocator> PartialEq<CustomSnapshot<B>> for CustomSnapshot<A> {
    fn eq(&self, other: &CustomSnapshot<B>) -> bool {
        self.metrics.as_slice() == other.metrics.as_slice()
            && self.marks.as_slice() == other.marks.as_slice()
            && self.dropped_marks == other.dropped_marks
            && self.overflow_metrics == other.overflow_metrics
            && self.jit == other.jit
    }
}

impl<A: Allocator> Eq for CustomSnapshot<A> {}

impl<A: Allocator> CustomSnapshot<A> {
    /// An empty snapshot in `alloc`.
    pub fn empty_in(alloc: A) -> CustomSnapshot<A>
    where
        A: Copy,
    {
        CustomSnapshot {
            metrics: Vec::new_in(alloc),
            marks: Vec::new_in(alloc),
            dropped_marks: 0,
            overflow_metrics: 0,
            jit: None,
        }
    }

    /// Deep copy into `alloc`.
    pub fn clone_in<B: Allocator + Copy>(&self, alloc: B) -> CustomSnapshot<B> {
        let mut metrics = Vec::with_capacity_in(self.metrics.len(), alloc);
        for metric in self.metrics.iter() {
            metrics.push(metric.clone_in(alloc));
        }
        let mut marks = Vec::with_capacity_in(self.marks.len(), alloc);
        for mark in self.marks.iter() {
            marks.push(mark.clone_in(alloc));
        }
        CustomSnapshot {
            metrics,
            marks,
            dropped_marks: self.dropped_marks,
            overflow_metrics: self.overflow_metrics,
            jit: self.jit,
        }
    }
}

/// Explicit-clock timed scope token for recording custom timer durations without ambient state.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TimedScope<'a> {
    name: &'a str,
    start_ns: u64,
}

impl<'a> TimedScope<'a> {
    /// Begin timing `name` at monotonic timestamp `start_ns`.
    pub const fn start(name: &'a str, start_ns: u64) -> TimedScope<'a> {
        TimedScope { name, start_ns }
    }

    /// Finish timing at `end_ns`, record elapsed nanoseconds into `recorder`, and return elapsed ns.
    pub fn finish<A: Allocator + Copy>(self, recorder: &mut CustomRecorder<A>, end_ns: u64) -> u64 {
        let elapsed = end_ns.saturating_sub(self.start_ns);
        recorder.record_timer(self.name, elapsed);
        elapsed
    }
}

/// Bounded, sans-IO recorder for explicit user counters, gauges, histograms, ratios, timers,
/// timeline marks, and optional JIT statistics.
pub struct CustomRecorder<A: Allocator + Copy> {
    alloc: A,
    metrics: Vec<CustomMetric<A>, A>,
    marks: Vec<Mark<A>, A>,
    mark_head: usize,
    dropped_marks: u64,
    overflow_metrics: u64,
    jit: Option<JitStats>,
}

impl<A: Allocator + Copy> CustomRecorder<A> {
    /// Create an empty recorder backed by `alloc`.
    pub fn new_in(alloc: A) -> CustomRecorder<A> {
        CustomRecorder {
            alloc,
            metrics: Vec::new_in(alloc),
            marks: Vec::new_in(alloc),
            mark_head: 0,
            dropped_marks: 0,
            overflow_metrics: 0,
            jit: None,
        }
    }

    fn metric_slot(&mut self, name: &str, kind: MetricKind, unit: &str) -> Option<&mut CustomMetric<A>> {
        let capped_name = truncate_utf8(name, MAX_NAME_BYTES);
        let capped_unit = truncate_utf8(unit, MAX_UNIT_BYTES);
        if let Some(idx) = self.metrics.iter().position(|m| m.kind == kind && m.name.as_str() == capped_name) {
            let slot = &mut self.metrics[idx];
            if slot.unit.is_empty() && !capped_unit.is_empty() {
                slot.unit.push_str(capped_unit);
            }
            return Some(slot);
        }
        if self.metrics.len() >= MAX_CUSTOM_METRICS {
            self.overflow_metrics = self.overflow_metrics.saturating_add(1);
            return None;
        }
        let dist = match kind {
            MetricKind::Hist | MetricKind::Timer => Some(Dist::ZERO),
            MetricKind::Counter | MetricKind::Gauge | MetricKind::Ratio => None,
        };
        self.metrics.push(CustomMetric {
            name: String::from_str_in(capped_name, self.alloc),
            unit: String::from_str_in(capped_unit, self.alloc),
            kind,
            count: 0,
            sum: 0,
            min: 0,
            max: 0,
            last: 0,
            hits: 0,
            total: 0,
            dist,
        });
        let idx = self.metrics.len() - 1;
        Some(&mut self.metrics[idx])
    }

    /// Add `delta` to a monotonic counter named `name`.
    pub fn counter(&mut self, name: &str, delta: u64) {
        let Some(m) = self.metric_slot(name, MetricKind::Counter, "") else {
            return;
        };
        if m.count == 0 {
            m.min = delta;
            m.max = delta;
        } else {
            m.min = m.min.min(delta);
            m.max = m.max.max(delta);
        }
        m.count = m.count.saturating_add(1);
        m.sum = m.sum.saturating_add(delta);
    }

    /// Set the current value of a signed gauge named `name`.
    pub fn gauge(&mut self, name: &str, value: i64) {
        let Some(m) = self.metric_slot(name, MetricKind::Gauge, "") else {
            return;
        };
        m.count = m.count.saturating_add(1);
        m.last = value;
    }

    /// Record a sample `value` (with optional `unit`, e.g. `"bytes"` or `"items"`) into a histogram.
    pub fn observe(&mut self, name: &str, value: u64, unit: &str) {
        let Some(m) = self.metric_slot(name, MetricKind::Hist, unit) else {
            return;
        };
        if m.count == 0 {
            m.min = value;
            m.max = value;
        } else {
            m.min = m.min.min(value);
            m.max = m.max.max(value);
        }
        m.count = m.count.saturating_add(1);
        m.sum = m.sum.saturating_add(value);
        m.dist.get_or_insert(Dist::ZERO).record(value);
    }

    /// Accumulate a hit/total ratio (e.g. cache hit rate) under `name`.
    pub fn ratio(&mut self, name: &str, hits: u64, total: u64) {
        let Some(m) = self.metric_slot(name, MetricKind::Ratio, "") else {
            return;
        };
        m.count = m.count.saturating_add(1);
        m.hits = m.hits.saturating_add(hits);
        m.total = m.total.saturating_add(total);
    }

    /// Record an elapsed duration in nanoseconds under timer `name`.
    pub fn record_timer(&mut self, name: &str, elapsed_ns: u64) {
        let Some(m) = self.metric_slot(name, MetricKind::Timer, "ns") else {
            return;
        };
        if m.count == 0 {
            m.min = elapsed_ns;
            m.max = elapsed_ns;
        } else {
            m.min = m.min.min(elapsed_ns);
            m.max = m.max.max(elapsed_ns);
        }
        m.count = m.count.saturating_add(1);
        m.sum = m.sum.saturating_add(elapsed_ns);
        m.dist.get_or_insert(Dist::ZERO).record(elapsed_ns);
    }

    /// Append a timestamped timeline mark into the bounded ring (`MAX_MARKS`), overwriting the
    /// oldest mark when full and counting it in `dropped_marks`.
    pub fn mark(&mut self, at_ns: u64, tag: &str, note: &str) {
        let tag = String::from_str_in(truncate_utf8(tag, MAX_NAME_BYTES), self.alloc);
        let note = String::from_str_in(truncate_utf8(note, MAX_NOTE_BYTES), self.alloc);
        self.mark_owned(at_ns, tag, note);
    }

    /// Append a timestamped timeline mark taking owned strings and truncating them in place.
    pub fn mark_owned(&mut self, at_ns: u64, mut tag: String<A>, mut note: String<A>) {
        truncate_string(&mut tag, MAX_NAME_BYTES);
        truncate_string(&mut note, MAX_NOTE_BYTES);
        let mark = Mark { at_ns, tag, note };
        if self.marks.len() < MAX_MARKS {
            self.marks.push(mark);
        } else {
            self.marks[self.mark_head] = mark;
            self.mark_head = (self.mark_head + 1) % MAX_MARKS;
            self.dropped_marks = self.dropped_marks.saturating_add(1);
        }
    }

    /// Record the latest JIT compilation and code-cache counters.
    pub fn set_jit_stats(&mut self, stats: JitStats) {
        self.jit = Some(stats);
    }

    /// Latest recorded JIT stats, if any.
    pub const fn jit_stats(&self) -> Option<JitStats> {
        self.jit
    }

    /// Number of active distinct metrics currently tracked.
    pub fn metric_count(&self) -> usize {
        self.metrics.len()
    }

    /// Number of metric updates refused because `MAX_CUSTOM_METRICS` distinct metrics were already held.
    pub const fn overflow_metrics(&self) -> u64 {
        self.overflow_metrics
    }

    /// Number of oldest timeline marks evicted from the ring buffer.
    pub const fn dropped_marks(&self) -> u64 {
        self.dropped_marks
    }

    /// Produce a deterministic snapshot in `alloc` (metrics sorted by `(name, kind)`, marks in
    /// chronological insertion order).
    pub fn snapshot_in<B: Allocator + Copy>(&self, alloc: B) -> CustomSnapshot<B> {
        let mut metrics = Vec::with_capacity_in(self.metrics.len(), alloc);
        for metric in self.metrics.iter() {
            metrics.push(metric.clone_in(alloc));
        }
        metrics.sort_unstable_by(|a, b| a.name.as_str().cmp(b.name.as_str()).then(a.kind.cmp(&b.kind)));

        let mut marks = Vec::with_capacity_in(self.marks.len(), alloc);
        if !self.marks.is_empty() {
            let split = if self.marks.len() < MAX_MARKS { 0 } else { self.mark_head };
            for mark in self.marks[split..].iter().chain(self.marks[..split].iter()) {
                marks.push(mark.clone_in(alloc));
            }
        }

        CustomSnapshot {
            metrics,
            marks,
            dropped_marks: self.dropped_marks,
            overflow_metrics: self.overflow_metrics,
            jit: self.jit,
        }
    }

    /// Clear accumulated deltas (counters, histograms, ratios, timers, marks, and overflow counters)
    /// while preserving active gauges and their last values.
    pub fn reset(&mut self) {
        self.metrics.retain_mut(|m| {
            if m.kind == MetricKind::Gauge {
                m.count = 0;
                true
            } else {
                false
            }
        });
        self.marks.clear();
        self.mark_head = 0;
        self.dropped_marks = 0;
        self.overflow_metrics = 0;
    }
}

/// Lock-free, zero-`unsafe` runtime profiling control state shared across workers.
///
/// Workers check [`ProfileControl::generation`] with a single atomic load on their polling boundary
/// and refresh `is_enabled`, `level`, and `sampler_enabled` only when the generation advances.
#[derive(Debug)]
pub struct ProfileControl {
    enabled: AtomicBool,
    level: AtomicU8,
    sampler: AtomicBool,
    generation: AtomicU64,
}

impl ProfileControl {
    /// Construct a new control state at generation `0`.
    pub const fn new(enabled: bool, level: Level, sampler: bool) -> ProfileControl {
        ProfileControl {
            enabled: AtomicBool::new(enabled),
            level: AtomicU8::new(level.code() as u8),
            sampler: AtomicBool::new(sampler),
            generation: AtomicU64::new(0),
        }
    }

    /// Whether profiling is currently active.
    #[inline]
    pub fn is_enabled(&self) -> bool {
        self.enabled.load(Ordering::Acquire)
    }

    /// Current profiling detail [`Level`].
    #[inline]
    pub fn level(&self) -> Level {
        Level::from_code(u64::from(self.level.load(Ordering::Acquire))).unwrap_or(Level::Totals)
    }

    /// Whether CPU stack sampling is currently active.
    #[inline]
    pub fn sampler_enabled(&self) -> bool {
        self.sampler.load(Ordering::Acquire)
    }

    /// Monotonic configuration generation; increments on every [`ProfileControl::set`].
    #[inline]
    pub fn generation(&self) -> u64 {
        self.generation.load(Ordering::Acquire)
    }

    /// Atomically update profiling state, bumping and returning the new generation.
    pub fn set(&self, enabled: bool, level: Option<Level>, sampler: Option<bool>) -> u64 {
        self.enabled.store(enabled, Ordering::Release);
        if let Some(level) = level {
            self.level.store(level.code() as u8, Ordering::Release);
        }
        if let Some(sampler) = sampler {
            self.sampler.store(sampler, Ordering::Release);
        }
        self.generation.fetch_add(1, Ordering::AcqRel).wrapping_add(1)
    }
}

#[cfg(test)]
mod tests {
    use std::format;

    use super::*;

    #[test]
    fn custom_recorder_tracks_all_metric_kinds_and_reset_preserves_gauges() {
        let alloc = blaze_own::testing::heap().shared();
        let mut rec = CustomRecorder::new_in(alloc);

        rec.counter("requests", 3);
        rec.counter("requests", 7);
        rec.gauge("queue_depth", -4);
        rec.gauge("queue_depth", 19);
        rec.observe("payload_size", 512, "bytes");
        rec.observe("payload_size", 4096, "bytes");
        rec.ratio("ir_cache", 18, 25);
        rec.ratio("ir_cache", 2, 5);
        let scope = TimedScope::start("parse_file", 1_000);
        assert_eq!(scope.finish(&mut rec, 2_500), 1_500);
        rec.record_timer("parse_file", 500);
        rec.mark(10_000, "phase", "codegen started");
        rec.set_jit_stats(JitStats {
            compiled_fns: 12,
            compile_ns: 4_000,
            tier2_fns: 2,
            tier2_ns: 1_200,
            exec_ns: 9_000,
            cache_hits: 10,
            cache_misses: 2,
        });

        let snap = rec.snapshot_in(alloc);
        assert_eq!(snap.metrics.len(), 5);
        assert_eq!(snap.marks.len(), 1);
        assert_eq!(snap.marks[0].tag.as_str(), "phase");
        assert_eq!(snap.marks[0].note.as_str(), "codegen started");
        assert_eq!(snap.jit.unwrap().compiled_fns, 12);

        let find = |name: &str| snap.metrics.iter().find(|m| m.name.as_str() == name).unwrap();
        let counter = find("requests");
        assert_eq!((counter.kind, counter.count, counter.sum, counter.min, counter.max), (MetricKind::Counter, 2, 10, 3, 7));

        let gauge = find("queue_depth");
        assert_eq!((gauge.kind, gauge.count, gauge.last), (MetricKind::Gauge, 2, 19));

        let hist = find("payload_size");
        assert_eq!((hist.kind, hist.unit.as_str(), hist.count, hist.sum, hist.min, hist.max), (MetricKind::Hist, "bytes", 2, 4608, 512, 4096));
        assert_eq!(hist.dist.unwrap().count(), 2);

        let ratio = find("ir_cache");
        assert_eq!((ratio.kind, ratio.hits, ratio.total, ratio.hit_rate_pct()), (MetricKind::Ratio, 20, 30, Some(66)));

        let timer = find("parse_file");
        assert_eq!((timer.kind, timer.unit.as_str(), timer.count, timer.sum, timer.min, timer.max, timer.avg()), (MetricKind::Timer, "ns", 2, 2000, 500, 1500, Some(1000)));
        assert_eq!(timer.dist.unwrap().count(), 2);

        // Reset clears delta metrics & marks, while preserving active gauges.
        rec.reset();
        let after = rec.snapshot_in(alloc);
        assert_eq!(after.metrics.len(), 1);
        assert_eq!(after.metrics[0].name.as_str(), "queue_depth");
        assert_eq!(after.metrics[0].last, 19);
        assert_eq!(after.metrics[0].count, 0);
        assert!(after.marks.is_empty());
        assert_eq!(after.dropped_marks, 0);
        assert_eq!(after.overflow_metrics, 0);
    }

    #[test]
    fn custom_recorder_enforces_bounds_on_metrics_marks_and_utf8() {
        let alloc = blaze_own::testing::heap().shared();
        let mut rec = CustomRecorder::new_in(alloc);

        for i in 0..(MAX_CUSTOM_METRICS + 17) {
            let name = format!("metric_{i:04}");
            rec.counter(&name, 1);
        }
        assert_eq!(rec.metric_count(), MAX_CUSTOM_METRICS);
        assert_eq!(rec.overflow_metrics(), 17);

        for i in 0..(MAX_MARKS + 10) {
            let tag = format!("t{i}");
            let note = format!("event-{i}");
            rec.mark(i as u64 * 100, &tag, &note);
        }
        let snap = rec.snapshot_in(alloc);
        assert_eq!(snap.marks.len(), MAX_MARKS);
        assert_eq!(snap.dropped_marks, 10);
        // Oldest 10 evicted; remaining marks are in strict chronological insertion order.
        assert_eq!(snap.marks[0].at_ns, 1_000);
        assert_eq!(snap.marks[0].tag.as_str(), "t10");
        assert_eq!(snap.marks[MAX_MARKS - 1].at_ns, (MAX_MARKS as u64 + 9) * 100);
        assert_eq!(snap.marks[MAX_MARKS - 1].tag.as_str(), format!("t{}", MAX_MARKS + 9).as_str());

        // Multi-byte UTF-8 truncation never splits a code point.
        let mut long_tag = std::string::String::new();
        for _ in 0..40 {
            long_tag.push('🦀');
        }
        let capped = truncate_utf8(&long_tag, MAX_NAME_BYTES);
        assert!(capped.len() <= MAX_NAME_BYTES);
        assert_eq!(capped.len() % 4, 0);
    }

    #[test]
    fn profile_control_toggles_levels_and_bumps_generation() {
        let ctrl = ProfileControl::new(false, Level::Totals, false);
        assert!(!ctrl.is_enabled());
        assert_eq!(ctrl.level(), Level::Totals);
        assert!(!ctrl.sampler_enabled());
        assert_eq!(ctrl.generation(), 0);

        let g1 = ctrl.set(true, Some(Level::Spans), Some(true));
        assert_eq!(g1, 1);
        assert!(ctrl.is_enabled());
        assert_eq!(ctrl.level(), Level::Spans);
        assert!(ctrl.sampler_enabled());
        assert_eq!(ctrl.generation(), 1);

        // Partial update keeps unchanged fields.
        let g2 = ctrl.set(true, Some(Level::Detail), None);
        assert_eq!(g2, 2);
        assert_eq!(ctrl.level(), Level::Detail);
        assert!(ctrl.sampler_enabled());

        let g3 = ctrl.set(false, None, Some(false));
        assert_eq!(g3, 3);
        assert!(!ctrl.is_enabled());
        assert_eq!(ctrl.level(), Level::Detail);
        assert!(!ctrl.sampler_enabled());

        let g4 = ctrl.set(true, Some(Level::Totals), None);
        assert_eq!(g4, 4);
        assert!(ctrl.is_enabled());
        assert_eq!(ctrl.level(), Level::Totals);
    }
}
