//! Bounded top-N slowest and largest compiled function statistics (Rule 18, Rule 30).
//!
//! One home shared by `engine_export.rs` (`blaze build`), `run_parent.rs` (`blaze run`), and
//! `phases.rs` (`.blaze/start.txt` and `--stats`).

use core::fmt::{self, Write as _};
use core::time::Duration;

use blaze_ladder::run::make_one::{LowerBreakdown, MakeSizes};
use blaze_own::{SharedAlloc, String, Vec};

/// Maximum number of entries retained in each per-worker and merged top-N compile profile table
/// (Rule 18: strictly bounded memory).
pub const TOP_FN_LIMIT: usize = 10;

/// Empty timing data for synthetic profile entries.
pub fn zero_lower_breakdown() -> LowerBreakdown {
    LowerBreakdown::default()
}

/// Borrowed comparison key shared by [`FnCompileStat`] and [`MakeSizes`] so fast-path rejection
/// before allocation and bounded insertion use one ordering (Rule 30).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FnCompileKey<'a> {
    pub name: &'a str,
    pub lower_ns: u64,
    pub lower_breakdown: LowerBreakdown,
    pub build_ns: u64,
    pub emit_ns: u64,
    pub insts: u64,
    pub blocks: u64,
    pub frame_estimate: u64,
    pub entry_bytes: u64,
}

impl<'a> FnCompileKey<'a> {
    pub fn of_sizes(sizes: &'a MakeSizes) -> Self {
        Self::of_named_sizes(&sizes.function.path, sizes)
    }

    pub fn of_named_sizes(name: &'a str, sizes: &'a MakeSizes) -> Self {
        let label: &'a str = if name.is_empty() { &*sizes.function.path } else { name };
        Self {
            name: label,
            lower_ns: u64::try_from(sizes.lower.as_nanos()).unwrap_or(u64::MAX),
            lower_breakdown: sizes.lower_breakdown,
            build_ns: u64::try_from(sizes.build.as_nanos()).unwrap_or(u64::MAX),
            emit_ns: u64::try_from(sizes.emit.as_nanos()).unwrap_or(u64::MAX),
            insts: sizes.insts,
            blocks: sizes.blocks,
            frame_estimate: sizes.frame_estimate,
            entry_bytes: sizes.entry_bytes,
        }
    }

    #[inline]
    pub const fn total_ns(&self) -> u64 {
        self.lower_ns.saturating_add(self.build_ns).saturating_add(self.emit_ns)
    }
}

/// Keep the complete sample in the ordering even when phase totals tie at the cutoff.
/// Exhaustive patterns force new fields to participate in this decision.
fn breakdown_key(b: &LowerBreakdown) -> impl Ord {
    use blaze_ladder::run::make_one::{RegularBuild, TypeRecordPeak};
    use blaze_ladder::seam::TypeRecordSource;

    let LowerBreakdown {
        open_names, lower_body, type_record, type_record_count, type_record_peak,
        table_facts, fact_adts, fact_heads, fact_opaque, fact_lang, fact_objects,
        fact_consts, fact_statics, consts, coro_lay, resolve_refs, vtables, seal_reads,
        ref_fills, ref_retries, regular: RegularBuild { count, checked_to_air, address_scan, stage_b },
    } = *b;
    let peak = type_record_peak.map(|TypeRecordPeak { owner, source, ns, rounds, rounds_ns }| {
        let source = match source {
            TypeRecordSource::World => 0,
            TypeRecordSource::Supplied => 1,
            TypeRecordSource::Check => 2,
            TypeRecordSource::InlineFor => 3,
        };
        (owner, source, ns, rounds, rounds_ns)
    });
    (
        (open_names, lower_body, type_record, type_record_count, peak),
        (table_facts, fact_adts, fact_heads, fact_opaque, fact_lang, fact_objects, fact_consts, fact_statics),
        (consts, coro_lay, resolve_refs, vtables, seal_reads, ref_fills, ref_retries),
        (count, checked_to_air, address_scan, stage_b),
    )
}

fn cmp_phases(a: &FnCompileKey<'_>, b: &FnCompileKey<'_>) -> core::cmp::Ordering {
    b.lower_ns.cmp(&a.lower_ns)
        .then_with(|| b.build_ns.cmp(&a.build_ns))
        .then_with(|| b.emit_ns.cmp(&a.emit_ns))
        .then_with(|| breakdown_key(&b.lower_breakdown).cmp(&breakdown_key(&a.lower_breakdown)))
}

/// Deterministic top-N ordering for slowest compiled functions: total compile time descending,
/// breaking ties deterministically by function name ascending then size/phase fields (Rule 25).
fn cmp_slowest_key(a: &FnCompileKey<'_>, b: &FnCompileKey<'_>) -> core::cmp::Ordering {
    b.total_ns()
        .cmp(&a.total_ns())
        .then_with(|| a.name.cmp(b.name))
        .then_with(|| b.insts.cmp(&a.insts))
        .then_with(|| b.frame_estimate.cmp(&a.frame_estimate))
        .then_with(|| b.blocks.cmp(&a.blocks))
        .then_with(|| b.entry_bytes.cmp(&a.entry_bytes))
        .then_with(|| cmp_phases(a, b))
}

/// Deterministic top-N ordering for largest compiled functions: LIR `insts` descending, then
/// `frame_estimate` descending, breaking ties deterministically by function name ascending then
/// remaining fields (Rule 25).
fn cmp_largest_key(a: &FnCompileKey<'_>, b: &FnCompileKey<'_>) -> core::cmp::Ordering {
    b.insts
        .cmp(&a.insts)
        .then_with(|| b.frame_estimate.cmp(&a.frame_estimate))
        .then_with(|| a.name.cmp(b.name))
        .then_with(|| b.blocks.cmp(&a.blocks))
        .then_with(|| b.entry_bytes.cmp(&a.entry_bytes))
        .then_with(|| b.total_ns().cmp(&a.total_ns()))
        .then_with(|| cmp_phases(a, b))
}

/// One compiled function's bounded profiling sample held in a worker or coordinator top-10 table.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FnCompileStat {
    pub name: String<SharedAlloc<'static>>,
    pub lower_ns: u64,
    pub lower_breakdown: LowerBreakdown,
    pub build_ns: u64,
    pub emit_ns: u64,
    pub insts: u64,
    pub blocks: u64,
    pub frame_estimate: u64,
    pub entry_bytes: u64,
}

impl FnCompileStat {
    pub fn from_key(key: &FnCompileKey<'_>, alloc: SharedAlloc<'static>) -> Self {
        let mut name = String::with_capacity_in(key.name.len(), alloc);
        name.push_str(key.name);
        Self {
            name,
            lower_ns: key.lower_ns,
            lower_breakdown: key.lower_breakdown,
            build_ns: key.build_ns,
            emit_ns: key.emit_ns,
            insts: key.insts,
            blocks: key.blocks,
            frame_estimate: key.frame_estimate,
            entry_bytes: key.entry_bytes,
        }
    }

    pub fn key(&self) -> FnCompileKey<'_> {
        FnCompileKey {
            name: self.name.as_str(),
            lower_ns: self.lower_ns,
            lower_breakdown: self.lower_breakdown,
            build_ns: self.build_ns,
            emit_ns: self.emit_ns,
            insts: self.insts,
            blocks: self.blocks,
            frame_estimate: self.frame_estimate,
            entry_bytes: self.entry_bytes,
        }
    }
}

fn would_accept_key(
    list: &[FnCompileStat],
    key: &FnCompileKey<'_>,
    cmp: fn(&FnCompileKey<'_>, &FnCompileKey<'_>) -> core::cmp::Ordering,
) -> bool {
    if list.len() < TOP_FN_LIMIT {
        return true;
    }
    list.last().map_or(false, |last| cmp(key, &last.key()) == core::cmp::Ordering::Less)
}

fn insert_bounded(
    list: &mut Vec<FnCompileStat, SharedAlloc<'static>>,
    entry: FnCompileStat,
    cmp: fn(&FnCompileKey<'_>, &FnCompileKey<'_>) -> core::cmp::Ordering,
) {
    let key = entry.key();
    if !would_accept_key(list.as_slice(), &key, cmp) {
        return;
    }
    let pos = list.binary_search_by(|existing| cmp(&existing.key(), &key)).unwrap_or_else(|i| i);
    if pos >= TOP_FN_LIMIT {
        return;
    }
    if list.len() == TOP_FN_LIMIT {
        list.pop();
    }
    list.insert_shift(pos, entry);
}

/// Lock-free per-worker (and post-join merged coordinator) bounded top-10 slowest and largest
/// compiled function tables collected across `blaze build` and `blaze run`.
#[derive(Debug)]
pub struct CompileTopStats {
    pub slowest: Vec<FnCompileStat, SharedAlloc<'static>>,
    pub largest: Vec<FnCompileStat, SharedAlloc<'static>>,
    alloc: SharedAlloc<'static>,
}

impl CompileTopStats {
    pub fn new_in(alloc: SharedAlloc<'static>) -> Self {
        Self {
            slowest: Vec::with_capacity_in(TOP_FN_LIMIT, alloc),
            largest: Vec::with_capacity_in(TOP_FN_LIMIT, alloc),
            alloc,
        }
    }

    pub fn is_empty(&self) -> bool {
        self.slowest.is_empty() && self.largest.is_empty()
    }

    pub fn record_sizes(&mut self, sizes: &MakeSizes) {
        let key = FnCompileKey::of_sizes(sizes);
        self.record_key(&key);
    }

    /// Records one compiled function's `MakeSizes` under an explicit display `name` (falling back
    /// to `sizes.function.path` when `name` is empty). Shared by `run_parent.rs` (JIT) and
    /// `engine_export.rs` (AOT).
    pub fn record_make_sizes(&mut self, name: &str, sizes: &MakeSizes) {
        let key = FnCompileKey::of_named_sizes(name, sizes);
        self.record_key(&key);
    }

    pub fn record_key(&mut self, key: &FnCompileKey<'_>) {
        let enter_slow = would_accept_key(self.slowest.as_slice(), key, cmp_slowest_key);
        let enter_large = would_accept_key(self.largest.as_slice(), key, cmp_largest_key);
        if !enter_slow && !enter_large {
            return;
        }
        let stat = FnCompileStat::from_key(key, self.alloc);
        match (enter_slow, enter_large) {
            (true, true) => {
                let dup = stat.clone();
                insert_bounded(&mut self.slowest, stat, cmp_slowest_key);
                insert_bounded(&mut self.largest, dup, cmp_largest_key);
            }
            (true, false) => insert_bounded(&mut self.slowest, stat, cmp_slowest_key),
            (false, true) => insert_bounded(&mut self.largest, stat, cmp_largest_key),
            (false, false) => {}
        }
    }

    /// Deterministically merges another worker's bounded top-10 tables into `self`.
    pub fn merge(&mut self, other: CompileTopStats) {
        for entry in other.slowest {
            insert_bounded(&mut self.slowest, entry, cmp_slowest_key);
        }
        for entry in other.largest {
            insert_bounded(&mut self.largest, entry, cmp_largest_key);
        }
    }
}

struct StackBuf {
    // Room for the peak owner, three counts and nine u64 durations with labels.
    buf: [u8; 448],
    len: usize,
}

impl StackBuf {
    fn new() -> Self {
        Self { buf: [0u8; 448], len: 0 }
    }

    fn as_str(&self) -> &str {
        core::str::from_utf8(self.buf.get(..self.len).unwrap_or_default()).unwrap_or("")
    }
}

impl fmt::Write for StackBuf {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        let bytes = s.as_bytes();
        let end = self.len.checked_add(bytes.len()).ok_or(fmt::Error)?;
        self.buf.get_mut(self.len..end).ok_or(fmt::Error)?.copy_from_slice(bytes);
        self.len = end;
        Ok(())
    }
}

fn write_ms1(out: &mut impl fmt::Write, ns: u64) -> fmt::Result {
    let tenths = ns.saturating_add(50_000) / 100_000;
    write!(out, "{}.{}", tenths / 10, tenths % 10)
}

fn write_kb1(out: &mut impl fmt::Write, bytes: u64) -> fmt::Result {
    let tenths = bytes.saturating_mul(10).saturating_add(512) / 1024;
    write!(out, "{}.{}", tenths / 10, tenths % 10)
}

fn format_time_col(entry: &FnCompileStat) -> Result<StackBuf, fmt::Error> {
    let (lower_ns, build_ns, emit_ns) = (entry.lower_ns, entry.build_ns, entry.emit_ns);
    let total = lower_ns.saturating_add(build_ns).saturating_add(emit_ns);
    let mut buf = StackBuf::new();
    write_ms1(&mut buf, total)?;
    buf.write_str("ms (")?;
    write_ms1(&mut buf, lower_ns)?;
    buf.write_str("/")?;
    write_ms1(&mut buf, build_ns)?;
    buf.write_str("/")?;
    write_ms1(&mut buf, emit_ns)?;
    buf.write_str(")")?;
    let regular = entry.lower_breakdown.regular;
    if regular.count != 0 {
        write!(buf, " regular(n={}", regular.count)?;
        for (label, elapsed) in [
            ("air", regular.checked_to_air),
            ("address_scan", regular.address_scan),
            ("stage_b", regular.stage_b),
        ] {
            write!(buf, " {label}=")?;
            write_ms1(&mut buf, u64::try_from(elapsed.as_nanos()).unwrap_or(u64::MAX))?;
            buf.write_str("ms")?;
        }
        buf.write_str(")")?;
    }
    Ok(buf)
}

fn dominant_lower_subphase(b: &LowerBreakdown) -> Option<(&'static str, u64)> {
    let phases: [(&'static str, Duration); 7] = [
        ("open_names", b.open_names),
        ("lower_body", b.lower_body),
        ("type_record", b.type_record),
        ("table_facts", b.table_facts),
        ("consts", b.consts),
        ("coro_lay", b.coro_lay),
        ("resolve_refs", b.resolve_refs),
    ];
    let mut best_name = "";
    let mut best_ns = 0u64;
    for (name, dur) in phases {
        let ns = u64::try_from(dur.as_nanos()).unwrap_or(u64::MAX);
        if ns > best_ns {
            best_ns = ns;
            best_name = name;
        }
    }
    (best_ns > 0).then_some((best_name, best_ns))
}

fn format_lower_top_col(b: &LowerBreakdown) -> Result<StackBuf, fmt::Error> {
    let mut buf = StackBuf::new();
    match dominant_lower_subphase(b) {
        Some((name, ns)) => {
            buf.write_str(name)?;
            buf.write_str(" ")?;
            write_ms1(&mut buf, ns)?;
            buf.write_str("ms")?;
            if let ("type_record", Some(peak)) = (name, b.type_record_peak) {
                write!(buf, " (n={} max={:?} ", b.type_record_count, peak.source)?;
                write_ms1(&mut buf, peak.ns)?;
                write!(buf, "ms owner={:032x})", peak.owner.0)?;
                if peak.rounds != 0 {
                    write!(buf, " peak_rounds={} round_time=", peak.rounds)?;
                    write_ms1(&mut buf, peak.rounds_ns)?;
                    buf.write_str("ms")?;
                }
            }
            // Nested timings explain the dominant phase without competing
            // with it. Gap fills between attempts may themselves check owners.
            for (label, elapsed) in [
                ("fact_consts", b.fact_consts),
                ("fact_statics", b.fact_statics),
                ("consts", b.consts),
                ("vtables", b.vtables),
                ("seal_reads", b.seal_reads),
                ("ref_fills", b.ref_fills),
            ] {
                if label != name && elapsed >= Duration::from_micros(50) {
                    write!(buf, " {label}=")?;
                    write_ms1(&mut buf, u64::try_from(elapsed.as_nanos()).unwrap_or(u64::MAX))?;
                    buf.write_str("ms")?;
                }
            }
            if b.ref_retries != 0 {
                write!(buf, " ref_retries={}", b.ref_retries)?;
            }
        }
        None => {
            buf.write_str("-")?;
        }
    }
    Ok(buf)
}

/// Formats the top-10 slowest and top-10 largest compiled function tables for `.blaze/start.txt`
/// and `--stats`, including the dominant `lower` sub-phase from [`LowerBreakdown`].
pub fn format_top_fn_tables(out: &mut impl fmt::Write, top: &CompileTopStats) -> fmt::Result {
    if !top.slowest.is_empty() {
        writeln!(out, "build top-{TOP_FN_LIMIT} slowest compiled fns:")?;
        writeln!(
            out,
            "  {:>2}  {:<30}  {:<22}  {:>8}  {:>6}  {:>12}  {}",
            "#", "total_ms (lower/build/emit)", "lower_top", "insts", "blocks", "frame_est_kb", "fn"
        )?;
        for (idx, entry) in top.slowest.iter().enumerate() {
            let time_buf = format_time_col(entry)?;
            let lower_top_buf = format_lower_top_col(&entry.lower_breakdown)?;
            let mut kb_buf = StackBuf::new();
            write_kb1(&mut kb_buf, entry.frame_estimate)?;
            writeln!(
                out,
                "  {:>2}  {:<30}  {:<22}  {:>8}  {:>6}  {:>12}  {}",
                idx + 1,
                time_buf.as_str(),
                lower_top_buf.as_str(),
                entry.insts,
                entry.blocks,
                kb_buf.as_str(),
                entry.name.as_str()
            )?;
        }
    }
    if !top.largest.is_empty() {
        writeln!(out, "build top-{TOP_FN_LIMIT} largest compiled fns (by LIR insts / frame_estimate):")?;
        writeln!(
            out,
            "  {:>2}  {:>8}  {:>6}  {:>12}  {:<30}  {:<22}  {}",
            "#", "insts", "blocks", "frame_est_kb", "total_ms (lower/build/emit)", "lower_top", "fn"
        )?;
        for (idx, entry) in top.largest.iter().enumerate() {
            let time_buf = format_time_col(entry)?;
            let lower_top_buf = format_lower_top_col(&entry.lower_breakdown)?;
            let mut kb_buf = StackBuf::new();
            write_kb1(&mut kb_buf, entry.frame_estimate)?;
            writeln!(
                out,
                "  {:>2}  {:>8}  {:>6}  {:>12}  {:<30}  {:<22}  {}",
                idx + 1,
                entry.insts,
                entry.blocks,
                kb_buf.as_str(),
                time_buf.as_str(),
                lower_top_buf.as_str(),
                entry.name.as_str()
            )?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use blaze_own::Erased;
    use bstd::mem::Frame;

    use super::{
        CompileTopStats, Duration, FnCompileKey, LowerBreakdown, SharedAlloc, String, TOP_FN_LIMIT,
        Vec, format_lower_top_col, format_top_fn_tables, zero_lower_breakdown,
    };

    #[test]
    fn top_slow_and_large_bounds_eviction_and_tie_breaking() {
        let shared = blaze_own::testing::heap().shared();
        let mut top = CompileTopStats::new_in(shared);

        // Insert 25 functions with distinct compile times and LIR sizes.
        for i in 0..25u64 {
            let name = std::format!("crate_a::fn_{i:02}");
            top.record_key(&FnCompileKey {
                name: name.as_str(),
                lower_ns: i * 1_000_000,
                lower_breakdown: zero_lower_breakdown(),
                build_ns: i * 2_000_000,
                emit_ns: i * 500_000,
                insts: (24 - i) * 100,
                blocks: (24 - i) * 5,
                frame_estimate: (24 - i) * 1024,
                entry_bytes: 512,
            });
        }
        assert_eq!(top.slowest.len(), TOP_FN_LIMIT);
        assert_eq!(top.largest.len(), TOP_FN_LIMIT);
        // Slowest: fn_24 down to fn_15.
        for (want, entry) in (0..=24u64).rev().zip(top.slowest.iter()) {
            assert_eq!(entry.name.as_str(), std::format!("crate_a::fn_{want:02}"));
            assert_eq!(entry.key().total_ns(), want * 3_500_000);
        }
        // Largest: fn_00 down to fn_09.
        for (want, entry) in (0u64..).zip(top.largest.iter()) {
            assert_eq!(entry.name.as_str(), std::format!("crate_a::fn_{want:02}"));
            assert_eq!(entry.insts, (24 - want) * 100);
        }

        // Tie-breaking (Rule 25): 12 functions with identical total_ns and insts, inserted in
        // reverse alphabetical order; top-10 must keep the lexicographically first 10 names.
        let mut tied = CompileTopStats::new_in(shared);
        for c in (b'a'..=b'l').rev() {
            let name = std::format!("tied::fn_{}", char::from(c));
            tied.record_key(&FnCompileKey {
                name: name.as_str(),
                lower_ns: 1_000_000,
                lower_breakdown: zero_lower_breakdown(),
                build_ns: 2_000_000,
                emit_ns: 3_000_000,
                insts: 500,
                blocks: 10,
                frame_estimate: 8192,
                entry_bytes: 1024,
            });
        }
        assert_eq!(tied.slowest.len(), TOP_FN_LIMIT);
        assert_eq!(tied.largest.len(), TOP_FN_LIMIT);
        for (rank, c) in (b'a'..=b'j').enumerate() {
            let want = std::format!("tied::fn_{}", char::from(c));
            assert_eq!(tied.slowest[rank].name.as_str(), want);
            assert_eq!(tied.largest[rank].name.as_str(), want);
        }

        // Secondary size tie-breaker: equal `insts`, higher `frame_estimate` ranks first.
        let mut frame_tie = CompileTopStats::new_in(shared);
        frame_tie.record_key(&FnCompileKey {
            name: "a::small_frame",
            lower_ns: 10,
            lower_breakdown: zero_lower_breakdown(),
            build_ns: 10,
            emit_ns: 10,
            insts: 100,
            blocks: 4,
            frame_estimate: 2048,
            entry_bytes: 256,
        });
        frame_tie.record_key(&FnCompileKey {
            name: "z::huge_frame",
            lower_ns: 10,
            lower_breakdown: zero_lower_breakdown(),
            build_ns: 10,
            emit_ns: 10,
            insts: 100,
            blocks: 4,
            frame_estimate: 65536,
            entry_bytes: 256,
        });
        assert_eq!(frame_tie.largest[0].name.as_str(), "z::huge_frame");
        assert_eq!(frame_tie.largest[1].name.as_str(), "a::small_frame");
    }

    #[test]
    fn breakdown_breaks_cutoff_ties_in_both_rankings() {
        let shared = blaze_own::testing::heap().shared();
        let mut key = FnCompileKey {
            name: "tied", lower_ns: 10, lower_breakdown: zero_lower_breakdown(),
            build_ns: 10, emit_ns: 10, insts: 1, blocks: 1, frame_estimate: 0, entry_bytes: 1,
        };
        let mut forward = CompileTopStats::new_in(shared);
        let mut reverse = CompileTopStats::new_in(shared);
        for _ in 0..TOP_FN_LIMIT {
            forward.record_key(&key);
        }
        key.lower_breakdown.regular.stage_b = Duration::from_nanos(1);
        forward.record_key(&key);
        reverse.record_key(&key);
        for list in [&forward.slowest, &forward.largest] {
            assert_eq!(list.len(), TOP_FN_LIMIT);
            assert_eq!(list.first().map(|entry| entry.key()), Some(key.clone()));
        }
        key.lower_breakdown = zero_lower_breakdown();
        for _ in 0..TOP_FN_LIMIT {
            reverse.record_key(&key);
        }
        assert_eq!(forward.slowest, reverse.slowest);
        assert_eq!(forward.largest, reverse.largest);
    }

    #[test]
    fn top_slow_parallel_worker_merge_matches_sequential_for_all_schedules() {
        let shared = blaze_own::testing::heap().shared();
        blaze_sim::check(blaze_sim::Config::cases(80), |tape| {
            let worker_count = tape.int_in(1..=8usize, "workers");
            let fn_count = tape.int_in(0..=64usize, "fns");

            let mut seq = CompileTopStats::new_in(shared);
            let mut workers: Vec<CompileTopStats, SharedAlloc<'static>> = Vec::with_capacity_in(worker_count, shared);
            for _ in 0..worker_count {
                workers.push(CompileTopStats::new_in(shared));
            }

            for i in 0..fn_count {
                let w = tape.int_in(0..=worker_count - 1, "owner");
                // Deliberately small value domains to force frequent ties across workers.
                let lower_ns = tape.int_in(0..=6u64, "lower") * 1_000_000;
                let build_ns = tape.int_in(0..=6u64, "build") * 1_000_000;
                let emit_ns = tape.int_in(0..=6u64, "emit") * 1_000_000;
                let insts = tape.int_in(1..=20u64, "insts") * 50;
                let blocks = tape.int_in(1..=10u64, "blocks");
                let frame_estimate = tape.int_in(1..=10u64, "frame") * 1024;
                let name = std::format!("mod_{}::fn_{i:02}", i % 5);
                let key = FnCompileKey {
                    name: name.as_str(),
                    lower_ns,
                    lower_breakdown: zero_lower_breakdown(),
                    build_ns,
                    emit_ns,
                    insts,
                    blocks,
                    frame_estimate,
                    entry_bytes: 512,
                };
                seq.record_key(&key);
                workers[w].record_key(&key);
            }

            // Shuffle worker join order.
            let mut order: Vec<usize, SharedAlloc<'static>> = Vec::with_capacity_in(worker_count, shared);
            for w in 0..worker_count {
                order.push(w);
            }
            for i in (1..order.len()).rev() {
                let j = tape.int_in(0..=i, "shuffle");
                order.swap(i, j);
            }

            let mut opt_workers: Vec<Option<CompileTopStats>, SharedAlloc<'static>> = Vec::with_capacity_in(worker_count, shared);
            for w in workers {
                assert!(w.slowest.len() <= TOP_FN_LIMIT);
                assert!(w.largest.len() <= TOP_FN_LIMIT);
                opt_workers.push(Some(w));
            }
            let mut merged = CompileTopStats::new_in(shared);
            for w in order {
                if let Some(part) = opt_workers[w].take() {
                    merged.merge(part);
                }
            }

            assert_eq!(merged.slowest, seq.slowest, "merged top-10 slowest must match sequential oracle");
            assert_eq!(merged.largest, seq.largest, "merged top-10 largest must match sequential oracle");
        });
    }

    #[test]
    fn lower_details_keep_nested_timings_separate_from_the_peak() -> core::fmt::Result {
        let breakdown = LowerBreakdown {
            table_facts: Duration::from_millis(5),
            fact_consts: Duration::from_millis(3),
            fact_statics: Duration::from_millis(1),
            consts: Duration::from_millis(2),
            resolve_refs: Duration::from_millis(8),
            vtables: Duration::from_millis(7),
            seal_reads: Duration::from_micros(500),
            ref_fills: Duration::from_millis(6),
            ref_retries: 2,
            ..LowerBreakdown::default()
        };
        assert_eq!(
            format_lower_top_col(&breakdown)?.as_str(),
            "resolve_refs 8.0ms fact_consts=3.0ms fact_statics=1.0ms consts=2.0ms vtables=7.0ms seal_reads=0.5ms ref_fills=6.0ms ref_retries=2",
        );
        assert_eq!(format_lower_top_col(&LowerBreakdown::default())?.as_str(), "-");
        Ok(())
    }

    #[test]
    fn top_fn_tables_render_dominant_lower_subphase() -> core::fmt::Result {
        let Ok(frame) = Frame::with_reserve(1 << 20, bstd::mem::Tag::Other) else {
            panic!("could not reserve a frame for the table test");
        };
        let erased = Erased::new(&frame);
        let shared = blaze_own::testing::heap().shared();

        let mut top = CompileTopStats::new_in(shared);
        let mut empty_tables = String::new_in(erased.handle());
        format_top_fn_tables(&mut empty_tables, &top)?;
        assert!(empty_tables.as_str().is_empty());

        let mut breakdown = zero_lower_breakdown();
        breakdown.open_names = Duration::from_millis(1);
        breakdown.type_record = Duration::from_micros(7_200);
        breakdown.type_record_count = 3;
        breakdown.type_record_peak = Some(blaze_ladder::run::make_one::TypeRecordPeak {
            owner: blaze_typeck::ItemKey(0xab),
            source: blaze_ladder::seam::TypeRecordSource::Check,
            ns: 5_100_000,
            rounds: 3,
            rounds_ns: 4_200_000,
        });
        breakdown.resolve_refs = Duration::from_millis(2);
        breakdown.regular.count = 2;
        breakdown.regular.checked_to_air = Duration::from_micros(1_200);
        breakdown.regular.address_scan = Duration::from_micros(200);
        breakdown.regular.stage_b = Duration::from_millis(24);
        top.record_key(&FnCompileKey {
            name: "my_crate::big_parser::parse_expr",
            lower_ns: 10_100_000,
            lower_breakdown: breakdown,
            build_ns: 25_400_000,
            emit_ns: 6_800_000,
            insts: 12_450,
            blocks: 312,
            frame_estimate: 145_920, // 142.5 KB
            entry_bytes: 40_960,
        });
        let mut tables = String::new_in(erased.handle());
        format_top_fn_tables(&mut tables, &top)?;
        let rendered = tables.as_str();
        assert!(rendered.contains("build top-10 slowest compiled fns:"), "{rendered}");
        assert!(rendered.contains("build top-10 largest compiled fns (by LIR insts / frame_estimate):"), "{rendered}");
        assert!(rendered.contains("42.3ms (10.1/25.4/6.8)"), "{rendered}");
        assert_eq!(rendered.matches("regular(n=2 air=1.2ms address_scan=0.2ms stage_b=24.0ms)").count(), 2);
        assert!(rendered.contains("type_record 7.2ms (n=3 max=Check 5.1ms owner=000000000000000000000000000000ab)"), "{rendered}");
        assert_eq!(rendered.matches("peak_rounds=3 round_time=4.2ms").count(), 2);
        assert!(rendered.contains("12450"), "{rendered}");
        assert!(rendered.contains("312"), "{rendered}");
        assert!(rendered.contains("142.5"), "{rendered}");
        assert!(rendered.contains("my_crate::big_parser::parse_expr"), "{rendered}");
        Ok(())
    }
}
