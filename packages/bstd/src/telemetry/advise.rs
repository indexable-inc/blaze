//! Deterministic, sans-IO bottleneck advisor answering "how can I make my thing faster
//! realistically?" with Amdahl-bounded impact estimates.
//!
//! Operates on a portable [`ProfileSummary`] extracted from either a finished [`Report`], a live
//! or historical CBOR snapshot, or standalone [`CustomSnapshot`] + [`JitStats`] data.

use core::{alloc::Allocator, fmt};

use crate::int::Cast;
use blaze_meter::{Bytes, Call, Grouped, Ns};
use blaze_own::{String, Vec, format_in};

use super::{
    Bracket, Report, SpanPath,
    custom::{CustomSnapshot, JitStats, MetricKind},
};

/// Maximum rows kept per table inside a portable [`ProfileSummary`].
pub const MAX_SUMMARY_SPANS: usize = 32;
pub const MAX_SUMMARY_WAITS: usize = 32;
pub const MAX_SUMMARY_SITES: usize = 32;

/// Priority of a performance finding.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Severity {
    High,
    Medium,
    Low,
    Info,
}

impl Severity {
    /// Wire discriminant used by deterministic CBOR encoding.
    pub const fn code(self) -> u64 {
        match self {
            Severity::High => 0,
            Severity::Medium => 1,
            Severity::Low => 2,
            Severity::Info => 3,
        }
    }

    /// Decode a wire discriminant back into a [`Severity`].
    pub const fn from_code(code: u64) -> Option<Severity> {
        match code {
            0 => Some(Severity::High),
            1 => Some(Severity::Medium),
            2 => Some(Severity::Low),
            3 => Some(Severity::Info),
            _ => None,
        }
    }

    /// Numeric priority rank (higher is more urgent).
    pub const fn rank(self) -> u8 {
        match self {
            Severity::High => 3,
            Severity::Medium => 2,
            Severity::Low => 1,
            Severity::Info => 0,
        }
    }

    /// Stable label for text/JSON formatting.
    pub const fn name(self) -> &'static str {
        match self {
            Severity::High => "high",
            Severity::Medium => "medium",
            Severity::Low => "low",
            Severity::Info => "info",
        }
    }

    /// Uppercase badge for human-readable reports.
    pub const fn badge(self) -> &'static str {
        match self {
            Severity::High => "HIGH",
            Severity::Medium => "MEDIUM",
            Severity::Low => "LOW",
            Severity::Info => "INFO",
        }
    }
}

/// Bottleneck family of an [`Advice`] item.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Category {
    CriticalPath,
    WaitContention,
    IoSyscalls,
    Allocation,
    Parallelism,
    JitOverhead,
    CustomRatio,
    TailLatency,
}

impl Category {
    /// Wire discriminant used by deterministic CBOR encoding.
    pub const fn code(self) -> u64 {
        match self {
            Category::CriticalPath => 0,
            Category::WaitContention => 1,
            Category::IoSyscalls => 2,
            Category::Allocation => 3,
            Category::Parallelism => 4,
            Category::JitOverhead => 5,
            Category::CustomRatio => 6,
            Category::TailLatency => 7,
        }
    }

    /// Decode a wire discriminant back into a [`Category`].
    pub const fn from_code(code: u64) -> Option<Category> {
        match code {
            0 => Some(Category::CriticalPath),
            1 => Some(Category::WaitContention),
            2 => Some(Category::IoSyscalls),
            3 => Some(Category::Allocation),
            4 => Some(Category::Parallelism),
            5 => Some(Category::JitOverhead),
            6 => Some(Category::CustomRatio),
            7 => Some(Category::TailLatency),
            _ => None,
        }
    }

    /// Stable snake_case identifier for text/JSON output.
    pub const fn name(self) -> &'static str {
        match self {
            Category::CriticalPath => "critical_path",
            Category::WaitContention => "wait_contention",
            Category::IoSyscalls => "io_syscalls",
            Category::Allocation => "allocation",
            Category::Parallelism => "parallelism",
            Category::JitOverhead => "jit_overhead",
            Category::CustomRatio => "custom_ratio",
            Category::TailLatency => "tail_latency",
        }
    }
}

/// One ranked, actionable optimization recommendation.
#[derive(Clone, Debug)]
pub struct Advice<A: Allocator> {
    pub severity: Severity,
    pub category: Category,
    pub subject: String<A>,
    /// Amdahl ceiling impact estimate (`0..=100` percent).
    pub impact_pct: u8,
    pub summary: String<A>,
    pub suggestion: String<A>,
}

impl<A: Allocator, B: Allocator> PartialEq<Advice<B>> for Advice<A> {
    fn eq(&self, other: &Advice<B>) -> bool {
        self.severity == other.severity
            && self.category == other.category
            && self.subject == other.subject
            && self.impact_pct == other.impact_pct
            && self.summary == other.summary
            && self.suggestion == other.suggestion
    }
}

impl<A: Allocator> Eq for Advice<A> {}

impl<A: Allocator> Advice<A> {
    /// Deep copy into `alloc`.
    pub fn clone_in<B: Allocator + Copy>(&self, alloc: B) -> Advice<B> {
        Advice {
            severity: self.severity,
            category: self.category,
            subject: self.subject.clone_in(alloc),
            impact_pct: self.impact_pct,
            summary: self.summary.clone_in(alloc),
            suggestion: self.suggestion.clone_in(alloc),
        }
    }
}

/// Portable summary of one span path.
#[derive(Clone, Debug)]
pub struct SpanSummary<A: Allocator> {
    pub path: String<A>,
    pub count: u64,
    pub wall_ns: u64,
    pub wall_most_ns: u64,
}

impl<A: Allocator, B: Allocator> PartialEq<SpanSummary<B>> for SpanSummary<A> {
    fn eq(&self, other: &SpanSummary<B>) -> bool {
        self.path == other.path
            && self.count == other.count
            && self.wall_ns == other.wall_ns
            && self.wall_most_ns == other.wall_most_ns
    }
}

impl<A: Allocator> Eq for SpanSummary<A> {}

impl<A: Allocator> SpanSummary<A> {
    pub fn clone_in<B: Allocator>(&self, alloc: B) -> SpanSummary<B> {
        SpanSummary {
            path: self.path.clone_in(alloc),
            count: self.count,
            wall_ns: self.wall_ns,
            wall_most_ns: self.wall_most_ns,
        }
    }
}

/// Portable summary of one wait site.
#[derive(Clone, Debug)]
pub struct WaitSummary<A: Allocator> {
    pub name: String<A>,
    pub count: u64,
    pub total_ns: u64,
    pub p50_ns: u64,
    pub p99_ns: u64,
    pub max_ns: u64,
}

impl<A: Allocator, B: Allocator> PartialEq<WaitSummary<B>> for WaitSummary<A> {
    fn eq(&self, other: &WaitSummary<B>) -> bool {
        self.name == other.name
            && self.count == other.count
            && self.total_ns == other.total_ns
            && self.p50_ns == other.p50_ns
            && self.p99_ns == other.p99_ns
            && self.max_ns == other.max_ns
    }
}

impl<A: Allocator> Eq for WaitSummary<A> {}

impl<A: Allocator> WaitSummary<A> {
    pub fn clone_in<B: Allocator>(&self, alloc: B) -> WaitSummary<B> {
        WaitSummary {
            name: self.name.clone_in(alloc),
            count: self.count,
            total_ns: self.total_ns,
            p50_ns: self.p50_ns,
            p99_ns: self.p99_ns,
            max_ns: self.max_ns,
        }
    }
}

/// Portable summary of one I/O or OS effect kind.
#[derive(Clone, Debug)]
pub struct EffectSummary<A: Allocator> {
    pub kind: String<A>,
    pub is_sync: bool,
    pub calls: u64,
    pub bytes: u64,
    pub total_ns: u64,
    pub max_ns: u64,
}

impl<A: Allocator, B: Allocator> PartialEq<EffectSummary<B>> for EffectSummary<A> {
    fn eq(&self, other: &EffectSummary<B>) -> bool {
        self.kind == other.kind
            && self.is_sync == other.is_sync
            && self.calls == other.calls
            && self.bytes == other.bytes
            && self.total_ns == other.total_ns
            && self.max_ns == other.max_ns
    }
}

impl<A: Allocator> Eq for EffectSummary<A> {}

impl<A: Allocator> EffectSummary<A> {
    pub fn clone_in<B: Allocator>(&self, alloc: B) -> EffectSummary<B> {
        EffectSummary {
            kind: self.kind.clone_in(alloc),
            is_sync: self.is_sync,
            calls: self.calls,
            bytes: self.bytes,
            total_ns: self.total_ns,
            max_ns: self.max_ns,
        }
    }
}

/// Portable summary of one allocation site.
#[derive(Clone, Debug)]
pub struct SiteSummary<A: Allocator> {
    pub site: String<A>,
    pub allocs: u64,
    pub bytes: u64,
}

impl<A: Allocator, B: Allocator> PartialEq<SiteSummary<B>> for SiteSummary<A> {
    fn eq(&self, other: &SiteSummary<B>) -> bool {
        self.site == other.site && self.allocs == other.allocs && self.bytes == other.bytes
    }
}

impl<A: Allocator> Eq for SiteSummary<A> {}

impl<A: Allocator> SiteSummary<A> {
    pub fn clone_in<B: Allocator>(&self, alloc: B) -> SiteSummary<B> {
        SiteSummary { site: self.site.clone_in(alloc), allocs: self.allocs, bytes: self.bytes }
    }
}

/// Portable profile summary shared across live reports, historical CBOR snapshots, and standalone
/// custom-instrumented runs.
#[derive(Clone, Debug)]
pub struct ProfileSummary<A: Allocator> {
    pub wall_ns: u64,
    pub cpu_ns: u64,
    pub workers: u32,
    pub top_spans: Vec<SpanSummary<A>, A>,
    pub top_waits: Vec<WaitSummary<A>, A>,
    pub effects: Vec<EffectSummary<A>, A>,
    pub top_sites: Vec<SiteSummary<A>, A>,
    pub jit: Option<JitStats>,
    pub custom: CustomSnapshot<A>,
}

impl<A: Allocator, B: Allocator> PartialEq<ProfileSummary<B>> for ProfileSummary<A> {
    fn eq(&self, other: &ProfileSummary<B>) -> bool {
        self.wall_ns == other.wall_ns
            && self.cpu_ns == other.cpu_ns
            && self.workers == other.workers
            && self.top_spans.as_slice() == other.top_spans.as_slice()
            && self.top_waits.as_slice() == other.top_waits.as_slice()
            && self.effects.as_slice() == other.effects.as_slice()
            && self.top_sites.as_slice() == other.top_sites.as_slice()
            && self.jit == other.jit
            && self.custom == other.custom
    }
}

impl<A: Allocator> Eq for ProfileSummary<A> {}

fn bracket_mid(b: Bracket) -> u64 {
    b.low + (b.high - b.low) / 2
}

fn format_span_path_in<A: Allocator>(path: &SpanPath, alloc: A) -> String<A> {
    let names = path.names();
    if names.is_empty() {
        return String::from_str_in("(other)", alloc);
    }
    let mut out = String::new_in(alloc);
    for (idx, name) in names.iter().enumerate() {
        if idx > 0 {
            out.push('/');
        }
        out.push_str(name);
    }
    if path.deeper() {
        out.push_str("/...");
    }
    out
}

impl<A: Allocator> ProfileSummary<A> {
    /// Construct an empty summary in `alloc`.
    pub fn empty_in(alloc: A) -> ProfileSummary<A>
    where
        A: Copy,
    {
        ProfileSummary {
            wall_ns: 0,
            cpu_ns: 0,
            workers: 0,
            top_spans: Vec::new_in(alloc),
            top_waits: Vec::new_in(alloc),
            effects: Vec::new_in(alloc),
            top_sites: Vec::new_in(alloc),
            jit: None,
            custom: CustomSnapshot::empty_in(alloc),
        }
    }

    /// Deep copy into `alloc`.
    pub fn clone_in<B: Allocator + Copy>(&self, alloc: B) -> ProfileSummary<B> {
        let mut top_spans = Vec::with_capacity_in(self.top_spans.len(), alloc);
        for row in self.top_spans.iter() {
            top_spans.push(row.clone_in(alloc));
        }
        let mut top_waits = Vec::with_capacity_in(self.top_waits.len(), alloc);
        for row in self.top_waits.iter() {
            top_waits.push(row.clone_in(alloc));
        }
        let mut effects = Vec::with_capacity_in(self.effects.len(), alloc);
        for row in self.effects.iter() {
            effects.push(row.clone_in(alloc));
        }
        let mut top_sites = Vec::with_capacity_in(self.top_sites.len(), alloc);
        for row in self.top_sites.iter() {
            top_sites.push(row.clone_in(alloc));
        }
        ProfileSummary {
            wall_ns: self.wall_ns,
            cpu_ns: self.cpu_ns,
            workers: self.workers,
            top_spans,
            top_waits,
            effects,
            top_sites,
            jit: self.jit,
            custom: self.custom.clone_in(alloc),
        }
    }

    /// Extract a portable summary from a [`Report`] plus optional [`CustomSnapshot`] and [`JitStats`].
    pub fn from_report_in<R: Allocator + Copy>(
        report: &Report<R>,
        custom: Option<&CustomSnapshot<A>>,
        jit: Option<JitStats>,
        alloc: A,
    ) -> ProfileSummary<A>
    where
        A: Copy,
    {
        let wall_ns = match report.reconciled() {
            Some(r) => r.wall_ns,
            None => report
                .workers()
                .iter()
                .filter_map(|w| w.pool.lifetime())
                .max()
                .or_else(|| report.spans().iter().map(|s| s.wall_ns).max())
                .unwrap_or(0),
        };
        let cpu_ns = match report.reconciled() {
            Some(r) => r.process_cpu_ns.or(r.span_cpu_ns).unwrap_or(r.working_ns),
            None => report.workers().iter().fold(0u64, |acc, w| acc.saturating_add(w.pool.working_ns)),
        };
        let workers = report.reconciled().map_or(report.merges(), |r| r.workers);

        let mut top_spans = Vec::new_in(alloc);
        for row in report.spans().iter() {
            if row.count == 0 && row.wall_ns == 0 {
                continue;
            }
            top_spans.push(SpanSummary {
                path: format_span_path_in(&row.path, alloc),
                count: row.count,
                wall_ns: row.wall_ns,
                wall_most_ns: row.wall_most,
            });
        }
        top_spans.sort_unstable_by(|a, b| b.wall_ns.cmp(&a.wall_ns).then_with(|| a.path.as_str().cmp(b.path.as_str())));
        top_spans.truncate(MAX_SUMMARY_SPANS);

        let mut top_waits = Vec::new_in(alloc);
        for row in report.waits().iter() {
            if row.count == 0 {
                continue;
            }
            top_waits.push(WaitSummary {
                name: String::from_str_in(row.on, alloc),
                count: row.count,
                total_ns: row.ns,
                p50_ns: row.dist.median().map_or(0, bracket_mid),
                p99_ns: row.dist.p99().map_or(0, bracket_mid),
                max_ns: row.most,
            });
        }
        top_waits.sort_unstable_by(|a, b| b.total_ns.cmp(&a.total_ns).then_with(|| a.name.as_str().cmp(b.name.as_str())));
        top_waits.truncate(MAX_SUMMARY_WAITS);

        let mut effects = Vec::new_in(alloc);
        for (call, row) in Call::ALL.into_iter().zip(report.effects()) {
            if row.count == 0 {
                continue;
            }
            effects.push(EffectSummary {
                kind: String::from_str_in(call.name(), alloc),
                is_sync: call == Call::Fsync,
                calls: row.count,
                bytes: row.bytes,
                total_ns: row.ns,
                max_ns: row.most_ns,
            });
        }
        effects.sort_unstable_by(|a, b| b.total_ns.cmp(&a.total_ns).then_with(|| a.kind.as_str().cmp(b.kind.as_str())));

        let mut top_sites = Vec::new_in(alloc);
        for row in report.sites().iter() {
            if row.count == 0 && row.bytes == 0 {
                continue;
            }
            top_sites.push(SiteSummary {
                site: String::from_str_in(row.site, alloc),
                allocs: row.count,
                bytes: row.bytes,
            });
        }
        top_sites.sort_unstable_by(|a, b| b.bytes.cmp(&a.bytes).then_with(|| a.site.as_str().cmp(b.site.as_str())));
        top_sites.truncate(MAX_SUMMARY_SITES);

        let custom_snap = match custom {
            Some(c) => c.clone_in(alloc),
            None => CustomSnapshot::empty_in(alloc),
        };
        let resolved_jit = jit.or(custom_snap.jit);

        ProfileSummary {
            wall_ns,
            cpu_ns,
            workers,
            top_spans,
            top_waits,
            effects,
            top_sites,
            jit: resolved_jit,
            custom: custom_snap,
        }
    }
}

fn pct_of(part: u64, whole: u64) -> u8 {
    if whole == 0 {
        return 0;
    }
    let p = (u128::from(part) * 100) / u128::from(whole);
    Cast::<u128, u8>::truncate(p.min(100))
}

/// Format Amdahl's maximum theoretical speedup `1 / (1 - share/100)` as tenths (e.g. `2.5x`).
struct AmdahlSpeedup(u8);

impl fmt::Display for AmdahlSpeedup {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.0 >= 99 {
            return f.write_str(">=100.0x");
        }
        let denom = u64::from(100 - self.0);
        let tenths = (1000 + denom / 2) / denom;
        write!(f, "{}.{}x", tenths / 10, tenths % 10)
    }
}

/// Deterministically analyze `summary` and return ranked optimization recommendations ordered by
/// `(severity desc, impact_pct desc, category, subject)`.
pub fn analyze_in<A: Allocator + Copy>(summary: &ProfileSummary<A>, alloc: A) -> Vec<Advice<A>, A> {
    let mut out = Vec::new_in(alloc);

    // 1. Critical path: hottest span > 25% of wall_ns -> exact share + Amdahl max speedup.
    let top = summary.top_spans.iter().max_by(|a, b| {
        a.wall_ns.cmp(&b.wall_ns).then_with(|| b.path.as_str().cmp(a.path.as_str()))
    });
    let critical = top.filter(|span| summary.wall_ns > 0 && u128::from(span.wall_ns) * 4 > u128::from(summary.wall_ns));
    if let Some(top) = critical {
        let share = pct_of(top.wall_ns, summary.wall_ns);
        let severity = if share >= 50 { Severity::High } else { Severity::Medium };
        out.push(Advice {
            severity,
            category: Category::CriticalPath,
            subject: top.path.clone_in(alloc),
            impact_pct: share,
            summary: format_in!(
                alloc,
                "span `{}` takes {}% of wall time ({} across {} calls; Amdahl max speedup {})",
                top.path.as_str(),
                share,
                Ns(top.wall_ns),
                Grouped(top.count),
                AmdahlSpeedup(share)
            ),
            suggestion: format_in!(
                alloc,
                "Optimize, cache, or parallelize `{}` first: removing it caps whole-run speedup at {} (Amdahl's law).",
                top.path.as_str(),
                AmdahlSpeedup(share)
            ),
        });
    }

    // 2. Wait contention: > 10% of wall_ns OR p99 > 8x p50.
    for wait in summary.top_waits.iter() {
        let share = pct_of(wait.total_ns, summary.wall_ns);
        let heavy_share = summary.wall_ns > 0 && u128::from(wait.total_ns) * 100 > u128::from(summary.wall_ns) * 10;
        let tail_spike = wait.p50_ns > 0 && wait.p99_ns > wait.p50_ns.saturating_mul(8);
        if !heavy_share && !tail_spike {
            continue;
        }
        let severity = if share >= 25 { Severity::High } else { Severity::Medium };
        let impact_pct = if heavy_share { share } else { share.max(5) };
        let summary_text = if tail_spike {
            let ratio = wait.p99_ns / wait.p50_ns.max(1);
            format_in!(
                alloc,
                "wait `{}` totals {} ({}% of wall, {} waits) with {}x tail spike (p50 {}, p99 {})",
                wait.name.as_str(),
                Ns(wait.total_ns),
                share,
                Grouped(wait.count),
                ratio,
                Ns(wait.p50_ns),
                Ns(wait.p99_ns)
            )
        } else {
            format_in!(
                alloc,
                "wait `{}` totals {} ({}% of wall across {} waits, max {})",
                wait.name.as_str(),
                Ns(wait.total_ns),
                share,
                Grouped(wait.count),
                Ns(wait.max_ns)
            )
        };
        out.push(Advice {
            severity,
            category: Category::WaitContention,
            subject: wait.name.clone_in(alloc),
            impact_pct,
            summary: summary_text,
            suggestion: format_in!(
                alloc,
                "Shorten lock/wait hold time on `{}`, shard contended state per worker, or move slow work outside the critical section.",
                wait.name.as_str()
            ),
        });
    }

    // 3. I/O & syscall overhead: fsync > 10% of wall_ns, or small I/O storms (calls >= 1000 & avg < 4 KiB).
    for eff in summary.effects.iter() {
        let share = pct_of(eff.total_ns, summary.wall_ns);
        if eff.is_sync && summary.wall_ns > 0 && u128::from(eff.total_ns) * 100 > u128::from(summary.wall_ns) * 10 {
            let severity = if share >= 25 { Severity::High } else { Severity::Medium };
            out.push(Advice {
                severity,
                category: Category::IoSyscalls,
                subject: eff.kind.clone_in(alloc),
                impact_pct: share,
                summary: format_in!(
                    alloc,
                    "sync `{}` spends {} ({}% of wall across {} calls, max {})",
                    eff.kind.as_str(),
                    Ns(eff.total_ns),
                    share,
                    Grouped(eff.calls),
                    Ns(eff.max_ns)
                ),
                suggestion: String::from_str_in(
                    "Batch writes and group-commit fsync barriers instead of syncing after each small write.",
                    alloc,
                ),
            });
        } else if !eff.is_sync && eff.calls >= 1_000 {
            let avg_bytes = eff.bytes / eff.calls;
            if avg_bytes < 4_096 {
                let severity = if share >= 25 {
                    Severity::High
                } else if share >= 10 || eff.calls >= 10_000 {
                    Severity::Medium
                } else {
                    Severity::Low
                };
                out.push(Advice {
                    severity,
                    category: Category::IoSyscalls,
                    subject: eff.kind.clone_in(alloc),
                    impact_pct: share.max(5),
                    summary: format_in!(
                        alloc,
                        "effect `{}` issued {} small calls (avg {} per call, {} total in {})",
                        eff.kind.as_str(),
                        Grouped(eff.calls),
                        Bytes(avg_bytes),
                        Bytes(eff.bytes),
                        Ns(eff.total_ns)
                    ),
                    suggestion: format_in!(
                        alloc,
                        "Buffer or batch `{}` operations into >= 4 KiB chunks (or bulk syscalls) to amortize kernel crossings.",
                        eff.kind.as_str()
                    ),
                });
            }
        }
    }

    // 4. Parallelism / serial floor: workers >= 4, wall >= 50ms, effective parallelism < 1.5x.
    if summary.workers >= 4
        && summary.wall_ns >= 50_000_000
        && u128::from(summary.cpu_ns) * 2 < u128::from(summary.wall_ns) * 3
    {
        let eff_x10 = (u128::from(summary.cpu_ns) * 10) / u128::from(summary.wall_ns);
        let denom = u128::from(summary.wall_ns) * u128::from(summary.workers);
        let used_pct = Cast::<u128, u8>::truncate(((u128::from(summary.cpu_ns) * 100) / denom).min(100));
        let idle_headroom = 100u8.saturating_sub(used_pct);
        let severity = if summary.workers >= 8 || summary.cpu_ns <= summary.wall_ns {
            Severity::High
        } else {
            Severity::Medium
        };
        out.push(Advice {
            severity,
            category: Category::Parallelism,
            subject: String::from_str_in("worker_pool", alloc),
            impact_pct: idle_headroom,
            summary: format_in!(
                alloc,
                "effective parallelism is {}.{}x across {} workers (cpu {} vs wall {})",
                eff_x10 / 10,
                eff_x10 % 10,
                summary.workers,
                Ns(summary.cpu_ns),
                Ns(summary.wall_ns)
            ),
            suggestion: String::from_str_in(
                "Identify serial phases or global barriers starving idle workers and split independent units across tasks.",
                alloc,
            ),
        });
    }

    // 5. JIT overhead: compile time > 25% of wall_ns, or code-cache miss storm.
    if let Some(jit) = summary.jit.or(summary.custom.jit) {
        if jit.compile_ns > 0 && summary.wall_ns > 0 && u128::from(jit.compile_ns) * 4 > u128::from(summary.wall_ns) {
            let share = pct_of(jit.compile_ns, summary.wall_ns);
            let severity = if share >= 40 { Severity::High } else { Severity::Medium };
            out.push(Advice {
                severity,
                category: Category::JitOverhead,
                subject: String::from_str_in("jit_compile", alloc),
                impact_pct: share,
                summary: format_in!(
                    alloc,
                    "JIT compilation spent {} ({}% of wall across {} functions, {} tier-2)",
                    Ns(jit.compile_ns),
                    share,
                    Grouped(jit.compiled_fns),
                    Grouped(jit.tier2_fns)
                ),
                suggestion: String::from_str_in(
                    "Enable persistent code caching, warm up PGO tiers once, or try --aot-experimental for standalone cold-start binaries.",
                    alloc,
                ),
            });
        }
        let cache_total = jit.cache_hits.saturating_add(jit.cache_misses);
        if cache_total > 50 && jit.cache_misses > jit.cache_hits.saturating_mul(2) {
            let hit_pct = pct_of(jit.cache_hits, cache_total);
            let miss_pct = 100u8.saturating_sub(hit_pct);
            let impact_pct = if summary.wall_ns > 0 && jit.compile_ns > 0 {
                pct_of(jit.compile_ns, summary.wall_ns).max(10)
            } else {
                (miss_pct / 2).max(10)
            };
            out.push(Advice {
                severity: Severity::Medium,
                category: Category::JitOverhead,
                subject: String::from_str_in("jit_code_cache", alloc),
                impact_pct,
                summary: format_in!(
                    alloc,
                    "JIT code cache hit rate is only {}% ({} hits, {} misses)",
                    hit_pct,
                    Grouped(jit.cache_hits),
                    Grouped(jit.cache_misses)
                ),
                suggestion: String::from_str_in(
                    "Stabilize JIT compilation cache keys, avoid recompiling identical stubs, or raise code-cache capacity.",
                    alloc,
                ),
            });
        }
    }

    // 6. Explicit user ratios: Ratio metric with total >= 20 and hit rate < 70%.
    // 7. Tail latency: Hist/Timer metric with count >= 32 and max > avg * 10.
    for metric in summary.custom.metrics.iter() {
        if metric.kind == MetricKind::Ratio && metric.total >= 20 {
            let hit_pct = metric.hit_rate_pct().unwrap_or(0);
            if hit_pct < 70 {
                let miss_pct = 100u8.saturating_sub(hit_pct);
                let severity = if hit_pct < 40 { Severity::High } else { Severity::Medium };
                out.push(Advice {
                    severity,
                    category: Category::CustomRatio,
                    subject: metric.name.clone_in(alloc),
                    impact_pct: (miss_pct / 2).max(5),
                    summary: format_in!(
                        alloc,
                        "custom ratio `{}` hit rate is {}% ({} / {})",
                        metric.name.as_str(),
                        hit_pct,
                        Grouped(metric.hits),
                        Grouped(metric.total)
                    ),
                    suggestion: format_in!(
                        alloc,
                        "Inspect `{}` key stability, cache capacity, eviction policy, or access locality to lift hit rate above 70%.",
                        metric.name.as_str()
                    ),
                });
            }
        }

        if matches!(metric.kind, MetricKind::Hist | MetricKind::Timer) && metric.count >= 32 {
            let avg = metric.sum / metric.count;
            if avg > 0 && metric.max > avg.saturating_mul(10) {
                let ratio = metric.max / avg;
                let severity = if ratio >= 50 { Severity::High } else { Severity::Medium };
                let impact_pct = if metric.kind == MetricKind::Timer && summary.wall_ns > 0 {
                    pct_of(metric.sum, summary.wall_ns).max(10)
                } else if severity == Severity::High {
                    15
                } else {
                    10
                };
                let summary_text = if metric.kind == MetricKind::Timer {
                    format_in!(
                        alloc,
                        "timer `{}` has a {}x tail spike (avg {}, max {} across {} samples)",
                        metric.name.as_str(),
                        ratio,
                        Ns(avg),
                        Ns(metric.max),
                        Grouped(metric.count)
                    )
                } else if metric.unit.is_empty() {
                    format_in!(
                        alloc,
                        "histogram `{}` has a {}x tail spike (avg {}, max {} across {} samples)",
                        metric.name.as_str(),
                        ratio,
                        Grouped(avg),
                        Grouped(metric.max),
                        Grouped(metric.count)
                    )
                } else {
                    format_in!(
                        alloc,
                        "histogram `{}` has a {}x tail spike (avg {} {}, max {} {} across {} samples)",
                        metric.name.as_str(),
                        ratio,
                        Grouped(avg),
                        metric.unit.as_str(),
                        Grouped(metric.max),
                        metric.unit.as_str(),
                        Grouped(metric.count)
                    )
                };
                out.push(Advice {
                    severity,
                    category: Category::TailLatency,
                    subject: metric.name.clone_in(alloc),
                    impact_pct,
                    summary: summary_text,
                    suggestion: format_in!(
                        alloc,
                        "Investigate worst-case outliers in `{}` (lock stalls, cold cache paths, resizing spikes, or unbounded inputs).",
                        metric.name.as_str()
                    ),
                });
            }
        }
    }

    // 8. Allocation hotspots: site > 32 MiB or > 100k allocs.
    const MIB_32: u64 = 32 * 1024 * 1024;
    const MIB_128: u64 = 128 * 1024 * 1024;
    for site in summary.top_sites.iter() {
        if site.bytes > MIB_32 || site.allocs > 100_000 {
            let severity = if site.bytes > MIB_128 || site.allocs > 500_000 {
                Severity::High
            } else {
                Severity::Medium
            };
            let impact_pct = if severity == Severity::High { 20 } else { 10 };
            out.push(Advice {
                severity,
                category: Category::Allocation,
                subject: site.site.clone_in(alloc),
                impact_pct,
                summary: format_in!(
                    alloc,
                    "allocation site `{}` allocated {} across {} allocations",
                    site.site.as_str(),
                    Bytes(site.bytes),
                    Grouped(site.allocs)
                ),
                suggestion: format_in!(
                    alloc,
                    "Reuse a bump `Frame`, arena, or pre-allocated scratch buffer in `{}` to cut heap churn.",
                    site.site.as_str()
                ),
            });
        }
    }

    out.sort_unstable_by(|a, b| {
        b.severity
            .rank()
            .cmp(&a.severity.rank())
            .then_with(|| b.impact_pct.cmp(&a.impact_pct))
            .then_with(|| a.category.code().cmp(&b.category.code()))
            .then_with(|| a.subject.as_str().cmp(b.subject.as_str()))
    });
    out
}

/// Format ranked recommendations into scannable human- and agent-friendly text.
pub fn format_advice_into<A: Allocator>(items: &[Advice<A>], out: &mut impl fmt::Write) -> fmt::Result {
    if items.is_empty() {
        return writeln!(out, "advice: no major bottlenecks detected");
    }
    for (idx, item) in items.iter().enumerate() {
        writeln!(
            out,
            "{}. [{}] {} (~{}% impact) -- {}",
            idx + 1,
            item.severity.badge(),
            item.category.name(),
            item.impact_pct,
            item.subject.as_str()
        )?;
        writeln!(out, "   {}", item.summary.as_str())?;
        writeln!(out, "   -> {}", item.suggestion.as_str())?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::telemetry::custom::CustomRecorder;

    #[test]
    fn analyze_catches_all_bottleneck_classes_with_amdahl_ranking() {
        let alloc = blaze_own::testing::heap().shared();
        let mut rec = CustomRecorder::new_in(alloc);
        rec.ratio("symbol_cache", 12, 40); // 30% hit rate (< 70%)
        for _ in 0..31 {
            rec.record_timer("parse_item", 1_000);
        }
        rec.record_timer("parse_item", 80_000); // avg ~3468, max 80_000 (> 10x avg)

        let mut summary = ProfileSummary::empty_in(alloc);
        summary.wall_ns = 1_000_000_000; // 1s
        summary.cpu_ns = 1_100_000_000; // 1.1x on 8 workers (< 1.5x)
        summary.workers = 8;
        summary.top_spans.push(SpanSummary {
            path: String::from_str_in("compile/typecheck", alloc),
            count: 42,
            wall_ns: 600_000_000, // 60% -> Amdahl 2.5x
            wall_most_ns: 90_000_000,
        });
        summary.top_waits.push(WaitSummary {
            name: String::from_str_in("interner_lock", alloc),
            count: 500,
            total_ns: 180_000_000, // 18% of wall
            p50_ns: 2_000,
            p99_ns: 40_000, // 20x p50
            max_ns: 250_000,
        });
        summary.effects.push(EffectSummary {
            kind: String::from_str_in("fsync", alloc),
            is_sync: true,
            calls: 64,
            bytes: 0,
            total_ns: 150_000_000, // 15% of wall
            max_ns: 8_000_000,
        });
        summary.effects.push(EffectSummary {
            kind: String::from_str_in("read", alloc),
            is_sync: false,
            calls: 12_000,
            bytes: 12_000 * 128, // 128 B avg < 4 KiB
            total_ns: 120_000_000,
            max_ns: 200_000,
        });
        summary.top_sites.push(SiteSummary {
            site: String::from_str_in("lower_body", alloc),
            allocs: 250_000,
            bytes: 64 * 1024 * 1024, // 64 MiB
        });
        summary.jit = Some(JitStats {
            compiled_fns: 300,
            compile_ns: 350_000_000, // 35% of wall
            tier2_fns: 10,
            tier2_ns: 50_000_000,
            exec_ns: 650_000_000,
            cache_hits: 10,
            cache_misses: 90, // > 2x hits, total 100 > 50
        });
        summary.custom = rec.snapshot_in(alloc);

        let items = analyze_in(&summary, alloc);

        let has = |cat: Category| items.iter().any(|a| a.category == cat);
        assert!(has(Category::CriticalPath), "missing critical path finding");
        assert!(has(Category::WaitContention), "missing wait contention finding");
        assert!(has(Category::IoSyscalls), "missing IO/syscall finding");
        assert!(has(Category::Parallelism), "missing parallelism finding");
        assert!(has(Category::JitOverhead), "missing JIT overhead finding");
        assert!(has(Category::CustomRatio), "missing custom ratio finding");
        assert!(has(Category::TailLatency), "missing tail latency finding");
        assert!(has(Category::Allocation), "missing allocation finding");

        // Verify exact Amdahl ceiling text on CriticalPath (60% -> 2.5x).
        let cp = items.iter().find(|a| a.category == Category::CriticalPath).unwrap();
        assert_eq!(cp.impact_pct, 60);
        assert_eq!(cp.severity, Severity::High);
        assert!(cp.summary.as_str().contains("60%"));
        assert!(cp.summary.as_str().contains("2.5x"));

        // Verify descending (severity, impact_pct) ordering.
        for pair in items.windows(2) {
            let a = &pair[0];
            let b = &pair[1];
            assert!(
                (a.severity.rank(), a.impact_pct) >= (b.severity.rank(), b.impact_pct),
                "advice not sorted: {a:?} before {b:?}"
            );
        }

        // Verify clean text formatting.
        let mut text = String::new_in(alloc);
        format_advice_into(&items, &mut text).unwrap();
        assert!(text.as_str().contains("[HIGH]"));
        assert!(text.as_str().contains("compile/typecheck"));
        assert!(text.as_str().contains("symbol_cache"));
    }

    #[test]
    fn analyze_clean_run_reports_no_bottlenecks() {
        let alloc = blaze_own::testing::heap().shared();
        let mut summary = ProfileSummary::empty_in(alloc);
        summary.wall_ns = 100_000_000;
        summary.cpu_ns = 700_000_000; // 7.0x on 8 workers
        summary.workers = 8;
        let items = analyze_in(&summary, alloc);
        assert!(items.is_empty());
        let mut text = String::new_in(alloc);
        format_advice_into(&items, &mut text).unwrap();
        assert!(text.as_str().contains("no major bottlenecks detected"));
    }
}
