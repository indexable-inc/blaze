//! Explicit failure-abort policy ([`FailurePolicy`]) and bounded deduplicated crash collector
//! ([`WalkFailureCollector`]) for `code_pool` compile walks and `blaze test` (Rules 3, 14, 18, 20, 25).
//!
//! [`FailurePolicy`] intentionally does NOT implement `Default`: every internal entry point must
//! accept `failure_policy: FailurePolicy` explicitly so no deep walk or runner can silently revert
//! to fail-fast during a large sweep.

use core::fmt;
use core::sync::atomic::{AtomicUsize, Ordering};

use blaze_core::lock::Lock;
use blaze_own::{CachePadded, SharedAlloc, String, Vec};
use crate::guarded::Scratch;
use blaze_typeck::ItemKey;

/// Hard cap on individually stored failure entries in [`WalkFailureCollector`] (Rule 18).
/// Total failure count is still tracked accurately via `AtomicUsize` past this cap.
pub(crate) const MAX_RECORDED_FAILURES: usize = 4_096;

/// Maximum sample function names displayed per unique crash signature in [`WalkFailureCollector::format_dedup_report`].
const MAX_FUNCTIONS_PER_SIGNATURE: usize = 8;

/// Explicit abort policy for compile walks (`blaze build --bundle=hot|all` / `--compile-all`)
/// and test runs (`blaze test`).
///
/// Intentionally does NOT derive `Default` so every internal API takes `failure_policy` explicitly.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub(crate) enum FailurePolicy {
    /// Continue scanning all remaining reachable items/tests after a failure or panic, reporting
    /// every failure grouped by deduplicated signature before exiting non-zero.
    KeepGoing = 0,
    /// Stop immediately on the first failing or panicking item/test.
    FailFast = 1,
}

impl FailurePolicy {
    /// Parses CLI `--on-failure=<POLICY>` strictly (Rule 3: refuses unknown spellings).
    pub(crate) fn parse(raw: &str) -> Option<Self> {
        match raw {
            "keep-going" => Some(Self::KeepGoing),
            "fail-fast" => Some(Self::FailFast),
            _ => None,
        }
    }

    #[inline]
    pub(crate) const fn as_str(self) -> &'static str {
        match self {
            Self::KeepGoing => "keep-going",
            Self::FailFast => "fail-fast",
        }
    }

    #[inline]
    pub(crate) const fn to_test_fail_fast(self) -> blaze_run::plan::FailFast {
        match self {
            Self::KeepGoing => blaze_run::plan::FailFast::Off,
            Self::FailFast => blaze_run::plan::FailFast::On,
        }
    }

    #[inline]
    pub(crate) const fn from_test_fail_fast(ff: blaze_run::plan::FailFast) -> Self {
        match ff {
            blaze_run::plan::FailFast::Off => Self::KeepGoing,
            blaze_run::plan::FailFast::On => Self::FailFast,
        }
    }
}

/// One recorded failure or caught worker panic from a compile walk.
#[derive(Clone, Debug)]
struct WalkFailureEntry {
    item: ItemKey,
    symbol: [u8; 32],
    symbol_name: String<SharedAlloc<'static>>,
    message: String<SharedAlloc<'static>>,
    is_panic: bool,
}

/// Bounded thread-safe failure/panic collector for `FailurePolicy::KeepGoing` sweeps.
///
/// Tracks total failures via lock-free [`AtomicUsize`] and stores up to [`MAX_RECORDED_FAILURES`]
/// `(ItemKey, symbol_name, message)` records for deterministic deduplicated crash reporting.
pub(crate) struct WalkFailureCollector {
    total_failures: CachePadded<AtomicUsize>,
    overflow_dropped: CachePadded<AtomicUsize>,
    allocation_dropped: AtomicUsize,
    entries: CachePadded<Lock<Vec<WalkFailureEntry, SharedAlloc<'static>>>>,
    alloc: SharedAlloc<'static>,
}

impl WalkFailureCollector {
    pub(crate) fn new_in(alloc: SharedAlloc<'static>) -> Self {
        Self {
            total_failures: CachePadded::new(AtomicUsize::new(0)),
            overflow_dropped: CachePadded::new(AtomicUsize::new(0)),
            allocation_dropped: AtomicUsize::new(0),
            entries: CachePadded::new(Lock::new("code_pool.walk_failures", Vec::new_in(alloc))),
            alloc,
        }
    }

    /// Records one failing `(item, symbol, symbol_name, message)` entry and returns the updated
    /// total failure count.
    pub(crate) fn record(
        &self,
        item: ItemKey,
        symbol: [u8; 32],
        symbol_name: &str,
        message: &str,
        is_panic: bool,
    ) -> usize {
        let mut entries = self.entries.lock();
        let total = self.total_failures.fetch_add(1, Ordering::AcqRel).saturating_add(1);
        if entries.len() >= MAX_RECORDED_FAILURES {
            self.overflow_dropped.fetch_add(1, Ordering::Relaxed);
            return total;
        }
        let mut owned_name = String::new_in(self.alloc);
        let mut owned_msg = String::new_in(self.alloc);
        if owned_name.try_push_str(symbol_name).is_err()
            || owned_msg.try_push_str(message).is_err()
            || entries.try_push(WalkFailureEntry {
                item,
                symbol,
                symbol_name: owned_name,
                message: owned_msg,
                is_panic,
            }).is_err()
        {
            self.allocation_dropped.fetch_add(1, Ordering::Relaxed);
        }
        total
    }

    #[inline]
    pub(crate) fn len(&self) -> usize {
        self.total_failures.load(Ordering::Acquire)
    }

    #[inline]
    pub(crate) fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Formats a crisp, deterministic deduplicated crash report grouped by panic/error signature
    /// (descending by hit count, tie-broken lexicographically) and returns `(total_failures, unique_signatures)`.
    pub(crate) fn format_dedup_report(
        &self,
        policy: FailurePolicy,
        out: &mut impl fmt::Write,
    ) -> Result<(usize, usize), fmt::Error> {
        let entries = self.entries.lock();
        let total = self.len();
        let overflow = self.overflow_dropped.load(Ordering::Relaxed);
        let allocation = self.allocation_dropped.load(Ordering::Relaxed);
        if total == 0 {
            return Ok((0, 0));
        }

        // Group entries by exact signature (`is_panic`, normalized first-line message).
        struct Group<'a> {
            signature: &'a str,
            is_panic: bool,
            count: usize,
            items: Scratch<'static, (&'a str, ItemKey, [u8; 32])>,
        }
        let alloc = self.alloc.local();
        let mut groups = with alloc = alloc { Scratch::new() };
        let mut by_signature = blaze_own::BTreeMap::new_in(self.alloc);
        for entry in entries.iter() {
            let sig = normalize_signature(entry.message.as_str());
            let at = *by_signature.entry((entry.is_panic, sig)).or_insert_with(|| {
                let at = groups.len();
                with alloc = alloc {
                    groups.push(Group {
                        signature: sig,
                        is_panic: entry.is_panic,
                        count: 0,
                        items: Scratch::new(),
                    });
                }
                at
            });
            let group = groups.get_mut(at).ok_or(fmt::Error)?;
            group.count += 1;
            with alloc = alloc { group.items.push((entry.symbol_name.as_str(), entry.item, entry.symbol)); }
        }
        groups.sort_unstable_by(|a, b| {
            b.count
                .cmp(&a.count)
                .then_with(|| b.is_panic.cmp(&a.is_panic))
                .then_with(|| a.signature.cmp(b.signature))
        });

        let unique = groups.len();
        write!(
            out,
            "blaze build: crash report — {total} failing symbol(s) across {unique} unique signature(s) (on-failure={})",
            policy.as_str()
        )?;
        if overflow > 0 {
            write!(out, " [{overflow} overflow entries omitted]")?;
        }
        if allocation > 0 {
            write!(out, " [{allocation} entries omitted due to allocation failure]")?;
        }
        writeln!(out)?;

        for group in groups.iter_mut() {
            let kind = if group.is_panic { "panic" } else { "error" };
            writeln!(out, "  [{}x {kind}] {}", group.count, group.signature)?;
            group.items.sort_unstable_by(|a, b| {
                a.0.cmp(b.0).then_with(|| a.1.cmp(&b.1)).then_with(|| a.2.cmp(&b.2))
            });
            group.items.dedup();
            let shown = group.items.len().min(MAX_FUNCTIONS_PER_SIGNATURE);
            for &(name, item, sym) in group.items.get(..shown).unwrap_or(&[]) {
                if name.is_empty() {
                    writeln!(
                        out,
                        "    - item {:032x} (sym {})",
                        item.0,
                        blaze_hex::Hex(&sym[..8])
                    )?;
                } else {
                    writeln!(out, "    - {name} (item {:032x})", item.0)?;
                }
            }
            let remaining = group.items.len().saturating_sub(shown);
            if remaining > 0 {
                writeln!(out, "    - ... (+{remaining} more symbols)")?;
            }
        }
        Ok((total, unique))
    }
}

/// Normalizes a panic/error message into a concise single-line grouping key.
fn normalize_signature(raw: &str) -> &str {
    let trimmed = raw.trim();
    trimmed.lines().next().unwrap_or(trimmed).trim()
}

/// Extracts a human-readable message from an arbitrary `std::panic::catch_unwind` payload.
pub(crate) fn panic_payload_message(payload: &(dyn core::any::Any + Send)) -> &str {
    if let Some(s) = payload.downcast_ref::<&str>() {
        s
    } else if let Some(s) = payload.downcast_ref::<std::string::String>() {
        s.as_str()
    } else {
        "panic with non-string payload"
    }
}

/// Sans-IO sweep helper executing `run_one` over every item in `items` under explicit `policy`:
/// - `FailurePolicy::KeepGoing`: catches per-item panics (`catch_unwind`) and errors, records EVERY
///   failure into `collector`, and completes the entire sweep.
/// - `FailurePolicy::FailFast`: records the first failing/panicking item and stops immediately.
/// Returns the number of items attempted.
#[cfg(test)]
pub(crate) fn run_sweep_with_policy<I, F>(
    items: &[I],
    policy: FailurePolicy,
    collector: &WalkFailureCollector,
    mut describe: impl FnMut(&I) -> (ItemKey, [u8; 32], &str),
    mut run_one: F,
) -> usize
where
    F: FnMut(&I) -> Result<(), &'static str>,
{
    let mut attempted = 0usize;
    for item in items {
        attempted = attempted.saturating_add(1);
        let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| run_one(item)));
        match outcome {
            Ok(Ok(())) => {}
            Ok(Err(msg)) => {
                let (key, sym, name) = describe(item);
                collector.record(key, sym, name, msg, false);
                if policy == FailurePolicy::FailFast {
                    break;
                }
            }
            Err(payload) => {
                let (key, sym, name) = describe(item);
                let msg = panic_payload_message(payload.as_ref());
                collector.record(key, sym, name, msg, true);
                if policy == FailurePolicy::FailFast {
                    break;
                }
            }
        }
    }
    attempted
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Rule 23 causal proof:
    /// - `FailurePolicy::KeepGoing` catches per-item panics/errors across the ENTIRE sweep and
    ///   reports EVERY failing symbol grouped by deduplicated signature.
    /// - `FailurePolicy::FailFast` halts immediately after the FIRST failing symbol.
    #[test]
    fn failure_policy_keep_going_reports_all_failures_while_fail_fast_stops_at_first() {
        let shared = blaze_own::testing::heap().shared();
        let items = [
            (ItemKey(1), [1u8; 32], "crate_a::ok_start"),
            (ItemKey(2), [2u8; 32], "crate_a::panic_oob_first"),
            (ItemKey(3), [3u8; 32], "crate_b::ok_middle"),
            (ItemKey(4), [4u8; 32], "crate_b::panic_layout_overflow"),
            (ItemKey(5), [5u8; 32], "crate_c::err_unsupported"),
            (ItemKey(6), [6u8; 32], "crate_c::panic_oob_second"),
        ];
        let run_item = |&(key, _, _): &(ItemKey, [u8; 32], &str)| -> Result<(), &'static str> {
            match key.0 {
                2 | 6 => panic!("index out of bounds: the len is 4 but the index is 4"),
                4 => panic!("layout size overflow"),
                5 => Err("unsupported intrinsic"),
                _ => Ok(()),
            }
        };

        // 1. KeepGoing sweeps ALL 6 items, catching all 4 failures (3 panics + 1 error) into 3 unique signatures.
        let keep_collector = WalkFailureCollector::new_in(shared);
        let keep_attempted = run_sweep_with_policy(
            &items,
            FailurePolicy::KeepGoing,
            &keep_collector,
            |&(k, s, n)| (k, s, n),
            run_item,
        );
        assert_eq!(keep_attempted, 6, "KeepGoing must scan all 6 reachable items");
        assert_eq!(keep_collector.len(), 4, "KeepGoing must record all 4 failing items");

        let mut report = std::string::String::new();
        let (total, unique) = keep_collector
            .format_dedup_report(FailurePolicy::KeepGoing, &mut report)
            .expect("format crash report");
        assert_eq!(total, 4);
        assert_eq!(unique, 3, "two identical OOB panics deduplicate into 1 signature: {report}");
        assert!(report.contains("on-failure=keep-going"), "{report}");
        assert!(report.contains("[2x panic] index out of bounds"), "{report}");
        assert!(report.contains("crate_a::panic_oob_first"), "{report}");
        assert!(report.contains("crate_c::panic_oob_second"), "{report}");
        assert!(report.contains("[1x panic] layout size overflow"), "{report}");
        assert!(report.contains("crate_b::panic_layout_overflow"), "{report}");
        assert!(report.contains("[1x error] unsupported intrinsic"), "{report}");
        assert!(report.contains("crate_c::err_unsupported"), "{report}");

        // 2. FailFast stops immediately after item #2 (attempted == 2, recorded == 1).
        let ff_collector = WalkFailureCollector::new_in(shared);
        let ff_attempted = run_sweep_with_policy(
            &items,
            FailurePolicy::FailFast,
            &ff_collector,
            |&(k, s, n)| (k, s, n),
            run_item,
        );
        assert_eq!(ff_attempted, 2, "FailFast must stop immediately after first failing item");
        assert_eq!(ff_collector.len(), 1, "FailFast must record only the first failure");
        let mut ff_report = std::string::String::new();
        let (ff_total, ff_unique) = ff_collector
            .format_dedup_report(FailurePolicy::FailFast, &mut ff_report)
            .expect("format ff report");
        assert_eq!((ff_total, ff_unique), (1, 1));
        assert!(ff_report.contains("crate_a::panic_oob_first"), "{ff_report}");
        assert!(!ff_report.contains("crate_c::panic_oob_second"), "{ff_report}");
    }

    #[test]
    fn failure_policy_parse_and_test_fail_fast_round_trip() {
        assert_eq!(FailurePolicy::parse("keep-going"), Some(FailurePolicy::KeepGoing));
        assert_eq!(FailurePolicy::parse("fail-fast"), Some(FailurePolicy::FailFast));
        assert_eq!(FailurePolicy::parse("unknown"), None);
        assert_eq!(
            FailurePolicy::from_test_fail_fast(FailurePolicy::KeepGoing.to_test_fail_fast()),
            FailurePolicy::KeepGoing
        );
        assert_eq!(
            FailurePolicy::from_test_fail_fast(FailurePolicy::FailFast.to_test_fail_fast()),
            FailurePolicy::FailFast
        );
    }
}
