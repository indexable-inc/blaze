//! A counting global allocator for allocation-budget tests.
//!
//! A hot crate's tests install it once:
//!
//! ```ignore
//! #[cfg(test)]
//! #[global_allocator]
//! static ALLOC: blaze_alloc_count::Counting = blaze_alloc_count::Counting;
//! ```
//!
//! and then hold a hot path to a budget:
//!
//! ```ignore
//! let (_, used) = blaze_alloc_count::measure(|| db.get(key));
//! assert_eq!(used.allocations, 0, "a memo hit allocates nothing");
//! ```
//!
//! Counts are per thread, so tests running in parallel don't see each other's allocations.
//! Work a closure hands to other threads is not counted; measure on the thread that does it.
//! These are request totals, including failed requests. Freeing a block leaves the totals
//! unchanged, and resizing charges the full new size even when the block shrinks.
//!
//! With `BLAZE_ALLOC_TRACE=1`, each allocation attempts to record its size and share the backtrace
//! of its innermost measurement. Capture happens at measurement entry because allocating
//! code may already hold std's nonrecursive backtrace lock. Trace storage is best effort
//! during thread teardown and allocation failure. Counts are independent of trace storage.
//! A test that checks a [`measure`]'s count itself gets them too. A panic prints the traces of that
//! thread's last measurement after the panic message, so a budget assertion right after its
//! measurement shows which measurement sites counted the allocations.
//!
//! What it takes from `std` is its subject, and stays (decision D170: the allocation counter is
//! a test tool, exempt from C1): `std::alloc::System`, the allocator it wraps and forwards to;
//! the per-thread counts (`thread_local!`), since a `#[global_allocator]` is called with no
//! context to hand them in; `Backtrace`, the panic hook that prints the traces, and the
//! `BLAZE_ALLOC_TRACE` setting, read once per process (`OnceLock`, `Once`); and the trace list
//! and reports as std's `Vec`, `String` and `Box`, which it allocates with its own counting
//! switched off (`own`). Everything else is `core`'s.

// `#[expect(blaze::..)]` names blaze's own lints; inert under rustc.
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::trust(
    unsafe,
    reason = "Counting implements GlobalAlloc by forwarding all requests unchanged to System and counting measured allocation requests"
)]

use core::alloc::{GlobalAlloc, Layout};
use core::cell::{Cell, RefCell};
use core::fmt::{self, Write as _};
use std::alloc::System;
use std::backtrace::Backtrace;
use std::collections::TryReserveError;
use std::rc::Rc;
use std::sync::{Once, OnceLock};

/// The system allocator, counting each thread's allocations while [`measure`] runs on it.
pub struct Counting;

/// What a measured closure allocated.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Used {
    /// Calls to `alloc`, `alloc_zeroed` and `realloc`, saturated at `u64::MAX`.
    pub allocations: u64,
    /// Bytes asked for by those calls (for `realloc`, the new size), saturated at `u64::MAX`.
    pub bytes: u64,
    /// The most bytes one of those calls asked for.
    pub largest: u64,
}

#[expect(
    blaze::process_static,
    reason = "TRACES retains the last measurement for panic reporting until the next outer measurement"
)]
thread_local! {
    // Reset, record, snapshot and restoration all run on the same thread.
    // No other thread observes these cells, even when the measured result is
    // later sent elsewhere. Only TRACE and PANIC_HOOK need synchronized publication.
    static ACTIVE: Cell<Option<Measurement>> = const { Cell::new(None) };
    // Set while this crate allocates for itself (a backtrace, the trace list, reading the
    // environment): those allocations are neither counted nor traced.
    static OWN: Cell<bool> = const { Cell::new(false) };
    static SITE: RefCell<Option<Rc<Backtrace>>> = const { RefCell::new(None) };
    static TRACES: RefCell<Vec<(usize, Rc<Backtrace>)>> = const { RefCell::new(Vec::new()) };
}

#[derive(Clone, Copy)]
struct Measurement {
    used: Used,
    tracing: bool,
}

impl Measurement {
    fn include(&mut self, used: Used) {
        self.used.allocations = self.used.allocations.saturating_add(used.allocations);
        self.used.bytes = self.used.bytes.saturating_add(used.bytes);
        self.used.largest = self.used.largest.max(used.largest);
    }
}

// On normal return and unwind, charge the enclosing measurement for this scope.
struct RestoreMeasurement {
    outer: Option<Measurement>,
    // Only restore SITE if setup actually replaced its value.
    site: Option<Option<Rc<Backtrace>>>,
}

impl Drop for RestoreMeasurement {
    fn drop(&mut self) {
        // Restore both locals before releasing the inner site. Even the last
        // Rc's destructor must run outside the enclosing allocation budget.
        own(|| {
            // If ACTIVE is gone the thread can no longer record allocations.
            let Ok(()) = ACTIVE.try_with(|active| {
                if let (Some(outer), Some(inner)) = (&mut self.outer, active.get()) {
                    outer.include(inner.used);
                }
                active.set(self.outer);
            }) else { return };
            if let Some(previous) = self.site.take() {
                let Ok(()) = SITE.try_with(|site| {
                    if let Ok(mut slot) = site.try_borrow_mut() {
                        *slot = previous;
                    }
                }) else { return };
            }
        });
    }
}

static TRACE: OnceLock<bool> = OnceLock::new();
static PANIC_HOOK: Once = Once::new();

fn install_panic_hook_once(once: &Once, install: impl FnOnce()) {
    // A destructor can start the first traced measurement during unwind.
    // Both hook APIs panic on a panicking thread. Leave the Once for a later caller.
    if !std::thread::panicking() {
        once.call_once(install);
    }
}

/// Chains a panic hook that prints [`panic_report`] after the previous hook's output.
fn install_panic_hook() {
    own(|| {
        let previous = std::panic::take_hook();
        std::panic::set_hook(Box::new(move |info| {
            // User hooks can run measurements of their own. Recording an allocation
            // now only clones the measurement site, even under std's backtrace lock.
            previous(info);
            if let Some(report) = panic_report() {
                own(|| {
                    use std::io::Write as _;
                    // The original hook has already run. A failed diagnostic
                    // must never cause a second panic or repeat a partial write.
                    let Ok(()) = writeln!(std::io::stderr(), "{report}") else { return };
                });
            }
        }));
    });
}

// Repeatedly rendering one backtrace can exhaust String capacity. fmt::Error
// stops formatting, while the report retains the prefix and the exact cause.
#[derive(Default)]
struct Report {
    text: String,
    failure: Option<TryReserveError>,
}

impl fmt::Write for Report {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        if let Err(error) = self.text.try_reserve(text.len()) {
            self.failure = Some(error);
            return Err(fmt::Error);
        }
        self.text.push_str(text);
        Ok(())
    }
}

impl fmt::Display for Report {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.text)?;
        if let Some(error) = &self.failure {
            write!(f, "\n(allocation report truncated: {error})")?;
        }
        Ok(())
    }
}

fn write_traces(report: &mut Report, traces: &[(usize, Rc<Backtrace>)]) {
    for (n, (size, trace)) in traces.iter().enumerate() {
        let index = n.saturating_add(1);
        if write!(report, "\nallocation {index} ({size} bytes):\nmeasurement site:\n{trace}").is_err() {
            break;
        }
    }
}

/// The traces this thread's last measurement kept, if it kept any. `try_`: a panic may come
/// from inside the trace list's own borrow, or from a thread being torn down.
fn panic_report() -> Option<Report> {
    own(|| {
        let report = TRACES.try_with(|traces| {
            let Ok(traces) = traces.try_borrow() else { return None };
            if traces.is_empty() {
                return None;
            }
            let mut out = Report::default();
            if write!(
                out,
                "this thread's last allocation measurement made {} traced allocations:",
                traces.len()
            ).is_ok() {
                write_traces(&mut out, &traces);
            }
            Some(out)
        });
        report.unwrap_or(None)
    })
}

#[cfg(test)]
fn forced() -> bool {
    tests::FORCE_TRACE.try_with(Cell::get).unwrap_or(false)
}

#[cfg(not(test))]
fn forced() -> bool {
    false
}

/// Runs `f` with [`OWN`] set, so what it allocates is this crate's and not the measured code's.
fn own<R>(f: impl FnOnce() -> R) -> R {
    struct RestoreOwn(Option<bool>);
    impl Drop for RestoreOwn {
        fn drop(&mut self) {
            if let Some(previous) = self.0 {
                // A destroyed key suppresses recording permanently in record().
                let Ok(()) = OWN.try_with(|own| own.set(previous)) else { return };
            }
        }
    }
    let _restore = RestoreOwn(match OWN.try_with(|own| own.replace(true)) {
        Ok(previous) => Some(previous),
        Err(_) => None,
    });
    f()
}

#[inline]
fn record(size: usize) {
    // GlobalAlloc guarantees thread_local! itself does not use the global
    // allocator. Both initializers are const, with no Drop or user code.
    // Check OWN first so growing TRACES never reenters its RefCell borrow.
    // try_with also tolerates allocations during thread teardown.
    if OWN.try_with(Cell::get).unwrap_or(true) {
        return;
    }
    let tracing = ACTIVE.try_with(|active| {
        let Some(mut current) = active.get() else { return false };
        let bytes = u64::try_from(size).unwrap_or(u64::MAX);
        current.include(Used { allocations: 1, bytes, largest: bytes });
        active.set(Some(current));
        current.tracing
    });
    if let Ok(true) = tracing {
        // Suppress recording even while setting up the unwind boundary.
        // OWN is live (checked above) and has no destructor.
        own(|| {
            let captured = std::panic::catch_unwind(|| {
                let Ok(Some(trace)) = SITE.try_with(|site| {
                    let Ok(slot) = site.try_borrow() else { return None };
                    slot.as_ref().map(Rc::clone)
                }) else { return };
                let Ok(()) = TRACES.try_with(|traces| {
                    let Ok(mut traces) = traces.try_borrow_mut() else { return };
                    // A failed trace allocation must not prevent System from
                    // handling the original request, including returning null.
                    if traces.try_reserve(1).is_ok() {
                        traces.push((size, trace));
                    }
                }) else { return };
            });
            // GlobalAlloc forbids unwinding. Abort before dropping an unknown
            // panic payload, which could itself panic.
            if captured.is_err() {
                std::process::abort();
            }
        });
    }
}

// SAFETY: System owns every block. We forward arguments and results unchanged,
// including null on failure, and never access block contents. We count requests
// even on failure. Counting uses non-panicking TLS cell operations and saturating
// arithmetic. Tracing suppresses recursive recording and aborts on unwind.
unsafe impl GlobalAlloc for Counting {
    #[inline]
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        record(layout.size());
        // SAFETY: the caller provides a valid layout with nonzero size.
        unsafe { System.alloc(layout) }
    }

    #[inline]
    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        record(layout.size());
        // SAFETY: the caller provides a valid nonzero layout. System zeroes
        // the entire requested block on success.
        unsafe { System.alloc_zeroed(layout) }
    }

    #[inline]
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        // SAFETY: the caller supplies a live block from this allocator
        // (hence System) and the exact layout used to allocate it.
        unsafe { System.dealloc(ptr, layout) }
    }

    #[inline]
    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        record(new_size);
        // SAFETY: the caller supplies a live System block and its exact layout.
        // new_size is positive and rounds up to at most isize::MAX at that
        // alignment. On null, System leaves the original block with the caller.
        unsafe { System.realloc(ptr, layout, new_size) }
    }
}

/// Runs `f` and returns what it allocated on this thread. Measurements nest: an inner one
/// counts only its own closure, and the outer one includes it.
pub fn measure<R>(f: impl FnOnce() -> R) -> (R, Used) {
    let (result, used, _) = measure_traced(f);
    (result, used)
}

/// [`measure`], and where this measurement's traces start in [`TRACES`].
fn measure_traced<R>(f: impl FnOnce() -> R) -> (R, Used, usize) {
    let setup = own(|| ACTIVE.try_with(|active| {
        // During thread teardown we can still count without either trace local.
        let start = TRACES.try_with(|traces| {
            let Ok(mut traces) = traces.try_borrow_mut() else { return None };
            // An outermost measurement drops the traces the last one kept.
            if active.get().is_none() {
                traces.clear();
            }
            Some(traces.len())
        }).unwrap_or(None);
        let enabled = *TRACE.get_or_init(|| {
            std::env::var_os("BLAZE_ALLOC_TRACE").is_some_and(|v| v == "1")
        }) || forced();
        let tracing = enabled && start.is_some();
        let site = SITE.try_with(|slot| {
            let current = tracing.then(|| {
                install_panic_hook_once(&PANIC_HOOK, install_panic_hook);
                Rc::new(Backtrace::force_capture())
            });
            let Ok(mut slot) = slot.try_borrow_mut() else { return None };
            Some(core::mem::replace(&mut *slot, current))
        }).unwrap_or(None);
        let current = Measurement { used: Used::default(), tracing: tracing && site.is_some() };
        let outer = active.replace(Some(current));
        (RestoreMeasurement { outer, site }, start.unwrap_or(0))
    }));
    let Ok((_restore, start)) = setup else {
        return (f(), Used::default(), 0);
    };
    let result = f();
    let used = ACTIVE.try_with(|active| active.get().map(|current| current.used).unwrap_or_default())
        .unwrap_or_default();
    (result, used, start)
}

/// Where each allocation traced since `start` came from, if any were saved.
fn traces_since(start: usize) -> Option<Report> {
    own(|| {
        TRACES.try_with(|traces| {
            let Ok(traces) = traces.try_borrow() else { return None };
            let recent = traces.get(start..).filter(|slice| !slice.is_empty())?;
            let mut out = Report::default();
            write_traces(&mut out, recent);
            Some(out)
        }).unwrap_or(None)
    })
}

/// Whether this binary's global allocator is [`Counting`]: without it every measurement is
/// zero, which a budget test must not read as a pass.
pub fn installed() -> bool {
    let (_, used) = measure(|| core::hint::black_box(Box::new(0u8)));
    used.allocations == 1
}

/// Test assertion for a thread-local allocation budget. Use [`measure`] to
/// inspect the count and handle a budget overrun without panicking.
///
/// # Panics
///
/// Fails the calling test with `what` and the measured counts when `f` makes
/// more than `max` allocations on this thread.
#[track_caller]
pub fn assert_at_most<R>(max: u64, what: &str, f: impl FnOnce() -> R) -> R {
    let (result, used, start) = measure_traced(f);
    if used.allocations > max {
        let traces = traces_since(start);
        // A failed trace reservation can leave the list empty. Avoid another
        // allocation for the hint, and only suggest enabling tracing if off.
        let details: &dyn fmt::Display = match &traces {
            Some(report) => report,
            None if forced() || TRACE.get() == Some(&true) => {
                &"\n(allocation tracing enabled, but no measurement sites were saved)"
            }
            None => &"\n(set BLAZE_ALLOC_TRACE=1 for the measurement site of each allocation)",
        };
        // The message carries them, so the panic hook does not print them again.
        own(|| {
            // After teardown the panic hook cannot see TRACES either.
            let Ok(()) = TRACES.try_with(|t| {
                if let Ok(mut traces) = t.try_borrow_mut() {
                    traces.truncate(start);
                }
            }) else { return };
        });
        panic!(
            "{what}: {} allocations ({} bytes), budget {max}{details}",
            used.allocations, used.bytes
        );
    }
    result
}

#[cfg(test)]
mod tests {
    use super::{
        ACTIVE, Counting, OWN, Report, SITE, TRACE, TRACES, Used, assert_at_most,
        install_panic_hook_once, installed, measure, own, panic_report, record,
    };
    use core::cell::Cell;
    use std::backtrace::Backtrace;
    use std::rc::Rc;
    use std::sync::Once;

    #[track_caller]
    fn must_ok<T, E: core::fmt::Debug>(result: Result<T, E>, context: &str) -> T {
        match result {
            Ok(value) => value,
            Err(error) => panic!("{context}: {error:?}"),
        }
    }

    #[track_caller]
    fn must_some<T>(value: Option<T>, context: &str) -> T {
        let Some(value) = value else { panic!("{context}") };
        value
    }

    #[track_caller]
    fn budget_message<T>(result: std::thread::Result<T>) -> String {
        let Err(payload) = result else { panic!("expected an over-budget panic") };
        *must_ok(payload.downcast::<String>(), "expected a formatted panic")
    }

    #[global_allocator]
    static ALLOC: Counting = Counting;

    thread_local! {
        // `BLAZE_ALLOC_TRACE` for this thread alone: setting the variable would reach every test.
        pub(super) static FORCE_TRACE: Cell<bool> = const { Cell::new(false) };
    }

    #[test]
    fn truncated_report_keeps_its_prefix_and_reservation_error() {
        let Err(error) = String::new().try_reserve(usize::MAX) else {
            panic!("expected capacity overflow");
        };
        let expected = format!("prefix\n(allocation report truncated: {error})");
        let report = Report { text: "prefix".to_owned(), failure: Some(error) };
        assert_eq!(report.to_string(), expected);
    }

    #[test]
    fn a_traced_failure_names_each_measurement_site() {
        FORCE_TRACE.with(|f| f.set(true));
        let failed = std::panic::catch_unwind(|| {
            assert_at_most(0, "two boxes", || (Box::new(1u8), Box::new([0u8; 40])));
        });
        FORCE_TRACE.with(|f| f.set(false));
        let message = budget_message(failed);
        assert!(message.starts_with("two boxes: 2 allocations (41 bytes), budget 0"), "{message}");
        assert!(message.contains("allocation 1 (1 bytes):\n"), "{message}");
        assert!(message.contains("allocation 2 (40 bytes):\n"), "{message}");
        assert!(
            message.contains("a_traced_failure_names_each_measurement_site"),
            "{message}"
        );
    }

    #[test]
    fn a_panic_after_a_traced_measurement_reports_its_allocations() {
        FORCE_TRACE.with(|f| f.set(true));
        let (_, used) = measure(|| Box::new([0u8; 24]));
        let report = panic_report();
        let failed = std::panic::catch_unwind(|| {
            assert_at_most(0, "a box", || Box::new(1u8));
        });
        let after_assert = panic_report();
        FORCE_TRACE.with(|f| f.set(false));
        assert_eq!(used.allocations, 1);
        assert!(failed.is_err(), "the box must exceed the budget");
        let report = must_some(report, "a traced measurement's report").to_string();
        assert!(report.contains("made 1 traced allocations"), "{report}");
        assert!(report.contains("allocation 1 (24 bytes):\n"), "{report}");
        assert!(after_assert.is_none(), "assert_at_most's message has its traces");
    }

    #[test]
    fn tracing_counts_only_what_is_measured() {
        FORCE_TRACE.with(|f| f.set(true));
        let (_, used) = measure(|| Box::new(7u32));
        FORCE_TRACE.with(|f| f.set(false));
        assert_eq!(used.allocations, 1, "the backtrace and the trace list are not counted");
    }

    #[test]
    fn an_untraced_failure_says_how_to_trace() {
        let failed = std::panic::catch_unwind(|| assert_at_most(0, "a box", || Box::new(1u8)));
        if TRACE.get() == Some(&true) {
            return;
        }
        let message = budget_message(failed);
        assert!(
            message.ends_with("(set BLAZE_ALLOC_TRACE=1 for the measurement site of each allocation)"),
            "{message}"
        );
    }

    #[test]
    fn unavailable_measurement_site_keeps_counts_and_reports_missing_traces() {
        FORCE_TRACE.with(|flag| flag.set(true));
        let failed = SITE.with(|site| {
            // Simulate a busy trace local without exhausting the allocator.
            let _busy = site.borrow();
            std::panic::catch_unwind(|| assert_at_most(0, "busy", || record(11)))
        });
        FORCE_TRACE.with(|flag| flag.set(false));
        let message = budget_message(failed);
        assert_eq!(
            message,
            "busy: 1 allocations (11 bytes), budget 0\n(allocation tracing enabled, but no measurement sites were saved)"
        );
    }

    #[test]
    fn nested_measurement_on_another_thread_has_independent_totals() {
        let (child, parent) = measure(|| {
            record(31);
            let child = std::thread::spawn(|| {
                assert!(ACTIVE.with(|active| active.get().is_none()));
                measure(|| record(usize::MAX)).1
            });
            must_ok(child.join(), "child measurement")
        });
        let size = u64::try_from(usize::MAX).unwrap_or(u64::MAX);
        assert_eq!(child, Used { allocations: 1, bytes: size, largest: size });
        // The spawn itself may allocate, but no live layout can reach usize::MAX.
        assert!(parent.largest >= 31 && parent.largest < size);
    }

    #[test]
    fn counts_only_inside_measure() {
        let _outside = vec![1u8; 10];
        let (_, used) = measure(|| ());
        assert_eq!(used, Used::default());
    }

    #[test]
    fn counts_allocations_and_bytes() {
        let (v, used) = measure(|| Vec::<u8>::with_capacity(64));
        assert_eq!(v.capacity(), 64);
        assert_eq!(used.allocations, 1);
        assert_eq!(used.bytes, 64);
        assert_eq!(used.largest, 64);
    }

    #[test]
    fn nests() {
        let ((_, inner), outer) = measure(|| {
            let _a = std::hint::black_box(Box::new([0u8; 100]));
            measure(|| Box::new(2u64))
        });
        assert_eq!(inner.allocations, 1);
        assert_eq!(inner.largest, 8);
        assert_eq!(outer.allocations, 2);
        assert_eq!(outer.largest, 100);
    }

    #[test]
    fn an_inner_measure_keeps_the_outer_largest() {
        let ((), outer) = measure(|| {
            let _a = std::hint::black_box(Vec::<u8>::with_capacity(500));
            let (_, inner) = measure(|| Box::new(1u8));
            assert_eq!(inner.largest, 1);
        });
        assert_eq!(outer.largest, 500);
    }

    #[test]
    fn tracing_a_backtrace_does_not_recapture_under_its_lock() {
        FORCE_TRACE.with(|f| f.set(true));
        drop(measure(Backtrace::force_capture));
        FORCE_TRACE.with(|f| f.set(false));
    }

    #[test]
    fn traced_measurement_can_start_during_unwind() {
        struct OnDrop<'a>(&'a Cell<u64>, &'a Once);

        impl Drop for OnDrop<'_> {
            fn drop(&mut self) {
                install_panic_hook_once(self.1, || {});
                FORCE_TRACE.with(|flag| flag.set(true));
                let (_, used) = measure(|| record(13));
                FORCE_TRACE.with(|flag| flag.set(false));
                self.0.set(used.bytes);
            }
        }

        let bytes = Cell::new(0);
        // Another test may have initialized PANIC_HOOK already.
        let once = Once::new();
        let failed = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let _guard = OnDrop(&bytes, &once);
            panic!("unwind");
        }));
        assert!(failed.is_err());
        assert_eq!(bytes.get(), 13);
        assert!(!once.is_completed());
        install_panic_hook_once(&once, || {});
        assert!(once.is_completed());
    }

    #[test]
    fn saturation_is_local_to_each_measurement() {
        let (inner, outer) = measure(|| {
            ACTIVE.with(|active| {
                let mut current = must_some(active.get(), "active measurement");
                current.used.bytes = u64::MAX;
                active.set(Some(current));
            });
            record(1);
            measure(|| record(2)).1
        });
        assert_eq!(inner.bytes, 2);
        assert_eq!(outer.bytes, u64::MAX);
        assert_eq!(outer.allocations, 2);
    }

    #[test]
    fn nested_totals_saturate_without_disabling_later_measurements() {
        let (inner, outer) = measure(|| {
            ACTIVE.with(|active| {
                let mut current = must_some(active.get(), "active measurement");
                current.used = Used { allocations: u64::MAX, bytes: u64::MAX - 1, largest: 1 };
                active.set(Some(current));
            });
            measure(|| {
                own(|| record(99));
                record(2);
            }).1
        });
        assert_eq!(inner, Used { allocations: 1, bytes: 2, largest: 2 });
        assert_eq!(outer, Used { allocations: u64::MAX, bytes: u64::MAX, largest: 2 });
        assert_eq!(measure(|| record(3)).1, Used { allocations: 1, bytes: 3, largest: 3 });
    }

    #[test]
    fn unwind_restores_nested_and_top_level_measurements() {
        let (_, outer) = measure(|| {
            record(4096);
            let inner = std::panic::catch_unwind(|| measure(|| panic!("inner")));
            assert!(inner.is_err());
        });
        assert!(outer.largest >= 4096);
        let failed = std::panic::catch_unwind(|| measure(|| panic!("outer")));
        assert!(failed.is_err());
        assert!(ACTIVE.with(|active| active.get().is_none()));
        assert!(!OWN.with(Cell::get));
    }

    #[test]
    fn traced_unwind_restores_the_outer_site() {
        FORCE_TRACE.with(|flag| flag.set(true));
        let ((site, before, _allocation), outer) = measure(|| {
            let site = SITE.with(|slot| must_some(slot.borrow().clone(), "outer site"));
            let inner = std::panic::catch_unwind(|| measure(|| panic!("inner")));
            assert!(inner.is_err());
            // Panic handling can allocate. Count only the box after the catch.
            let before = ACTIVE.with(|active| must_some(active.get(), "outer measurement").used.allocations);
            (site, before, core::hint::black_box(Box::new(7u8)))
        });
        FORCE_TRACE.with(|flag| flag.set(false));
        assert_eq!(outer.allocations, before + 1);
        TRACES.with(|traces| {
            let traces = traces.borrow();
            let (size, recorded) = must_some(traces.last(), "traced box");
            assert_eq!(*size, 1);
            assert!(Rc::ptr_eq(recorded, &site));
        });
    }

    #[test]
    fn measurement_runs_during_thread_teardown() {
        use std::sync::{Arc, atomic::{AtomicU64, Ordering}};

        struct OnDrop(Arc<AtomicU64>);
        impl Drop for OnDrop {
            fn drop(&mut self) {
                let (_allocation, used) = measure(|| core::hint::black_box(Box::new(1u8)));
                self.0.store(used.allocations, Ordering::Relaxed);
            }
        }
        thread_local! {
            static LAST: Cell<Option<OnDrop>> = const { Cell::new(None) };
        }

        let allocations = Arc::new(AtomicU64::new(0));
        let count = Arc::clone(&allocations);
        let child = std::thread::spawn(move || {
            // Initialize first so the trace locals are destroyed before OnDrop.
            LAST.with(|slot| slot.set(Some(OnDrop(count))));
            measure(|| ());
        });
        must_ok(child.join(), "thread teardown");
        // Joining publishes the destructor's store, including on AArch64.
        assert_eq!(allocations.load(Ordering::Relaxed), 1);
    }

    #[test]
    fn knows_it_is_installed() {
        assert!(installed());
    }

    #[test]
    #[should_panic(expected = "budget 0")]
    fn budget_fails_loudly() {
        assert_at_most(0, "no allocation", || Box::new(3u8));
    }
}
