//! `shared-lock` (`blaze::shared_lock`): warns by default on shared mutable locks (`Mutex`,
//! `RwLock`) — type references, imports, and constructions across `std::sync`, `parking_lot`,
//! `tokio::sync`, `spin`, `async_lock`, and `Arc<Mutex<...>>` / `Arc<RwLock<...>>` — emitting one
//! crisp diagnostic per lock site without double-firing on `Arc<Mutex<T>>`.
//!
//! Exempt in test code (`TestBits::ANY`) and locally suppressible with
//! `#[allow(blaze::shared_lock)]` / `#[expect(blaze::shared_lock)]` /
//! `#![allow(blaze::shared_lock)]`.

use crate::rules::scope_track::{is_locally_allowed, matching_angle_close, path_start};
use crate::rules::{Kind, Module, Sink, View};
use crate::sequences::{W_LET, W_MUT, W_MUTEX, W_RWLOCK};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::SharedLock,
    template: Template::SharedLock,
    name: "shared-lock",
    lint: "shared_lock",
    version: 1,
    exempt: TestBits::ANY,
    kinds: &[Kind {
        name: "shared-lock",
        message: "shared lock (`Mutex`/`RwLock`) is usually not the best way to structure concurrent code; \
                  prefer share-nothing single-owner actors (`bstd::actors`), per-core state, or lock-free \
                  atomics/SPSC rings; silence locally with `#[allow(blaze::shared_lock)]` if shared locking \
                  is genuinely unavoidable here",
    }],
    check,
};

const SHARED_LOCK: u8 = 0;

/// Fused single-pass entry point called from `Pass::on_word` on `W_MUTEX | W_RWLOCK` when `!t.in_attr()`.
#[inline]
pub(crate) fn check_at(view: &View<'_>, sink: &mut Sink<'_, '_>, i: usize) {
    let Some(tok) = view.tok(i) else { return };
    if tok.after_dot() || tok.is_decl_name() || is_let_binding(view, i) {
        return;
    }
    if is_locally_allowed(view, i, "shared_lock") {
        return;
    }
    sink.report(lock_span(view, i), SHARED_LOCK);
}

pub(crate) fn check(view: &View<'_>, sink: &mut Sink<'_, '_>) {
    let len = view.len();
    let mut i = 0;
    // Bounded: one turn per token.
    while i < len {
        if let Some(tok) = view.tok(i)
            && !tok.in_attr()
            && matches!(tok.word(), W_MUTEX | W_RWLOCK)
        {
            check_at(view, sink, i);
        }
        i += 1;
    }
}

/// True when `Mutex`/`RwLock` is a local binding name (`let Mutex = ...` / `let mut Mutex = ...`).
#[inline]
fn is_let_binding(view: &View<'_>, i: usize) -> bool {
    (i >= 1 && view.tok(i - 1).is_some_and(|t| t.word() == W_LET))
        || (i >= 2
            && view.tok(i - 2).is_some_and(|t| t.word() == W_LET)
            && view.tok(i - 1).is_some_and(|t| t.word() == W_MUT))
}

/// Computes one crisp span for a `Mutex`/`RwLock` site at `i` (never double-firing on `Arc<Mutex<T>>`).
fn lock_span(view: &View<'_>, i: usize) -> crate::Span {
    let start = path_start(view, i);
    // Optional leading `::` in `Arc<::std::sync::Mutex<T>>`.
    let before = if start >= 2 && view.colons(start - 2) { start - 2 } else { start };
    // Directly wrapped in `Arc<...>` (or `std::sync::Arc<...>`): span the whole `Arc<Mutex<...>>`.
    if before >= 2 && view.punct(before - 1, b'<') && view.is_ident(before - 2, "Arc") {
        let arc_start = path_start(view, before - 2);
        if let Some(arc_close) = matching_angle_close(view, before - 1) {
            return view.span(arc_start, arc_close);
        }
    }
    // Associated item or turbofish constructor: `Mutex::new`, `Mutex::<T>::new`.
    if view.colons(i + 1) {
        if view.punct(i + 3, b'<') {
            if let Some(gt) = matching_angle_close(view, i + 3) {
                if view.colons(gt + 1) && view.ident(gt + 3).is_some() {
                    return view.span(start, gt + 3);
                }
                return view.span(start, gt);
            }
        } else if view.ident(i + 3).is_some() {
            return view.span(start, i + 3);
        }
    }
    // Generic type reference: `Mutex<T>`, `parking_lot::RwLock<T>`.
    if view.punct(i + 1, b'<')
        && let Some(gt) = matching_angle_close(view, i + 1)
    {
        return view.span(start, gt);
    }
    view.span(start, i)
}

#[cfg(test)]
mod tests {
    use blaze_own::String as OwnString;

    use crate::rules::tests::{FILE, found, kinds, none};
    use crate::{Findings, Level, RootMarks, Rule, RuleSet, Scope, Step, Template, TestBits, Unit, lint, show_message};

    const R: Rule = Rule::SharedLock;

    #[test]
    fn registration_metadata_and_steps() {
        assert!(R.name() == "shared-lock");
        assert!(Rule::from_name("shared-lock") == Some(R));
        assert!(R.lint() == Some("shared_lock"));
        assert!(Rule::from_lint("shared_lock") == Some(R));
        assert!(Template::SharedLock.rule() == R);
        assert!(!R.typed());
        assert!(crate::pgo::is_perf_rule(R));

        assert!(!Step::Rust.rules().runs(R));
        for step in [Step::Suggest, Step::Edition, Step::Strict] {
            assert!(step.rules().runs(R), "{} must run {}", step.name(), R.name());
            assert!(step.levels().of(R) == Level::Advice);
        }

        let allow = RootMarks::read("#![allow(blaze::shared_lock)]\nfn f() {}");
        assert!(allow.levels(Step::Suggest.levels()).of(R) == Level::Off);
        let deny = RootMarks::read("#![deny(blaze::shared_lock)]\nfn f() {}");
        assert!(deny.denies(R));
        assert!(deny.rules(Step::Rust.rules()).runs(R));
        assert!(deny.levels(Step::Rust.levels()).of(R) == Level::Error);
    }

    #[test]
    fn flags_mutex_and_rwlock_constructions_types_and_imports_without_double_fire() {
        assert!(found(R, "fn f() { let _ = Mutex::new(0); }", FILE) == [("shared-lock", "Mutex::new")]);
        assert!(found(R, "fn f() { let _ = RwLock::new(0); }", FILE) == [("shared-lock", "RwLock::new")]);
        assert!(
            found(R, "fn f(m: Arc<Mutex<BTreeMap<K, V>>>) { let _ = m; }", FILE)
                == [("shared-lock", "Arc<Mutex<BTreeMap<K, V>>>")]
        );
        assert!(
            found(R, "fn f(m: std::sync::Arc<std::sync::Mutex<u32>>) { let _ = m; }", FILE)
                == [("shared-lock", "std::sync::Arc<std::sync::Mutex<u32>>")]
        );
        assert!(
            found(R, "fn f(m: Arc<RwLock<State>>) { let _ = m; }", FILE)
                == [("shared-lock", "Arc<RwLock<State>>")]
        );
        assert!(
            found(R, "fn f(m: std::sync::Mutex<T>) { let _ = m; }", FILE)
                == [("shared-lock", "std::sync::Mutex<T>")]
        );
        assert!(
            found(R, "fn f(m: parking_lot::RwLock<T>) { let _ = m; }", FILE)
                == [("shared-lock", "parking_lot::RwLock<T>")]
        );
        assert!(
            found(R, "fn f(m: tokio::sync::Mutex<T>) { let _ = m; }", FILE)
                == [("shared-lock", "tokio::sync::Mutex<T>")]
        );
        assert!(
            found(R, "fn f(m: spin::Mutex<u32>, r: async_lock::RwLock<u32>) {}", FILE)
                == [("shared-lock", "spin::Mutex<u32>"), ("shared-lock", "async_lock::RwLock<u32>")]
        );
        assert!(
            found(R, "use std::sync::{Arc, Mutex, RwLock};", FILE)
                == [("shared-lock", "Mutex"), ("shared-lock", "RwLock")]
        );
        assert!(
            found(R, "use parking_lot::Mutex;", FILE)
                == [("shared-lock", "parking_lot::Mutex")]
        );
        assert!(
            found(R, "fn f() { let _ = Arc::new(Mutex::new(1)); }", FILE)
                == [("shared-lock", "Mutex::new")]
        );
        assert!(
            found(R, "fn f() { let _ = Mutex::<u32>::new(1); }", FILE)
                == [("shared-lock", "Mutex::<u32>::new")]
        );

        // Verify diagnostic message carries Andrew's exact guidance & allow hatch.
        let alloc = blaze_own::testing::heap().alloc();
        let src = "fn f(m: Arc<Mutex<BTreeMap<K, V>>>) { let _ = m; }";
        let only = RuleSet::only(&[R]);
        let mut out = Findings::new_in(alloc);
        assert!(lint(&only, &Unit { text: src, holes: &[], scope: FILE }, alloc, &mut out).is_ok());
        assert!(out.list.len() == 1);
        let mut msg = OwnString::new_in(alloc);
        show_message(&only, src, &out, &out.list[0], &mut msg);
        let s = msg.as_str();
        assert!(s.contains("shared lock (`Mutex`/`RwLock`)"), "msg: {s}");
        assert!(s.contains("bstd::actors"), "msg: {s}");
        assert!(s.contains("#[allow(blaze::shared_lock)]"), "msg: {s}");
    }

    #[test]
    fn suppresses_with_allow_and_stays_silent_on_lock_free_and_test_code() {
        none(
            R,
            &[
                // Lock-free & actor idioms: zero warnings.
                "struct Counter { n: AtomicU64, actor: ActorRef<Msg>, slice: TenantMemorySlice }",
                "fn f(a: &AtomicU64, r: &ActorRef<Msg>, s: &TenantMemorySlice) { a.fetch_add(1, Ordering::Relaxed); }",
                // Comments and string literals never trigger.
                "const S: &str = \"Arc<Mutex<u32>> RwLock::new(0)\";",
                "// Mutex::new(0) RwLock::new(0)\nfn f() {}",
                // Guard types are not lock types.
                "fn f(g: MutexGuard<'_, u32>, r: RwLockReadGuard<'_, u32>) {}",
                // Outer `#[allow(blaze::shared_lock)]` / `#[expect(..)]` on items, fields, statements.
                "#[allow(blaze::shared_lock)]\nfn f() { let _ = Mutex::new(0); }",
                "#[expect(blaze::shared_lock, reason = \"FFI boundary\")]\nfn f(m: Arc<Mutex<u32>>) {}",
                "#[allow(blaze::shared_lock)]\nuse std::sync::{Mutex, RwLock};",
                "#[allow(blaze::shared_lock)]\nstruct S { m: parking_lot::RwLock<u32> }",
                "struct S { #[allow(blaze::shared_lock)] m: Arc<Mutex<BTreeMap<K, V>>> }",
                "fn f() { #[allow(blaze::shared_lock)] let _ = RwLock::new(0); }",
                // Inner `#![allow(blaze::shared_lock)]`.
                "#![allow(blaze::shared_lock)]\nfn f() { let _ = Mutex::new(0); }",
                "fn f() { #![allow(blaze::shared_lock)] let _ = Mutex::new(0); }",
                // Group allow.
                "#[allow(blaze::general)]\nfn f() { let _ = Mutex::new(0); }",
                // Test code is exempt.
                "#[test]\nfn t() { let _ = Mutex::new(0); }",
                "#[cfg(test)]\nmod tests { use std::sync::Mutex; fn h() { let _ = RwLock::new(0); } }",
            ],
        );

        // Field-scoped allow suppresses only the annotated field, not a sibling field.
        let partial = "struct S { #[allow(blaze::shared_lock)] a: Arc<Mutex<BTreeMap<K, V>>>, b: RwLock<u32> }";
        assert!(found(R, partial, FILE) == [("shared-lock", "RwLock<u32>")]);

        // Test scope exemption check.
        assert!(found(R, "fn f() { let _ = Mutex::new(0); }", Scope::file(TestBits::CFG, false, false)).is_empty());
        assert!(kinds(R, "fn f() { let _ = Mutex::new(0); }") == ["shared-lock"]);
    }
}
