#![blaze::spelling_table = "shared lock primitive, guard, and lock-shaped receiver spellings checked by shared-lock"]
//! `shared-lock` (`blaze::shared_lock`): warns by default on shared mutable locks (`Mutex`,
//! `RwLock`, `SpinLock`, `RawMutex`, `RawRwLock`, `FairMutex`, `ReentrantMutex`, `Condvar`,
//! lock guards, `bstd::sync`/`blaze_core` locks, custom `*Lock`/`*Mutex` primitives, and
//! unambiguous `.lock()`/`.try_lock()`/`.read()`/`.write()` calls on lock-shaped receivers) —
//! emitting one crisp diagnostic per lock site without double-firing on `Arc<Mutex<T>>`.
//!
//! Exempt in test code (`TestBits::ANY`) and locally suppressible with
//! `#[expect(blaze::shared_lock, reason = "...")]` / `#![expect(blaze::shared_lock, reason = "...")]`
//! (legacy `#[allow(blaze::shared_lock)]` is also honored when present).

use crate::engine::K;
use crate::rules::scope_track::{is_locally_allowed, matching_angle_close, path_start};
use crate::rules::{Kind, Module, Sink, View};
use crate::sequences::{
    W_AS, W_CONDVAR, W_ENUM, W_FN, W_LET, W_LOCK, W_LOCK_TYPE, W_MOD, W_MUT, W_MUTEX,
    W_RANKED_LOCK, W_READ, W_READ_LOCK, W_RWLOCK, W_STRUCT, W_TRAIT, W_TRY_LOCK, W_TRY_READ,
    W_TRY_WRITE, W_TYPE, W_UNION, W_WRITE,
};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::SharedLock,
    template: Template::SharedLock,
    name: "shared-lock",
    lint: "shared_lock",
    version: 2,
    exempt: TestBits::ANY,
    kinds: &[Kind {
        name: "shared-lock",
        message: "shared lock contends across cores, serializes parallel work, and risks deadlocks; \
                  prefer a share-nothing actor (`bstd::actors` / `Inbox<M>`), a per-worker local \
                  buffer merged at end, an immutable snapshot + atomic swap, or an SPSC/MPSC ring; \
                  silence genuinely cold OS/init seams with \
                  `#[expect(blaze::shared_lock, reason = \"...\")]`",
    }],
    check,
};

const SHARED_LOCK: u8 = 0;

/// Fast O(1) classifier for `NO_WORD` identifiers that name custom or external shared-lock
/// primitives and guards (`SpinLock`, `RawMutex`, `RawRwLock`, `FairMutex`, `ReentrantMutex`,
/// `MutexGuard`, `RwLockReadGuard`, `RwLockWriteGuard`, `LockGuard`, `MyMutex`, `MySpinLock`,
/// `*Lock`, etc.). Rejects 99.5%+ of identifiers in two byte compares.
#[inline]
pub(crate) fn is_custom_lock_ident(s: &str) -> bool {
    let b = s.as_bytes();
    let (Some(&first), Some(&last)) = (b.first(), b.last()) else {
        return false;
    };
    if b.len() < 4 || !first.is_ascii_uppercase() {
        return false;
    }
    match last {
        b'x' => s.ends_with("Mutex"),
        b'k' => (s.ends_with("Lock") || s.ends_with("Spinlock")) && !is_non_shared_lock_type(s),
        b'd' => {
            s.ends_with("MutexGuard")
                || s.ends_with("LockGuard")
                || s.ends_with("RwLockReadGuard")
                || s.ends_with("RwLockWriteGuard")
                || s.ends_with("RwLockUpgradableReadGuard")
                || matches!(s, "RankedGuard" | "ReadGuard" | "WriteGuard")
        }
        b'r' => s.ends_with("Condvar"),
        _ => false,
    }
}

/// Non-shared-memory `*Lock` types (OS advisory file locks, lockfiles, keyboard keys, error names).
#[inline]
fn is_non_shared_lock_type(s: &str) -> bool {
    matches!(
        s,
        "FileLock"
            | "DirLock"
            | "PathLock"
            | "AdvisoryLock"
            | "FlockLock"
            | "CargoLock"
            | "BlazeLock"
            | "PackageLock"
            | "PkgLock"
            | "DepLock"
            | "DepsLock"
            | "VersionLock"
            | "CapsLock"
            | "NumLock"
            | "ScrollLock"
            | "DeadLock"
    )
}

/// Fused single-pass entry point called from `Pass::on_word` on `WC_MOD_SHARED_LOCK` words and
/// `NO_WORD` identifiers matching [`is_custom_lock_ident`] when `!t.in_attr()`.
#[inline]
pub(crate) fn check_at(view: &View<'_>, sink: &mut Sink<'_, '_>, i: usize) {
    let Some(tok) = view.tok(i) else { return };
    let word = tok.word();

    // 1. Method calls: `.lock()`, `.try_lock()`, `.read()`, `.try_read()`, `.write()`, `.try_write()`.
    if tok.after_dot() {
        check_method_at(view, sink, i, word);
        return;
    }

    // Lowercase lock/read/write words outside method position are never lock types.
    if matches!(word, W_LOCK | W_TRY_LOCK | W_READ | W_TRY_READ | W_WRITE | W_TRY_WRITE) {
        return;
    }

    if is_let_binding(view, i) {
        return;
    }

    // Declaration-name handling: flag `struct MySpinLock` / `enum`/`union`/`trait`, while skipping
    // `use ... as MyMutex;` and `type MyMutex = ...;` (to avoid double-firing with the target type)
    // as well as `fn`/`mod` names.
    let mut decl_intro: Option<usize> = None;
    if tok.is_decl_name() {
        let Some(prev) = i.checked_sub(1).and_then(|p| view.tok(p)) else { return };
        match prev.word() {
            W_STRUCT | W_ENUM | W_UNION | W_TRAIT => {
                decl_intro = Some(i - 1);
            }
            W_AS | W_TYPE | W_FN | W_MOD => return,
            _ => return,
        }
    }

    // Disambiguate short generic names (`Lock`, `ReadGuard`, `WriteGuard`) so OS file handles
    // (`blaze_core::handle::Lock<'io>`) and unrelated enum variants (`Kind::Lock`) never false-fire.
    if word == W_LOCK_TYPE {
        if !is_shared_lock_usage(view, i, decl_intro.is_some()) {
            return;
        }
    } else {
        let text = view.str_at(i);
        if matches!(text, "ReadGuard" | "WriteGuard") && !has_sync_or_lock_prefix(view, i) {
            return;
        }
    }

    if is_locally_allowed(view, i, "shared_lock") {
        return;
    }

    let span = match decl_intro {
        Some(intro) => view.span(intro, i),
        None => lock_span(view, i),
    };
    sink.report(span, SHARED_LOCK);
}

pub(crate) fn check(view: &View<'_>, sink: &mut Sink<'_, '_>) {
    let len = view.len();
    let mut i = 0;
    // Bounded: one turn per token.
    while i < len {
        if let Some(tok) = view.tok(i)
            && tok.k == K::Ident
            && !tok.in_attr()
        {
            let w = tok.word();
            let is_known = matches!(
                w,
                W_MUTEX
                    | W_RWLOCK
                    | W_CONDVAR
                    | W_LOCK_TYPE
                    | W_READ_LOCK
                    | W_RANKED_LOCK
                    | W_LOCK
                    | W_TRY_LOCK
                    | W_READ
                    | W_TRY_READ
                    | W_WRITE
                    | W_TRY_WRITE
            );
            if is_known || is_custom_lock_ident(view.str_at(i)) {
                check_at(view, sink, i);
            }
        }
        i += 1;
    }
}

/// Checks `.lock()`, `.try_lock()`, `.read()`, `.try_read()`, `.write()`, `.try_write()` on
/// unambiguously lock-shaped receivers with zero arguments. Never fires on `io::Read::read(buf)`,
/// `io::Write::write(buf)`, or `fs::File::lock()` (`file.lock()`).
fn check_method_at(view: &View<'_>, sink: &mut Sink<'_, '_>, i: usize, word: u16) {
    let is_mutex_method = matches!(word, W_LOCK | W_TRY_LOCK);
    let is_rw_method = matches!(word, W_READ | W_TRY_READ | W_WRITE | W_TRY_WRITE);
    if !is_mutex_method && !is_rw_method {
        return;
    }
    // Must be a zero-argument call `.(lock|try_lock|read|try_read|write|try_write)()`.
    if !(view.punct(i + 1, b'(') && view.punct(i + 2, b')')) {
        return;
    }
    // Receiver directly before `.` must be an identifier naming a lock variable/field.
    if i < 2 || !view.punct(i - 1, b'.') {
        return;
    }
    let Some(recv) = view.ident(i - 2) else { return };
    let matched = if is_mutex_method {
        is_lock_receiver_name(recv)
    } else {
        is_rwlock_receiver_name(recv)
    };
    if !matched {
        return;
    }
    if is_locally_allowed(view, i, "shared_lock") {
        return;
    }
    sink.report(view.span(i - 2, i + 2), SHARED_LOCK);
}

#[inline]
fn is_file_shaped_receiver(name: &str) -> bool {
    matches!(
        name,
        "file" | "f" | "fd" | "flock" | "lock_file" | "lockfile" | "file_lock" | "dir_lock"
            | "path_lock" | "pid_file" | "dir" | "reader" | "writer" | "stream" | "socket"
    ) || name.ends_with("_file")
        || name.ends_with("_fd")
        || name.ends_with("_file_lock")
        || name.ends_with("_dir_lock")
}

#[inline]
fn is_lock_receiver_name(name: &str) -> bool {
    if is_file_shaped_receiver(name) {
        return false;
    }
    matches!(
        name,
        "mu" | "mtx" | "mutex" | "lock" | "rwlock" | "rw_lock" | "spinlock" | "spin_lock"
            | "shared_lock" | "state_lock" | "inner_lock"
    ) || name.ends_with("_mu")
        || name.ends_with("_mtx")
        || name.ends_with("_mutex")
        || name.ends_with("_lock")
        || name.ends_with("_rwlock")
        || name.ends_with("_spinlock")
}

#[inline]
fn is_rwlock_receiver_name(name: &str) -> bool {
    if is_file_shaped_receiver(name) {
        return false;
    }
    matches!(name, "rw" | "rwlock" | "rw_lock" | "read_lock" | "shared_lock")
        || name.ends_with("_rw")
        || name.ends_with("_rwlock")
        || name.ends_with("_rw_lock")
        || name.ends_with("_read_lock")
        || name.ends_with("_shared_lock")
}

/// True when `Lock` at `i` unambiguously refers to a shared memory lock (`bstd::sync::Lock`,
/// `blaze_core::lock::Lock`, `Lock::new`, `Lock<T>` without a leading lifetime like `Lock<'io>`).
fn is_shared_lock_usage(view: &View<'_>, i: usize, is_decl: bool) -> bool {
    if has_sync_or_lock_prefix(view, i) {
        return true;
    }
    // Exclude non-sync module qualifiers like `handle::Lock`, `fs::Lock`, `request::Lock`.
    if i >= 3 && view.colons(i - 2) {
        return false;
    }
    if is_decl {
        // `struct Lock<T>` (not lifetime-only handle `struct Lock<'io>`).
        return view.punct(i + 1, b'<') && view.kind(i + 2) != Some(K::Life);
    }
    // `Lock::new`, `Lock::unrecorded`, `Lock::probed`, or `Lock::<T>::new`.
    if view.colons(i + 1) {
        let ctor_idx = if view.punct(i + 3, b'<') {
            let Some(gt) = matching_angle_close(view, i + 3) else { return false };
            if !view.colons(gt + 1) {
                return false;
            }
            gt + 3
        } else {
            i + 3
        };
        if matches!(view.ident(ctor_idx), Some("new" | "unrecorded" | "probed")) {
            return true;
        }
    }
    // Generic type `Lock<T>` where the first generic argument is a type, not a lifetime `'io`.
    view.punct(i + 1, b'<') && view.kind(i + 2) != Some(K::Life)
}

/// True when token `i` is qualified by `sync::` / `lock::` directly (`bstd::sync::Lock`,
/// `blaze_core::lock::ReadGuard`) or inside a `use ...::sync::{..., Lock}` / `use ...::lock::{...}` group.
fn has_sync_or_lock_prefix(view: &View<'_>, i: usize) -> bool {
    if i >= 3 && view.colons(i - 2) && matches!(view.ident(i - 3), Some("sync" | "lock")) {
        return true;
    }
    // Check enclosing `use ...::{..., Ident}` brace group within the same statement.
    let mut p = i;
    let mut depth = 0u32;
    // Bounded: scans backward at most to the start of the enclosing `use` statement.
    while p > 0 {
        p -= 1;
        if view.punct(p, b'}') {
            depth = depth.saturating_add(1);
        } else if view.punct(p, b'{') {
            if depth == 0 {
                return p >= 3
                    && view.colons(p - 2)
                    && matches!(view.ident(p - 3), Some("sync" | "lock"));
            }
            depth = depth.saturating_sub(1);
        } else if depth == 0 && (view.punct(p, b';') || view.is_ident(p, "use")) {
            return false;
        }
    }
    false
}

/// True when `Mutex`/`RwLock` is a local binding name (`let Mutex = ...` / `let mut Mutex = ...`).
#[inline]
fn is_let_binding(view: &View<'_>, i: usize) -> bool {
    (i >= 1 && view.tok(i - 1).is_some_and(|t| t.word() == W_LET))
        || (i >= 2
            && view.tok(i - 2).is_some_and(|t| t.word() == W_LET)
            && view.tok(i - 1).is_some_and(|t| t.word() == W_MUT))
}

/// Computes one crisp span for a lock type/constructor site at `i` (never double-firing on
/// `Arc<Mutex<T>>` / `Arc<RwLock<T>>` / `Arc<SpinLock<T>>`).
fn lock_span(view: &View<'_>, i: usize) -> crate::Span {
    let start = path_start(view, i);
    // Optional leading `::` in `Arc<::std::sync::Mutex<T>>`.
    let before = if start >= 2 && view.colons(start - 2) { start - 2 } else { start };
    // Directly wrapped in `Arc<...>` (or `std::sync::Arc<...>`): span the whole `Arc<Lock<...>>`.
    if before >= 2 && view.punct(before - 1, b'<') && view.is_ident(before - 2, "Arc") {
        let arc_start = path_start(view, before - 2);
        if let Some(arc_close) = matching_angle_close(view, before - 1) {
            return view.span(arc_start, arc_close);
        }
    }
    // Associated item or turbofish constructor: `Mutex::new`, `SpinLock::<T>::new`.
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
    // Generic type reference: `Mutex<T>`, `parking_lot::RwLock<T>`, `MutexGuard<'_, T>`.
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
    fn flags_std_external_bstd_guards_custom_locks_and_lock_calls() {
        // Stdlib & external crate locks without double-firing on Arc<...>.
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
            found(R, "fn f(m: futures::lock::Mutex<T>) { let _ = m; }", FILE)
                == [("shared-lock", "futures::lock::Mutex<T>")]
        );
        assert!(
            found(R, "fn f(m: bstd::sync::Mutex<T>) { let _ = m; }", FILE)
                == [("shared-lock", "bstd::sync::Mutex<T>")]
        );
        assert!(
            found(R, "fn f(m: bstd::sync::Lock<T>, r: bstd::sync::RankedLock<T, R>) {}", FILE)
                == [("shared-lock", "bstd::sync::Lock<T>"), ("shared-lock", "bstd::sync::RankedLock<T, R>")]
        );
        assert!(
            found(R, "fn f() { let _ = blaze_core::lock::Lock::new(0); }", FILE)
                == [("shared-lock", "blaze_core::lock::Lock::new")]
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
            found(R, "use bstd::sync::Lock;", FILE)
                == [("shared-lock", "bstd::sync::Lock")]
        );
        assert!(
            found(R, "fn f() { let _ = Arc::new(Mutex::new(1)); }", FILE)
                == [("shared-lock", "Mutex::new")]
        );
        assert!(
            found(R, "fn f() { let _ = Mutex::<u32>::new(1); }", FILE)
                == [("shared-lock", "Mutex::<u32>::new")]
        );

        // SpinLock, RawMutex, RawRwLock, FairMutex, ReentrantMutex, Condvar.
        assert!(found(R, "fn f() { let _ = SpinLock::new(0); }", FILE) == [("shared-lock", "SpinLock::new")]);
        assert!(found(R, "fn f() { let _ = Condvar::new(); }", FILE) == [("shared-lock", "Condvar::new")]);
        assert!(
            found(R, "struct S { a: RawMutex, b: RawRwLock, c: FairMutex<u8>, d: ReentrantMutex<u8> }", FILE)
                == [
                    ("shared-lock", "RawMutex"),
                    ("shared-lock", "RawRwLock"),
                    ("shared-lock", "FairMutex<u8>"),
                    ("shared-lock", "ReentrantMutex<u8>"),
                ]
        );

        // Lock guards across std/parking_lot/blaze_core.
        assert!(
            found(R, "fn f(g: MutexGuard<'_, u32>, r: RwLockReadGuard<'_, u32>, w: RwLockWriteGuard<'_, u32>) {}", FILE)
                == [
                    ("shared-lock", "MutexGuard<'_, u32>"),
                    ("shared-lock", "RwLockReadGuard<'_, u32>"),
                    ("shared-lock", "RwLockWriteGuard<'_, u32>"),
                ]
        );
        assert!(
            found(R, "fn f(g: blaze_core::lock::ReadGuard<'_, u32>, w: blaze_core::lock::WriteGuard<'_, u32>) {}", FILE)
                == [
                    ("shared-lock", "blaze_core::lock::ReadGuard<'_, u32>"),
                    ("shared-lock", "blaze_core::lock::WriteGuard<'_, u32>"),
                ]
        );

        // Custom user lock structs & types (`struct MySpinLock`, `MyMutex<T>`, `TicketLock`).
        assert!(
            found(R, "struct MySpinLock { locked: AtomicBool }", FILE)
                == [("shared-lock", "struct MySpinLock")]
        );
        assert!(
            found(R, "fn f(m: MyMutex<u32>, t: TicketLock) { let _ = MySpinLock::new(0); }", FILE)
                == [
                    ("shared-lock", "MyMutex<u32>"),
                    ("shared-lock", "TicketLock"),
                    ("shared-lock", "MySpinLock::new"),
                ]
        );
        // Alias does not double-fire.
        assert!(
            found(R, "use std::sync::Mutex as MyMutex;", FILE)
                == [("shared-lock", "std::sync::Mutex")]
        );
        assert!(
            found(R, "type MyLock<T> = std::sync::Mutex<T>;", FILE)
                == [("shared-lock", "std::sync::Mutex<T>")]
        );

        // Unambiguous `.lock()` / `.try_lock()` / `.read()` / `.write()` on lock-shaped receivers.
        assert!(
            found(R, "fn f(s: &State) { let _ = s.mutex.lock(); let _ = s.mu.try_lock(); }", FILE)
                == [("shared-lock", "mutex.lock()"), ("shared-lock", "mu.try_lock()")]
        );
        assert!(
            found(R, "fn f(s: &State) { let _ = s.rw_lock.read(); let _ = s.rwlock.write(); }", FILE)
                == [("shared-lock", "rw_lock.read()"), ("shared-lock", "rwlock.write()")]
        );

        // Actionable diagnostic message carries share-nothing replacements & allow hatch.
        let alloc = blaze_own::testing::heap().alloc();
        let src = "fn f(m: Arc<Mutex<BTreeMap<K, V>>>) { let _ = m; }";
        let only = RuleSet::only(&[R]);
        let mut out = Findings::new_in(alloc);
        assert!(lint(&only, &Unit { text: src, holes: &[], scope: FILE }, alloc, &mut out).is_ok());
        assert!(out.list.len() == 1);
        let mut msg = OwnString::new_in(alloc);
        show_message(&only, src, &out, &out.list[0], &mut msg);
        let s = msg.as_str();
        assert!(s.contains("Inbox<M>"), "msg: {s}");
        assert!(s.contains("per-worker local buffer merged at end"), "msg: {s}");
        assert!(s.contains("immutable snapshot + atomic swap"), "msg: {s}");
        assert!(s.contains("SPSC/MPSC ring"), "msg: {s}");
        assert!(s.contains("#[expect(blaze::shared_lock, reason = \"...\")]"), "msg: {s}");
    }

    #[test]
    fn suppresses_with_allow_and_stays_silent_on_lock_free_io_and_test_code() {
        none(
            R,
            &[
                // Lock-free & actor idioms: zero warnings.
                "struct Counter { n: AtomicU64, actor: ActorRef<Msg>, inbox: Inbox<Msg>, slice: TenantMemorySlice }",
                "fn f(a: &AtomicU64, r: &ActorRef<Msg>, inbox: &mut Inbox<Msg>) { a.fetch_add(1, Ordering::Relaxed); let _ = inbox.recv(); }",
                // IO Read/Write and OS File::lock: zero false positives.
                "fn f(r: &mut impl io::Read, w: &mut impl io::Write, buf: &mut [u8]) { let _ = io::Read::read(r, buf); let _ = io::Write::write(w, buf); let _ = r.read(buf); let _ = w.write(buf); }",
                "fn f(file: &std::fs::File, lock_file: &File) { let _ = std::fs::File::lock(file); let _ = file.lock(); let _ = file.try_lock(); let _ = lock_file.lock(); }",
                // Non-shared-memory `*Lock` types & normal structs/handles.
                "struct FileLock { fd: i32 } struct CargoLock { ver: u32 } struct BasicBlock { id: u32 } struct WallClock { ns: u64 }",
                "fn f(l: blaze_core::handle::Lock<'_>, k: Key) { let _ = (l, k, Key::CapsLock); }",
                // Comments and string literals never trigger.
                "const S: &str = \"Arc<Mutex<u32>> RwLock::new(0) SpinLock Condvar\";",
                "// Mutex::new(0) RwLock::new(0) SpinLock::new(0)\nfn f() {}",
                // Preferred `#[expect(blaze::shared_lock, reason = "...")]` on items, modules, fields, blocks, statements.
                "#[expect(blaze::shared_lock, reason = \"cold OS/init seam\")]\nfn f() { let _ = Mutex::new(0); }",
                "#[expect(shared_lock, reason = \"cold OS/init seam\")]\nfn f() { let _ = SpinLock::new(0); }",
                "#[expect(blaze::shared_lock, reason = \"OS FFI lock wrapper\")]\nstruct MySpinLock { locked: AtomicBool }",
                "#[expect(blaze::shared_lock, reason = \"cold OS/init seam\")]\nmod os_seam { pub fn init() { let _ = std::sync::Mutex::new(0); } }",
                "#[expect(blaze::shared_lock, reason = \"FFI boundary\")]\nfn f(m: Arc<Mutex<u32>>) {}",
                "#[expect(blaze::shared_lock, reason = \"cold init\")]\nuse std::sync::{Mutex, RwLock, Condvar};",
                "#[expect(blaze::shared_lock, reason = \"cold init\")]\nstruct S { m: parking_lot::RwLock<u32> }",
                "struct S { #[expect(blaze::shared_lock, reason = \"cold init\")] m: Arc<Mutex<BTreeMap<K, V>>> }",
                "fn f() { #[expect(blaze::shared_lock, reason = \"cold init\")] let _ = RwLock::new(0); }",
                "fn f() { #[expect(blaze::shared_lock, reason = \"cold init\")] { let _ = Mutex::new(0); } }",
                // Inner `#![expect(blaze::shared_lock, reason = "...")]`.
                "#![expect(blaze::shared_lock, reason = \"cold OS module\")]\nfn f() { let _ = Mutex::new(0); }",
                "#![expect(shared_lock, reason = \"cold OS module\")]\nfn f() { let _ = Mutex::new(0); }",
                "fn f() { #![expect(blaze::shared_lock, reason = \"cold init\")] let _ = Mutex::new(0); }",
                // Legacy `#[allow(...)]` still honored cleanly when present.
                "#[allow(blaze::shared_lock)]\nfn f() { let _ = Mutex::new(0); }",
                "#[allow(shared_lock)]\nfn f() { let _ = SpinLock::new(0); }",
                "#![allow(blaze::shared_lock)]\nfn f() { let _ = Mutex::new(0); }",
                // Group suppression.
                "#[expect(blaze::general, reason = \"legacy\")]\nfn f() { let _ = Mutex::new(0); }",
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
