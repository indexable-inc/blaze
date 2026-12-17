//! Unit and deterministic simulation tests for `blaze gc`, budget environment variables,
//! non-blocking exclusive GC lock, dry-run mode, and old-format store cleanup.

use blaze_cas::Key as CasKey;
use blaze_cas::plain::{CACHEDIR_SIGNATURE, CACHEDIR_TAG, MIN_MAX_STORE_BYTES, ROOT_LIFE_NS, Settings};
use blaze_ids::ContentId;
use blaze_keyed::kind::{Namespace, Tag};
use bstd::fs::{Content, Durable};
use bstd::io::{Io, Limits, SimWorld};
use bstd::mem::TASK_FRAME;
use bstd::path::Path;
use bstd::test::BUDGET;

use super::{
    ACTIVE_SESSION_GRACE_NS, AUX_EXPIRY_NS, AuxCaps, AuxLimits, AuxSweepPlant, CACHE_EXPIRY_NS,
    DEFAULT_BUDGET, GcError, GcOpts, ORPHAN_GRACE_NS, PidProbe, PidState, VIEWER_DEAD_GRACE_NS,
    acquire_session_lease, parse_args, parse_budget_values, parse_meta_pid, parse_native_work_pid,
    parse_pid_prefix, parse_session_lease, run_with, run_with_probe, scan_session_leases,
    should_sweep_run, sweep_aux_for_budget_in_home, sweep_aux_with, sweep_aux_with_caps,
    sweep_aux_with_limits, sweep_toolchain_packs, try_acquire_gc_lock,
};
use crate::CliError;
use crate::store::plain_place::{Facts, STORE_DIR, STORE_ROOT};
use crate::store::Home;

const TEST_TAG: Tag = Tag(1);

fn key(n: u32) -> CasKey {
    CasKey(ContentId::of("blaze cli gc test key", &n.to_le_bytes()))
}

fn payload(n: u32, size: usize) -> crate::guarded::Scratch<'static, u8> {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let mut out = crate::guarded::Scratch::with_capacity(size);
        for i in 0..size {
            out.push(u8::try_from((usize::try_from(n).unwrap_or(0).wrapping_mul(29).wrapping_add(i)) & 0xff).unwrap_or(0));
        }
        out
    }
}

#[test]
fn budget_env_parsing_and_clamping() {
    assert_eq!(parse_budget_values(None, None).expect("unset"), None);
    assert_eq!(parse_budget_values(Some(""), Some("  ")).expect("blank"), None);
    assert_eq!(Settings::default().cap_bytes(), DEFAULT_BUDGET);

    // 0 means unlimited.
    assert_eq!(parse_budget_values(Some("0"), None).expect("zero bytes"), Some(0));
    assert_eq!(parse_budget_values(None, Some("0")).expect("zero gb"), Some(0));
    assert_eq!(Settings { max_store_bytes: Some(0), ..Settings::default() }.cap_bytes(), u64::MAX);

    // Non-zero values clamp to MIN_MAX_STORE_BYTES (1 GiB).
    assert_eq!(parse_budget_values(Some("4096"), None).expect("clamped"), Some(MIN_MAX_STORE_BYTES));
    assert_eq!(parse_budget_values(None, Some("1")).expect("1 gb"), Some(1 << 30));
    assert_eq!(parse_budget_values(None, Some("64")).expect("64 gb"), Some(64 << 30));

    // BLAZE_STORE_MAX_BYTES takes precedence over BLAZE_STORE_MAX_GB.
    assert_eq!(parse_budget_values(Some("2147483648"), Some("64")).expect("bytes wins"), Some(2 << 30));

    // Invalid values return typed errors.
    assert!(matches!(parse_budget_values(Some("not-a-num"), None), Err(GcError::InvalidBudget { .. })));
    assert!(matches!(parse_budget_values(None, Some("-5")), Err(GcError::InvalidBudget { .. })));
}

#[test]
fn gc_cli_arg_parsing() {
    assert_eq!(parse_args(core::iter::empty()).expect("empty"), GcOpts::default());
    assert_eq!(
        parse_args(["--max-gb", "16", "--dry-run", "--all-formats"].into_iter()).expect("flags"),
        GcOpts { max_store_bytes: Some(16 << 30), dry_run: true, all_formats: true, background: false }
    );
    assert_eq!(
        parse_args(["--max-gb=0", "--background"].into_iter()).expect("bg unlimited"),
        GcOpts { max_store_bytes: Some(0), dry_run: false, all_formats: false, background: true }
    );
    assert_eq!(
        parse_args(["--max-bytes=16384"].into_iter()).expect("exact bytes"),
        GcOpts { max_store_bytes: Some(16384), dry_run: false, all_formats: false, background: false }
    );
    match parse_args(["--unknown"].into_iter()) {
        Err(CliError::Usage(_)) => {}
        other => panic!("--unknown: {other:?}"),
    }
    match parse_args(["--max-gb", "abc"].into_iter()) {
        Err(CliError::Gc(GcError::InvalidBudget { .. })) => {}
        other => panic!("--max-gb abc: {other:?}"),
    }
}

#[test]
fn gc_dry_run_and_budget_eviction_reclaims_oldest_roots_and_old_formats() {
    let io = Io::simulated(SimWorld::new(71, Limits::USUAL));
    let cx = io.cx(BUDGET, TASK_FRAME).expect("root cx");
    let fs = io.need_fs().expect("fs");
    let host = io.need_host().expect("host");
    let clock = io.need_clock().expect("clock");
    let mut rng = io.need_rng().expect("rng");
    let out = io.need_out().expect("out");
    let err = io.need_err().expect("err");
    let heap = blaze_own::testing::heap();

    let home = Home::of(&cx, &fs, Some(crate::store::HomeRoot::UserHome("/h"))).expect("home");
    // Seed 5 roots (~4 KiB each = ~20 KiB total) in the active f5s3 store.
    let names = ["ans.0", "ans.1", "ans.2", "ans.3", "ans.4"];
    for (i, name) in names.iter().enumerate() {
        let id = u32::try_from(i).unwrap_or(0);
        let lent = home.open_store(&Settings::default(), Facts { boot: Some(1), nonce: 100 + u64::from(id) }, heap.alloc()).expect("open");
        let k = key(id);
        let bytes = payload(id, 4000);
        lent.put(&k, Namespace::LOCAL, TEST_TAG, &bytes).expect("put");
        lent.root_for(name, &[k], ROOT_LIFE_NS).expect("root");
        lent.release_lease();
        lent.commit().expect("commit");
    }

    // Seed CACHEDIR.TAG, an old-format folder `f5s2`, and legacy format-4 files in `store/`.
    let tag_path = Path::new(STORE_ROOT).expect("root").join(&Path::new(CACHEDIR_TAG).expect("tag"));
    home.dir().publish(&cx, &tag_path, Content::bytes(CACHEDIR_SIGNATURE), Durable::No).expect("tag");
    let f5s2_head = Path::new("store/f5s2/head").expect("f5s2 head");
    home.dir().publish(&cx, &f5s2_head, Content::bytes(b"old-format-head"), Durable::No).expect("f5s2");
    let legacy_seg = Path::new("store/seg-0000000000000001").expect("legacy seg");
    home.dir().publish(&cx, &legacy_seg, Content::bytes(b"legacy-v4-seg"), Durable::No).expect("legacy");

    // 1. Dry-run: reports evictions and old formats, mutates NOTHING!
    let dry = run_with(
        &cx,
        &fs,
        &host,
        &clock,
        &mut rng,
        Some(crate::store::HomeRoot::UserHome("/h")),
        GcOpts { max_store_bytes: Some(14 << 10), dry_run: true, all_formats: true, background: false },
        &out,
        &err,
        heap,
    )
    .expect("dry run");
    assert!(dry.evicted_roots >= 2, "dry-run must plan LRU evictions: {dry:?}");
    assert_eq!(dry.other_forms_removed, 2, "dry-run must report f5s2 + legacy format-4: {dry:?}");
    assert!(home.dir().stat(&cx, &f5s2_head).expect("stat").is_some(), "dry-run must not remove f5s2");
    assert!(home.dir().stat(&cx, &legacy_seg).expect("stat").is_some(), "dry-run must not remove legacy seg");
    {
        let lent = home.open_store(&Settings::default(), Facts { boot: Some(1), nonce: 200 }, heap.alloc()).expect("open");
        assert_eq!(lent.roots().len(), 5, "dry-run must not drop any roots");
    }

    // 2. Default run without `--all-formats`: recent old-format stores stay within grace period,
    //    while active store shrinks under budget via root-LRU eviction!
    let live_gc = run_with(
        &cx,
        &fs,
        &host,
        &clock,
        &mut rng,
        Some(crate::store::HomeRoot::UserHome("/h")),
        GcOpts { max_store_bytes: Some(14 << 10), dry_run: false, all_formats: false, background: false },
        &out,
        &err,
        heap,
    )
    .expect("gc run");
    assert!(!live_gc.skipped_locked);
    assert!(live_gc.evicted_roots >= 2, "gc must evict oldest roots: {live_gc:?}");
    assert!(live_gc.bytes_after < live_gc.bytes_before, "gc must shrink store bytes: {live_gc:?}");
    assert_eq!(live_gc.other_forms_removed, 0, "recent other-format stores stay within 30-day grace");
    assert!(home.dir().stat(&cx, &f5s2_head).expect("stat").is_some(), "f5s2 kept within grace");

    // Verify newest roots survived intact and oldest roots were evicted.
    {
        let lent = home.open_store(&Settings::default(), Facts { boot: Some(1), nonce: 201 }, heap.alloc()).expect("open");
        assert!(lent.root_named("ans.0").is_none(), "oldest root ans.0 evicted");
        assert!(lent.root_named("ans.4").is_some(), "newest root ans.4 survived");
        let got = lent.get(&key(4)).expect("get").expect("newest record readable");
        assert_eq!(got.bytes, payload(4, 4000).as_slice());
    }

    // 3. Run with `--all-formats`: removes f5s2 + legacy format-4 files while keeping active f5s3 + CACHEDIR.TAG!
    let all_gc = run_with(
        &cx,
        &fs,
        &host,
        &clock,
        &mut rng,
        Some(crate::store::HomeRoot::UserHome("/h")),
        GcOpts { max_store_bytes: Some(14 << 10), dry_run: false, all_formats: true, background: false },
        &out,
        &err,
        heap,
    )
    .expect("gc --all-formats");
    assert_eq!(all_gc.other_forms_removed, 2, "all-formats removes both f5s2 and legacy format-4");
    assert!(home.dir().stat(&cx, &f5s2_head).expect("stat").is_none(), "f5s2 removed");
    assert!(home.dir().stat(&cx, &legacy_seg).expect("stat").is_none(), "legacy format-4 removed");
    assert!(home.dir().stat(&cx, &tag_path).expect("stat").is_some(), "CACHEDIR.TAG preserved");
    assert!(home.dir().stat(&cx, &Path::new(STORE_DIR).expect("store dir")).expect("stat").is_some(), "active f5s3 preserved");
}

#[test]
fn gc_lock_prevents_concurrent_background_gc() {
    let io = Io::simulated(SimWorld::new(72, Limits::USUAL));
    let cx = io.cx(BUDGET, TASK_FRAME).expect("root cx");
    let fs = io.need_fs().expect("fs");
    let host = io.need_host().expect("host");
    let clock = io.need_clock().expect("clock");
    let mut rng = io.need_rng().expect("rng");
    let out = io.need_out().expect("out");
    let err = io.need_err().expect("err");
    let heap = blaze_own::testing::heap();

    let home = Home::of(&cx, &fs, Some(crate::store::HomeRoot::UserHome("/h"))).expect("home");
    // Hold the exclusive GC lock as if another background GC is already running.
    let held = try_acquire_gc_lock(&cx, home.dir()).expect("acquire").expect("lock free");

    // Second background GC sees the lock contended and exits cleanly without blocking!
    let second = run_with(
        &cx,
        &fs,
        &host,
        &clock,
        &mut rng,
        Some(crate::store::HomeRoot::UserHome("/h")),
        GcOpts { max_store_bytes: None, dry_run: false, all_formats: false, background: true },
        &out,
        &err,
        heap,
    )
    .expect("contended bg gc exits cleanly");
    assert!(second.skipped_locked, "concurrent background gc must skip when gc.lock is held");

    // Once released, the next GC acquires the lock and runs normally.
    drop(held);
    let after = run_with(
        &cx,
        &fs,
        &host,
        &clock,
        &mut rng,
        Some(crate::store::HomeRoot::UserHome("/h")),
        GcOpts { max_store_bytes: None, dry_run: false, all_formats: false, background: true },
        &out,
        &err,
        heap,
    )
    .expect("after unlock gc runs");
    assert!(!after.skipped_locked, "gc must acquire lock once previous holder exits");
}

#[cfg(target_os = "macos")]
#[test]
fn background_gc_preserves_background_qos_and_restores_caller_class() {
    use blaze_core::threads::qos::{self, Qos};

    let (before_class, before_rel) = qos::this_thread().expect("read qos");
    let _restore = qos::Lowered::at_most(Qos::UserInteractive).ok();
    qos::set_this_thread(Qos::UserInitiated, 0).expect("set caller class");
    let io = Io::simulated(SimWorld::new(73, Limits::USUAL));
    let cx = io.cx(BUDGET, TASK_FRAME).expect("root cx");
    let fs = io.need_fs().expect("fs");
    let host = io.need_host().expect("host");
    let clock = io.need_clock().expect("clock");
    let mut rng = io.need_rng().expect("rng");
    let out = io.need_out().expect("out");
    let err = io.need_err().expect("err");
    let heap = blaze_own::testing::heap();

    let summary = run_with(
        &cx,
        &fs,
        &host,
        &clock,
        &mut rng,
        Some(crate::store::HomeRoot::UserHome("/h")),
        GcOpts { max_store_bytes: None, dry_run: false, all_formats: false, background: true },
        &out,
        &err,
        heap,
    )
    .expect("bg gc");
    let restored = qos::this_thread().expect("qos after").0;
    let _ = qos::set_this_thread(before_class.settable(), before_rel);
    assert!(!summary.skipped_locked);
    assert_eq!(restored, Qos::UserInitiated, "caller thread QoS must be restored after background gc");
}

struct FixedPids<'a>(&'a [u32]);

impl PidProbe for FixedPids<'_> {
    fn probe(&self, pid: u32) -> PidState {
        if self.0.contains(&pid) { PidState::Alive } else { PidState::Dead }
    }
}

#[test]
fn gc_sweeps_dead_runs_keeps_live_and_viewer_protected_with_planted_control() {
    use bstd::fs::{Content, Durable};

    assert_eq!(parse_meta_pid(b"pid=4242\npackage=foo\n"), Some(4242));
    assert_eq!(parse_meta_pid(b"pid=0\n"), None);
    assert_eq!(parse_pid_prefix("999-123456789"), Some(999));
    assert_eq!(parse_pid_prefix("notapid-1"), None);

    let io = Io::simulated(SimWorld::new(74, Limits::USUAL));
    let cx = io.cx(BUDGET, TASK_FRAME).expect("root cx");
    let fs = io.need_fs().expect("fs");
    let clock = io.need_clock().expect("clock");
    let home = Home::of(&cx, &fs, Some(crate::store::HomeRoot::UserHome("/h"))).expect("home");
    let now_ns = clock.wall().as_ns();

    let put = |rel: &str, bytes: &[u8]| {
        home.dir().publish(&cx, &Path::new(rel).expect("path"), Content::bytes(bytes), Durable::No).expect("publish");
    };
    put("runs/live-1111.telem", &[1u8; 64]);
    put("runs/live-1111.meta", b"pid=1001\npackage=live\n");
    put("runs/dead-2222.telem", &[2u8; 128]);
    put("runs/dead-2222.meta", b"pid=2002\npackage=dead\n");
    put("runs/orphan-3333.telem", &[3u8; 32]);
    put("test/tmp/1001-100/0/a.txt", b"live");
    put("test/tmp/2002-100/0/b.txt", b"dead-test");
    put("run/records/oldrecord", &[9u8; 40]);

    let probe = FixedPids(&[1001]);

    // 1. Dry-run reports dead run + dead test tmp without deleting anything.
    let dry = sweep_aux_with(&cx, home.dir(), now_ns, &probe, true, AuxSweepPlant::None);
    assert_eq!(dry.files, 3, "dead .telem + dead .meta + dead test tmp file");
    assert!(home.dir().stat(&cx, &Path::new("runs/dead-2222.telem").expect("p")).expect("s").is_some());

    // 2. Real sweep removes dead run + dead test tmp, keeps live run, live test tmp, fresh orphan, fresh record.
    let gone = sweep_aux_with(&cx, home.dir(), now_ns, &probe, false, AuxSweepPlant::None);
    assert_eq!(gone.files, 3);
    assert!(home.dir().stat(&cx, &Path::new("runs/live-1111.telem").expect("p")).expect("s").is_some(), "live telem kept");
    assert!(home.dir().stat(&cx, &Path::new("runs/live-1111.meta").expect("p")).expect("s").is_some(), "live meta kept");
    assert!(home.dir().stat(&cx, &Path::new("runs/dead-2222.telem").expect("p")).expect("s").is_none(), "dead telem swept");
    assert!(home.dir().stat(&cx, &Path::new("runs/dead-2222.meta").expect("p")).expect("s").is_none(), "dead meta swept");
    assert!(home.dir().stat(&cx, &Path::new("runs/orphan-3333.telem").expect("p")).expect("s").is_some(), "fresh orphan kept within grace");
    assert!(home.dir().stat(&cx, &Path::new("test/tmp/1001-100/0/a.txt").expect("p")).expect("s").is_some(), "live test tmp kept");
    assert!(home.dir().stat(&cx, &Path::new("test/tmp/2002-100").expect("p")).expect("s").is_none(), "dead test tmp dir swept");
    assert!(home.dir().stat(&cx, &Path::new("run/records/oldrecord").expect("p")).expect("s").is_some(), "fresh record kept");

    // 3. Past orphan + expiry grace, orphan .telem and expired record are swept while live PID stays.
    let later = now_ns.saturating_add(AUX_EXPIRY_NS).saturating_add(ORPHAN_GRACE_NS);
    let gone_later = sweep_aux_with(&cx, home.dir(), later, &probe, false, AuxSweepPlant::None);
    assert_eq!(gone_later.files, 2, "expired orphan .telem + expired run record");
    assert!(home.dir().stat(&cx, &Path::new("runs/orphan-3333.telem").expect("p")).expect("s").is_none());
    assert!(home.dir().stat(&cx, &Path::new("run/records/oldrecord").expect("p")).expect("s").is_none());
    assert!(home.dir().stat(&cx, &Path::new("runs/live-1111.telem").expect("p")).expect("s").is_some(), "live telem still kept");

    // 4. Viewer-active grace check (pure decision): dead PID kept within VIEWER_DEAD_GRACE_NS when viewer holds lock, swept after.
    assert!(!should_sweep_run(Some(PidState::Dead), true, now_ns, now_ns + VIEWER_DEAD_GRACE_NS - 1, AuxSweepPlant::None));
    assert!(should_sweep_run(Some(PidState::Dead), true, now_ns, now_ns + VIEWER_DEAD_GRACE_NS, AuxSweepPlant::None));

    // 5. Planted bug control (rule 43): ignoring PidState::Alive deletes the live run.
    let planted = sweep_aux_with(&cx, home.dir(), later, &probe, false, AuxSweepPlant::IgnorePidAlive);
    assert!(planted.files >= 2, "planted bug must delete live run to prove oracle");
    assert!(home.dir().stat(&cx, &Path::new("runs/live-1111.telem").expect("p")).expect("s").is_none());
}

#[test]
fn gc_sweeps_native_work_caches_and_superseded_toolchain_packs_preserving_active_and_bootstrap() {
    use bstd::fs::{Content, Durable};

    let io = Io::simulated(SimWorld::new(75, Limits::USUAL));
    let cx = io.cx(BUDGET, TASK_FRAME).expect("root cx");
    let fs = io.need_fs().expect("fs");
    let clock = io.need_clock().expect("clock");
    let home = Home::of(&cx, &fs, Some(crate::store::HomeRoot::UserHome("/h"))).expect("home");
    let put = |rel: &str, bytes: &[u8]| {
        home.dir().publish(&cx, &Path::new(rel).expect("path"), Content::bytes(bytes), Durable::No).expect("publish");
    };

    // Native-work: expired work dir + live/dead jobserver FIFOs.
    put("native-work/build-script/out/oldkey/libfoo.a", &[7u8; 64]);
    put("native-work/build-script/jobs/1001", b"");
    put("native-work/build-script/jobs/2002", b"");

    // Caches vs bootstrap `modules/` directories (layout.rs: modules/ must NEVER be swept).
    put("proc-macro/modules/keep.wasm", b"boot-pm");
    put("proc-macro/compiled/old.cwasm", &[1u8; 32]);
    put("proc-macro/expansions/old.exp", &[2u8; 32]);
    put("build-script/modules/keep.wasm", b"boot-bs");
    put("build-script/compiled/old.cwasm", &[3u8; 32]);
    put("build-script/records/old.rec", &[4u8; 32]);
    put("build-script/files/old.out", &[5u8; 32]);
    put("sdk-answers/old.ans", &[6u8; 16]);

    // Real verified toolchain manifest with 1 active pack + 1 superseded 64-hex pack + clang dir.
    let active_pack = [0xabu8; 32];
    let stale_pack = [0xcdu8; 32];
    let heap = blaze_own::testing::heap();
    let krate = blaze_toolchain::record::CrateIn {
        name: "core",
        version: "0.0.0",
        edition: "2024",
        lib: "core",
        root: "src/lib.rs",
        dir: "core",
        role: blaze_toolchain::Role::Core,
        pack_kind: 3,
        pack_len: 16,
        pack: active_pack,
    };
    let alloc = heap.alloc();
    let manifest = blaze_toolchain::record::write(&[krate], &[], alloc).expect("write manifest");
    let pinned = blaze_toolchain::ToolchainView::id_of_bytes(manifest.as_slice());
    let hex_of = |id: [u8; 32]| {
        let h = crate::fetch::key_hex(&blaze_ids::ContentId(id));
        blaze_own::text::format(cx.frame(), core::format_args!("{}", core::str::from_utf8(&h).expect("hex")))
    };
    let pinned_hex = hex_of(pinned.0);
    let active_hex = hex_of(active_pack);
    let stale_hex = hex_of(stale_pack);

    put(blaze_own::text::format(cx.frame(), core::format_args!("toolchain/{}", pinned_hex.as_str())).as_str(), manifest.as_slice());
    put(blaze_own::text::format(cx.frame(), core::format_args!("toolchain/{}", active_hex.as_str())).as_str(), &[0x11u8; 16]);
    put(blaze_own::text::format(cx.frame(), core::format_args!("toolchain/{}", stale_hex.as_str())).as_str(), &[0x22u8; 48]);
    put("toolchain/clang/bin/clang", b"elf");

    let after_puts_ns = clock.wall().as_ns();
    let probe = FixedPids(&[1001]);

    // 1. At after_puts_ns: only dead jobserver entry (2002) is swept; fresh work/caches/packs stay.
    let immediate = sweep_aux_with(&cx, home.dir(), after_puts_ns, &probe, false, AuxSweepPlant::None);
    assert_eq!(immediate.files, 1, "only dead jobserver FIFO 2002 swept immediately");
    assert!(home.dir().stat(&cx, &Path::new("native-work/build-script/jobs/1001").expect("p")).expect("s").is_some());
    assert!(home.dir().stat(&cx, &Path::new("native-work/build-script/jobs/2002").expect("p")).expect("s").is_none());

    // 2. Past 7d (AUX_EXPIRY_NS) but before 30d: native-work out dir swept, 30d caches/packs kept.
    let after_7d = after_puts_ns.saturating_add(AUX_EXPIRY_NS).saturating_add(1_000_000_000);
    let week = sweep_aux_with(&cx, home.dir(), after_7d, &probe, false, AuxSweepPlant::None);
    assert_eq!(week.files, 1, "expired native-work out/oldkey/libfoo.a swept at 7d");
    assert!(home.dir().stat(&cx, &Path::new("native-work/build-script/out/oldkey").expect("p")).expect("s").is_none());
    assert!(home.dir().stat(&cx, &Path::new("proc-macro/compiled/old.cwasm").expect("p")).expect("s").is_some());
    let tc_early = sweep_toolchain_packs(&cx, home.dir(), pinned, after_7d, false, AuxSweepPlant::None);
    assert_eq!(tc_early.files, 0, "superseded pack kept within 30d grace");

    // 3. Past 30d (CACHE_EXPIRY_NS): all 6 cache dirs + superseded pack swept; bootstrap modules,
    //    live job FIFO, active manifest, active pack, and clang/ ALL preserved.
    let after_30d = after_puts_ns.saturating_add(CACHE_EXPIRY_NS).saturating_add(1_000_000_000);
    let month = sweep_aux_with(&cx, home.dir(), after_30d, &probe, false, AuxSweepPlant::None);
    assert_eq!(month.files, 6, "6 expired cache files swept at 30d");
    let tc_swept = sweep_toolchain_packs(&cx, home.dir(), pinned, after_30d, false, AuxSweepPlant::None);
    assert_eq!(tc_swept.files, 1, "only superseded toolchain pack swept");
    assert_eq!(tc_swept.bytes, 48);

    assert!(home.dir().stat(&cx, &Path::new("proc-macro/modules/keep.wasm").expect("p")).expect("s").is_some(), "bootstrap proc-macro/modules kept");
    assert!(home.dir().stat(&cx, &Path::new("build-script/modules/keep.wasm").expect("p")).expect("s").is_some(), "bootstrap build-script/modules kept");
    assert!(home.dir().stat(&cx, &Path::new("native-work/build-script/jobs/1001").expect("p")).expect("s").is_some(), "live jobserver FIFO kept");
    assert!(home.dir().stat(&cx, &Path::new("toolchain/clang/bin/clang").expect("p")).expect("s").is_some(), "clang kept");
    assert!(home.dir().stat(&cx, &Path::new(blaze_own::text::format(cx.frame(), core::format_args!("toolchain/{}", pinned_hex.as_str())).as_str()).expect("p")).expect("s").is_some(), "pinned manifest kept");
    assert!(home.dir().stat(&cx, &Path::new(blaze_own::text::format(cx.frame(), core::format_args!("toolchain/{}", active_hex.as_str())).as_str()).expect("p")).expect("s").is_some(), "active pack kept");
    assert!(home.dir().stat(&cx, &Path::new(blaze_own::text::format(cx.frame(), core::format_args!("toolchain/{}", stale_hex.as_str())).as_str()).expect("p")).expect("s").is_none(), "stale pack swept");

    // 4. Planted bug control (rule 43): ignoring active toolchain pack set deletes active pack + manifest.
    let planted = sweep_toolchain_packs(&cx, home.dir(), pinned, after_30d, false, AuxSweepPlant::IgnoreActiveToolchain);
    assert_eq!(planted.files, 2, "planted bug must delete pinned manifest + active pack to prove oracle");
}

#[test]
fn gc_aux_size_budget_lru_evicts_oldest_and_preserves_newest_and_live_jobs() {
    use core::time::Duration;
    use bstd::fs::{Content, Durable};

    let io = Io::simulated(SimWorld::new(76, Limits::USUAL));
    let cx = io.cx(BUDGET, TASK_FRAME).expect("root cx");
    let fs = io.need_fs().expect("fs");
    let clock = io.need_clock().expect("clock");
    let home = Home::of(&cx, &fs, Some(crate::store::HomeRoot::UserHome("/h"))).expect("home");
    let put = |rel: &str, bytes: &[u8]| {
        home.dir().publish(&cx, &Path::new(rel).expect("path"), Content::bytes(bytes), Durable::No).expect("publish");
    };

    // Seed 3 age-ordered entries (100 bytes each = 300 bytes total) in each of the 3 capped aux
    // directories, all fresh (< 7 days old), plus a live jobserver FIFO under `native-work/.../jobs`.
    put("build-script/files/dir-old/a.bin", &[1u8; 100]);
    put("native-work/build-script/out/oldkey/a.o", &[2u8; 100]);
    put("run/records/rec-old", &[3u8; 100]);
    clock.sleep(&cx, Duration::from_millis(50)).expect("sleep 1");

    put("build-script/files/dir-mid/b.bin", &[4u8; 100]);
    put("native-work/build-script/out/midkey/b.o", &[5u8; 100]);
    put("run/records/rec-mid", &[6u8; 100]);
    clock.sleep(&cx, Duration::from_millis(50)).expect("sleep 2");

    put("build-script/files/dir-new/c.bin", &[7u8; 100]);
    put("native-work/build-script/out/newkey/c.o", &[8u8; 100]);
    put("run/records/rec-new", &[9u8; 100]);
    put("native-work/build-script/jobs/1001", b"");

    let now_ns = clock.wall().as_ns();
    let probe = FixedPids(&[1001]);
    // Cap = 200 bytes -> 75% low watermark = 150 bytes; 300 bytes > 200 evicts oldest 2 entries
    // (200 bytes) per directory, leaving the newest 100-byte entry (<= 150) and live FIFO intact.
    let caps = AuxCaps { build_script_files: 200, native_work: 200, run_records: 200 };

    // Dry-run plans all 6 evictions without deleting anything.
    let dry = sweep_aux_with_caps(&cx, home.dir(), now_ns, caps, &probe, true, AuxSweepPlant::None);
    assert_eq!(dry.files, 6, "dry-run must plan 2 oldest entries from each of the 3 capped dirs");
    assert_eq!(dry.bytes, 600);
    assert!(home.dir().stat(&cx, &Path::new("run/records/rec-old").expect("p")).expect("s").is_some());

    // Live sweep evicts oldest + mid in all 3 directories and keeps newest + live jobserver FIFO.
    let swept = sweep_aux_with_caps(&cx, home.dir(), now_ns, caps, &probe, false, AuxSweepPlant::None);
    assert_eq!(swept.files, 6);
    assert_eq!(swept.bytes, 600);
    assert!(home.dir().stat(&cx, &Path::new("build-script/files/dir-old").expect("p")).expect("s").is_none());
    assert!(home.dir().stat(&cx, &Path::new("build-script/files/dir-mid").expect("p")).expect("s").is_none());
    assert!(home.dir().stat(&cx, &Path::new("build-script/files/dir-new/c.bin").expect("p")).expect("s").is_some());

    assert!(home.dir().stat(&cx, &Path::new("native-work/build-script/out/oldkey").expect("p")).expect("s").is_none());
    assert!(home.dir().stat(&cx, &Path::new("native-work/build-script/out/midkey").expect("p")).expect("s").is_none());
    assert!(home.dir().stat(&cx, &Path::new("native-work/build-script/out/newkey/c.o").expect("p")).expect("s").is_some());
    assert!(home.dir().stat(&cx, &Path::new("native-work/build-script/jobs/1001").expect("p")).expect("s").is_some(), "live jobserver FIFO must never be LRU-evicted");

    assert!(home.dir().stat(&cx, &Path::new("run/records/rec-old").expect("p")).expect("s").is_none());
    assert!(home.dir().stat(&cx, &Path::new("run/records/rec-mid").expect("p")).expect("s").is_none());
    assert!(home.dir().stat(&cx, &Path::new("run/records/rec-new").expect("p")).expect("s").is_some());
}

#[test]
fn gc_native_work_pid_awareness_sweeps_dead_protects_live_and_fact_shim_with_planted_control() {
    use bstd::fs::{Content, Durable};

    let hex64 = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
    assert_eq!(parse_native_work_pid("0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef-1001-7"), Some(1001));
    assert_eq!(parse_native_work_pid("0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef-2002-0.lock"), Some(2002));
    assert_eq!(parse_native_work_pid("1001-active"), Some(1001));
    assert_eq!(parse_native_work_pid("oldkey"), None);
    assert_eq!(parse_native_work_pid("0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef-0-1"), None);

    let io = Io::simulated(SimWorld::new(78, Limits::USUAL));
    let cx = io.cx(BUDGET, TASK_FRAME).expect("root cx");
    let fs = io.need_fs().expect("fs");
    let clock = io.need_clock().expect("clock");
    let home = Home::of(&cx, &fs, Some(crate::store::HomeRoot::UserHome("/h"))).expect("home");
    let put = |rel: &str, bytes: &[u8]| {
        home.dir().publish(&cx, &Path::new(rel).expect("path"), Content::bytes(bytes), Durable::No).expect("publish");
    };

    // Live PID (1001) native-work run folders/locks + shared fact-shim binary.
    let live_paths = [
        blaze_own::text::format(cx.frame(), core::format_args!("native-work/blaze/out/{hex64}-1001-1/liba.a")),
        blaze_own::text::format(cx.frame(), core::format_args!("native-work/blaze/pkg/{hex64}-1001-1/build.rs")),
        blaze_own::text::format(cx.frame(), core::format_args!("native-work/blaze/deps/{hex64}-1001-1/dep.h")),
        blaze_own::text::format(cx.frame(), core::format_args!("native-work/blaze/facts/{hex64}-1001-1/pins")),
        blaze_own::text::format(cx.frame(), core::format_args!("native-work/blaze/facts/{hex64}-1001-1.lock")),
        blaze_own::text::format(cx.frame(), core::format_args!("native-work/1001-active/tmp.o")),
    ];
    for p in &live_paths {
        put(p.as_str(), &[1u8; 200]);
    }
    let shim_path = blaze_own::text::format(cx.frame(), core::format_args!("native-work/blaze/fact-shim/{hex64}/blaze-fact-shim"));
    put(shim_path.as_str(), &[3u8; 200]);

    // Dead PID (2002) crash debris across all buckets + top-level PID dir.
    let dead_paths = [
        blaze_own::text::format(cx.frame(), core::format_args!("native-work/blaze/out/{hex64}-2002-1/libdead.a")),
        blaze_own::text::format(cx.frame(), core::format_args!("native-work/blaze/pkg/{hex64}-2002-1/build.rs")),
        blaze_own::text::format(cx.frame(), core::format_args!("native-work/blaze/deps/{hex64}-2002-1/dep.h")),
        blaze_own::text::format(cx.frame(), core::format_args!("native-work/blaze/facts/{hex64}-2002-1/pins")),
        blaze_own::text::format(cx.frame(), core::format_args!("native-work/blaze/facts/{hex64}-2002-1.lock")),
        blaze_own::text::format(cx.frame(), core::format_args!("native-work/2002-orphan/tmp.o")),
    ];
    for p in &dead_paths {
        put(p.as_str(), &[2u8; 200]);
    }

    let now_ns = clock.wall().as_ns();
    let probe = FixedPids(&[1001]);
    // Tight 50-byte cap (smaller than every single live entry & fact-shim!) verifies live PIDs
    // and fact-shim are NEVER LRU-evicted, while dead-PID entries are pruned immediately.
    let tight = AuxCaps { build_script_files: 0, native_work: 50, run_records: 0 };

    let immediate = sweep_aux_with_caps(&cx, home.dir(), now_ns, tight, &probe, false, AuxSweepPlant::None);
    assert_eq!(immediate.files, 6, "all 6 dead-PID native-work entries must be swept immediately");
    for p in &dead_paths {
        assert!(home.dir().stat(&cx, &Path::new(p.as_str()).expect("p")).expect("s").is_none(), "dead entry must be gone: {}", p.as_str());
    }
    for p in &live_paths {
        assert!(home.dir().stat(&cx, &Path::new(p.as_str()).expect("p")).expect("s").is_some(), "live PID entry must survive tight cap: {}", p.as_str());
    }
    assert!(home.dir().stat(&cx, &Path::new(shim_path.as_str()).expect("p")).expect("s").is_some(), "fact-shim must never be LRU-evicted");

    // Past 7-day AUX_EXPIRY_NS: live PID entries and fact-shim (< CACHE_EXPIRY_NS) STILL survive.
    let after_7d = now_ns.saturating_add(AUX_EXPIRY_NS).saturating_add(1_000_000_000);
    let week = sweep_aux_with_caps(&cx, home.dir(), after_7d, tight, &probe, false, AuxSweepPlant::None);
    assert_eq!(week.files, 0, "live PID work dirs and fresh fact-shim must survive past 7d");
    for p in &live_paths {
        assert!(home.dir().stat(&cx, &Path::new(p.as_str()).expect("p")).expect("s").is_some(), "live PID entry must survive past 7d: {}", p.as_str());
    }

    // Planted-bug control (rule 43): ignoring PidState::Alive deletes all 6 live-PID entries.
    let planted = sweep_aux_with_caps(&cx, home.dir(), after_7d, tight, &probe, false, AuxSweepPlant::IgnorePidAlive);
    assert_eq!(planted.files, 6, "planted bug control must delete all 6 live-PID entries to prove oracle");
    assert!(home.dir().stat(&cx, &Path::new(shim_path.as_str()).expect("p")).expect("s").is_some(), "fact-shim remains immune to IgnorePidAlive");
}

#[test]
fn gc_aux_bounded_work_cap_limits_removals_and_converges_cleanly() {
    use core::time::Duration;
    use bstd::fs::{Content, Durable};

    let io = Io::simulated(SimWorld::new(79, Limits::USUAL));
    let cx = io.cx(BUDGET, TASK_FRAME).expect("root cx");
    let fs = io.need_fs().expect("fs");
    let clock = io.need_clock().expect("clock");
    let home = Home::of(&cx, &fs, Some(crate::store::HomeRoot::UserHome("/h"))).expect("home");
    let put = |rel: &str, bytes: &[u8]| {
        home.dir().publish(&cx, &Path::new(rel).expect("path"), Content::bytes(bytes), Durable::No).expect("publish");
    };

    let hex64 = "fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210";

    // Seed 30 stale files across build-script/files (12), native-work dead PIDs (8), run/records (10).
    for i in 0..12u32 {
        let rel = blaze_own::text::format(cx.frame(), core::format_args!("build-script/files/stale-{i:02}.bin"));
        put(rel.as_str(), &[1u8; 64]);
    }
    for i in 0..8u32 {
        let rel = blaze_own::text::format(cx.frame(), core::format_args!("native-work/blaze/out/{hex64}-2002-{i}/obj.o"));
        put(rel.as_str(), &[2u8; 64]);
    }
    for i in 0..10u32 {
        let rel = blaze_own::text::format(cx.frame(), core::format_args!("run/records/stale-{i:02}"));
        put(rel.as_str(), &[3u8; 64]);
    }

    // Advance virtual clock so fresh/live files have strictly newer mtime than stale ones.
    clock.sleep(&cx, Duration::from_millis(50)).expect("sleep");
    put("build-script/files/fresh-0.bin", &[9u8; 64]);
    put("build-script/files/fresh-1.bin", &[9u8; 64]);
    let live_work = blaze_own::text::format(cx.frame(), core::format_args!("native-work/blaze/out/{hex64}-1001-0/live.o"));
    put(live_work.as_str(), &[9u8; 64]);
    put("run/records/fresh-0", &[9u8; 64]);
    put("run/records/fresh-1", &[9u8; 64]);

    let now_ns = clock.wall().as_ns();
    let probe = FixedPids(&[1001]);
    // Cap = 200 bytes (75% low watermark = 150 bytes): evicts all 12 old build-script/files and
    // all 10 old run/records while keeping the 2 fresh files (128 bytes <= 150) in each, plus
    // sweeps all 8 dead-PID native-work dirs while keeping the live PID dir intact.
    let limits = AuxLimits {
        caps: AuxCaps { build_script_files: 200, native_work: 200, run_records: 200 },
        max_ops: 8,
        max_visits: 1024,
    };

    // Each bounded sweep must remove at most `max_ops` files and never error, converging cleanly
    // across passes until all 30 stale files are gone.
    let mut total_removed = 0u32;
    let mut passes = 0u32;
    for _ in 0..32u32 {
        let step = sweep_aux_with_limits(&cx, home.dir(), now_ns, limits, &probe, false, AuxSweepPlant::None);
        assert!(usize::try_from(step.files).unwrap_or(usize::MAX) <= limits.max_ops, "sweep exceeded max_ops cap: {step:?}");
        if step.files == 0 {
            break;
        }
        total_removed = total_removed.saturating_add(step.files);
        passes += 1;
    }
    assert!(passes >= 4, "max_ops=8 must split 30 stale files across multiple bounded passes (passes={passes})");
    assert_eq!(total_removed, 30, "bounded sweeps must converge to remove all 30 stale files");

    // All 5 fresh/live files must remain completely intact.
    for kept in [
        "build-script/files/fresh-0.bin",
        "build-script/files/fresh-1.bin",
        live_work.as_str(),
        "run/records/fresh-0",
        "run/records/fresh-1",
    ] {
        assert!(home.dir().stat(&cx, &Path::new(kept).expect("p")).expect("s").is_some(), "fresh/live entry must be preserved: {kept}");
    }

    // Tight `max_visits` budget during tree measurement must terminate cleanly without errors.
    let tiny_visit = AuxLimits {
        caps: AuxCaps { build_script_files: 10, native_work: 10, run_records: 10 },
        max_ops: 4,
        max_visits: 1,
    };
    let bounded = sweep_aux_with_limits(&cx, home.dir(), now_ns, tiny_visit, &probe, false, AuxSweepPlant::None);
    assert!(usize::try_from(bounded.files).unwrap_or(usize::MAX) <= tiny_visit.max_ops);
    assert!(home.dir().stat(&cx, &Path::new(live_work.as_str()).expect("p")).expect("s").is_some(), "live PID entry preserved under tiny caps/visits");
}

#[test]
fn unlimited_budget_preserves_unexpired_build_script_files() {
    let io = Io::simulated(SimWorld::new(77, Limits::USUAL));
    let cx = io.cx(BUDGET, TASK_FRAME).expect("root cx");
    let fs = io.need_fs().expect("fs");
    let clock = io.need_clock().expect("clock");
    let home = Home::of(&cx, &fs, Some(crate::store::HomeRoot::UserHome("/h"))).expect("home");

    let put = |rel: &str, bytes: &[u8]| {
        home.dir().publish(&cx, &Path::new(rel).expect("path"), Content::bytes(bytes), Durable::No).expect("publish");
    };
    put("build-script/files/fresh-lib.a", &[7u8; 256]);
    put("sources/fresh-src.bin", &[8u8; 256]);
    put("proc-macro/compiled/fresh-pm.cwasm", &[9u8; 256]);

    let now_ns = clock.wall().as_ns();
    let probe = FixedPids(&[]);
    // `cap_bytes == u64::MAX` (`BLAZE_STORE_MAX_GB=0`): no byte-cap eviction of unexpired files.
    let res = sweep_aux_for_budget_in_home(&cx, home.dir(), None, now_ns, u64::MAX, &probe, false, AuxSweepPlant::None);
    assert_eq!(res.files, 0, "unlimited budget must not evict unexpired aux cache files: {res:?}");
    for kept in [
        "build-script/files/fresh-lib.a",
        "sources/fresh-src.bin",
        "proc-macro/compiled/fresh-pm.cwasm",
    ] {
        assert!(home.dir().stat(&cx, &Path::new(kept).expect("p")).expect("s").is_some(), "kept: {kept}");
    }
}

/// An edge variable the command's `Env` may not read is an error naming it (main.rs
/// `env_var`), never read as unset: before, a narrowed `Env` gave the default budget. The
/// cause removed (the variable allowed again), the same read answers its value.
#[test]
fn a_variable_the_env_may_not_read_is_an_error_never_unset() {
    let vars = bstd::env::Vars::from_pairs_in(&[(super::ENV_MAX_GB, "3")], blaze_own::testing::heap().shared());
    let whole = bstd::env::Env::from_vars(vars);
    assert_eq!(super::budget_from_env(Some(&whole)).expect("an allowed read"), Some(3 << 30));
    assert_eq!(super::budget_from_env(None).expect("no grant"), None);
    let home = bstd::env::VarName::new("HOME").expect("a name");
    let narrowed = whole.only(core::slice::from_ref(&home));
    match super::budget_from_env(Some(&narrowed)) {
        Err(CliError::EnvNotAllowed(why)) => assert_eq!(why.name.as_str(), super::ENV_MAX_BYTES, "the first variable read is named"),
        other => panic!("a narrowed Env must refuse the budget's variables, got {other:?}"),
    }
    match crate::env_var(Some(&whole), "NOT=A NAME") {
        Err(CliError::EnvName(_)) => {}
        other => panic!("a name that is no variable's must be refused, got {other:?}"),
    }
}

/// Causal test (Rule 23, Rule 43): while a live `blaze` / `blaze jit-exec` process holds a
/// session lease under `store/locks/`, GC MUST NEVER unlink retired plain-store segments or
/// recently-written `run/records/` / `build-script/files/` records (even past `GRACE_NS` and
/// over byte caps), MUST reap dead-PID lease files, and MUST immediately reclaim expired
/// unreferenced records once the live session lease drops.
#[test]
fn gc_session_lease_pins_live_store_and_aux_records_and_reclaims_after_release() {
    use core::time::Duration;
    use blaze_cas::plain::GRACE_NS;

    assert_eq!(parse_session_lease(b"pid=1001\nopened_ns=42000\n"), Some((1001, 42_000)));
    assert_eq!(parse_session_lease(b"pid=0\nopened_ns=42000\n"), None);
    assert_eq!(parse_session_lease(b"pid=1001\n"), None);

    let io = Io::simulated(SimWorld::new(81, Limits::USUAL));
    let cx = io.cx(BUDGET, TASK_FRAME).expect("root cx");
    let fs = io.need_fs().expect("fs");
    let host = io.need_host().expect("host");
    let clock = io.need_clock().expect("clock");
    let mut rng = io.need_rng().expect("rng");
    let out = io.need_out().expect("out");
    let err = io.need_err().expect("err");
    let heap = blaze_own::testing::heap();

    let home = Home::of(&cx, &fs, Some(crate::store::HomeRoot::UserHome("/h"))).expect("home");
    let put = |rel: &str, bytes: &[u8]| {
        home.dir().publish(&cx, &Path::new(rel).expect("path"), Content::bytes(bytes), Durable::No).expect("publish");
    };

    // 1. Seed ancient aux entries (> 10 minutes older than the live session).
    put("run/records/ancient-stale", &[1u8; 200]);
    put("build-script/files/ancient.a", &[2u8; 200]);
    clock.sleep(&cx, Duration::from_nanos(ACTIVE_SESSION_GRACE_NS + 60_000_000_000)).expect("sleep ancient");

    // 2. Seed 6 small unleased segments in the plain store (so tier-0 compaction retires them)
    //    plus 1 rooted live record.
    {
        let lent = home.open_store(&Settings::default(), Facts { boot: Some(1), nonce: 10 }, heap.alloc()).expect("open seed");
        let live_k = key(900);
        let live_bytes = payload(900, 1024);
        lent.put(&live_k, Namespace::LOCAL, TEST_TAG, &live_bytes).expect("put live");
        lent.root_for("ans.live", &[live_k], ROOT_LIFE_NS).expect("root live");
        lent.release_lease();
        lent.commit().expect("commit live");
        for i in 0..6u32 {
            let k = key(910 + i);
            let b = payload(910 + i, 1024);
            lent.put(&k, Namespace::LOCAL, TEST_TAG, &b).expect("put seg");
            lent.release_lease();
            lent.commit().expect("commit seg");
        }
    }

    // 3. Acquire a live session lease (PID 1001) and a dead crashed process lease (PID 2002).
    let live_opened_ns = clock.wall().as_ns();
    let mut live_lease = acquire_session_lease(&cx, home.dir(), None, 1001, 0xaa, live_opened_ns, heap.alloc()).expect("live lease");
    let dead_lease = acquire_session_lease(&cx, home.dir(), None, 2002, 0xbb, live_opened_ns, heap.alloc()).expect("dead lease");
    let dead_rel = blaze_own::text::format(cx.frame(), core::format_args!("{}", dead_lease.rel_path()));

    // Write freshly materialized JIT records while live PID 1001 is warming up.
    put("store/extents/ecff0416", &[7u8; 200]);
    put("build-script/files/df4ad3a3.a", &[8u8; 200]);

    let probe = FixedPids(&[1001]);

    // 4. First GC compacts the 6 tier-0 segments into 1 merged segment (retiring the 6 originals),
    //    reaps dead PID 2002's lease, and keeps live PID 1001's lease intact.
    let pass1 = run_with_probe(
        &cx,
        &fs,
        &host,
        &clock,
        &mut rng,
        Some(crate::store::HomeRoot::UserHome("/h")),
        GcOpts { max_store_bytes: None, dry_run: false, all_formats: false, background: true },
        &probe,
        &out,
        &err,
        heap,
    )
    .expect("gc pass 1");
    assert_eq!(pass1.files_unlinked, 0, "freshly retired segments must not unlink on pass 1");
    assert!(home.dir().stat(&cx, &Path::new(dead_rel.as_str()).expect("p")).expect("s").is_none(), "dead-PID lease must be reaped");
    assert!(home.dir().stat(&cx, &Path::new(live_lease.rel_path()).expect("p")).expect("s").is_some(), "live-PID lease must survive");

    // 5. Advance past `GRACE_NS` (90s) while live PID 1001 STILL holds its session lease:
    //    GC MUST NOT unlink retired store segments and MUST NOT LRU-evict freshly written aux records!
    clock.sleep(&cx, Duration::from_nanos(GRACE_NS + 30_000_000_000)).expect("sleep past grace");
    let now_live = clock.wall().as_ns();
    let sessions = scan_session_leases(&cx, home.dir(), None, &probe, true);
    assert_eq!(sessions.live_count, 1, "live session 1001 must be detected");
    assert!(sessions.pin_cutoff_ns(now_live).is_some_and(|c| c <= live_opened_ns));

    let pass2 = run_with_probe(
        &cx,
        &fs,
        &host,
        &clock,
        &mut rng,
        Some(crate::store::HomeRoot::UserHome("/h")),
        GcOpts { max_store_bytes: None, dry_run: false, all_formats: false, background: true },
        &probe,
        &out,
        &err,
        heap,
    )
    .expect("gc pass 2 while pinned");
    assert_eq!(pass2.files_unlinked, 0, "active session lease MUST prevent unlinking retired segments past GRACE_NS: {pass2:?}");

    // Tight 50-byte aux cap while live PID 1001 holds its lease: ancient entries (>10m before
    // session) evict cleanly, while freshly written JIT/build-script records STAY PROTECTED!
    let tight = AuxCaps { build_script_files: 50, native_work: 0, run_records: 50 };
    let aux_pinned = sweep_aux_with_caps(&cx, home.dir(), now_live, tight, &probe, false, AuxSweepPlant::None);
    assert_eq!(aux_pinned.files, 2, "only the 2 ancient pre-session entries should evict under tight cap: {aux_pinned:?}");
    assert!(home.dir().stat(&cx, &Path::new("run/records/ancient-stale").expect("p")).expect("s").is_none());
    assert!(home.dir().stat(&cx, &Path::new("build-script/files/ancient.a").expect("p")).expect("s").is_none());
    assert!(home.dir().stat(&cx, &Path::new("store/extents/ecff0416").expect("p")).expect("s").is_some(), "active JIT record must survive GC");
    assert!(home.dir().stat(&cx, &Path::new("build-script/files/df4ad3a3.a").expect("p")).expect("s").is_some(), "active build-script record must survive GC");

    // 6. Planted-bug control (Rule 43): ignoring session leases deletes the active JIT records!
    let planted_dry = sweep_aux_with_caps(&cx, home.dir(), now_live, tight, &probe, true, AuxSweepPlant::IgnoreSessionLease);
    assert_eq!(planted_dry.files, 2, "planted IgnoreSessionLease must flag both active records for deletion");

    // 7. Release live PID 1001's session lease -> GC immediately unlinks retired segments & over-cap aux files!
    live_lease.release(&cx, home.dir());
    // A partial lease must pin even ancient files, regardless of its apparent PID or mtime.
    let malformed = "store/locks/session-2002-cc.lease";
    put(malformed, b"pid=2002\n");
    let incomplete = scan_session_leases(&cx, home.dir(), None, &probe, false);
    assert_eq!(incomplete.pin_cutoff_ns(now_live), Some(0));
    home.dir().remove(&cx, &Path::new(malformed).expect("lease path"), Durable::No).expect("remove partial lease");
    let pass3 = run_with_probe(
        &cx,
        &fs,
        &host,
        &clock,
        &mut rng,
        Some(crate::store::HomeRoot::UserHome("/h")),
        GcOpts { max_store_bytes: None, dry_run: false, all_formats: false, background: true },
        &probe,
        &out,
        &err,
        heap,
    )
    .expect("gc pass 3 after release");
    assert!(pass3.files_unlinked >= 5, "dropping session lease must unblock unlinking retired segments: {pass3:?}");
    let aux_after = sweep_aux_with_caps(&cx, home.dir(), clock.wall().as_ns(), tight, &probe, false, AuxSweepPlant::None);
    assert_eq!(aux_after.files, 2, "dropping session lease must unblock over-cap aux LRU eviction: {aux_after:?}");
}

/// The `v2/runs/` sweep's DST (rule 43, the change of c9159d8762 to what it deletes):
/// `sweep_runs_in`, the sweep's whole decision core, run over a model home whose runs start,
/// write their `.meta`, end and crash between gcs and between the sweep's own reads, with
/// listings, stats, reads and removes failing and the pid probe answering unknown.
mod runs_dst {
    use core::cell::RefCell;
    use core::fmt;

    use blaze_sim::{Broken, Config, Tape};
    use bstd::io::Io;
    use bstd::mem::{Frame, TASK_FRAME};
    use bstd::test::BUDGET;

    use super::super::{
        AUX_EXPIRY_NS, AuxLimits, AuxSweepCtx, AuxSweepPlant, BUILDS_KEEP_MOST, ORPHAN_GRACE_NS, PidProbe, PidState, RunsFile, RunsFolder,
        RunsPlant, Seen, Stamp, VIEWER_DEAD_GRACE_NS, sweep_runs_in,
    };

    const SECOND: u64 = 1_000_000_000;
    const DAY: u64 = 86_400 * SECOND;
    /// Run `i`'s process id is `FIRST_PID + i`.
    const FIRST_PID: u32 = 1000;
    /// How far the clock moves in one step: a live run writes its ring at each.
    const STEPS: [u64; 6] = [SECOND, 30 * SECOND, 120 * SECOND, 1200 * SECOND, 7200 * SECOND, 3 * DAY];

    /// One run of the model home: its process and what it wrote under `v2/runs/` as `r<i>.*`.
    #[derive(Clone, Copy, Debug)]
    struct Run {
        live: bool,
        /// The `.telem` ring's modified stamp: written first, and again at each step while live.
        telem: Option<u64>,
        /// The `.meta`'s modified stamp, and whether it holds a `pid=` line.
        meta: Option<(u64, bool)>,
        /// The `.build.json` summary's modified stamp, written when the run ends cleanly.
        build: Option<u64>,
    }

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    enum Part {
        Telem,
        Meta,
        Build,
    }

    impl Part {
        const ALL: [(Part, &'static str); 3] = [(Part::Telem, "telem"), (Part::Meta, "meta"), (Part::Build, "build.json")];
    }

    /// `r<i>.<part>` as the run and the part, or `None` for any other name.
    fn parse(name: &str) -> Option<(usize, Part)> {
        let (stem, ext) = name.split_once('.')?;
        let part = Part::ALL.iter().find(|(_, suffix)| *suffix == ext)?.0;
        Some((stem.strip_prefix('r')?.parse().ok()?, part))
    }

    /// The reference model: the runs of a home, the virtual clock, and whether a viewer holds
    /// its lock (it changes only between gcs: the sweep reads it once, at its start).
    struct Home {
        now_ns: u64,
        viewer: bool,
        runs: Vec<Run>,
    }

    impl Home {
        /// A home holding old finished runs of every age up to ten days, some of whose files
        /// are gone, many with summaries (more than `BUILDS_KEEP_MOST`, so they are ranked).
        fn seeded(tape: &Tape) -> Home {
            let now_ns = 30 * DAY;
            let mut runs = Vec::new();
            for _ in 0..tape.below(100, "old finished runs") {
                let ended = now_ns - tape.below(10 * DAY, "how long ago it ended");
                let meta = tape.coin("its .meta is there").then(|| (ended, !tape.one_in(6, "the old .meta has no pid line")));
                runs.push(Run {
                    live: false,
                    telem: tape.coin("its ring is there").then_some(ended),
                    meta,
                    build: tape.coin("its summary is there").then_some(ended),
                });
            }
            Home { now_ns, viewer: tape.coin("a viewer at the start"), runs }
        }

        fn at(&self, run: usize, part: Part) -> Option<u64> {
            let run = self.runs.get(run)?;
            match part {
                Part::Telem => run.telem,
                Part::Meta => run.meta.map(|(at, _)| at),
                Part::Build => run.build,
            }
        }

        fn remove(&mut self, run: usize, part: Part) {
            if let Some(run) = self.runs.get_mut(run) {
                match part {
                    Part::Telem => run.telem = None,
                    Part::Meta => run.meta = None,
                    Part::Build => run.build = None,
                }
            }
        }

        fn live(&self, pick: impl Fn(&Run) -> bool) -> Vec<usize> {
            (0..self.runs.len()).filter(|&i| self.runs[i].live && pick(&self.runs[i])).collect()
        }

        /// A run starts (its ring first, its `.meta` now or later), writes its `.meta`, or ends
        /// (with its summary, or by a crash with none).
        fn event(&mut self, tape: &Tape) {
            let now = self.now_ns;
            match tape.below(3, "which run event") {
                0 => {
                    let meta = tape.coin("the run writes its .meta at once").then(|| (now, !tape.one_in(6, "the .meta has no pid line")));
                    self.runs.push(Run { live: true, telem: Some(now), meta, build: None });
                }
                1 => {
                    let waiting = self.live(|run| run.meta.is_none());
                    if let Some(&run) = tape.pick(&waiting, "the run writing its .meta") {
                        self.runs[run].meta = Some((now, !tape.one_in(6, "the late .meta has no pid line")));
                    }
                }
                _ => {
                    let live = self.live(|_| true);
                    if let Some(&run) = tape.pick(&live, "the run ending") {
                        self.runs[run].live = false;
                        if tape.coin("it ends with a summary") {
                            self.runs[run].build = Some(now);
                        }
                    }
                }
            }
        }

        /// The clock moves `by`; each live run writes its ring meanwhile.
        fn advance(&mut self, by: u64) {
            self.now_ns += by;
            let now = self.now_ns;
            for run in self.runs.iter_mut().filter(|run| run.live) {
                run.telem = Some(now);
            }
        }
    }

    /// What the oracle saw broken.
    #[derive(Debug)]
    enum RunsBroken {
        /// A file of a run whose process is alive was removed.
        LiveRemoved { file: String },
        /// An entry one of whose reads failed in this sweep was removed.
        UnreadRemoved { file: String },
        /// A dead or unowned run's file was removed younger than its keep age: 0 for a known dead
        /// owner with no viewer, `VIEWER_DEAD_GRACE_NS` with one, `ORPHAN_GRACE_NS` for an owner
        /// no `pid=` names.
        YoungRemoved { file: String, age_ns: u64, keep_ns: u64 },
        /// A file the model has no rule to remove (the viewer's lock, a summary neither expired
        /// nor ranked past the newest `BUILDS_KEEP_MOST`).
        NotRemovable { file: String },
        /// The sweep's unread count is not the number of its calls that failed.
        UnreadUncounted { failed: u32, counted: u32 },
        /// The sweep made more calls than its listing bounds.
        Unbounded { calls: u32, listed: u32 },
    }

    impl fmt::Display for RunsBroken {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            match self {
                RunsBroken::LiveRemoved { file } => write!(f, "`{file}` of a live run was removed"),
                RunsBroken::UnreadRemoved { file } => write!(f, "`{file}` was removed in the sweep that failed to read it"),
                RunsBroken::YoungRemoved { file, age_ns, keep_ns } => write!(f, "`{file}` was removed at {age_ns} ns old, under its keep age {keep_ns} ns"),
                RunsBroken::NotRemovable { file } => write!(f, "`{file}` was removed, which nothing makes removable"),
                RunsBroken::UnreadUncounted { failed, counted } => write!(f, "{failed} call(s) failed and the sweep counted {counted} unread"),
                RunsBroken::Unbounded { calls, listed } => write!(f, "{calls} calls for a listing of {listed} files"),
            }
        }
    }

    blaze_sim::plants! {
        impl RunsPlant breaks RunsBroken {
            None,
            FailedStatIsEpoch => RunsBroken::UnreadRemoved { .. } | RunsBroken::LiveRemoved { .. },
            UnknownOwnerIsDead => RunsBroken::LiveRemoved { .. } | RunsBroken::YoungRemoved { .. },
            UnreadNotCounted => RunsBroken::UnreadUncounted { .. },
        }
    }

    /// What one sweep did to the model, beside it.
    #[derive(Default)]
    struct Log {
        calls: u32,
        listed: u32,
        failed: u32,
        /// The entries a read of which failed: the run, and whether it is its summary (else its
        /// `.telem`/`.meta` pair).
        unread: Vec<(usize, bool)>,
        broken: Option<RunsBroken>,
    }

    /// The model home as the sweep's folder: each call may first let a run move, then fail.
    struct Folder<'a> {
        tape: &'a Tape,
        home: &'a RefCell<Home>,
        log: RefCell<Log>,
    }

    impl Folder<'_> {
        /// One call of the sweep: a run may start, write its `.meta` or end before it answers.
        fn moves(&self) {
            self.log.borrow_mut().calls += 1;
            if self.tape.one_in(4, "a run moves during the sweep") {
                self.home.borrow_mut().event(self.tape);
            }
        }

        /// Whether this call fails; a failed read marks its entry unread.
        fn fails(&self, run: usize, part: Part, read: bool) -> bool {
            if !self.tape.one_in(6, "the call fails") {
                return false;
            }
            let mut log = self.log.borrow_mut();
            log.failed += 1;
            if read {
                log.unread.push((run, part == Part::Build));
            }
            true
        }

        /// The first invariant the removal of `name` breaks, judged on the model as it is now.
        fn judge(&self, name: &str) -> Option<RunsBroken> {
            let file = || name.to_owned();
            let home = self.home.borrow();
            let log = self.log.borrow();
            let Some((run, part)) = parse(name) else { return Some(RunsBroken::NotRemovable { file: file() }) };
            let Some(r) = home.runs.get(run) else { return Some(RunsBroken::NotRemovable { file: file() }) };
            match part {
                Part::Telem | Part::Meta => {
                    if r.live {
                        return Some(RunsBroken::LiveRemoved { file: file() });
                    }
                    if log.unread.contains(&(run, false)) {
                        return Some(RunsBroken::UnreadRemoved { file: file() });
                    }
                    let newest = r.telem.into_iter().chain(r.meta.map(|(at, _)| at)).max()?;
                    let age_ns = home.now_ns.saturating_sub(newest);
                    let keep_ns = match r.meta {
                        Some((_, true)) if home.viewer => VIEWER_DEAD_GRACE_NS,
                        Some((_, true)) => 0,
                        Some((_, false)) | None => ORPHAN_GRACE_NS,
                    };
                    (age_ns < keep_ns).then(|| RunsBroken::YoungRemoved { file: file(), age_ns, keep_ns })
                }
                Part::Build => {
                    if log.unread.contains(&(run, true)) {
                        return Some(RunsBroken::UnreadRemoved { file: file() });
                    }
                    let at = r.build?;
                    if home.now_ns.saturating_sub(at) >= AUX_EXPIRY_NS {
                        return None;
                    }
                    let newer = home.runs.iter().enumerate().filter(|&(j, other)| j != run && other.build.is_some_and(|b| b >= at)).count();
                    (newer < BUILDS_KEEP_MOST).then(|| RunsBroken::NotRemovable { file: file() })
                }
            }
        }
    }

    impl RunsFolder for Folder<'_> {
        fn files<'f>(&self, frame: &'f Frame) -> Seen<blaze_run::guarded::GuardedVec<'f, RunsFile<'f>>> {
            self.moves();
            if self.tape.one_in(6, "the listing fails") {
                self.log.borrow_mut().failed += 1;
                return Seen::Failed;
            }
            let home = self.home.borrow();
            let mut files = blaze_run::guarded::GuardedVec::new_in(frame.arena().alloc());
            files.push(RunsFile { name: blaze_own::text::format(frame, core::format_args!("{}", blaze_launch::telemetry::VIEWER_LOCK_LEAF)), len: 0 });
            for run in 0..home.runs.len() {
                for (part, suffix) in Part::ALL {
                    if home.at(run, part).is_some() {
                        files.push(RunsFile { name: blaze_own::text::format(frame, core::format_args!("r{run}.{suffix}")), len: 16 });
                    }
                }
            }
            self.log.borrow_mut().listed = u32::try_from(files.len()).unwrap_or(u32::MAX);
            Seen::Got(files)
        }

        fn stamp(&self, name: &str) -> Seen<Stamp> {
            self.moves();
            let Some((run, part)) = parse(name) else { return Seen::Gone };
            let Some(at) = self.home.borrow().at(run, part) else { return Seen::Gone };
            if self.fails(run, part, true) {
                return Seen::Failed;
            }
            Seen::Got(Stamp { modified_ns: at, len: 16 })
        }

        fn read_pid(&self, name: &str) -> Seen<Option<u32>> {
            self.moves();
            let Some((run, Part::Meta)) = parse(name) else { return Seen::Gone };
            let Some((_, has_pid)) = self.home.borrow().runs.get(run).and_then(|r| r.meta) else { return Seen::Gone };
            if self.fails(run, Part::Meta, true) {
                return Seen::Failed;
            }
            Seen::Got(has_pid.then(|| FIRST_PID + u32::try_from(run).unwrap_or(0)))
        }

        fn remove(&self, name: &str) -> bool {
            self.moves();
            if let Some(broken) = self.judge(name) {
                self.log.borrow_mut().broken.get_or_insert(broken);
            }
            let Some((run, part)) = parse(name) else { return false };
            if self.fails(run, part, false) {
                return false;
            }
            self.home.borrow_mut().remove(run, part);
            true
        }
    }

    /// The model's processes: a run's pid is alive while the run is; one probe in eight
    /// answers unknown (`kill` failing otherwise than `ESRCH`/`EPERM`).
    struct Probe<'a> {
        tape: &'a Tape,
        home: &'a RefCell<Home>,
    }

    impl PidProbe for Probe<'_> {
        fn probe(&self, pid: u32) -> PidState {
            if self.tape.one_in(8, "the probe answers unknown") {
                return PidState::Unknown;
            }
            let run = usize::try_from(pid.saturating_sub(FIRST_PID)).unwrap_or(usize::MAX);
            match self.home.borrow().runs.get(run) {
                Some(run) if run.live => PidState::Alive,
                Some(_) | None => PidState::Dead,
            }
        }
    }

    /// One gc of the home's `v2/runs/` at the model's clock, judged.
    fn gc(tape: &Tape, frame: &Frame, home: &RefCell<Home>, plant: RunsPlant) -> Result<(), Broken<RunsBroken>> {
        let (now_ns, viewer) = {
            let home = home.borrow();
            (home.now_ns, home.viewer)
        };
        let folder = Folder { tape, home, log: RefCell::new(Log::default()) };
        let probe = Probe { tape, home };
        let mut ctx = AuxSweepCtx::new(now_ns, AuxLimits::DEFAULT, 0, 0, None, false, AuxSweepPlant::None);
        sweep_runs_in(frame, &folder, &probe, viewer, &mut ctx, plant);
        let log = folder.log.into_inner();
        if let Some(broken) = log.broken {
            return Err(Broken::Oracle(broken));
        }
        if ctx.summary.unread != log.failed {
            return Err(Broken::Oracle(RunsBroken::UnreadUncounted { failed: log.failed, counted: ctx.summary.unread }));
        }
        // Per listed file at most a stamp, a second stamp and a read (its `.meta`) and two
        // removes; and the listing itself.
        if log.calls > 5 * log.listed + 1 {
            return Err(Broken::Oracle(RunsBroken::Unbounded { calls: log.calls, listed: log.listed }));
        }
        Ok(())
    }

    /// A home's life: runs starting, writing their `.meta`, ending and crashing, the clock
    /// moving, a viewer coming and going, gcs between, and a last gc.
    fn life(tape: &Tape, plant: RunsPlant) -> Result<(), Broken<RunsBroken>> {
        let io = Io::sim(tape.next_u64("the world's seed"));
        let cx = io.cx(BUDGET, TASK_FRAME).map_err(|error| Broken::Harness(format!("a root context: {error:?}")))?;
        let home = RefCell::new(Home::seeded(tape));
        for _ in 0..tape.range(4..40, "steps") {
            match tape.below(6, "the next step") {
                0 | 1 => home.borrow_mut().event(tape),
                2 => {
                    let by = tape.pick(&STEPS, "how far the clock moves").copied().unwrap_or(SECOND);
                    home.borrow_mut().advance(by + tape.below(SECOND, "and a part of a second"));
                }
                3 => {
                    let mut home = home.borrow_mut();
                    home.viewer = !home.viewer;
                }
                _ => gc(tape, cx.frame(), &home, plant)?,
            }
        }
        gc(tape, cx.frame(), &home, plant)
    }

    /// The invariant: a gc of `v2/runs/` interleaved with runs starting, writing their
    /// `.meta`, ending and crashing, under failing listings, stats, reads and removes and pid
    /// probes answering unknown, never removes a live run's file; removes a dead or unowned
    /// run's file only past its keep age, and a summary only expired or ranked past the newest
    /// `BUILDS_KEEP_MOST`; never removes an entry in the sweep that failed to read it, and counts
    /// each failed call once in `AuxSummary::unread`; and ends within five calls per listed file.
    /// The controls (`RunsPlant`): a failed stat judged as modified at 0 (`runs_stamp`, the
    /// line before c9159d8762), an owner not known alive judged dead (`runs_should_sweep`), and
    /// an unread entry not counted (`runs_unread`).
    ///
    /// Expected: `test gc::tests::runs_dst::a_gc_never_removes_a_live_or_unread_run_entry ... ok`
    #[test]
    fn a_gc_never_removes_a_live_or_unread_run_entry() {
        blaze_sim::check(Config::cases(96), |tape| life(tape, RunsPlant::None));
    }

    #[test]
    fn the_oracle_catches_runs_plant_bugs() {
        blaze_sim::controls(Config::cases(96), life);
    }
}
