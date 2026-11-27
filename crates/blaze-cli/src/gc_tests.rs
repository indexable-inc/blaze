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
    AUX_EXPIRY_NS, AuxCaps, AuxLimits, AuxSweepPlant, CACHE_EXPIRY_NS, DEFAULT_BUDGET, GcError, GcOpts,
    ORPHAN_GRACE_NS, PidProbe, PidState, VIEWER_DEAD_GRACE_NS, parse_args, parse_budget_values,
    parse_hex_32, parse_meta_pid, parse_native_work_pid, parse_pid_prefix, run_with, should_sweep_run,
    sweep_aux_for_budget, sweep_aux_with, sweep_aux_with_caps, sweep_aux_with_limits, sweep_toolchain_packs, try_acquire_gc_lock,
};
use crate::CliError;
use crate::store::plain_place::{Facts, STORE_DIR, STORE_ROOT};
use crate::store::Home;

const TEST_TAG: Tag = Tag(1);

fn key(n: u32) -> CasKey {
    CasKey(ContentId::of("blaze cli gc test key", &n.to_le_bytes()))
}

fn payload(n: u32, size: usize) -> blaze_own::Vec<u8, blaze_own::Alloc<'static>> {
    let mut out = blaze_own::Vec::with_capacity_in(size, blaze_own::testing::heap().alloc());
    for i in 0..size {
        out.push(u8::try_from((usize::try_from(n).unwrap_or(0).wrapping_mul(29).wrapping_add(i)) & 0xff).unwrap_or(0));
    }
    out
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
    assert!(matches!(parse_args(["--unknown"].into_iter()), Err(CliError::Usage(_))));
    assert!(matches!(parse_args(["--max-gb", "abc"].into_iter()), Err(CliError::Gc(GcError::InvalidBudget { .. }))));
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

    let home = Home::of(&cx, &fs, Some("/h")).expect("home");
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

    // Seed CACHEDIR.TAG, an old-format folder `f5s2`, and legacy format-4 files in `v2/store/`.
    let tag_path = Path::new(STORE_ROOT).expect("root").join(&Path::new(CACHEDIR_TAG).expect("tag"));
    home.dir().publish(&cx, &tag_path, Content::bytes(CACHEDIR_SIGNATURE), Durable::No).expect("tag");
    let f5s2_head = Path::new("v2/store/f5s2/head").expect("f5s2 head");
    home.dir().publish(&cx, &f5s2_head, Content::bytes(b"old-format-head"), Durable::No).expect("f5s2");
    let legacy_seg = Path::new("v2/store/seg-0000000000000001").expect("legacy seg");
    home.dir().publish(&cx, &legacy_seg, Content::bytes(b"legacy-v4-seg"), Durable::No).expect("legacy");

    // 1. Dry-run: reports evictions and old formats, mutates NOTHING!
    let dry = run_with(
        &cx,
        &fs,
        &host,
        &clock,
        &mut rng,
        Some("/h"),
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
        Some("/h"),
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
        Some("/h"),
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

    let home = Home::of(&cx, &fs, Some("/h")).expect("home");
    // Hold the exclusive GC lock as if another background GC is already running.
    let held = try_acquire_gc_lock(&cx, home.dir()).expect("acquire").expect("lock free");

    // Second background GC sees the lock contended and exits cleanly without blocking!
    let second = run_with(
        &cx,
        &fs,
        &host,
        &clock,
        &mut rng,
        Some("/h"),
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
        Some("/h"),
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
        Some("/h"),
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
    let home = Home::of(&cx, &fs, Some("/h")).expect("home");
    let now_ns = clock.wall().as_ns();

    let put = |rel: &str, bytes: &[u8]| {
        home.dir().publish(&cx, &Path::new(rel).expect("path"), Content::bytes(bytes), Durable::No).expect("publish");
    };
    put("v2/runs/live-1111.telem", &[1u8; 64]);
    put("v2/runs/live-1111.meta", b"pid=1001\npackage=live\n");
    put("v2/runs/dead-2222.telem", &[2u8; 128]);
    put("v2/runs/dead-2222.meta", b"pid=2002\npackage=dead\n");
    put("v2/runs/orphan-3333.telem", &[3u8; 32]);
    put("v2/test/tmp/1001-100/0/a.txt", b"live");
    put("v2/test/tmp/2002-100/0/b.txt", b"dead-test");
    put("v2/run/records/oldrecord", &[9u8; 40]);

    let probe = FixedPids(&[1001]);

    // 1. Dry-run reports dead run + dead test tmp without deleting anything.
    let dry = sweep_aux_with(&cx, home.dir(), now_ns, &probe, true, AuxSweepPlant::None);
    assert_eq!(dry.files, 3, "dead .telem + dead .meta + dead test tmp file");
    assert!(home.dir().stat(&cx, &Path::new("v2/runs/dead-2222.telem").expect("p")).expect("s").is_some());

    // 2. Real sweep removes dead run + dead test tmp, keeps live run, live test tmp, fresh orphan, fresh record.
    let gone = sweep_aux_with(&cx, home.dir(), now_ns, &probe, false, AuxSweepPlant::None);
    assert_eq!(gone.files, 3);
    assert!(home.dir().stat(&cx, &Path::new("v2/runs/live-1111.telem").expect("p")).expect("s").is_some(), "live telem kept");
    assert!(home.dir().stat(&cx, &Path::new("v2/runs/live-1111.meta").expect("p")).expect("s").is_some(), "live meta kept");
    assert!(home.dir().stat(&cx, &Path::new("v2/runs/dead-2222.telem").expect("p")).expect("s").is_none(), "dead telem swept");
    assert!(home.dir().stat(&cx, &Path::new("v2/runs/dead-2222.meta").expect("p")).expect("s").is_none(), "dead meta swept");
    assert!(home.dir().stat(&cx, &Path::new("v2/runs/orphan-3333.telem").expect("p")).expect("s").is_some(), "fresh orphan kept within grace");
    assert!(home.dir().stat(&cx, &Path::new("v2/test/tmp/1001-100/0/a.txt").expect("p")).expect("s").is_some(), "live test tmp kept");
    assert!(home.dir().stat(&cx, &Path::new("v2/test/tmp/2002-100").expect("p")).expect("s").is_none(), "dead test tmp dir swept");
    assert!(home.dir().stat(&cx, &Path::new("v2/run/records/oldrecord").expect("p")).expect("s").is_some(), "fresh record kept");

    // 3. Past orphan + expiry grace, orphan .telem and expired record are swept while live PID stays.
    let later = now_ns.saturating_add(AUX_EXPIRY_NS).saturating_add(ORPHAN_GRACE_NS);
    let gone_later = sweep_aux_with(&cx, home.dir(), later, &probe, false, AuxSweepPlant::None);
    assert_eq!(gone_later.files, 2, "expired orphan .telem + expired run record");
    assert!(home.dir().stat(&cx, &Path::new("v2/runs/orphan-3333.telem").expect("p")).expect("s").is_none());
    assert!(home.dir().stat(&cx, &Path::new("v2/run/records/oldrecord").expect("p")).expect("s").is_none());
    assert!(home.dir().stat(&cx, &Path::new("v2/runs/live-1111.telem").expect("p")).expect("s").is_some(), "live telem still kept");

    // 4. Viewer-active grace check (pure decision): dead PID kept within VIEWER_DEAD_GRACE_NS when viewer holds lock, swept after.
    assert!(!should_sweep_run(Some(PidState::Dead), true, now_ns, now_ns + VIEWER_DEAD_GRACE_NS - 1, AuxSweepPlant::None));
    assert!(should_sweep_run(Some(PidState::Dead), true, now_ns, now_ns + VIEWER_DEAD_GRACE_NS, AuxSweepPlant::None));

    // 5. Planted bug control (rule 43): ignoring PidState::Alive deletes the live run.
    let planted = sweep_aux_with(&cx, home.dir(), later, &probe, false, AuxSweepPlant::IgnorePidAlive);
    assert!(planted.files >= 2, "planted bug must delete live run to prove oracle");
    assert!(home.dir().stat(&cx, &Path::new("v2/runs/live-1111.telem").expect("p")).expect("s").is_none());
}

#[test]
fn gc_sweeps_native_work_caches_and_superseded_toolchain_packs_preserving_active_and_bootstrap() {
    use bstd::fs::{Content, Durable};

    let io = Io::simulated(SimWorld::new(75, Limits::USUAL));
    let cx = io.cx(BUDGET, TASK_FRAME).expect("root cx");
    let fs = io.need_fs().expect("fs");
    let clock = io.need_clock().expect("clock");
    let home = Home::of(&cx, &fs, Some("/h")).expect("home");
    let put = |rel: &str, bytes: &[u8]| {
        home.dir().publish(&cx, &Path::new(rel).expect("path"), Content::bytes(bytes), Durable::No).expect("publish");
    };

    // Native-work: expired work dir + live/dead jobserver FIFOs.
    put("v2/native-work/build-script/out/oldkey/libfoo.a", &[7u8; 64]);
    put("v2/native-work/build-script/jobs/1001", b"");
    put("v2/native-work/build-script/jobs/2002", b"");

    // Caches vs bootstrap `modules/` directories (layout.rs: modules/ must NEVER be swept).
    put("v2/proc-macro/modules/keep.wasm", b"boot-pm");
    put("v2/proc-macro/compiled/old.cwasm", &[1u8; 32]);
    put("v2/proc-macro/expansions/old.exp", &[2u8; 32]);
    put("v2/build-script/modules/keep.wasm", b"boot-bs");
    put("v2/build-script/compiled/old.cwasm", &[3u8; 32]);
    put("v2/build-script/records/old.rec", &[4u8; 32]);
    put("v2/build-script/files/old.out", &[5u8; 32]);
    put("v2/sdk-answers/old.ans", &[6u8; 16]);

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
    let manifest = blaze_toolchain::record::write(&[krate], &[], heap.alloc()).expect("write manifest");
    let pinned = blaze_toolchain::ToolchainView::id_of_bytes(manifest.as_slice());
    let hex_of = |id: [u8; 32]| {
        let h = crate::fetch::key_hex(&blaze_ids::ContentId(id));
        bstd::mem::format_in!(cx.frame(), "{}", core::str::from_utf8(&h).expect("hex"))
    };
    let pinned_hex = hex_of(pinned.0);
    let active_hex = hex_of(active_pack);
    let stale_hex = hex_of(stale_pack);
    assert_eq!(parse_hex_32(active_hex.as_str()), Some(active_pack));
    assert_eq!(parse_hex_32("not-hex"), None);

    put(bstd::mem::format_in!(cx.frame(), "v2/toolchain/{}", pinned_hex.as_str()).as_str(), manifest.as_slice());
    put(bstd::mem::format_in!(cx.frame(), "v2/toolchain/{}", active_hex.as_str()).as_str(), &[0x11u8; 16]);
    put(bstd::mem::format_in!(cx.frame(), "v2/toolchain/{}", stale_hex.as_str()).as_str(), &[0x22u8; 48]);
    put("v2/toolchain/clang/bin/clang", b"elf");

    let after_puts_ns = clock.wall().as_ns();
    let probe = FixedPids(&[1001]);

    // 1. At after_puts_ns: only dead jobserver entry (2002) is swept; fresh work/caches/packs stay.
    let immediate = sweep_aux_with(&cx, home.dir(), after_puts_ns, &probe, false, AuxSweepPlant::None);
    assert_eq!(immediate.files, 1, "only dead jobserver FIFO 2002 swept immediately");
    assert!(home.dir().stat(&cx, &Path::new("v2/native-work/build-script/jobs/1001").expect("p")).expect("s").is_some());
    assert!(home.dir().stat(&cx, &Path::new("v2/native-work/build-script/jobs/2002").expect("p")).expect("s").is_none());

    // 2. Past 7d (AUX_EXPIRY_NS) but before 30d: native-work out dir swept, 30d caches/packs kept.
    let after_7d = after_puts_ns.saturating_add(AUX_EXPIRY_NS).saturating_add(1_000_000_000);
    let week = sweep_aux_with(&cx, home.dir(), after_7d, &probe, false, AuxSweepPlant::None);
    assert_eq!(week.files, 1, "expired native-work out/oldkey/libfoo.a swept at 7d");
    assert!(home.dir().stat(&cx, &Path::new("v2/native-work/build-script/out/oldkey").expect("p")).expect("s").is_none());
    assert!(home.dir().stat(&cx, &Path::new("v2/proc-macro/compiled/old.cwasm").expect("p")).expect("s").is_some());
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

    assert!(home.dir().stat(&cx, &Path::new("v2/proc-macro/modules/keep.wasm").expect("p")).expect("s").is_some(), "bootstrap proc-macro/modules kept");
    assert!(home.dir().stat(&cx, &Path::new("v2/build-script/modules/keep.wasm").expect("p")).expect("s").is_some(), "bootstrap build-script/modules kept");
    assert!(home.dir().stat(&cx, &Path::new("v2/native-work/build-script/jobs/1001").expect("p")).expect("s").is_some(), "live jobserver FIFO kept");
    assert!(home.dir().stat(&cx, &Path::new("v2/toolchain/clang/bin/clang").expect("p")).expect("s").is_some(), "clang kept");
    assert!(home.dir().stat(&cx, &Path::new(bstd::mem::format_in!(cx.frame(), "v2/toolchain/{}", pinned_hex.as_str()).as_str()).expect("p")).expect("s").is_some(), "pinned manifest kept");
    assert!(home.dir().stat(&cx, &Path::new(bstd::mem::format_in!(cx.frame(), "v2/toolchain/{}", active_hex.as_str()).as_str()).expect("p")).expect("s").is_some(), "active pack kept");
    assert!(home.dir().stat(&cx, &Path::new(bstd::mem::format_in!(cx.frame(), "v2/toolchain/{}", stale_hex.as_str()).as_str()).expect("p")).expect("s").is_none(), "stale pack swept");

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
    let home = Home::of(&cx, &fs, Some("/h")).expect("home");
    let put = |rel: &str, bytes: &[u8]| {
        home.dir().publish(&cx, &Path::new(rel).expect("path"), Content::bytes(bytes), Durable::No).expect("publish");
    };

    // Seed 3 age-ordered entries (100 bytes each = 300 bytes total) in each of the 3 capped aux
    // directories, all fresh (< 7 days old), plus a live jobserver FIFO under `native-work/.../jobs`.
    put("v2/build-script/files/dir-old/a.bin", &[1u8; 100]);
    put("v2/native-work/build-script/out/oldkey/a.o", &[2u8; 100]);
    put("v2/run/records/rec-old", &[3u8; 100]);
    clock.sleep(&cx, Duration::from_millis(50)).expect("sleep 1");

    put("v2/build-script/files/dir-mid/b.bin", &[4u8; 100]);
    put("v2/native-work/build-script/out/midkey/b.o", &[5u8; 100]);
    put("v2/run/records/rec-mid", &[6u8; 100]);
    clock.sleep(&cx, Duration::from_millis(50)).expect("sleep 2");

    put("v2/build-script/files/dir-new/c.bin", &[7u8; 100]);
    put("v2/native-work/build-script/out/newkey/c.o", &[8u8; 100]);
    put("v2/run/records/rec-new", &[9u8; 100]);
    put("v2/native-work/build-script/jobs/1001", b"");

    let now_ns = clock.wall().as_ns();
    let probe = FixedPids(&[1001]);
    // Cap = 200 bytes -> 75% low watermark = 150 bytes; 300 bytes > 200 evicts oldest 2 entries
    // (200 bytes) per directory, leaving the newest 100-byte entry (<= 150) and live FIFO intact.
    let caps = AuxCaps { build_script_files: 200, native_work: 200, run_records: 200 };

    // Dry-run plans all 6 evictions without deleting anything.
    let dry = sweep_aux_with_caps(&cx, home.dir(), now_ns, caps, &probe, true, AuxSweepPlant::None);
    assert_eq!(dry.files, 6, "dry-run must plan 2 oldest entries from each of the 3 capped dirs");
    assert_eq!(dry.bytes, 600);
    assert!(home.dir().stat(&cx, &Path::new("v2/run/records/rec-old").expect("p")).expect("s").is_some());

    // Live sweep evicts oldest + mid in all 3 directories and keeps newest + live jobserver FIFO.
    let swept = sweep_aux_with_caps(&cx, home.dir(), now_ns, caps, &probe, false, AuxSweepPlant::None);
    assert_eq!(swept.files, 6);
    assert_eq!(swept.bytes, 600);
    assert!(home.dir().stat(&cx, &Path::new("v2/build-script/files/dir-old").expect("p")).expect("s").is_none());
    assert!(home.dir().stat(&cx, &Path::new("v2/build-script/files/dir-mid").expect("p")).expect("s").is_none());
    assert!(home.dir().stat(&cx, &Path::new("v2/build-script/files/dir-new/c.bin").expect("p")).expect("s").is_some());

    assert!(home.dir().stat(&cx, &Path::new("v2/native-work/build-script/out/oldkey").expect("p")).expect("s").is_none());
    assert!(home.dir().stat(&cx, &Path::new("v2/native-work/build-script/out/midkey").expect("p")).expect("s").is_none());
    assert!(home.dir().stat(&cx, &Path::new("v2/native-work/build-script/out/newkey/c.o").expect("p")).expect("s").is_some());
    assert!(home.dir().stat(&cx, &Path::new("v2/native-work/build-script/jobs/1001").expect("p")).expect("s").is_some(), "live jobserver FIFO must never be LRU-evicted");

    assert!(home.dir().stat(&cx, &Path::new("v2/run/records/rec-old").expect("p")).expect("s").is_none());
    assert!(home.dir().stat(&cx, &Path::new("v2/run/records/rec-mid").expect("p")).expect("s").is_none());
    assert!(home.dir().stat(&cx, &Path::new("v2/run/records/rec-new").expect("p")).expect("s").is_some());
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
    let home = Home::of(&cx, &fs, Some("/h")).expect("home");
    let put = |rel: &str, bytes: &[u8]| {
        home.dir().publish(&cx, &Path::new(rel).expect("path"), Content::bytes(bytes), Durable::No).expect("publish");
    };

    // Live PID (1001) native-work run folders/locks + shared fact-shim binary.
    let live_paths = [
        bstd::mem::format_in!(cx.frame(), "v2/native-work/blaze/out/{hex64}-1001-1/liba.a"),
        bstd::mem::format_in!(cx.frame(), "v2/native-work/blaze/pkg/{hex64}-1001-1/build.rs"),
        bstd::mem::format_in!(cx.frame(), "v2/native-work/blaze/deps/{hex64}-1001-1/dep.h"),
        bstd::mem::format_in!(cx.frame(), "v2/native-work/blaze/facts/{hex64}-1001-1/pins"),
        bstd::mem::format_in!(cx.frame(), "v2/native-work/blaze/facts/{hex64}-1001-1.lock"),
        bstd::mem::format_in!(cx.frame(), "v2/native-work/1001-active/tmp.o"),
    ];
    for p in &live_paths {
        put(p.as_str(), &[1u8; 200]);
    }
    let shim_path = bstd::mem::format_in!(cx.frame(), "v2/native-work/blaze/fact-shim/{hex64}/blaze-fact-shim");
    put(shim_path.as_str(), &[3u8; 200]);

    // Dead PID (2002) crash debris across all buckets + top-level PID dir.
    let dead_paths = [
        bstd::mem::format_in!(cx.frame(), "v2/native-work/blaze/out/{hex64}-2002-1/libdead.a"),
        bstd::mem::format_in!(cx.frame(), "v2/native-work/blaze/pkg/{hex64}-2002-1/build.rs"),
        bstd::mem::format_in!(cx.frame(), "v2/native-work/blaze/deps/{hex64}-2002-1/dep.h"),
        bstd::mem::format_in!(cx.frame(), "v2/native-work/blaze/facts/{hex64}-2002-1/pins"),
        bstd::mem::format_in!(cx.frame(), "v2/native-work/blaze/facts/{hex64}-2002-1.lock"),
        bstd::mem::format_in!(cx.frame(), "v2/native-work/2002-orphan/tmp.o"),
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
    let home = Home::of(&cx, &fs, Some("/h")).expect("home");
    let put = |rel: &str, bytes: &[u8]| {
        home.dir().publish(&cx, &Path::new(rel).expect("path"), Content::bytes(bytes), Durable::No).expect("publish");
    };

    let hex64 = "fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210";

    // Seed 30 stale files across build-script/files (12), native-work dead PIDs (8), run/records (10).
    for i in 0..12u32 {
        let rel = bstd::mem::format_in!(cx.frame(), "v2/build-script/files/stale-{i:02}.bin");
        put(rel.as_str(), &[1u8; 64]);
    }
    for i in 0..8u32 {
        let rel = bstd::mem::format_in!(cx.frame(), "v2/native-work/blaze/out/{hex64}-2002-{i}/obj.o");
        put(rel.as_str(), &[2u8; 64]);
    }
    for i in 0..10u32 {
        let rel = bstd::mem::format_in!(cx.frame(), "v2/run/records/stale-{i:02}");
        put(rel.as_str(), &[3u8; 64]);
    }

    // Advance virtual clock so fresh/live files have strictly newer mtime than stale ones.
    clock.sleep(&cx, Duration::from_millis(50)).expect("sleep");
    put("v2/build-script/files/fresh-0.bin", &[9u8; 64]);
    put("v2/build-script/files/fresh-1.bin", &[9u8; 64]);
    let live_work = bstd::mem::format_in!(cx.frame(), "v2/native-work/blaze/out/{hex64}-1001-0/live.o");
    put(live_work.as_str(), &[9u8; 64]);
    put("v2/run/records/fresh-0", &[9u8; 64]);
    put("v2/run/records/fresh-1", &[9u8; 64]);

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
        "v2/build-script/files/fresh-0.bin",
        "v2/build-script/files/fresh-1.bin",
        live_work.as_str(),
        "v2/run/records/fresh-0",
        "v2/run/records/fresh-1",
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
    let home = Home::of(&cx, &fs, Some("/h")).expect("home");

    let put = |rel: &str, bytes: &[u8]| {
        home.dir().publish(&cx, &Path::new(rel).expect("path"), Content::bytes(bytes), Durable::No).expect("publish");
    };
    put("v2/build-script/files/fresh-lib.a", &[7u8; 256]);
    put("v2/sources/fresh-src.bin", &[8u8; 256]);
    put("v2/proc-macro/compiled/fresh-pm.cwasm", &[9u8; 256]);

    let now_ns = clock.wall().as_ns();
    let probe = FixedPids(&[]);
    // `cap_bytes == u64::MAX` (`BLAZE_STORE_MAX_GB=0`): no byte-cap eviction of unexpired files.
    let res = sweep_aux_for_budget(&cx, home.dir(), now_ns, u64::MAX, &probe, false, AuxSweepPlant::None);
    assert_eq!(res.files, 0, "unlimited budget must not evict unexpired aux cache files: {res:?}");
    for kept in [
        "v2/build-script/files/fresh-lib.a",
        "v2/sources/fresh-src.bin",
        "v2/proc-macro/compiled/fresh-pm.cwasm",
    ] {
        assert!(home.dir().stat(&cx, &Path::new(kept).expect("p")).expect("s").is_some(), "kept: {kept}");
    }
}

/// An edge variable the command's `Env` may not read is an error naming it (main.rs
/// `env_var`), never read as unset: before, a narrowed `Env` gave the default budget. The
/// cause removed (the variable allowed again), the same read answers its value.
#[test]
fn a_variable_the_env_may_not_read_is_an_error_never_unset() {
    let vars = bstd::env::Vars::from_pairs_in(&[(super::ENV_MAX_GB, "3")], blaze_own::testing::heap().alloc());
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
