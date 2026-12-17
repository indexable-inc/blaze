//! CLI error mapping and end-to-end fetch tests for the LAN peer.

pub(crate) use blaze_cli_peer::peer::{
    DiscoveredSegzPeer, PeerError, SegzFetchError, SegzPeerConn, probe_lan_segz,
};
use blaze_cli_peer::peer::RunError;
use bstd::args::Args;
use bstd::clock::Clock;
use bstd::cx::Cx;
use bstd::entry::Status;
use bstd::env::Env;
use bstd::fs::Fs;
use bstd::net::Net;
use bstd::out::Out;
use bstd::rng::Rng;

#[expect(clippy::too_many_arguments, reason = "top-level subcommand entry takes explicit capabilities (rule 75)")]
pub(crate) fn run(
    cx: &Cx,
    args: &Args,
    fs: &Fs,
    env: Option<&Env>,
    net: Option<&Net>,
    clock: &Clock,
    rng: &mut Rng,
    out: &Out,
) -> Result<Status, crate::CliError> {
    blaze_cli_peer::peer::run(cx, args, fs, env, net, clock, rng, out).map_err(|error| match error {
        RunError::Peer(error) => crate::CliError::Peer(error),
        RunError::Env(error) => crate::CliError::from(error),
        RunError::Out(error) => crate::CliError::Out(error),
    })
}

#[cfg(test)]
mod tests {
    use crate::fetch::LanPeerConfig;
    #[cfg(feature = "fetch")]
    use {
        core::net::SocketAddr,
        core::num::NonZeroU32,
        core::sync::atomic::{AtomicBool, Ordering},
        core::time::Duration,
        blaze_cli_peer::peer::{Served, StopOnDrop, serve_loopback},
        super::PeerError,
        bstd::fs::{Content, Durable},
        bstd::io::Io,
        bstd::mem::{Bytes, TASK_FRAME},
        bstd::path::Path,
        blaze_drive::fetch_task,
        blaze_fetch::{pack::PackView, peer::sha256, plan::Unit},
        blaze_own::{Alloc, String as OwnString, Vec as OwnVec},
        blaze_tar::{Make, Writer},
        blaze_text::Writes as _,
        crate::fetch::{FetchEnv, Lockfile},
        crate::work::Did,
    };

    #[cfg(feature = "fetch")]
    fn make_crate_bytes(name: &str, version: &str, lib_rs: &[u8]) -> OwnVec<u8, Alloc<'static>> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut tar = OwnVec::new_in(alloc);
        let mut w = Writer::new();
        let mut dir = OwnString::new_in(alloc);
        dir.str(name).str("-").str(version);
        w.entry(dir.as_str(), Make::Dir, &[], &mut tar).unwrap_or_else(|e| panic!("dir: {e:?}"));

        let mut manifest_path = OwnString::new_in(alloc);
        manifest_path.str(dir.as_str()).str("/Cargo.toml");
        let mut manifest = OwnString::new_in(alloc);
        manifest.str("[package]\nname = \"").str(name).str("\"\nversion = \"").str(version).str("\"\n");
        w.entry(manifest_path.as_str(), Make::File { exec: false }, manifest.as_str().as_bytes(), &mut tar)
            .unwrap_or_else(|e| panic!("manifest: {e:?}"));

        let mut lib_path = OwnString::new_in(alloc);
        lib_path.str(dir.as_str()).str("/src/lib.rs");
        w.entry(lib_path.as_str(), Make::File { exec: false }, lib_rs, &mut tar).unwrap_or_else(|e| panic!("lib: {e:?}"));
        w.finish(&mut tar).unwrap_or_else(|e| panic!("tar: {e:?}"));
        let mut gz = OwnVec::new_in(alloc);
        blaze_deflate::gzip(tar.as_slice(), blaze_deflate::Level::Fast, alloc, &mut gz).unwrap_or_else(|e| panic!("gzip: {e:?}"));
        gz
    }

    #[cfg(feature = "fetch")]
    fn lock_for_crate(name: &str, version: &str, digest: &[u8; 32]) -> OwnString<Alloc<'static>> {
        let mut s = OwnString::new_in(blaze_own::testing::heap().alloc());
        s.str("version = 4\n\n[[package]]\nname = \"app\"\nversion = \"0.1.0\"\ndependencies = [\n \"")
            .str(name)
            .str("\",\n]\n\n[[package]]\nname = \"")
            .str(name)
            .str("\"\nversion = \"")
            .str(version)
            .str("\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"\nchecksum = \"")
            .hex_bytes(digest)
            .str("\"\n");
        s
    }

    /// Outcome of a loopback peer fetch test (flattened so `Did<'f>` doesn't escape the frame).
    #[cfg(feature = "fetch")]
    enum LoopbackDid {
        DoneClean,
        DoneWithFindings,
        NotDone,
    }

    /// Runs a real loopback `blaze peer` server on a bstd worker thread and drives
    /// `crate::fetch::run` from the parent thread against it (zero `std::fs` / `std::thread`).
    #[cfg(feature = "fetch")]
    fn run_loopback_case(
        label: &str,
        crate_name: &str,
        lib_rs: &[u8],
        udp_port: u16,
        corrupt: bool,
    ) -> (LoopbackDid, Option<OwnVec<u8, Alloc<'static>>>, [u8; 32]) {
        let io: Io = bstd::test::native("/tmp".as_ref()).unwrap_or_else(|e| panic!("native world over /tmp: {e:?}"));
        let workers = NonZeroU32::new(2).unwrap_or_else(|| panic!("two workers"));
        let archive = make_crate_bytes(crate_name, "0.1.0", lib_rs);
        let digest = sha256(archive.as_slice());

        io.with_test_workers(workers, |cx| {
            let fs = io.need_fs().unwrap_or_else(|e| panic!("fs: {e:?}"));
            let clock = io.need_clock().unwrap_or_else(|e| panic!("clock: {e:?}"));
            let mut rng = io.need_rng().unwrap_or_else(|e| panic!("rng: {e:?}"));
            let tag = rng.next_u64() ^ u64::from(udp_port);

            let sub = blaze_own::text::format(cx.frame(), core::format_args!("blaze-peer-test-{label}-{tag:x}"));
            let peer_cargo_abs = blaze_own::text::format(cx.frame(), core::format_args!("/tmp/{}/peer-cargo", sub.as_str()));
            let client_home_abs = blaze_own::text::format(cx.frame(), core::format_args!("/tmp/{}/client-home", sub.as_str()));
            let client_cargo_abs = blaze_own::text::format(cx.frame(), core::format_args!("/tmp/{}/client-cargo", sub.as_str()));
            let crate_rel = blaze_own::text::format(
                cx.frame(),
                core::format_args!(
                    "{}/peer-cargo/registry/cache/index.crates.io-1949cf8c6b5b557f/{crate_name}-0.1.0.crate",
                    sub.as_str(),
                ),
            );
            let client_marker_rel = blaze_own::text::format(cx.frame(), core::format_args!("{}/client-home/.keep", sub.as_str()));
            let cargo_marker_rel = blaze_own::text::format(cx.frame(), core::format_args!("{}/client-cargo/.keep", sub.as_str()));
            fs.root()
                .publish(cx, &Path::new(crate_rel.as_str()).unwrap_or_else(|e| panic!("crate path: {e:?}")), Content::bytes(archive.as_slice()), Durable::No)
                .unwrap_or_else(|e| panic!("write cached crate: {e:?}"));
            fs.root()
                .publish(cx, &Path::new(client_marker_rel.as_str()).unwrap_or_else(|e| panic!("home marker: {e:?}")), Content::bytes(b""), Durable::No)
                .unwrap_or_else(|e| panic!("mkdir client home: {e:?}"));
            fs.root()
                .publish(cx, &Path::new(cargo_marker_rel.as_str()).unwrap_or_else(|e| panic!("cargo marker: {e:?}")), Content::bytes(b""), Durable::No)
                .unwrap_or_else(|e| panic!("mkdir client cargo: {e:?}"));

            let short_cx = cx.until(clock.after(Duration::from_secs(15)));
            let cx = &short_cx;
            let stop = AtomicBool::new(false);
            let (ready_tx, ready_rx) = blaze_core::chan::bounded::<SocketAddr>(1);
            let scope = cx.scope();
            let peer_cargo_str = peer_cargo_abs.as_str();
            let stop_ref = &stop;
            let peer_task = scope
                .must_overlap("blaze-peer-loopback", TASK_FRAME, move |_| -> Result<Served, PeerError> {
                    serve_loopback(peer_cargo_str, udp_port, corrupt, ready_tx, stop_ref)
                })
                .unwrap_or_else(|e| panic!("spawn peer task on worker pool: {e:?}"));
            let _stop_on_drop = StopOnDrop(&stop);

            let udp_addr = ready_rx.recv_timeout(Duration::from_secs(5)).unwrap_or_else(|e| panic!("peer started: {e:?}"));

            let lock = lock_for_crate(crate_name, "0.1.0", &digest);
            let mut lockfile = Lockfile::read(lock.as_str().as_bytes(), blaze_own::testing::heap(), cx.frame()).unwrap_or_else(|e| panic!("plan: {e:?}"));
            let planned_unit = {
                let planned = blaze_fetch::plan::plan(lockfile.lock, blaze_own::testing::heap().alloc()).unwrap_or_else(|e| panic!("plan: {e:?}"));
                planned.units.into_iter().find(|u| matches!(u, Unit::Crate { .. })).unwrap_or_else(|| panic!("unit"))
            };
            let task_name = fetch_task::name(&planned_unit);
            let env = FetchEnv {
                clock: io.need_clock().unwrap_or_else(|e| panic!("clock: {e:?}")),
                checkout: "",
                served: crate::engine_script_reads::Served::Simulated,
                cert_file: None,
                cert_dir: None,
                rustflags: blaze_manifest::rustflags::RustflagsEnv::default(),
                home: Some(client_home_abs.as_str()),
                blaze_home: None,
                cargo_home: Some(client_cargo_abs.as_str()),
                start: None,
                toolchain: blaze_toolchain::PINNED,
                fs: io.need_fs().unwrap_or_else(|e| panic!("fs: {e:?}")),
                sdk: crate::sdk::NONE_IN_TESTS,
                linux_sysroot: Ok(None),
                linux_sysroot_env: crate::sdk::LinuxSysrootEnv::default(),
                exe_dir: Err(crate::fetch::ExeDirWhy::NotRead),
                lan_peer: LanPeerConfig { enabled: true, udp_port, unicast_target: Some(udp_addr) },
                // This test deliberately uses real UDP discovery and an HTTP peer.
                shelf_mode: blaze_proc_macro::clang_shelf::ShelfMode::Online,
                target: crate::graph::TargetTriple::host().unwrap_or(crate::graph::TargetTriple::Aarch64AppleDarwin),
                target_given: false,
                target_sysroot_env: None,
                heap: blaze_own::testing::heap(),
            };

            let did = crate::fetch::run(cx, &mut lockfile, &env, task_name, cx.frame()).unwrap_or_else(|e| panic!("fetch run: {e:?}"));
            stop.store(true, Ordering::Relaxed);
            let peer_result = lockfile.peer_result(udp_addr.ip());
            drop(lockfile); // Release the HTTP client before waiting for the peer's keep-alive connection.
            peer_task.join(cx).unwrap_or_else(|e| panic!("the peer server ends without a failure: {e:?}"));
            scope.join(cx).unwrap_or_else(|e| panic!("the test's scope: {e:?}"));
            assert_eq!(peer_result, Some((u64::from(!corrupt), corrupt)));
            let outcome = match did {
                Did::Done(record) if record.findings.is_empty() => LoopbackDid::DoneClean,
                Did::Done(_) => LoopbackDid::DoneWithFindings,
                Did::Failed(failure) => {
                    if !corrupt {
                        panic!("loopback honest peer fetch failed: {failure:?}");
                    }
                    LoopbackDid::NotDone
                }
                Did::FailedSaying(failure, words) | Did::Hole(failure, words) => {
                    if !corrupt {
                        panic!("loopback honest peer fetch failed: {failure:?}: {words}");
                    }
                    LoopbackDid::NotDone
                }
                Did::Need(_) => {
                    if !corrupt {
                        panic!("loopback honest peer fetch returned Did::Need");
                    }
                    LoopbackDid::NotDone
                }
            };

            let key_bytes = crate::fetch::key_hex(&planned_unit.key());
            let key_str = core::str::from_utf8(&key_bytes).unwrap_or_else(|e| panic!("hex: {e:?}"));
            let stored_rel = blaze_own::text::format(cx.frame(), core::format_args!("{}/client-home/{}/{key_str}", sub.as_str(), blaze_paths::home::SOURCES));
            let stored = {
                let mut rec = Bytes::new_in(cx.frame(), "read stored BLZFPK03");
                if fs.root().read_all(cx, &Path::new(stored_rel.as_str()).unwrap_or_else(|e| panic!("stored path: {e:?}")), &mut rec).is_ok() {
                    let mut copy = OwnVec::new_in(blaze_own::testing::heap().alloc());
                    copy.extend_from_slice(rec.as_slice());
                    Some(copy)
                } else {
                    None
                }
            };

            // Best-effort cleanup of the temporary files under /tmp.
            let _ = fs.root().remove(cx, &Path::new(crate_rel.as_str()).unwrap_or_else(|e| panic!("p: {e:?}")), Durable::No);
            let _ = fs.root().remove(cx, &Path::new(stored_rel.as_str()).unwrap_or_else(|e| panic!("p: {e:?}")), Durable::No);
            let _ = fs.root().remove(cx, &Path::new(client_marker_rel.as_str()).unwrap_or_else(|e| panic!("p: {e:?}")), Durable::No);
            let _ = fs.root().remove(cx, &Path::new(cargo_marker_rel.as_str()).unwrap_or_else(|e| panic!("p: {e:?}")), Durable::No);

            (outcome, stored, digest)
        })
    }

    /// End-to-end loopback test:
    /// - A real `blaze peer` scans a peer `CARGO_HOME` containing `lan_demo-0.1.0.crate`,
    ///   responds to a `BLZP` `HAVE` probe with `HAS`, and serves `GET /v1/crate/<sha256>`.
    /// - A client with an empty sources store and empty local cargo cache fetches `lan_demo`
    ///   through `crate::fetch::run`, receiving the verified `.crate` from the loopback peer,
    ///   verifying SHA-256, and writing a valid `BLZFPK03` record into `<HOME>/.blaze/sources`.
    #[cfg(feature = "fetch")]
    #[test]
    fn loopback_peer_serves_verified_crate_to_client_fetch() {
        let lib = b"pub fn from_lan() -> u32 { 7 }\n";
        let (did, stored, digest) = run_loopback_case("honest", "lan_demo", lib, 43729, false);
        assert!(matches!(did, LoopbackDid::DoneClean), "expected clean Did::Done from loopback peer");
        let rec = stored.unwrap_or_else(|| panic!("valid BLZFPK03 stored by client fetch"));
        let mut ver = OwnString::new_in(blaze_own::testing::heap().alloc());
        ver.str("0.1.0");
        let unit = Unit::Crate { package: blaze_manifest::lock::LockId(0), name: "lan_demo", version: ver, sha256: digest };
        let view = PackView::open_source(&unit.source(), rec.as_slice()).unwrap_or_else(|e| panic!("valid BLZFPK04: {e:?}"));
        let file = view.read("src/lib.rs", blaze_own::testing::heap().alloc()).unwrap_or_else(|e| panic!("read: {e:?}")).unwrap_or_else(|| panic!("src/lib.rs"));
        assert_eq!(file.bytes.as_slice(), &lib[..]);
    }

    /// End-to-end loopback security test:
    /// - A corrupted loopback peer flips a byte of the `.crate` before serving it.
    /// - The client's SHA-256 verification catches the corruption, bans the peer, NEVER writes
    ///   corrupted bytes into `<HOME>/.blaze/sources`, and falls through cleanly.
    #[cfg(feature = "fetch")]
    #[test]
    fn corrupted_loopback_peer_is_rejected_and_never_stored() {
        let name = "blaze_nonexistent_corrupt_peer_test_crate_99999";
        let (did, stored, _digest) = run_loopback_case("corrupt", name, b"pub fn honest() {}\n", 44729, true);
        assert!(
            matches!(did, LoopbackDid::NotDone),
            "corrupted peer bytes MUST NEVER produce Did::Done"
        );
        assert!(
            stored.is_none(),
            "corrupted peer bytes MUST NEVER be written into the sources store"
        );
    }

    #[test]
    fn lan_peer_config_honors_opt_out_env() {
        assert!(LanPeerConfig::from_env(None).enabled);
        assert!(LanPeerConfig::from_env(Some("")).enabled);
        assert!(LanPeerConfig::from_env(Some("0")).enabled);
        assert!(LanPeerConfig::from_env(Some("false")).enabled);
        assert!(!LanPeerConfig::from_env(Some("1")).enabled);
        assert!(!LanPeerConfig::from_env(Some("true")).enabled);
    }
}
