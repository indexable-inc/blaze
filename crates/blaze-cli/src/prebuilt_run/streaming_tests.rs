use std::io::{BufRead, BufReader, Read, Write};
use std::net::{SocketAddr, TcpListener, TcpStream};
use std::sync::{Arc, Condvar, Mutex};
use std::sync::atomic::{AtomicBool, Ordering};
use std::thread::{JoinHandle, spawn};
use core::time::Duration;

use blaze_cas::plain::{Namespace, Settings, seal_segment};
use blaze_ids::ContentId;
use blaze_keyed::exec::RecordRef;
use blaze_keyed::kind::Tag;
use blaze_own::Share as _;
use blaze_remote::store_bundle::{
    StoreBundleLimits, StoreBundleMeta, pack_startup_store_bundle, parse_bundle_prefix_checked,
};
use bstd::fs::Durable;
use bstd::mem::TASK_FRAME;
use bstd::path::Path;

use super::{
    BrandedAlloc, HttpStreamTransport, LaunchMode, LinearGuard, LocalCasChunkStore, PeerStats,
    PgoSpinePackSpec, PgoSpinePlanner, PgoStartupProfile, SlotPayload, StreamDriverError,
    StreamExecDriver, collect_configured_peers, host_target_triple, run_bzex01_streaming_package,
    run_bzst01_streaming_package, stream_error_to_cli,
};
use crate::profile_cmd::{EXECUTABLE_PAGE_TAG, cached_bundle_segment};
use crate::store::plain_place::{self, Facts};

const TEST_BUDGET: Duration = Duration::from_secs(15);

#[derive(Default)]
struct Gate {
    open: AtomicBool,
    origin: Mutex<OriginState>,
    origin_changed: Condvar,
    cold_requests: Mutex<std::vec::Vec<(usize, usize, bool)>>,
}

#[derive(Default, PartialEq, Eq)]
enum OriginState {
    #[default]
    Idle,
    Started,
    Cancelled,
}

struct Server {
    address: SocketAddr,
    stop: Arc<AtomicBool>,
    worker: Option<JoinHandle<()>>,
}

impl Server {
    fn start(serve: impl Fn(TcpStream) + Sync + Send + 'static) -> Self {
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind package server");
        let address = listener.local_addr().expect("package server address");
        let stop = Arc::new(AtomicBool::new(false));
        let running = Arc::clone(&stop);
        let worker = spawn(move || {
            std::thread::scope(|scope| {
                for socket in listener.incoming() {
                    let socket = socket.expect("accept package request");
                    if running.load(Ordering::Acquire) {
                        break;
                    }
                    let serve = &serve;
                    scope.spawn(move || serve(socket));
                }
            });
        });
        Self { address, stop, worker: Some(worker) }
    }
}

impl Drop for Server {
    fn drop(&mut self) {
        self.stop.store(true, Ordering::Release);
        let _ = TcpStream::connect(self.address);
        if let Some(worker) = self.worker.take() {
            worker.join().expect("package server finished");
        }
    }
}

fn request(socket: &mut TcpStream) -> Option<(std::string::String, Option<(usize, usize)>)> {
    socket.set_read_timeout(Some(TEST_BUDGET)).ok()?;
    let mut input = BufReader::new(socket);
    let mut line = std::string::String::new();
    input.read_line(&mut line).ok()?;
    let path = line.split_ascii_whitespace().nth(1)?.to_owned();
    let mut range = None;
    loop {
        line.clear();
        if input.read_line(&mut line).ok()? == 0 || line == "\r\n" {
            return Some((path, range));
        }
        let Some((name, value)) = line.split_once(':') else { continue };
        if name.eq_ignore_ascii_case("range") {
            let (start, end) = value.trim().strip_prefix("bytes=")?.split_once('-')?;
            let start = start.parse().ok()?;
            let inclusive_end: usize = end.parse().ok()?;
            range = Some((start, inclusive_end.checked_add(1)?));
        }
    }
}

fn send(mut socket: TcpStream, status: &str, body: &[u8], range: Option<(usize, usize, usize)>) {
    let extra = range.map_or_else(std::string::String::new, |(start, end, size)| {
        std::format!("Content-Range: bytes {start}-{}/{size}\r\n", end - 1)
    });
    let head = std::format!(
        "HTTP/1.1 {status}\r\nContent-Length: {}\r\n{extra}Connection: close\r\n\r\n",
        body.len(),
    );
    // The verified winner can cancel the origin while its server still has the socket.
    if socket.write_all(head.as_bytes()).is_ok() {
        let _ = socket.write_all(body);
    }
}

fn raw_segment(namespace: Namespace, key: ContentId, tag: Tag, bytes: &[u8]) -> std::vec::Vec<u8, crate::store::StoreAlloc> {
    let mut raw = std::vec::Vec::new_in(blaze_own::testing::heap().alloc());
    seal_segment(namespace, &[(RecordRef { key, tag }, bytes)], &mut raw)
        .expect("seal package record");
    raw
}

#[test]
fn bzex01_launches_before_cold_range_and_cancels_the_origin() {
    const IMAGE: &[u8] = b"#!/bin/sh\nexit 0\n";
    let heap = blaze_own::testing::heap();
    let namespace = Namespace::PUBLIC;
    let mut executable = [0; 32];
    executable[..8].copy_from_slice(b"BZEXE001");
    let hot = raw_segment(namespace, ContentId(executable), EXECUTABLE_PAGE_TAG, IMAGE);
    let cold_a = raw_segment(namespace, ContentId([1; 32]), Tag(3), b"first cold code record");
    let cold_b = raw_segment(namespace, ContentId([2; 32]), Tag(3), b"second cold code record");
    let mut wire = blaze_own::Vec::new_in(heap.alloc());
    pack_startup_store_bundle(
        StoreBundleMeta { namespace, toolchain: "stable", target: host_target_triple(), cfg: "default" },
        &[&hot, &cold_a, &cold_b], 1, &mut wire, heap.alloc(),
    ).expect("pack executable with a cold tail");
    let prefix = parse_bundle_prefix_checked(wire.as_slice(), None, StoreBundleLimits::DEFAULT, heap.alloc())
        .expect("read package directory");
    let [hot, cold_a, cold_b] = <[_; 3]>::try_from(prefix.entries.as_slice()).expect("three package segments");
    let offsets = |entry: blaze_remote::store_bundle::BundleDirEntry| {
        (usize::try_from(entry.wire_offset).expect("range start"), usize::try_from(entry.wire_end()).expect("range end"))
    };
    let (hot_start, hot_end) = offsets(hot);
    let (fault_start, fault_end) = offsets(cold_b);
    let (background_start, background_end) = offsets(cold_a);
    let bundle: Arc<[u8]> = Arc::from(wire.as_slice());
    let gate = Arc::new(Gate::default());

    let origin = Server::start({
        let gate = Arc::clone(&gate);
        let bundle = Arc::clone(&bundle);
        move |mut socket| {
            let Some((_, Some((start, request_end)))) = request(&mut socket) else {
                return send(socket, "400 Bad Request", &[], None);
            };
            let end = request_end.min(bundle.len());
            if (start, end) == (hot_start, hot_end) {
                let mut state = gate.origin.lock().expect("origin start state");
                *state = OriginState::Started;
                gate.origin_changed.notify_all();
                drop(state);
                // The origin never sends the hot segment. Cancellation must close its socket.
                assert_eq!(socket.read(&mut [0]).expect("read cancelled origin socket"), 0);
                *gate.origin.lock().expect("origin cancellation state") = OriginState::Cancelled;
                gate.origin_changed.notify_all();
                return;
            }
            if end > hot_end {
                let open = gate.open.load(Ordering::Acquire);
                gate.cold_requests.lock().expect("cold range log").push((start, end, open));
                if !open {
                    return send(socket, "409 Conflict", &[], None);
                }
            }
            let bytes = bundle.get(start..end).expect("valid origin range");
            send(socket, "206 Partial Content", bytes, Some((start, end, bundle.len())));
        }
    });
    let peer = Server::start({
        let gate = Arc::clone(&gate);
        let bundle = Arc::clone(&bundle);
        let mut hex = [0; 64];
        let digest = blaze_hex::encode_array_str::<32, 64>(&hot.digest.0, &mut hex);
        let path = std::format!("/v1/store-segment/{digest}");
        move |mut socket| {
            let Some((got, None)) = request(&mut socket) else {
                return send(socket, "400 Bad Request", &[], None);
            };
            assert_eq!(got, path);
            let state = gate.origin.lock().expect("origin start state");
            let (state, _) = gate.origin_changed.wait_timeout_while(state, TEST_BUDGET, |state| {
                *state == OriginState::Idle
            })
                .expect("wait for speculative origin dispatch");
            assert!(*state == OriginState::Started, "origin was dispatched concurrently with the peer");
            drop(state);
            send(socket, "200 OK", &bundle[hot_start..hot_end], None);
        }
    });

    let temp = blaze_core::temp::TempDir::for_test("blaze-streaming-e2e-");
    let io = bstd::test::native(temp.path()).expect("native package world");
    let cx = io.cx(TEST_BUDGET, TASK_FRAME).expect("package context");
    let fs = io.need_fs().expect("filesystem");
    let clock = io.need_clock().expect("clock");
    let root = fs.root();
    let profile = Path::new("profile").expect("profile path");
    let profile = root.make_dir(&cx, &profile, Durable::Yes).expect("create profile");
    let driver = root.lend(&Path::new("store").expect("store path"));
    let cfg = plain_place::config(driver.dir().share(), &Settings::default(), Facts { boot: Some(1), nonce: 3702 }, heap.alloc());
    let lent = plain_place::open(driver, cfg, heap.alloc()).expect("open real Lent store");
    let mut transport = HttpStreamTransport::new(&clock, heap);
    let url = std::format!("http://{}/tool.bzex01", origin.address);
    let peer_url = std::format!("http://{}", peer.address);

    BrandedAlloc::scope(heap.alloc(), |alloc| {
        let peers = with alloc = heap.alloc() {
            collect_configured_peers(&[peer_url.as_str()], None)
                .map_err(|why| stream_error_to_cli(&why))
                .expect("configure LAN peer")
        };
        let (_, report) = run_bzex01_streaming_package(
            &cx, &fs, "/", &profile, &lent, &url, None, host_target_triple(),
            peers.as_slice(), &mut transport, alloc,
            |image, session| {
                assert_eq!(image, IMAGE);
                assert!(!gate.open.load(Ordering::Acquire));
                assert!(gate.cold_requests.lock().expect("cold range log").is_empty());
                assert_eq!(session.report().cold_bytes_fetched_at_launch, 0);
                assert_eq!(session.report().cold_bytes_fetched, 0);
                assert!(session.report().race_stats.lan_wins > 0);
                assert!(session.report().race_stats.cancels_emitted > 0);
                let state = gate.origin.lock().expect("origin cancellation state");
                let (state, _) = gate.origin_changed.wait_timeout_while(state, TEST_BUDGET, |state| {
                    *state != OriginState::Cancelled
                }).expect("wait for origin cancellation");
                assert!(*state == OriginState::Cancelled);
                drop(state);
                assert!(cached_bundle_segment(&lent, &hot).expect("hot cache lookup").is_some());
                assert!(cached_bundle_segment(&lent, &cold_a).expect("cold cache lookup").is_none());
                gate.open.store(true, Ordering::Release);

                assert!(session.fault_fill_cold_segment(cold_b.index)?);
                assert_eq!(gate.cold_requests.lock().expect("fault range log").as_slice(), &[(fault_start, fault_end, true)]);
                assert!(cached_bundle_segment(&lent, &cold_b).expect("fault cache lookup").is_some());
                assert!(!session.fault_fill_cold_segment(cold_b.index)?);
                while session.step_background_cold_prefetch()? {}
                Ok(())
            },
        ).expect("run streaming package");
        assert_eq!(report.segments_completed, report.segment_count);
        assert_eq!(report.segments_completed, 3);
        assert_eq!(report.cold_bytes_fetched, cold_a.wire_len + cold_b.wire_len);
        assert_eq!(
            gate.cold_requests.lock().expect("cold range log").as_slice(),
            &[(fault_start, fault_end, true), (background_start, background_end, true)],
        );
        assert!(cached_bundle_segment(&lent, &cold_a).expect("background cache lookup").is_some());

        let prefix_len = usize::try_from(prefix.dir_end).expect("directory length");
        let (_, cached) = run_bzex01_streaming_package(
            &cx, &fs, "/", &profile, &lent, &url, Some(&wire.as_slice()[..prefix_len]),
            host_target_triple(), peers.as_slice(), &mut transport, alloc,
            |image, session| {
                assert_eq!(image, IMAGE);
                session.complete_cold_prefetch()
            },
        ).expect("run warm streaming package against the expected prefix");
        assert_eq!(cached.fast_path_hits, 3);
        assert_eq!(cached.bytes_fetched_shared, 0);
        assert_eq!(cached.race_stats.races_started, 0);
        assert_eq!(cached.cold_bytes_fetched, 0);
        assert_eq!(gate.cold_requests.lock().expect("warm range log").len(), 2);
    });
}

#[test]
fn bzst01_hands_off_verified_spine_before_a_gated_cold_range() {
    let heap = blaze_own::testing::heap();
    let temp = blaze_core::temp::TempDir::for_test("blaze-bzst01-streaming-e2e-");
    let io = bstd::test::native(temp.path()).expect("native package world");
    let cx = io.cx(TEST_BUDGET, TASK_FRAME).expect("package context");
    let fs = io.need_fs().expect("filesystem");
    let clock = io.need_clock().expect("clock");
    let root = fs.root();
    let driver = root.lend(&Path::new("store").expect("store path"));
    let cfg = plain_place::config(driver.dir().share(), &Settings::default(), Facts { boot: Some(1), nonce: 3703 }, heap.alloc());
    let lent = plain_place::open(driver, cfg, heap.alloc()).expect("open real Lent store");
    let mut store = LocalCasChunkStore::new(&lent);
    let mut transport = HttpStreamTransport::new(&clock, heap);

    BrandedAlloc::scope(heap.alloc(), |alloc| {
        let bundle = LinearGuard::new(
            PgoSpinePlanner::pack(
                &PgoSpinePackSpec {
                    package: "tool",
                    bin: "tool",
                    target: host_target_triple(),
                    slots: &[
                        SlotPayload { slot_id: 0, bytes: &[0; 64], shared_dep: false },
                        SlotPayload { slot_id: 1, bytes: &[1; 64], shared_dep: false },
                        SlotPayload { slot_id: 2, bytes: &[2; 64], shared_dep: false },
                    ],
                    profiles: &[
                        PgoStartupProfile { slot_id: 0, startup_rank: Some(1), hot_entry_count: 2 },
                        PgoStartupProfile { slot_id: 1, startup_rank: Some(0), hot_entry_count: 4 },
                    ],
                    cap_manifest_digest: blaze_ids::b3::hash(b"test capability manifest"),
                    attestation_digest: blaze_ids::b3::hash(b"test attestation"),
                    max_chunk_bytes: 64,
                },
                alloc,
            ).map_err(|why| stream_error_to_cli(&StreamDriverError::Stream(why)))
                .expect("pack PGO-ordered BZST01"),
            |bundle| bundle.free(alloc),
        );
        let payload: Arc<[u8]> = Arc::from(bundle.payload_bytes());
        assert_eq!(&payload[..64], &[1; 64]);
        let gate = Arc::new(Gate::default());
        let origin = Server::start({
            let gate = Arc::clone(&gate);
            move |mut socket| {
                let Some((_, Some((start, end)))) = request(&mut socket) else {
                    return send(socket, "400 Bad Request", &[], None);
                };
                if end > 128 {
                    let open = gate.open.load(Ordering::Acquire);
                    gate.cold_requests.lock().expect("cold range log").push((start, end, open));
                    if !open {
                        return send(socket, "409 Conflict", &[], None);
                    }
                }
                let bytes = payload.get(start..end).expect("valid origin range");
                send(socket, "206 Partial Content", bytes, Some((start, end, payload.len())));
            }
        });
        let url = std::format!("http://{}/tool.bzst01.bin", origin.address);
        let mut driver = LinearGuard::new(
            StreamExecDriver::start_from_header(
                bundle.header_bytes(), &url, Some((bundle.package(), bundle.bin(), bundle.target())), PeerStats::default_origin_cdn(),
                &[], &mut store, alloc,
            ).map_err(|why| stream_error_to_cli(&why)).expect("start live BZST01 driver"),
            |driver| driver.free(alloc),
        );
        run_bzst01_streaming_package(
            &mut driver, &mut transport, &mut store, alloc,
            |ready, driver, transport, store, now_us| {
                assert!(!gate.open.load(Ordering::Acquire));
                assert!(gate.cold_requests.lock().expect("cold range log").is_empty());
                assert!(ready.launch_mode == LaunchMode::StreamingStartup);
                assert_eq!(ready.startup_bytes_downloaded, 128);
                assert_eq!(ready.remaining_background_chunks, 1);
                gate.open.store(true, Ordering::Release);
                let fault = driver.handle_lazy_slot_fault(2, transport, store, now_us, alloc)?;
                assert!(!fault.already_mapped);
                assert!(fault.woken_slots > 0);
                Ok(())
            },
        ).map_err(|why| stream_error_to_cli(&why)).expect("hand off verified startup spine");
        assert!(driver.scheduler().machine().is_complete());
        assert_eq!(gate.cold_requests.lock().expect("cold range log").as_slice(), &[(128, 192, true)]);
    });
}
