use std::io::{BufRead, BufReader, Write};
use std::net::{TcpListener, TcpStream};
use std::ops::Range;
use std::time::{Duration, Instant};

use blaze_cas::plain::{Namespace, Settings, seal_segment};
use blaze_ids::ContentId;
use blaze_keyed::exec::RecordRef;
use blaze_keyed::kind::Tag;
use blaze_own::{BrandedAlloc, LinearGuard, Share as _, Vec, with_brand};
use blaze_profile::ProfileStore;
use blaze_remote::store_bundle::{StoreBundleLimits, StoreBundleMeta, pack_store_bundle, parse_bundle_prefix};
use bstd::fs::Durable;
use bstd::mem::{Bytes, TASK_FRAME};
use bstd::path::Path;
use bstd::test::BUDGET;

use super::{EXECUTABLE_PAGE_TAG, InstallOptions, install_bzex01_via_range_transport, read_http_range};
use crate::prebuilt_run::{HttpStreamTransport, host_target_triple};
use crate::store::plain_place::{self, Facts};

fn reply(
    mut socket: TcpStream,
    a: &[u8],
    b: &[u8],
) -> (&'static str, Range<u64>) {
    socket.set_read_timeout(Some(Duration::from_secs(5))).expect("request timeout");
    socket.set_write_timeout(Some(Duration::from_secs(5))).expect("response timeout");
    let mut reader = BufReader::new(&mut socket);
    let mut line = std::string::String::new();
    reader.read_line(&mut line).expect("HTTP request line");
    let (app, bytes) = match line.split_ascii_whitespace().nth(1) {
        Some("/a.bzex01") => ("a", a),
        Some("/b.bzex01") => ("b", b),
        other => panic!("unexpected bundle request {other:?}"),
    };
    let mut range = None;
    loop {
        line.clear();
        assert_ne!(reader.read_line(&mut line).expect("HTTP header"), 0);
        if line == "\r\n" {
            break;
        }
        let Some((name, value)) = line.split_once(':') else { continue };
        if name.eq_ignore_ascii_case("range") {
            let (start, end) = value.trim().strip_prefix("bytes=").expect("bytes unit")
                .split_once('-').expect("start and end");
            let start = start.parse::<u64>().expect("range start");
            let last = end.parse::<u64>().expect("range end");
            range = Some(start..last.checked_add(1).expect("end in bounds"));
        }
    }
    let range = range.expect("every request is a Range request");
    let start = usize::try_from(range.start).expect("start fits usize");
    let end = usize::try_from(range.end).expect("end fits usize");
    let payload = bytes.get(start..end).expect("range within bundle");
    write!(
        socket,
        "HTTP/1.1 206 Partial Content\r\nContent-Range: bytes {}-{}/{}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
        start, end - 1, bytes.len(), payload.len(),
    ).expect("range response head");
    socket.write_all(payload).expect("range response bytes");
    (app, range)
}

#[test]
fn different_apps_reuse_shared_code_records_over_real_http_ranges() {
    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    let segment = |key, tag, body: &[u8]| {
        let mut bytes = std::vec::Vec::new_in(alloc);
        let rec = RecordRef { key, tag };
        seal_segment(Namespace::PUBLIC, &[(rec, body)], &mut bytes).expect("seal CodeRecord segment");
        bytes
    };

    let shared_payload = [0x73; 4096];
    let shared_segment = segment(ContentId::of("profile E2E shared record", &shared_payload), Tag(3), &shared_payload);
    let mut exec_key = [0; 32];
    exec_key[..8].copy_from_slice(b"BZEXE001");
    let a_payload = b"#!/bin/sh\nexit 11\n";
    let b_payload = b"#!/bin/sh\nexit 12\n";
    let a_unique = segment(ContentId(exec_key), EXECUTABLE_PAGE_TAG, a_payload);
    let b_unique = segment(ContentId(exec_key), EXECUTABLE_PAGE_TAG, b_payload);
    let meta = StoreBundleMeta {
        namespace: Namespace::PUBLIC,
        toolchain: "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
        target: host_target_triple(),
        cfg: "release",
    };
    let bundle = |unique: &[u8]| {
        let mut wire = Vec::new_in(alloc);
        pack_store_bundle(meta, &[shared_segment.as_slice(), unique], &mut wire, alloc)
            .expect("pack real app bundle");
        wire
    };
    let a = bundle(a_unique.as_slice());
    let b = bundle(b_unique.as_slice());
    let prefix_a = parse_bundle_prefix(a.as_slice(), StoreBundleLimits::DEFAULT, alloc).expect("app A directory");
    let prefix_b = parse_bundle_prefix(b.as_slice(), StoreBundleLimits::DEFAULT, alloc).expect("app B directory");
    let shared: std::vec::Vec<_> = prefix_b.entries.iter().filter(|entry|
        prefix_a.entries.iter().any(|a| a.extent == entry.extent)
    ).collect();
    assert_eq!(shared.len(), 1);
    let shared_range = shared[0].wire_offset..shared[0].wire_end();
    let b_unique = prefix_b.entries.iter().find(|entry| entry.extent != shared[0].extent).expect("app B unique segment");
    let b_unique_range = b_unique.wire_offset..b_unique.wire_end();

    let listener = TcpListener::bind("127.0.0.1:0").expect("bind local Range origin");
    listener.set_nonblocking(true).expect("nonblocking listener");
    let port = listener.local_addr().expect("local address").port();
    let a_wire = a.as_slice().to_vec();
    let b_wire = b.as_slice().to_vec();
    let server = std::thread::spawn(move || {
        let deadline = Instant::now() + Duration::from_secs(10);
        let mut requests = std::vec::Vec::new();
        // Two prefix reads and one payload read per bundle. App A's segments are contiguous.
        while requests.len() < 6 {
            match listener.accept() {
                Ok((socket, _)) => requests.push(reply(socket, &a_wire, &b_wire)),
                Err(error) if error.kind() == std::io::ErrorKind::WouldBlock => {
                    assert!(Instant::now() < deadline, "timed out waiting for expected Range requests");
                    std::thread::sleep(Duration::from_millis(1));
                }
                Err(error) => panic!("accept Range request: {error}"),
            }
        }
        requests
    });

    let temp = blaze_core::temp::TempDir::for_test("blaze-profile-range-e2e-");
    let io = bstd::test::native(temp.path()).expect("native profile world");
    let cx = io.cx(BUDGET, TASK_FRAME).expect("profile context");
    let root = io.need_fs().expect("native filesystem").root();
    let profile = Path::new("profile").expect("profile directory path");
    let home = root.make_dir(&cx, &profile, Durable::Yes).expect("create profile directory");
    let driver = root.lend(&Path::new("store").expect("store path"));
    let cfg = plain_place::config(driver.dir().share(), &Settings::default(), Facts { boot: Some(1), nonce: 3702 }, alloc);
    let lent = plain_place::open(driver, cfg, alloc).expect("open live Lent store");
    let clock = io.need_clock().expect("native clock");
    let mut transport = HttpStreamTransport::new(&clock, heap);

    with_brand(|brand| {
        let branded = BrandedAlloc::new(alloc, brand);
        let mut install = |command| {
            let url = std::format!("http://127.0.0.1:{port}/{command}.bzex01");
            let options = InstallOptions {
                command, target: meta.target, pin_generation: false, directory: None,
            };
            install_bzex01_via_range_transport(
                &cx, &home, &lent, &branded, options,
                |range| read_http_range(&mut transport, &url, range, alloc),
            ).expect("production range install")
        };
        let a = install("a");
        assert_eq!(a.generation.raw(), 1);
        assert_eq!(a.fast_path_hits, 0);
        let b = install("b");
        assert_eq!(b.generation.raw(), 2);
        assert_ne!(a.app_hash, b.app_hash);
        assert_eq!(b.fast_path_hits, u32::try_from(shared.len()).expect("shared count fits u32"));
        assert_eq!(b.bytes_fetched_shared, 0);
        assert_eq!(b.bytes_saved_via_range, shared_range.end - shared_range.start);

        let mut bytes = Bytes::new_in(cx.frame(), "profile range E2E read");
        home.read_all(&cx, &Path::new("profile.bzex01").expect("profile path"), &mut bytes)
            .expect("read both installed apps");
        let decoded = LinearGuard::new(
            ProfileStore::decode_wire(&branded, bytes.as_slice()).expect("verify persisted BZEX01"),
            |decoded| decoded.free(&branded),
        );
        assert_eq!(
            super::profile_segment(&decoded.store, shared[0]),
            Some(shared_segment.as_slice()),
            "the profile stores the uncompressed shared extent",
        );
        assert_eq!(
            super::cached_bundle_segment(&lent, shared[0]).expect("read cached extent"),
            Some(shared_segment.as_slice()),
        );
        let stats = decoded.store.dedup_stats();
        assert!(stats.shared_records_count > 0);
        assert!(stats.shared_bytes_saved > 0);
        assert!(stats.dedup_ratio_x1000 > 1000);
    });

    let requests = server.join().expect("read loopback request log");
    assert!(requests.iter().any(|(app, range)| *app == "a"
        && range.start <= shared_range.start && range.end >= shared_range.end));
    assert!(requests.iter().any(|(app, range)| *app == "b" && range == &b_unique_range));
    assert!(requests.iter().filter(|(app, _)| *app == "b").all(|(_, range)|
        range.end <= shared_range.start || range.start >= shared_range.end
    ));
}
