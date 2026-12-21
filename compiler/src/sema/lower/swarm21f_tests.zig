const root = @import("../lower.zig");
const std = root.std;
const workspace = root.workspace;
const resolve = root.resolve;
const typeck = root.typeck;
const lowerWorkspace = root.lowerWorkspace;

fn run(src: []const u8) !void {
    const gpa = std.testing.allocator;
    var loaded = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "swarm21f", src, .{ .include_tests = true });
    defer loaded.deinit(gpa);
    const ws = &loaded;
    const jit = @import("../../codegen/jit.zig");
    const arm = @import("../../codegen/aarch64.zig");
    const opt = @import("../../ir/opt.zig");
    var res = try resolve.resolveWorkspace(gpa, ws);
    defer res.deinit(gpa);
    var tc = try typeck.checkWorkspace(gpa, ws, &res);
    defer tc.deinit(gpa);
    var out = try lowerWorkspace(gpa, ws, &res, &tc, .{
        .test_mode = true,
        .test_filter = "",
        .test_panic_addr = @intFromPtr(&jit.blazeTestPanicUnwind),
    });
    defer out.deinit(gpa);
    try std.testing.expectEqual(1, out.test_fns.items.len);
    _ = try opt.optimizeModule(gpa, &out.module);
    try opt.validateModule(gpa, &out.module);
    var compiled = try arm.compileModule(gpa, &out.module, .native);
    defer compiled.deinit(gpa);
    var arena = try jit.JitArena.load(gpa, &compiled);
    defer arena.deinit();
    for (out.test_fns.items) |entry| {
        const result = try arena.callTestWithTimeout(entry.fn_id, 5000);
        errdefer std.debug.print("failed {s}\n", .{entry.name});
        try std.testing.expect(result == .passed);
    }
}

test "swarm21f socket address parsing and mutation" {
    const src = try std.fmt.allocPrint(std.testing.allocator,
        \\use std::net::Ipv4Addr;
        \\#[test] fn check() {{
        \\    let mut addr = "{f}".parse::<std::net::SocketAddr>().unwrap();
        \\    let local = "{f}".parse::<std::net::SocketAddrV4>().unwrap();
        \\    assert!(addr.ip().is_unspecified());
        \\    assert_eq!(local.port(), 2345);
        \\    addr.set_ip(Ipv4Addr::LOCALHOST.into());
        \\    assert!(addr.ip().is_loopback());
        \\    assert_eq!(addr.port(), 1234);
        \\    addr.set_port(local.port());
        \\    assert_eq!(addr.port(), 2345);
        \\    let bytes = addr.ip().octets();
        \\    let expected = local.ip().octets();
        \\    assert_eq!(bytes[0], expected[0]);
        \\    assert_eq!(bytes[3], expected[3]);
        \\}}
    , .{ std.Io.net.Ip4Address.unspecified(1234), std.Io.net.Ip4Address.loopback(2345) });
    defer std.testing.allocator.free(src);
    try run(src);
}

test "swarm21f UDP peek leaves the datagram queued with array buffers" {
    const src = try std.fmt.allocPrint(std.testing.allocator,
        \\use std::net::UdpSocket;
        \\use std::time::Duration;
        \\#[test] fn check() {{
        \\    let socket = UdpSocket::bind("{f}").unwrap();
        \\    socket.set_read_timeout(Some(Duration::from_millis(500))).unwrap();
        \\    let dst = socket.local_addr().unwrap();
        \\    let payload = [41u8, 42, 43];
        \\    assert_eq!(socket.send_to(&payload, dst).unwrap(), 3);
        \\    let mut prefix = [0u8; 2];
        \\    let (n, src) = socket.peek_from(&mut prefix).unwrap();
        \\    assert_eq!(n, 2);
        \\    assert_eq!(src.port(), dst.port());
        \\    assert_eq!(prefix[1], 42);
        \\    let mut buf = [0; 65536];
        \\    let (size, peer) = socket.recv_from(&mut buf).unwrap();
        \\    assert_eq!(size, 3);
        \\    assert_eq!(peer.port(), src.port());
        \\    assert_eq!(buf[2], 43);
        \\}}
    , .{std.Io.net.Ip4Address.loopback(0)});
    defer std.testing.allocator.free(src);
    try run(src);
}

test "swarm21f exact chunk count" {
    try run(
        \\#[test] fn check() {
        \\    let data = [1u8, 2, 3, 4, 5];
        \\    assert_eq!(data.chunks_exact(2).len(), 2);
        \\}
    );
}

test "swarm21f chained inclusive ranges" {
    try run(
        \\#[test] fn check() {
        \\    let mut digits = 0u32;
        \\    for id in (1u32..=4).chain(6..=8) { digits = digits * 10 + id; }
        \\    assert_eq!(digits, 1234678);
        \\}
    );
}

test "swarm21f position of missing option" {
    try run(
        \\#[test] fn check() {
        \\    let slots = [Some(4u32), None, Some(7)];
        \\    assert_eq!(slots.iter().position(Option::is_none).unwrap(), 1);
        \\}
    );
}

test "swarm21f flat map little endian bytes" {
    try run(
        \\#[test] fn check() {
        \\    let bytes: Vec<u8> = (0..3i16).flat_map(i16::to_le_bytes).collect();
        \\    assert_eq!(bytes.len(), 6);
        \\    assert_eq!(bytes[2], 1);
        \\    assert_eq!(bytes[4], 2);
        \\    assert_eq!(bytes[5], 0);
        \\}
    );
}

test "swarm21f mutable map values" {
    try run(
        \\use std::collections::BTreeMap;
        \\#[test] fn check() {
        \\    let mut map = BTreeMap::new();
        \\    map.insert(1u32, 8u32);
        \\    map.insert(2u32, 9u32);
        \\    for value in map.values_mut() { *value += 3; }
        \\    assert_eq!(*map.get(&1u32).unwrap(), 11);
        \\    assert_eq!(*map.get(&2u32).unwrap(), 12);
        \\}
    );
}

test "swarm21f returned exact size iterator" {
    try run(
        \\struct Numbers { xs: [u32; 3] }
        \\impl Numbers {
        \\    fn items(&self) -> impl ExactSizeIterator<Item = &u32> {
        \\        self.xs.iter()
        \\    }
        \\}
        \\#[test] fn check() {
        \\    let numbers = Numbers { xs: [5u32, 6, 7] };
        \\    let it = numbers.items();
        \\    let copy: Vec<u32> = it.cloned().collect();
        \\    assert_eq!(copy.len(), 3);
        \\    assert_eq!(copy[1], 6);
        \\}
    );
}

test "swarm21f mapped string slices" {
    try run(
        \\#[test] fn check() {
        \\    let names = [String::from("first"), String::from("last")];
        \\    assert_eq!(names.iter().map(String::as_str).next().unwrap(), "first");
        \\}
    );
}

test "swarm21f dispatch through nested trait object references" {
    try run(
        \\trait ReadValue { fn value(&self) -> u32; }
        \\struct Number { n: u32 }
        \\impl ReadValue for Number { fn value(&self) -> u32 { self.n } }
        \\fn read(x: &&&dyn ReadValue) -> u32 { x.value() }
        \\fn read_box(x: &&Box<dyn ReadValue>) -> u32 { x.value() }
        \\#[test] fn check() {
        \\    let number = Number { n: 13 };
        \\    let view: &dyn ReadValue = &number;
        \\    let boxed: Box<dyn ReadValue> = Box::new(Number { n: 27 });
        \\    assert_eq!(read(&&view), 13);
        \\    assert_eq!(read_box(&&boxed), 27);
        \\}
    );
}

test "swarm21f generic error conversion and borrowed option adapters" {
    try run(
        \\use std::fmt::Display;
        \\use std::sync::Arc;
        \\fn err<E: Display>(e: E) -> String { e.to_string() }
        \\#[test] fn check() {
        \\    let result: Result<u32, u32> = Err(42);
        \\    assert_eq!(result.map_err(err).unwrap_err(), "42");
        \\    let value = Arc::new(9u32);
        \\    let default = &3u32;
        \\    assert_eq!(*Some(&value).map_or(default, Arc::as_ref), 9);
        \\    let absent: Option<&Arc<u32>> = None;
        \\    assert_eq!(*absent.map_or(default, Arc::as_ref), 3);
        \\    assert_eq!(Some("owned").map(str::to_owned).unwrap(), "owned");
        \\}
    );
}

test "swarm21f slice chunks, repetition and array references" {
    try run(
        \\#[test] fn check() {
        \\    let bytes: &[u8] = b"abcde";
        \\    let copies = bytes.repeat(2);
        \\    assert_eq!(copies.len(), 10);
        \\    assert_eq!(copies[5], b'a');
        \\    let (first, tail) = bytes.split_first_chunk::<4>().unwrap();
        \\    assert_eq!(first[3], b'd');
        \\    assert_eq!(tail[0], b'e');
        \\    let (pairs, rest) = bytes.as_chunks::<2>();
        \\    assert_eq!(pairs.len(), 2);
        \\    assert_eq!(pairs[1][0], b'c');
        \\    assert_eq!(rest[0], b'e');
        \\    let nums = [3u32, 5, 7];
        \\    let refs = nums.each_ref();
        \\    assert_eq!(*refs[1], 5);
        \\}
    );
}

test "swarm21f ASCII, character patterns and string replacement" {
    try run(
        \\#[test] fn check() {
        \\    let bytes: &[u8] = &[65u8, 128];
        \\    assert!(!bytes.is_ascii());
        \\    assert!("fizz".is_ascii());
        \\    assert!("fizz".contains(&['a', 'z']));
        \\    assert!(!"foo".contains(&['a', 'z']));
        \\    let mut s = String::from("abcd");
        \\    s.replace_range(1..3, "xyz");
        \\    assert_eq!(s.as_str(), "axyzd");
        \\}
    );
}

test "swarm21f checked multiples and transposing nested results" {
    try run(
        \\#[test] fn check() {
        \\    assert_eq!(13u32.checked_next_multiple_of(5).unwrap(), 15);
        \\    assert!(255u8.checked_next_multiple_of(2).is_none());
        \\    let a: Option<Result<u32, u32>> = Some(Err(17));
        \\    assert_eq!(a.transpose().unwrap_err(), 17);
        \\    let b: Result<Option<u32>, u32> = Ok(Some(23));
        \\    assert_eq!(b.transpose().unwrap().unwrap(), 23);
        \\}
    );
}

test "swarm21f instant minimum, empty map removal and command arguments" {
    try run(
        \\use std::time::{Instant, Duration};
        \\use std::collections::BTreeMap;
        \\use std::process::Command;
        \\#[test] fn check() {
        \\    let now = Instant::now();
        \\    let later = now.checked_add(Duration::from_secs(1)).unwrap();
        \\    assert!(later > now);
        \\    assert_eq!(later.min(now), now);
        \\    let mut map: BTreeMap<u32, u32> = BTreeMap::new();
        \\    assert!(map.remove(&7u32).is_none());
        \\    let mut cmd = Command::new("example");
        \\    cmd.arg("first").arg("second");
        \\    assert_eq!(cmd.get_args().count(), 2);
        \\}
    );
}

test "swarm21f channel drains before disconnect" {
    try run(
        \\use std::sync::mpsc;
        \\use std::time::Duration;
        \\#[test] fn check() {
        \\    let empty = 0u64;
        \\    let timeout = 0u64;
        \\    let disconnected = 1u64;
        \\    let (tx, rx) = mpsc::channel::<u32>();
        \\    let other = tx.clone();
        \\    tx.send(13u32).unwrap();
        \\    drop(tx);
        \\    assert_eq!(rx.recv().unwrap(), 13);
        \\    assert_eq!(rx.try_recv().unwrap_err().0, empty);
        \\    assert_eq!(rx.recv_timeout(Duration::from_millis(1)).unwrap_err().0, timeout);
        \\    other.send(17u32).unwrap();
        \\    drop(other);
        \\    assert_eq!(rx.try_recv().unwrap(), 17);
        \\    assert_eq!(rx.try_recv().unwrap_err().0, disconnected);
        \\}
    );
}

test "swarm21f seek and existence" {
    try run(
        \\use std::fs::File;
        \\use std::io::{Seek, SeekFrom};
        \\use std::path::Path;
        \\#[test] fn check() {
        \\    assert!(Path::new("src/e2e_tests.zig").try_exists().unwrap());
        \\    assert!(!Path::new("src/swarm21f_missing").try_exists().unwrap());
        \\    let mut file = File::open("src/e2e_tests.zig").unwrap();
        \\    assert_eq!(file.seek(SeekFrom::Start(8)).unwrap(), 8);
        \\    assert_eq!(file.seek(SeekFrom::Current(-3)).unwrap(), 5);
        \\    let end = file.seek(SeekFrom::End(0)).unwrap();
        \\    assert!(end > 8);
        \\    assert_eq!(file.seek(SeekFrom::End(-2)).unwrap(), end - 2);
        \\}
    );
}

test "swarm21f mutex recovery and poison display" {
    try run(
        \\use std::sync::Mutex;
        \\struct PoisonError<T> { data: T }
        \\#[test] fn check() {
        \\    let m = Mutex::new(42u32);
        \\    let guard = m.lock().unwrap_or_else(|e| e.into_inner());
        \\    assert_eq!(*guard, 42);
        \\    let error = PoisonError { data: 9u32 };
        \\    assert_eq!(error.to_string(), "poisoned lock");
        \\}
    );
}

test "swarm21f exact slice pattern binds both words of a slice" {
    try run(
        \\fn read(parts: &[&[u8]]) -> usize {
        \\    if let [part] = parts { return part.len() + part[1] as usize; }
        \\    0
        \\}
        \\#[test] fn check() {
        \\    let a: &[u8] = &[3u8, 7];
        \\    assert_eq!(read(&[a, a]), 0);
        \\    assert_eq!(read(&[a]), 9);
        \\}
    );
}

test "swarm21f slice rest checks both ends and binds suffix" {
    try run(
        \\fn read(values: &[u8]) -> u8 {
        \\    if let [2, .., x, 8] = values { return x; }
        \\    0
        \\}
        \\#[test] fn check() {
        \\    assert_eq!(read(&[2, 8]), 0);
        \\    assert_eq!(read(&[2, 4, 8]), 4);
        \\    assert_eq!(read(&[2, 4, 6, 8]), 6);
        \\    assert_eq!(read(&[2, 4, 6, 9]), 0);
        \\    assert_eq!(read(&[1, 4, 6, 8]), 0);
        \\}
    );
}

test "swarm21f range pattern evaluates named constants" {
    try run(
        \\const LOW: usize = 3;
        \\const HIGH: usize = 4 * 3;
        \\fn inside(n: usize) -> bool {
        \\    match n { LOW..=HIGH => true, _ => false }
        \\}
        \\#[test] fn check() {
        \\    assert!(!inside(2));
        \\    assert!(inside(3));
        \\    assert!(inside(12));
        \\    assert!(!inside(13));
        \\}
    );
}

test "swarm21f reference operands use the integer value" {
    try run(
        \\fn split(value: &u8) {
        \\    assert_eq!(value & 15, 11);
        \\    assert_eq!(value >> 4, 10);
        \\}
        \\#[test] fn check() { split(&171u8); }
    );
}

test "swarm21f qualified tuple constructor" {
    try run(
        \\mod items { pub mod units { pub struct Count(pub u32); } }
        \\#[test] fn check() {
        \\    let n = items::units::Count(37u32);
        \\    assert_eq!(n.0, 37);
        \\}
    );
}

test "swarm21f imported unit and Self tuple constructors" {
    try run(
        \\enum State { Empty, Full(u32) }
        \\use State::Empty;
        \\impl State {
        \\    fn make(n: u32) -> Self { Self::Full(n) }
        \\}
        \\fn read(s: State) -> u32 {
        \\    match s { State::Empty => 0, State::Full(n) => n }
        \\}
        \\#[test] fn check() {
        \\    assert_eq!(read(Empty), 0);
        \\    assert_eq!(read(State::make(17)), 17);
        \\}
    );
}

test "swarm21f mutex default initializes inner value" {
    try run(
        \\use std::sync::Mutex;
        \\#[test] fn check() {
        \\    let m: Mutex<u32> = Mutex::default();
        \\    let guard = m.lock().unwrap_or_else(|e| e.into_inner());
        \\    assert_eq!(*guard, 0);
        \\}
    );
}

test "swarm21f env reads a process variable with or without a diagnostic" {
    try run(
        \\use std::env::consts;
        \\use std::env::consts::{ARCH, OS};
        \\#[test] fn check() {
        \\    assert!(ARCH.len() > 0);
        \\    assert!(OS.len() > 0);
        \\    assert_eq!(ARCH, consts::ARCH);
        \\    assert_eq!(OS, consts::OS);
        \\    assert_eq!(ARCH, std::env::consts::ARCH);
        \\    assert_eq!(OS, std::env::consts::OS);
        \\    let value: &'static str = env!("PATH");
        \\    assert!(value.len() > 0);
        \\    assert_eq!(value, env!("PATH", "missing search path"));
        \\}
    );
}

test "swarm21f continued format captures a constant alongside thirteen arguments" {
    try run(
        \\const COUNT: usize = 13;
        \\#[test] fn check() {
        \\    let text = format!(
        \\        "{COUNT}: {} {} {} {} {} {} \
        \\         {} {} {} {} {} {} {}",
        \\        1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13
        \\    );
        \\    assert_eq!(text, "13: 1 2 3 4 5 6 7 8 9 10 11 12 13");
        \\}
    );
}

test "swarm21f V6 constructor preserves the unspecified address" {
    try run(
        \\use std::net::{IpAddr, Ipv6Addr};
        \\#[test] fn check() {
        \\    let addr = IpAddr::V6(Ipv6Addr::from([0u8; 16]));
        \\    assert!(addr.is_unspecified());
        \\}
    );
}

test "swarm21f vector conversion infers width from the consumer" {
    try run(
        \\fn second(pair: [&str; 2]) -> Result<usize, u8> { Ok(pair[1].len()) }
        \\fn decode(line: &str) -> Result<usize, u8> {
        \\    let fields = line.split('\t').collect::<Vec<_>>().try_into().map_err(|_| 7u8)?;
        \\    second(fields)
        \\}
        \\#[test] fn check() {
        \\    assert_eq!(decode("a\txyz").unwrap(), 3usize);
        \\    assert!(decode("a").is_err());
        \\    assert!(decode("a\tb\tc").is_err());
        \\}
    );
}

test "swarm21f command lends stderr to a reader" {
    try run(
        \\use std::process::{Command, Stdio};
        \\use std::io::{BufRead, BufReader};
        \\#[test] fn check() {
        \\    let mut cmd = Command::new("/bin/sh");
        \\    cmd.arg("-c").arg("echo x >&2").stderr(Stdio::piped());
        \\    let mut child = cmd.spawn().unwrap();
        \\    drop(cmd);
        \\    let mut reader = BufReader::new(child.stderr.as_mut().unwrap());
        \\    let mut line = String::new();
        \\    let n = reader.read_line(&mut line).unwrap();
        \\    assert!(child.wait().unwrap().success());
        \\    assert_eq!(n, 2usize);
        \\    assert_eq!(line.as_str(), "x\n");
        \\}
    );
}

test "swarm21f result map drop preserves errors" {
    try run(
        \\fn value(ok: bool) -> Result<u32, u8> {
        \\    if ok { Ok(42u32) } else { Err(3u8) }
        \\}
        \\fn discard(ok: bool) -> Result<(), u8> {
        \\    value(ok).map(drop)
        \\}
        \\#[test] fn check() {
        \\    assert!(discard(true).is_ok());
        \\    assert_eq!(discard(false).unwrap_err(), 3u8);
        \\}
    );
}

test "swarm21f mapped optional array supports iteration" {
    try run(
        \\#[test] fn check() {
        \\    let a = 1u64;
        \\    let b = 2u64;
        \\    let items = [&a, &b].map(|x| Some(*x));
        \\    assert!(items.iter().all(|item| item.unwrap_or(0) > 0));
        \\    assert!(!items.iter().all(|item| item.unwrap_or(0) == 1));
        \\}
    );
}

test "swarm21f array conversion follows a destructured closure parameter" {
    try run(
        \\fn parse(line: &str, consume: impl Fn([&str; 2]) -> Result<usize, u8>) -> Result<usize, u8> {
        \\    let fields = line.split('\t').collect::<Vec<_>>().try_into().map_err(|_| 1u8)?;
        \\    consume(fields)
        \\}
        \\#[test] fn check() {
        \\    assert_eq!(parse("x\tyz", |[a, b]| Ok(a.len() + b.len())).unwrap(), 3usize);
        \\    let short: Result<[u8; 2], Vec<u8>> = vec![9u8].try_into();
        \\    let original = short.unwrap_err();
        \\    assert_eq!(original.len(), 1usize);
        \\    assert_eq!(original[0], 9u8);
        \\}
    );
}

test "swarm21f hex pairs collect and convert" {
    try run(
        \\fn decode(s: &str) -> Result<Vec<u8>, u8> {
        \\    let digit = |b: u8| -> Result<u32, u8> { (b as char).to_digit(16).ok_or(1u8) };
        \\    s.as_bytes().chunks_exact(2).map(|p| Ok((digit(p[0])? * 16 + digit(p[1])?) as u8)).collect()
        \\}
        \\fn bytes<const N: usize>(s: &str) -> [u8; N] {
        \\    std::convert::TryInto::try_into(decode(s).unwrap()).unwrap()
        \\}
        \\#[test] fn check() {
        \\    assert_eq!(bytes::<3>("aF1300"), [175u8, 19, 0]);
        \\    assert!(decode("0g").is_err());
        \\}
    );
}

test "swarm21f overlapping and partial slices" {
    try run(
        \\#[test] fn check() {
        \\    let v = vec![1u8, 2, 3];
        \\    assert!(v.windows(2).any(|w| w == [2u8, 3]));
        \\    assert_eq!((&v).windows(4).len(), 0usize);
        \\    let a = [1u8, 2, 3];
        \\    assert_eq!(a.windows(2).rev().next().unwrap()[0], 2u8);
        \\    assert_eq!((&a).chunks(2).count(), 2usize);
        \\    let s: &[u8] = &a;
        \\    assert_eq!(s.chunks_exact(2).count(), 1usize);
        \\}
    );
}

test "swarm21f slice reader advances" {
    try run(
        \\fn take(input: &mut &[u8]) -> u8 {
        \\    let mut bytes = [0u8; 2];
        \\    std::io::Read::read_exact(input, &mut bytes).unwrap();
        \\    bytes[1]
        \\}
        \\#[test] fn check() {
        \\    let mut s: &[u8] = &[1u8, 2, 3];
        \\    assert_eq!(take(&mut s), 2u8);
        \\    assert_eq!(s.len(), 1usize);
        \\    assert_eq!(s[0], 3u8);
        \\    let mut buf = [0u8; 2];
        \\    assert!(std::io::Read::read_exact(&mut s, &mut buf).is_err());
        \\    assert!(s.is_empty());
        \\}
    );
}

test "swarm21f map slots" {
    try run(
        \\use std::collections::BTreeMap;
        \\use std::collections::btree_map::Entry;
        \\#[test] fn check() {
        \\    let mut m: BTreeMap<u32, u32> = BTreeMap::new();
        \\    if let Entry::Vacant(slot) = m.entry(3u32) {
        \\        *slot.insert(5u32) += 1;
        \\    }
        \\    if let Entry::Occupied(mut slot) = m.entry(3u32) {
        \\        assert_eq!(*slot.key(), 3u32);
        \\        assert_eq!(*slot.get(), 6u32);
        \\        *slot.get_mut() += 1;
        \\        assert_eq!(slot.remove(), 7u32);
        \\    } else { panic!(); }
        \\    assert!(m.is_empty());
        \\}
    );
}

test "swarm21f argument errors convert to boxed errors" {
    try run(
        \\fn value(item: Option<String>) -> Result<String, Box<dyn std::error::Error>> {
        \\    let v = item.ok_or_else(|| format!("missing"))?;
        \\    Ok(v)
        \\}
        \\#[test] fn check() {
        \\    assert!(value(None).is_err());
        \\    assert!(value(Some(String::new())).is_ok());
        \\}
    );
}

test "swarm21f debug builder formats nested floats" {
    try run(
        \\use std::fmt;
        \\#[derive(Debug)]
        \\struct Point { x: f64 }
        \\struct Line { start: Point }
        \\impl fmt::Debug for Line {
        \\    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        \\        f.debug_struct("Line").field("start", &self.start).finish()
        \\    }
        \\}
        \\#[test] fn check() {
        \\    let line = Line { start: Point { x: 1.25 } };
        \\    let text = format!("{:?}", line);
        \\    assert!(text.contains("1.25"));
        \\}
    );
}

test "swarm21f UDP receives into inferred arrays through borrowed tuple loop bindings" {
    const addr = std.Io.net.Ip4Address.loopback(0);
    const src = try std.fmt.allocPrint(std.testing.allocator,
        \\use std::net::UdpSocket;
        \\use std::time::Duration;
        \\#[test] fn check() {{
        \\    let a = UdpSocket::bind("{f}").unwrap();
        \\    let b = UdpSocket::bind("{f}").unwrap();
        \\    let mut total = 0usize;
        \\    for (src, dst, bytes) in [(&a, &b, vec![11u8, 12]), (&b, &a, vec![21u8, 22, 23])] {{
        \\        dst.set_read_timeout(Some(Duration::from_millis(500))).unwrap();
        \\        src.send_to(&bytes, dst.local_addr().unwrap()).unwrap();
        \\        let mut buf = [0; 512];
        \\        let (len, from) = dst.recv_from(&mut buf).unwrap();
        \\        assert_eq!(from.port(), src.local_addr().unwrap().port());
        \\        assert_eq!(len, bytes.len());
        \\        assert_eq!(buf[1], bytes[1]);
        \\        total += len;
        \\    }}
        \\    assert_eq!(total, 5);
        \\}}
    , .{ addr, addr });
    defer std.testing.allocator.free(src);
    try run(src);
}

test "swarm21f TCP listener operations lower with a typed descriptor parameter" {
    const gpa = std.testing.allocator;
    // Enqueue the parameterized function as an IR root without invoking it.
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "listener",
        \\use std::net::TcpListener;
        \\#[test] fn check(listener: TcpListener) {
        \\    listener.set_nonblocking(true).unwrap();
        \\    let addr = listener.local_addr().unwrap();
        \\    let (stream, peer) = listener.accept().unwrap();
        \\    stream.set_nodelay(true).unwrap();
        \\    let mut peek_buf = [0u8; 8];
        \\    let _ = stream.peek(&mut peek_buf).unwrap();
        \\    let ports = (addr.port(), peer.port());
        \\    let copy = listener.try_clone().unwrap();
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var tc = try typeck.checkWorkspace(gpa, &ws, &res);
    defer tc.deinit(gpa);
    var out = try lowerWorkspace(gpa, &ws, &res, &tc, .{ .test_mode = true });
    defer out.deinit(gpa);
    try std.testing.expectEqual(1, out.test_fns.items.len);
    try std.testing.expectEqual(0, out.diagnostics.items.len);
    try @import("../../ir/opt.zig").validateModule(gpa, &out.module);
}

test "swarm21f local closures preserve annotated and chained return types" {
    try run(
        \\#[test] fn check() {
        \\    let parse_opt = |b: u8| -> Option<u8> { if b == 0 { None } else { Some(b) } };
        \\    assert_eq!(parse_opt(7).unwrap(), 7);
        \\    assert!(parse_opt(0).is_none());
        \\    let digit = |b: u8| (b as char).to_digit(16).ok_or(1u8);
        \\    assert_eq!(digit(b'f').unwrap(), 15u32);
        \\    assert_eq!(digit(b'g'), Err(1u8));
        \\}
    );
}

test "swarm21f local closure infers mapped array elements for iteration" {
    try run(
        \\#[test] fn check() {
        \\    let sizes = || [1u32, 2u32].map(|x| Some(x * 10));
        \\    let values = sizes();
        \\    let mut it = values.iter();
        \\    assert_eq!(*it.next().unwrap(), Some(10u32));
        \\    assert_eq!(*it.next().unwrap(), Some(20u32));
        \\}
    );
}

test "swarm21f local closure infers struct variant and coerces borrowed fields in a tuple" {
    try run(
        \\enum Addr { V4 { ip: [u8; 4], port: u16 } }
        \\#[test] fn check() {
        \\    let mk = |p: u16| Addr::V4 { ip: [127, 0, 0, 1], port: p };
        \\    let addr = mk(8080);
        \\    let Addr::V4 { ip, port } = &addr;
        \\    let parts: (u8, &[u8], u16) = (4, ip, *port);
        \\    assert_eq!(parts.0, 4);
        \\    assert_eq!(parts.1.len(), 4);
        \\    assert_eq!(parts.1[0], 127);
        \\    assert_eq!(parts.2, 8080);
        \\}
    );
}

test "swarm21f binding captures every nested or pattern alternative" {
    try run(
        \\fn escape(ch: char) -> char {
        \\    match ch { c @ ('"' | '\\' | '/') => c, _ => 'x' }
        \\}
        \\#[test] fn check() {
        \\    assert_eq!(escape('"'), '"');
        \\    assert_eq!(escape('\\'), '\\');
        \\    assert_eq!(escape('/'), '/');
        \\    assert_eq!(escape('q'), 'x');
        \\}
    );
}

test "swarm21f channel infers String from send" {
    try run(
        \\use std::sync::mpsc;
        \\#[test] fn check() {
        \\    let (tx, rx) = mpsc::channel();
        \\    tx.send(String::from("ping")).unwrap();
        \\    assert_eq!(rx.recv().unwrap(), "ping");
        \\}
    );
}

test "swarm21f Reverse sorts descending and destructures by value and mutable reference" {
    try run(
        \\use std::cmp::Reverse;
        \\#[test] fn check() {
        \\    let mut items = Vec::new();
        \\    items.push((Reverse(3u128), 1u8));
        \\    items.push((Reverse(9u128), 2u8));
        \\    items.sort();
        \\    let mut order = 0u8;
        \\    for (Reverse(mut v), id) in items {
        \\        assert_eq!(v, if id == 2 { 9u128 } else { 3u128 });
        \\        v += 1;
        \\        assert!(v == 10 || v == 4);
        \\        order = order * 10 + id;
        \\    }
        \\    assert_eq!(order, 21);
        \\    let mut key = Reverse(7u128);
        \\    let Reverse(r) = &mut key;
        \\    *r += 2;
        \\    assert_eq!(key.0, 9);
        \\}
    );
}

test "swarm21f BTreeMap equality compares entries directly and inside structs" {
    try run(
        \\use std::collections::BTreeMap;
        \\#[derive(PartialEq)]
        \\struct Table { entries: BTreeMap<u8, u16> }
        \\#[test] fn check() {
        \\    let mut a = BTreeMap::new();
        \\    let mut b = BTreeMap::new();
        \\    a.insert(1, 10);
        \\    a.insert(2, 20);
        \\    b.insert(2, 20);
        \\    assert!(a != b);
        \\    b.insert(1, 10);
        \\    assert!(a == b);
        \\    assert!(!(a != b));
        \\    let left = Table { entries: a };
        \\    let mut right = Table { entries: b };
        \\    assert!(left == right);
        \\    right.entries.insert(1, 11);
        \\    assert!(left.entries != right.entries);
        \\    assert!(left != right);
        \\}
    );
}

test "swarm21f BTreeSet equality ignores insertion order and checks membership" {
    try run(
        \\use std::collections::BTreeSet;
        \\#[test] fn check() {
        \\    let mut a = BTreeSet::new();
        \\    let mut b = BTreeSet::new();
        \\    a.insert(1u8);
        \\    a.insert(2u8);
        \\    b.insert(2u8);
        \\    assert!(a != b);
        \\    b.insert(1u8);
        \\    assert!(a == b);
        \\    assert!(!(a != b));
        \\    a.insert(3u8);
        \\    b.insert(4u8);
        \\    assert!(a != b);
        \\}
    );
}

test "swarm21f HashMap equality compares entries directly and inside structs" {
    try run(
        \\use std::collections::HashMap;
        \\#[derive(PartialEq)]
        \\struct Table { entries: HashMap<u8, u16> }
        \\#[test] fn check() {
        \\    let mut a = HashMap::new();
        \\    let mut b = HashMap::new();
        \\    a.insert(1, 10);
        \\    a.insert(2, 20);
        \\    b.insert(2, 20);
        \\    assert!(a != b);
        \\    b.insert(1, 10);
        \\    assert!(a == b);
        \\    assert!(!(a != b));
        \\    let left = Table { entries: a };
        \\    let mut right = Table { entries: b };
        \\    assert!(left == right);
        \\    right.entries.insert(1, 11);
        \\    assert!(left.entries != right.entries);
        \\    assert!(left != right);
        \\}
    );
}

test "swarm21f HashSet equality ignores insertion order and checks membership" {
    try run(
        \\use std::collections::HashSet;
        \\#[test] fn check() {
        \\    let mut a = HashSet::new();
        \\    let mut b = HashSet::new();
        \\    a.insert(1u8);
        \\    a.insert(2u8);
        \\    b.insert(2u8);
        \\    assert!(a != b);
        \\    b.insert(1u8);
        \\    assert!(a == b);
        \\    assert!(!(a != b));
        \\    a.insert(3u8);
        \\    b.insert(4u8);
        \\    assert!(a != b);
        \\}
    );
}

test "swarm21f IP constants agree with constructors" {
    try run(
        \\use std::net::{Ipv4Addr, Ipv6Addr};
        \\#[test] fn check() {
        \\    assert_eq!(Ipv4Addr::LOCALHOST, Ipv4Addr::new(127, 0, 0, 1));
        \\    assert_eq!(Ipv4Addr::from([127, 0, 0, 1]), Ipv4Addr::LOCALHOST);
        \\    assert_eq!(Ipv4Addr::UNSPECIFIED.octets(), [0u8; 4]);
        \\    assert_eq!(Ipv6Addr::LOCALHOST.octets()[15], 1);
        \\    assert_eq!(Ipv6Addr::LOCALHOST.octets()[0], 0);
        \\}
    );
}

test "swarm21f TCP connects to an ephemeral loopback listener" {
    try run(
        \\use std::net::{Ipv4Addr, SocketAddr, TcpListener, TcpStream};
        \\#[test] fn check() {
        \\    let listener = TcpListener::bind(SocketAddr::from((Ipv4Addr::LOCALHOST, 0))).unwrap();
        \\    let addr = listener.local_addr().unwrap();
        \\    assert_ne!(addr.port(), 0);
        \\    let stream = TcpStream::connect(addr);
        \\    assert!(stream.is_ok());
        \\}
    );
}

test "swarm21f Cursor advances between reads" {
    try run(
        \\use std::io::Read;
        \\#[test] fn check() {
        \\    let mut cur = std::io::Cursor::new(vec![10u8, 20, 30, 40]);
        \\    let mut buf = [0u8; 2];
        \\    assert_eq!(cur.read(&mut buf).unwrap(), 2);
        \\    assert_eq!(buf, [10, 20]);
        \\    assert_eq!(cur.read(&mut buf).unwrap(), 2);
        \\    assert_eq!(buf, [30, 40]);
        \\}
    );
}

test "swarm21f offset_of includes padding and nested field offsets" {
    try run(
        \\use core::mem::offset_of;
        \\#[repr(C)] struct Pair { first: u8, second: u64 }
        \\#[repr(C)] struct Outer { tag: u32, inner: Pair }
        \\#[test] fn check() {
        \\    assert_eq!(core::mem::offset_of!(Pair, first), 0);
        \\    assert_eq!(offset_of!(Pair, second), 8);
        \\    assert_eq!(offset_of!(Outer, inner.second), 16);
        \\}
    );
}

test "swarm21f null pointers and cloned Arc pointer identity" {
    try run(
        \\use core::ptr::{null, null_mut};
        \\use std::sync::Arc;
        \\#[test] fn check() {
        \\    assert!(null::<u8>().is_null());
        \\    assert!(null_mut::<u32>().is_null());
        \\    let a = Arc::new(7u32);
        \\    let b = Arc::clone(&a);
        \\    assert!(!Arc::as_ptr(&a).is_null());
        \\    assert!(Arc::as_ptr(&a) == Arc::as_ptr(&b));
        \\}
    );
}

test "swarm21f catch_unwind returns the closure value" {
    try run(
        \\#[test] fn check() {
        \\    assert_eq!(std::panic::catch_unwind(|| 42u32).unwrap(), 42);
        \\}
    );
}

test "swarm21f byte string pattern matches the full slice" {
    try run(
        \\fn hello(bytes: &[u8]) -> bool {
        \\    match bytes { b"hello" => true, _ => false }
        \\}
        \\#[test] fn check() {
        \\    assert!(hello(b"hello"));
        \\    assert!(!hello(b"hellx"));
        \\    assert!(!hello(b"hell"));
        \\}
    );
}

test "swarm21f alternate lowercase hex includes the prefix" {
    try run(
        \\#[test] fn check() {
        \\    assert_eq!(format!("{:#x}", 42u32), "0x2a");
        \\}
    );
}

test "swarm21f downstream struct and call infer distinct const array lengths" {
    try run(
        \\struct Header { bytes: [u8; 4] }
        \\fn field<const N: usize>(byte: u8) -> Result<[u8; N], ()> { Ok([byte; N]) }
        \\fn pair(bytes: [u8; 2]) -> u8 { bytes[1] }
        \\#[test] fn check() {
        \\    let bytes = field(7).unwrap();
        \\    let header = Header { bytes };
        \\    assert_eq!(header.bytes[3], 7);
        \\    let other = field(9).unwrap();
        \\    assert_eq!(pair(other), 9);
        \\}
    );
}

test "swarm21f mapped address preserves both octet order and port" {
    try run(
        \\use std::net::{Ipv4Addr, SocketAddr};
        \\#[test] fn check() {
        \\    let v4 = Ipv4Addr::LOCALHOST;
        \\    let mapped = v4.to_ipv6_mapped();
        \\    let bytes = mapped.octets();
        \\    assert_eq!(bytes[9], 0);
        \\    assert_eq!(bytes[10], 255);
        \\    assert_eq!(bytes[11], 255);
        \\    assert_eq!(bytes[12], v4.octets()[0]);
        \\    assert_eq!(bytes[15], v4.octets()[3]);
        \\    let addr = SocketAddr::from((mapped, 42u16));
        \\    assert_eq!(addr.port(), 42);
        \\    assert_eq!(SocketAddr::from((bytes, 42u16)), addr);
        \\}
    );
}

test "swarm21f entry field writes update the stored value" {
    try run(
        \\use std::collections::HashMap;
        \\struct Pair { first: u32, second: u32 }
        \\#[test] fn check() {
        \\    let mut map: HashMap<u32, Pair> = HashMap::new();
        \\    let pair = map.entry(1).or_insert(Pair { first: 3, second: 4 });
        \\    pair.second = 11;
        \\    pair.second -= pair.first;
        \\    let again = map.entry(1).or_insert(Pair { first: 0, second: 0 });
        \\    assert_eq!(again.second, 8);
        \\    assert_eq!(again.first, 3);
        \\}
    );
}

test "swarm21f nested struct variant checks the inner discriminant" {
    try run(
        \\enum Event { Skip, Change { old: u32, new: u32 } }
        \\fn delta(event: Option<Event>) -> u32 {
        \\    if let Some(Event::Change { old, new }) = event { return new - old; }
        \\    0
        \\}
        \\#[test] fn check() {
        \\    assert_eq!(delta(Some(Event::Change { old: 4, new: 9 })), 5);
        \\    assert_eq!(delta(Some(Event::Skip)), 0);
        \\    assert_eq!(delta(None), 0);
        \\}
    );
}

test "swarm21f mutable stream suffix leaves the prefix intact" {
    try run(
        \\use std::io::{Read, Write};
        \\use std::net::{Ipv4Addr, SocketAddr, TcpListener, TcpStream};
        \\#[test] fn check() {
        \\    let listener = TcpListener::bind(SocketAddr::from((Ipv4Addr::LOCALHOST, 0))).unwrap();
        \\    let mut tx = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
        \\    let (mut rx, _) = listener.accept().unwrap();
        \\    tx.write_all(&[7u8, 8]).unwrap();
        \\    drop(tx);
        \\    let mut buf = [3u8; 3];
        \\    let start = 1usize;
        \\    rx.read_exact(&mut buf[start..]).unwrap();
        \\    assert_eq!(buf, [3u8, 7, 8]);
        \\}
    );
}

test "swarm21f child working directory is local to the command" {
    try run(
        \\use std::process::Command;
        \\#[test] fn check() {
        \\    let before = std::env::current_dir().unwrap();
        \\    let mut cmd = Command::new("/bin/sh");
        \\    cmd.current_dir("/").arg("-c").arg("test \"$PWD\" = /");
        \\    let mut child = cmd.spawn().unwrap();
        \\    assert!(child.wait().unwrap().success());
        \\    assert_eq!(std::env::current_dir().unwrap(), before);
        \\}
    );
}

test "swarm21f producer determines mutable closure argument and iteration type" {
    try run(
        \\fn apply<T>(mut make: impl FnMut() -> T, mut visit: impl FnMut(&mut T)) {
        \\    let mut data = make();
        \\    visit(&mut data);
        \\}
        \\fn each<T>(make: impl FnMut() -> Vec<T>, mut visit: impl FnMut(&mut T)) {
        \\    apply(make, |values| {
        \\        assert_eq!(values.len(), 2);
        \\        for value in values { visit(value); }
        \\    });
        \\}
        \\fn check_value(value: &mut u32) { assert_eq!(*value, 7); }
        \\#[test] fn check() {
        \\    each(|| vec![7u32, 7], &check_value);
        \\}
    );
}

test "swarm21f returning a file inside a record preserves its descriptor" {
    try run(
        \\use std::fs::File;
        \\use std::io::Read;
        \\struct Reader { file: File }
        \\fn reader() -> Reader {
        \\    let file = File::open("/dev/null").unwrap();
        \\    let owner = Reader { file };
        \\    return owner;
        \\}
        \\#[test] fn check() {
        \\    let mut owner = reader();
        \\    let mut buf = [0u8; 1];
        \\    assert_eq!(owner.file.read(&mut buf).unwrap(), 0);
        \\}
    );
}

test "swarm21f file cleanup releases locks on scope exits and replacement" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const io = std.testing.io;
    var buf: [96]u8 = undefined;
    const path = try std.fmt.bufPrint(&buf, "/tmp/blaze_scope_lock_{d}", .{std.c.getpid()});
    const file = try std.Io.Dir.createFileAbsolute(io, path, .{ .exclusive = true });
    file.close(io);
    defer std.Io.Dir.deleteFileAbsolute(io, path) catch |err| std.debug.panic("cleanup {s}: {s}", .{ path, @errorName(err) });
    const src = try std.fmt.allocPrint(std.testing.allocator,
        \\use std::fs::File;
        \\fn open_file() -> File {{ File::open("{s}").unwrap() }}
        \\fn fail() -> Result<(), u32> {{ Err(9) }}
        \\fn leave(early: bool) -> Result<(), u32> {{
        \\    let file = open_file();
        \\    file.try_lock().unwrap();
        \\    if early {{ return Ok(()); }}
        \\    fail()?;
        \\    Ok(())
        \\}}
        \\#[test] fn check() {{
        \\    {{
        \\        let file = open_file();
        \\        file.try_lock().unwrap();
        \\    }}
        \\    assert!(leave(true).is_ok());
        \\    assert_eq!(leave(false).unwrap_err(), 9);
        \\    let mut count = 0;
        \\    loop {{
        \\        let file = open_file();
        \\        file.try_lock().unwrap();
        \\        count += 1;
        \\        if count < 2 {{ continue; }}
        \\        break;
        \\    }}
        \\    let mut slot = open_file();
        \\    slot.try_lock().unwrap();
        \\    slot = open_file();
        \\    slot.try_lock().unwrap();
        \\}}
    , .{path});
    defer std.testing.allocator.free(src);
    try run(src);
}

test "swarm21f expected success type selects associated trait function" {
    try run(
        \\trait Make { fn make() -> Result<Self, u8>; }
        \\impl Make for u16 { fn make() -> Result<Self, u8> { Ok(7) } }
        \\fn build() -> Result<u16, u8> {
        \\    let value: u16 = Make::make()?;
        \\    Ok(value)
        \\}
        \\#[test] fn check() { assert_eq!(build().unwrap(), 7); }
    );
}

test "swarm21f references compare record values across allocations" {
    try run(
        \\#[derive(PartialEq)] struct Key([u8; 2]);
        \\#[test] fn check() {
        \\    let a = Key([1, 2]);
        \\    let b = Key([1, 2]);
        \\    assert!(&a == &b);
        \\    assert!(&a != &Key([1, 3]));
        \\}
    );
}

test "swarm21f chained bitwise operators call record trait implementations" {
    try run(
        \\use std::ops::{BitOr, BitAnd};
        \\#[derive(Clone, Copy)] struct Bits(u8);
        \\impl BitOr for Bits {
        \\    type Output = Self;
        \\    fn bitor(self, rhs: Self) -> Self { Bits(self.0 | rhs.0) }
        \\}
        \\impl BitAnd for Bits {
        \\    type Output = Self;
        \\    fn bitand(self, rhs: Self) -> Self { Bits(self.0 & rhs.0) }
        \\}
        \\#[test] fn check() { assert_eq!(((Bits(3) | Bits(4)) & Bits(6)).0, 6); }
    );
}

test "swarm21f datagram descriptors survive record construction and IPv6 round trips" {
    try run(
        \\use std::net::UdpSocket;
        \\struct Endpoint { socket: UdpSocket }
        \\fn wrap(socket: UdpSocket) -> Endpoint { Endpoint { socket } }
        \\#[test] fn check() {
        \\    assert!(UdpSocket::bind("[::1]:65536").is_err());
        \\    let a = UdpSocket::bind("[::1]:0").map(wrap).unwrap();
        \\    let addr = a.socket.local_addr().unwrap();
        \\    assert!(addr.is_ipv6());
        \\    assert_eq!(a.socket.send_to(b"z", addr).unwrap(), 1);
        \\    let mut buf = [0u8; 1];
        \\    let (n, from) = a.socket.recv_from(&mut buf).unwrap();
        \\    assert_eq!(n, 1);
        \\    assert_eq!(from, addr);
        \\    assert_eq!(buf[0], b'z');
        \\}
    );
}

test "scalar patterns inspect borrowed option payloads in tuples" {
    try run(
        \\fn classify(data: &[u8]) -> u8 {
        \\    match (data.get(0), data.len()) {
        \\        (Some(4), 1) => 1,
        \\        (Some(5..=8), 1) => 2,
        \\        _ => 0,
        \\    }
        \\}
        \\#[test] fn check() {
        \\    assert_eq!(classify(&[4]), 1);
        \\    assert_eq!(classify(&[7]), 2);
        \\    assert_eq!(classify(&[9]), 0);
        \\    assert_eq!(classify(&[]), 0);
        \\}
    );
}

test "swarm21f mixed address families preserve predicates across array storage" {
    try run(
        \\use std::net::{IpAddr, Ipv4Addr, Ipv6Addr};
        \\#[test] fn check() {
        \\    let ips = [IpAddr::V4(Ipv4Addr::new(127,0,0,1)), IpAddr::V6(Ipv6Addr::from([0u8;16]))];
        \\    assert!(ips[0].is_loopback());
        \\    assert!(ips[1].is_unspecified());
        \\    assert_eq!(ips[1], IpAddr::V6(Ipv6Addr::from([0u8;16])));
        \\    assert!(!ips[1].is_loopback());
        \\}
    );
}

test "swarm21f empty leading variant keeps subsequent integer width" {
    try run(
        \\#[test] fn check() {
        \\    let values = [None, Some(5u16)];
        \\    assert_eq!(values[1].unwrap().to_be_bytes().len(), 2);
        \\}
    );
}

test "array trait methods bind receiver width" {
    try run(
        \\trait Width { fn width(&self) -> usize; fn zeros() -> Self; }
        \\impl<const N: usize> Width for [u8; N] {
        \\    fn width(&self) -> usize { N }
        \\    fn zeros() -> Self { [0u8; N] }
        \\}
        \\#[test] fn check() {
        \\    let x: [u8; 3] = Width::zeros();
        \\    let y: [u8; 5] = Width::zeros();
        \\    assert_eq!(x.width(), 3);
        \\    assert_eq!(y.width(), 5);
        \\}
    );
}

test "swarm21f initially empty option retains a later vector payload" {
    try run(
        \\#[test] fn check() {
        \\    let mut opt = None;
        \\    for n in [7u8] { opt = Some(vec![n, 2]); }
        \\    assert_eq!(opt, Some(vec![7u8, 2]));
        \\}
    );
}

test "swarm21f keyed extrema keep first minimum and last maximum" {
    try run(
        \\#[test] fn check() {
        \\    let values = [(3u8,1u8), (3u8,2u8)];
        \\    assert_eq!(values.iter().min_by_key(|row| row.0).unwrap().1, 1);
        \\    assert_eq!(values.iter().max_by_key(|row| row.0).unwrap().1, 2);
        \\}
    );
}

test "swarm21f slice extension constrains later unsuffixed pushes" {
    try run(
        \\fn encode(input: &[u8]) -> Vec<u8> {
        \\    let mut data = Vec::new();
        \\    data.extend_from_slice(input);
        \\    data.push(0);
        \\    data
        \\}
        \\#[test] fn check() { assert_eq!(encode(b"abc"), b"abc\0"); }
    );
}

test "nested flatten and integer distances" {
    try run(
        \\#[test] fn check() {
        \\    let mut parts: Vec<Option<Vec<u8>>> = vec![Some(vec![3u8]), None, Some(vec![4u8, 5u8])];
        \\    let bytes: Vec<u8> = parts.drain(..).flatten().flatten().collect();
        \\    assert_eq!(bytes, vec![3u8, 4u8, 5u8]);
        \\    assert_eq!(3u8.wrapping_neg(), 253u8);
        \\    assert_eq!((-128i8).abs_diff(127i8), 255u8);
        \\    assert_eq!(3u128.abs_diff(8u128), 5u128);
        \\}
    );
}

test "swarm21f array loop preserves record stride when a closure shadows a function" {
    try run(
        \\struct Record { first: u64, last: u64 }
        \\fn accept(x: u8) -> bool { x == 1 }
        \\#[test] fn check() {
        \\    let a = Record { first: 1, last: 2 };
        \\    let b = Record { first: 3, last: 4 };
        \\    let accept = |r: Record| r.last == r.first + 1;
        \\    for record in [a, b] { assert!(accept(record)); }
        \\}
    );
}

test "swarm21f iterator predicates infer a closure boolean result" {
    try run(
        \\#[test] fn check() {
        \\    let items = [2u8, 4];
        \\    let contains = |id| items.iter().any(|x| *x == id);
        \\    assert!(contains(4u8));
        \\    assert!(!contains(3u8));
        \\}
    );
}

test "array pattern and returned fields constrain sequential generic reads" {
    try run(
        \\struct Packet { left: Option<[u8; 2]>, right: Option<[u8; 3]> }
        \\fn read<const N: usize>(s: &mut &[u8]) -> Result<[u8; N], u8> {
        \\    let mut bytes = [0u8; N];
        \\    std::io::Read::read_exact(s, &mut bytes).map_err(|_| 1u8)?;
        \\    Ok(bytes)
        \\}
        \\fn parse(mut s: &[u8]) -> Result<Packet, u8> {
        \\    let present = match read(&mut s)? { [1] => true, [0] => false, _ => return Err(2) };
        \\    let (left, right) = if present {
        \\        (Some(read(&mut s)?), Some(read(&mut s)?))
        \\    } else { (None, None) };
        \\    if !s.is_empty() { return Err(3); }
        \\    Ok(Packet { left, right })
        \\}
        \\#[test] fn check() {
        \\    let p = parse(&[1u8, 2, 3, 4, 5, 6]).unwrap();
        \\    assert_eq!(p.left.unwrap(), [2u8, 3]);
        \\    assert_eq!(p.right.unwrap(), [4u8, 5, 6]);
        \\}
    );
}

test "swarm21f constant enum slices outlive the producing call" {
    try run(
        \\enum E { A, B(u8), C }
        \\fn values() -> &'static [E] { &[E::A, E::C] }
        \\#[test] fn check() {
        \\    let items = values();
        \\    assert!(matches!(items[1], E::C));
        \\}
    );
}

test "swarm21f window predicate constrains unsuffixed array literals" {
    try run(
        \\#[test] fn check() {
        \\    let bytes = vec![0u8, 7, 9, 11];
        \\    let needle = [7, 9];
        \\    assert!(bytes.windows(needle.len()).any(|part| part == needle));
        \\}
    );
}

test "nested option equality honors user-defined equality" {
    try run(
        \\struct Entry { id: u32, cached: u32 }
        \\impl PartialEq for Entry {
        \\    fn eq(&self, other: &Self) -> bool { self.id == other.id }
        \\}
        \\#[test] fn check() {
        \\    let a = Some(Entry { id: 1, cached: 2 });
        \\    assert!(a == Some(Entry { id: 1, cached: 3 }));
        \\    assert!(a != Some(Entry { id: 2, cached: 2 }));
        \\}
    );
}

test "swarm21f wide range iterator carries through the low word" {
    try run(
        \\#[test] fn check() {
        \\    let start = 18446744073709551615u128;
        \\    let ids = (start..=start + 2).map(|id| id).collect::<Vec<_>>();
        \\    assert_eq!(ids.len(), 3);
        \\    assert_eq!(ids[1], 18446744073709551616u128);
        \\}
    );
}

test "swarm21f idle datagram and stream reads honor short timeouts" {
    try run(
        \\use std::io::Read;
        \\use std::net::{Ipv4Addr, SocketAddr, TcpListener, TcpStream, UdpSocket};
        \\use std::time::Duration;
        \\#[test] fn check() {
        \\    let addr = SocketAddr::from((Ipv4Addr::LOCALHOST, 0));
        \\    let mut buf = [0u8; 1];
        \\    let udp = UdpSocket::bind(addr).unwrap();
        \\    udp.set_read_timeout(Some(Duration::from_millis(25))).unwrap();
        \\    assert!(udp.recv_from(&mut buf).is_err());
        \\    let listener = TcpListener::bind(addr).unwrap();
        \\    let tx = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
        \\    let (mut rx, _) = listener.accept().unwrap();
        \\    rx.set_read_timeout(Some(Duration::from_millis(25))).unwrap();
        \\    assert!(rx.read(&mut buf).is_err());
        \\    drop(tx);
        \\}
    );
}

test "projected array arguments constrain captured tuple layout" {
    try run(
        \\fn check_parts(a: &[u8; 3], b: &[u8; 2]) {
        \\    assert_eq!(a[2], 3);
        \\    assert_eq!(b[0], 4);
        \\}
        \\#[test] fn check() {
        \\    let mut pair = ([0; 3], [0; 2]);
        \\    let mut update = || { pair = ([1u8, 2, 3], [4u8, 5]); };
        \\    update();
        \\    check_parts(&pair.0, &pair.1);
        \\}
    );
}

test "volatile pointer operations preserve neighboring bytes" {
    try run(
        \\#[test] fn check() {
        \\    let mut bytes = [1u8, 2, 3];
        \\    let ptr = &mut bytes[1] as *mut u8;
        \\    unsafe {
        \\        ptr.write_volatile(9);
        \\        assert_eq!(ptr.read_volatile(), 9);
        \\    }
        \\    assert_eq!(bytes, [1u8, 9, 3]);
        \\}
    );
}

test "zero-sized drop guards run once on scope exit and early drop" {
    try run(
        \\use std::cell::Cell;
        \\thread_local! {
        \\    static DROPS: Cell<u32> = const { Cell::new(0) };
        \\}
        \\struct Guard;
        \\impl Drop for Guard {
        \\    fn drop(&mut self) {
        \\        DROPS.with(|c| c.set(c.get() + 1));
        \\    }
        \\}
        \\fn enter(early: bool) {
        \\    let _g = Guard;
        \\    if early {
        \\        return;
        \\    }
        \\}
        \\#[test] fn check() {
        \\    enter(false);
        \\    enter(true);
        \\    {
        \\        let g = Guard;
        \\        std::mem::drop(g);
        \\    }
        \\    DROPS.with(|c| assert_eq!(c.get(), 3));
        \\}
    );
}

test "absent environment value can be formatted in a match arm" {
    try run(
        \\#[test] fn check() {
        \\    let label = "version";
        \\    let text = match option_env!("OPTIONAL_REVISION") {
        \\        None => label.to_string(),
        \\        Some(rev) => format!("{label} ({rev})"),
        \\    };
        \\    assert_eq!(text, label);
        \\}
    );
}

test "sk3 O(N log N) sort on 20000 elements and custom comparators" {
    const start_ts = std.Io.Clock.Timestamp.now(std.testing.io, .awake);
    try run(
        \\fn descending(v: &[i64]) {
        \\    assert_eq!(v.len(), 1000);
        \\    for i in 0..1000 {
        \\        assert_eq!(v[i], 1000 - i as i64);
        \\    }
        \\}
        \\#[test] fn check() {
        \\    let mut v: Vec<i64> = Vec::new();
        \\    for i in 0..20000 {
        \\        v.push(20000 - i as i64);
        \\    }
        \\    let t0 = std::time::Instant::now();
        \\    v.sort();
        \\    let sort_ms = t0.elapsed().as_millis();
        \\    assert!(sort_ms < 2000);
        \\    assert_eq!(v.len(), 20000);
        \\    assert_eq!(v[0], 1);
        \\    assert_eq!(v[19999], 20000);
        \\    let mut sum = v[0];
        \\    for i in 1..v.len() {
        \\        assert!(v[i - 1] <= v[i]);
        \\        assert_eq!(v[i], i as i64 + 1);
        \\        sum += v[i];
        \\    }
        \\    assert_eq!(sum, 200_010_000);
        \\    v.truncate(1000);
        \\    v.sort_by(|a, b| b.cmp(a));
        \\    descending(&v);
        \\    v.sort_unstable();
        \\    for i in 0..1000 {
        \\        assert_eq!(v[i], i as i64 + 1);
        \\    }
        \\    v.sort_by_key(|x| -x);
        \\    descending(&v);
        \\    v.reverse();
        \\    v.sort_unstable_by(|a, b| b.cmp(a));
        \\    descending(&v);
        \\    v.reverse();
        \\    v.sort_unstable_by_key(|x| -x);
        \\    descending(&v);
        \\    for n in [0usize, 1, 2, 15, 16, 17] {
        \\        let mut a = [0i64; 18];
        \\        for i in 0..n {
        \\            a[i] = (n - i) as i64;
        \\        }
        \\        a[..n].sort();
        \\        for i in 0..n {
        \\            assert_eq!(a[i], i as i64 + 1);
        \\        }
        \\        assert_eq!(a[n], 0);
        \\    }
        \\}
    );
    const elapsed_ns = start_ts.untilNow(std.testing.io).raw.nanoseconds;
    std.debug.print("\n[SK3 20k sort compile+JIT+run] {d:.2} ms\n", .{@as(f64, @floatFromInt(elapsed_ns)) / 1_000_000.0});
}

test "sk3 String::to_string distinct buffer and slice to_owned returns Vec" {
    try run(
        \\#[test] fn check() {
        \\    let mut s = String::from("hello");
        \\    let t = s.to_string();
        \\    assert!(s.as_ptr() != t.as_ptr());
        \\    s.push_str(" world");
        \\    assert_eq!(t, "hello");
        \\    assert_eq!(s, "hello world");
        \\    drop(s);
        \\    drop(t);
        \\    let nums: &[u32] = &[10, 20, 30];
        \\    let mut v: Vec<u32> = nums.to_owned();
        \\    v.push(40);
        \\    assert_eq!(v, vec![10, 20, 30, 40]);
        \\    let text: &str = "abc";
        \\    let owned: String = text.to_owned();
        \\    assert_eq!(owned, "abc");
        \\}
    );
}

test "sk3 VecDeque wrapped ring buffer respects head across all operations" {
    try run(
        \\use std::collections::VecDeque;
        \\#[test] fn check() {
        \\    let mut q: VecDeque<i32> = VecDeque::new();
        \\    for i in 1i32..6 { q.push_back(i); }
        \\    for i in 1i32..4 { assert_eq!(q.pop_front(), Some(i)); }
        \\    for i in 6i32..12 { q.push_back(i); }
        \\    q.push_front(99i32);
        \\    q.push_front(98i32);
        \\    let expected = [98i32, 99, 4, 5, 6, 7, 8, 9, 10, 11];
        \\    assert_eq!(q.len(), 10);
        \\    assert_eq!(q.front(), Some(&98));
        \\    assert_eq!(q.back(), Some(&11));
        \\    for i in 0..10 { assert_eq!(q.get(i), Some(&expected[i])); }
        \\    assert_eq!(q.get(10), None);
        \\    let mut count = 0;
        \\    for x in q.iter() {
        \\        assert_eq!(*x, expected[count]);
        \\        count += 1;
        \\    }
        \\    assert_eq!(count, 10);
        \\    assert!(q.contains(&7));
        \\    assert!(!q.contains(&3));
        \\    let (left, right) = q.as_slices();
        \\    assert_eq!(left, &expected[..left.len()]);
        \\    assert_eq!(right, &expected[left.len()..]);
        \\    q.swap(0, q.len() - 1);
        \\    let swapped = [11i32, 99, 4, 5, 6, 7, 8, 9, 10, 98];
        \\    for i in 0..10 { assert_eq!(q[i], swapped[i]); }
        \\    q.reserve(32);
        \\    assert!(q.capacity() >= 42);
        \\    for i in 0..10 { assert_eq!(q[i], swapped[i]); }
        \\    let cont: &[i32] = q.make_contiguous();
        \\    assert_eq!(cont, &swapped[..]);
        \\    q.truncate(3);
        \\    assert_eq!(q.len(), 3);
        \\    let cont2: &[i32] = q.make_contiguous();
        \\    assert_eq!(cont2, &[11i32, 99, 4]);
        \\    q.clear();
        \\    assert!(q.is_empty());
        \\    q.push_back(42);
        \\    q.push_front(41);
        \\    assert_eq!(q.pop_back(), Some(42));
        \\    assert_eq!(q.pop_front(), Some(41));
        \\    assert_eq!(q.pop_front(), None);
        \\}
    );
}

test "sk3 Vec clear and truncate drop removed elements" {
    try run(
        \\use std::cell::Cell;
        \\thread_local! {
        \\    static DROPS: Cell<u32> = const { Cell::new(0) };
        \\}
        \\struct Tracked(u32);
        \\impl Drop for Tracked {
        \\    fn drop(&mut self) {
        \\        DROPS.with(|c| c.set(c.get() + 1));
        \\    }
        \\}
        \\#[test] fn check() {
        \\    let mut v = Vec::new();
        \\    for i in 0..5 { v.push(Tracked(i)); }
        \\    v.truncate(2);
        \\    DROPS.with(|c| assert_eq!(c.get(), 3));
        \\    assert_eq!(v.len(), 2);
        \\    assert_eq!(v[1].0, 1);
        \\    v.clear();
        \\    DROPS.with(|c| assert_eq!(c.get(), 5));
        \\    assert!(v.is_empty());
        \\    drop(v);
        \\    DROPS.with(|c| assert_eq!(c.get(), 5));
        \\}
    );
}

test "sk3 str find contains split_once and moveBytes fast paths" {
    try run(
        \\fn shift(n: usize, at: usize) {
        \\    let mut v: Vec<u8> = Vec::with_capacity(n + 1);
        \\    for i in 0..n { v.push(i as u8); }
        \\    v.insert(at, 255);
        \\    assert_eq!(v.len(), n + 1);
        \\    assert_eq!(v[at], 255);
        \\    for i in 0..at { assert_eq!(v[i], i as u8); }
        \\    for i in at..n { assert_eq!(v[i + 1], i as u8); }
        \\    assert_eq!(v.remove(at), 255);
        \\    assert_eq!(v.len(), n);
        \\    for i in 0..n { assert_eq!(v[i], i as u8); }
        \\}
        \\#[test] fn check() {
        \\    let prefix = "a".repeat(2000);
        \\    let mut text = prefix.clone();
        \\    text.push_str("needletail");
        \\    let s = text.as_str();
        \\    assert_eq!(s.find("needle"), Some(2000));
        \\    assert!(s.contains("needle"));
        \\    assert_eq!(s.split_once("needle"), Some((prefix.as_str(), "tail")));
        \\    assert_eq!(s.find('n'), Some(2000));
        \\    assert!(s.contains('n'));
        \\    assert_eq!(s.split_once('n'), Some((prefix.as_str(), "eedletail")));
        \\    assert_eq!(s.find("needles"), None);
        \\    assert!(!s.contains("needles"));
        \\    assert_eq!(s.split_once("needles"), None);
        \\    assert_eq!(s.find(""), Some(0));
        \\    assert!(s.contains(""));
        \\    assert_eq!(s.split_once(""), Some(("", s)));
        \\    assert_eq!(s.find("aaa"), Some(0));
        \\    assert!(s.contains("aaa"));
        \\    assert_eq!(s.split_once("aaa"), Some(("", &s[3..])));
        \\    assert_eq!(s.find("tail"), Some(2006));
        \\    assert!(s.contains("tail"));
        \\    assert_eq!(s.split_once("tail"), Some((&s[..2006], "")));
        \\    for size in 1..26 {
        \\        shift(size, 0);
        \\        shift(size * 2, size);
        \\    }
        \\    shift(193, 0);
        \\    shift(193, 95);
        \\}
    );
}

test "sk3 Option copied and cloned preserve fat refs" {
    try run(
        \\#[test] fn check() {
        \\    let opt_str: Option<&str> = Some("hello world");
        \\    assert_eq!(opt_str.as_ref().copied(), Some("hello world"));
        \\    assert_eq!(opt_str.as_ref().cloned(), Some("hello world"));
        \\    assert_eq!(opt_str.as_ref().copied().unwrap().len(), 11);
        \\    let opt_bytes: Option<&[u8]> = Some(&[1u8, 2, 3, 4, 5]);
        \\    assert_eq!(opt_bytes.as_ref().copied().unwrap().len(), 5);
        \\    assert_eq!(opt_bytes.as_ref().cloned().unwrap()[4], 5);
        \\    let none_str: Option<&str> = None;
        \\    assert!(none_str.as_ref().copied().is_none());
        \\    let strs = ["alpha", "beta"];
        \\    assert_eq!(strs.first().copied(), Some("alpha"));
        \\    assert_eq!(strs.first().cloned(), Some("alpha"));
        \\    let direct: Option<&str> = Some("fat_ref");
        \\    assert_eq!(direct.copied(), Some("fat_ref"));
        \\    let direct_bytes: Option<&[u8]> = Some(&[1u8, 2, 3]);
        \\    assert_eq!(direct_bytes.copied().unwrap().len(), 3);
        \\}
    );
}

test "sk3 Clone deep-clones arrays and Cow::Owned without double-free" {
    try run(
        \\use std::borrow::Cow;
        \\#[test] fn check() {
        \\    let arr = [String::from("alpha"), String::from("beta"), String::from("gamma")];
        \\    let mut arr2 = arr.clone();
        \\    for i in 0..3 {
        \\        assert_eq!(arr[i], arr2[i]);
        \\        assert!(arr[i].as_ptr() != arr2[i].as_ptr());
        \\    }
        \\    arr2[0].push_str("!");
        \\    assert_eq!(arr[0], "alpha");
        \\    assert_eq!(arr2[0], "alpha!");
        \\    drop(arr2);
        \\    drop(arr);
        \\    let c1: Cow<str> = Cow::Owned(String::from("owned_cow"));
        \\    let mut c2 = c1.clone();
        \\    assert!(c1.as_ptr() != c2.as_ptr());
        \\    c2.to_mut().push_str("_mut");
        \\    assert_eq!(c1, "owned_cow");
        \\    assert_eq!(c2, "owned_cow_mut");
        \\    drop(c1);
        \\    drop(c2);
        \\}
    );
}

test "sk3 dropValue drops HashMap BTreeMap HashSet Vec::IntoIter Cow and cyclic POD structs" {
    try run(
        \\use std::borrow::Cow;
        \\use std::collections::{HashMap, BTreeMap, HashSet};
        \\use std::cell::Cell;
        \\thread_local! {
        \\    static DROPS: Cell<u32> = const { Cell::new(0) };
        \\}
        \\#[derive(Hash, PartialEq, Eq)]
        \\struct Tracked(u32);
        \\impl Drop for Tracked {
        \\    fn drop(&mut self) {
        \\        DROPS.with(|c| c.set(c.get() + 1));
        \\    }
        \\}
        \\struct Node { next: *const Node, val: u64 }
        \\#[test] fn check() {
        \\    let mut map = HashMap::new();
        \\    let mut tree = BTreeMap::new();
        \\    let mut set = HashSet::new();
        \\    for i in 0..3 {
        \\        map.insert(i, Tracked(i));
        \\        tree.insert(i, Tracked(i));
        \\        assert!(set.insert(Tracked(i)));
        \\    }
        \\    DROPS.with(|c| assert_eq!(c.get(), 0));
        \\    drop(map);
        \\    DROPS.with(|c| assert_eq!(c.get(), 3));
        \\    drop(tree);
        \\    DROPS.with(|c| assert_eq!(c.get(), 6));
        \\    drop(set);
        \\    DROPS.with(|c| assert_eq!(c.get(), 9));
        \\    let mut v = Vec::new();
        \\    for i in 0..4 { v.push(Tracked(i)); }
        \\    let mut iter = v.into_iter();
        \\    let first = iter.next().unwrap();
        \\    assert_eq!(first.0, 0);
        \\    drop(first);
        \\    DROPS.with(|c| assert_eq!(c.get(), 10));
        \\    drop(iter);
        \\    DROPS.with(|c| assert_eq!(c.get(), 13));
        \\    let owned: Cow<str> = Cow::Owned(String::from("owned"));
        \\    let borrowed: Cow<str> = Cow::Borrowed("borrowed");
        \\    drop(owned);
        \\    drop(borrowed);
        \\    let mut node = Node { next: std::ptr::null(), val: 42 };
        \\    node.next = &node;
        \\    assert_eq!(node.val, 42);
        \\    drop(node);
        \\}
    );
}

test "sk3 Box<dyn Trait> drops concrete value via vtable drop_in_place" {
    try run(
        \\use std::cell::Cell;
        \\thread_local! {
        \\    static DROPS: Cell<u32> = const { Cell::new(0) };
        \\}
        \\struct Loud(u32);
        \\impl Drop for Loud {
        \\    fn drop(&mut self) {
        \\        DROPS.with(|c| c.set(c.get() + 1));
        \\    }
        \\}
        \\trait Speak { fn code(&self) -> u32; }
        \\trait Marker {}
        \\impl Speak for Loud {
        \\    fn code(&self) -> u32 { self.0 }
        \\}
        \\impl Marker for Loud {}
        \\#[test] fn check() {
        \\    {
        \\        let b: Box<dyn Speak> = Box::new(Loud(7));
        \\        assert_eq!(b.code(), 7);
        \\        drop(b);
        \\    }
        \\    DROPS.with(|c| assert_eq!(c.get(), 1));
        \\    {
        \\        let m: Box<dyn Marker> = Box::new(Loud(9));
        \\        drop(m);
        \\    }
        \\    DROPS.with(|c| assert_eq!(c.get(), 2));
        \\}
    );
}

test "sk3 5+ generic parameters compile and run without OOB panic" {
    try run(
        \\struct Five<A, B, C, D, E> { a: A, b: B, c: C, d: D, e: E }
        \\impl<A, B, C, D, E> Five<A, B, C, D, E> {
        \\    fn first(&self) -> &A { &self.a }
        \\    fn last(&self) -> &E { &self.e }
        \\}
        \\#[test] fn check() {
        \\    let five = Five { a: 1u32, b: 2u32, c: 3u32, d: 4u32, e: 5u64 };
        \\    assert_eq!(*five.first(), 1);
        \\    assert_eq!(*five.last(), 5);
        \\}
    );
}

test "sk3 derive(Hash) hashes structs and enums deterministically" {
    try run(
        \\use std::collections::hash_map::RandomState;
        \\use std::collections::HashMap;
        \\use std::hash::{BuildHasher, Hash, Hasher};
        \\#[derive(Hash, PartialEq, Eq)]
        \\struct Key { id: u32, tag: &'static str }
        \\#[derive(Hash, PartialEq, Eq)]
        \\enum Kind { A, B(u64) }
        \\struct FnvHasher(u64);
        \\impl Hasher for FnvHasher {
        \\    fn write(&mut self, bytes: &[u8]) {
        \\        for &b in bytes {
        \\            self.0 = (self.0 ^ b as u64).wrapping_mul(0x100000001b3);
        \\        }
        \\    }
        \\    fn finish(&self) -> u64 { self.0 }
        \\}
        \\fn digest<T: Hash>(value: &T) -> u64 {
        \\    let mut h = FnvHasher(0xcbf29ce484222325);
        \\    value.hash(&mut h);
        \\    h.finish()
        \\}
        \\#[test] fn check() {
        \\    let key = Key { id: 7, tag: "one" };
        \\    let same = Key { id: 7, tag: "one" };
        \\    let other = Key { id: 7, tag: "two" };
        \\    assert_eq!(digest(&key), digest(&same));
        \\    assert_ne!(digest(&key), digest(&other));
        \\    assert_ne!(digest(&key), digest(&Key { id: 8, tag: "one" }));
        \\    let a = digest(&Kind::A);
        \\    let b = digest(&Kind::B(1));
        \\    let c = digest(&Kind::B(2));
        \\    assert_eq!(b, digest(&Kind::B(1)));
        \\    assert_ne!(a, b);
        \\    assert_ne!(a, c);
        \\    assert_ne!(b, c);
        \\    let mut dh = RandomState::new().build_hasher();
        \\    let before = dh.finish();
        \\    key.hash(&mut dh);
        \\    assert_ne!(dh.finish(), before);
        \\    let mut map = HashMap::new();
        \\    map.insert(key, 42);
        \\    assert_eq!(map.get(&same), Some(&42));
        \\    assert_eq!(map.get(&other), None);
        \\}
    );
}

test "sk3 const aggregate rvalue mutation does not SIGSEGV and const int width validation" {
    try run(
        \\const ARR: [u32; 8] = [8, 7, 6, 5, 4, 3, 2, 1];
        \\#[derive(Clone, Copy)]
        \\struct Boxed { a: u64, b: u64 }
        \\impl Boxed {
        \\    fn bump(&mut self) -> u64 { self.a += 10; self.a + self.b }
        \\}
        \\const BOXED: Boxed = Boxed { a: 1, b: 2 };
        \\const OK_MIN: i8 = -128;
        \\const OK_CAST: i8 = 200 as i8;
        \\enum E1 { A = 1 }
        \\enum E2 { A = 2 }
        \\const C: E1 = E1::A;
        \\const D: E2 = E2::A;
        \\#[test] fn check() {
        \\    ARR.sort();
        \\    assert_eq!(ARR[0], 8);
        \\    assert_eq!(ARR[7], 1);
        \\    let r = BOXED.bump();
        \\    assert_eq!(r, 13);
        \\    assert_eq!(BOXED.a, 1);
        \\    assert_eq!(OK_MIN, -128);
        \\    assert_eq!(OK_CAST, -56);
        \\    assert_eq!(C as u32, 1);
        \\    assert_eq!(D as u32, 2);
        \\}
    );

    const gpa = std.testing.allocator;
    for ([_][]const u8{
        "const X: i8 = 200; #[test] fn check() { let _ = X; }",
        "const A: [i8; 2] = [1, 200]; #[test] fn check() { let _ = A[0]; }",
        "enum E1 { A = 1 } enum E2 { A = 2 } const C: E1 = E2::A; #[test] fn check() { let _ = C; }",
    }) |src| {
        var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "swarm21f", src, .{ .include_tests = true });
        defer ws.deinit(gpa);
        var res = try resolve.resolveWorkspace(gpa, &ws);
        defer res.deinit(gpa);
        var tc = try typeck.checkWorkspace(gpa, &ws, &res);
        defer tc.deinit(gpa);
        if (lowerWorkspace(gpa, &ws, &res, &tc, .{ .test_mode = true })) |result| {
            var out = result;
            defer out.deinit(gpa);
            std.debug.print("unexpectedly lowered {s}\n", .{src});
            return error.TestExpectedError;
        } else |err| {
            try std.testing.expectEqual(error.InvalidLiteral, err);
        }
    }
}
