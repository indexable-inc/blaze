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
        const result = try arena.callTest(entry.fn_id);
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
