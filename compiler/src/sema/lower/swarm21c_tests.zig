const root = @import("../lower.zig");
const std = root.std;
const workspace = root.workspace;
const resolve = root.resolve;
const typeck = root.typeck;
const lowerWorkspace = root.lowerWorkspace;

fn run(src: []const u8) !void {
    const gpa = std.testing.allocator;
    var loaded = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "swarm21c", src, .{ .include_tests = true });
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
    try @import("../../e2e_tests.zig").requireArmImage(&compiled);
    var arena = try jit.JitArena.load(gpa, &compiled);
    defer arena.deinit();
    for (out.test_fns.items) |entry| {
        const result = try arena.callTest(entry.fn_id);
        errdefer std.debug.print("failed {s}\n", .{entry.name});
        try std.testing.expect(result == .passed);
    }
}

test "UDP loopback through a borrowed socket and a socket field" {
    try run(
        \\use std::net::{UdpSocket, SocketAddr};
        \\use std::time::Duration;
        \\struct Endpoint { socket: UdpSocket }
        \\fn transmit(socket: &UdpSocket, dst: &SocketAddr) {
        \\    socket.set_write_timeout(Some(Duration::from_millis(500))).unwrap();
        \\    let copy = socket.try_clone().unwrap();
        \\    assert_eq!(copy.local_addr().unwrap().port(), socket.local_addr().unwrap().port());
        \\    assert_eq!(socket.send_to(b"abc", dst).unwrap(), 3);
        \\}
        \\#[test] fn check() {
        \\    let sender = UdpSocket::bind("127.0.0.1:0").unwrap();
        \\    let ep = Endpoint { socket: UdpSocket::bind("127.0.0.1:0").unwrap() };
        \\    let dst = ep.socket.local_addr().unwrap();
        \\    let mut buf = [0u8; 8];
        \\    ep.socket.set_nonblocking(true).unwrap();
        \\    assert!(ep.socket.recv_from(&mut buf[..]).is_err());
        \\    ep.socket.set_nonblocking(false).unwrap();
        \\    ep.socket.set_read_timeout(Some(Duration::from_millis(500))).unwrap();
        \\    transmit(&sender, &dst);
        \\    let (n, src) = ep.socket.recv_from(&mut buf[..]).unwrap();
        \\    assert_eq!(n, 3);
        \\    assert_eq!(src.port(), sender.local_addr().unwrap().port());
        \\    assert_eq!(buf[2], 99);
        \\}
    );
}

test "file locks contend across opens and share ownership across clones" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const io = std.testing.io;
    var buf: [96]u8 = undefined;
    const path = try std.fmt.bufPrint(&buf, "/tmp/blaze_swarm21c_lock_{d}", .{std.c.getpid()});
    const file = try std.Io.Dir.createFileAbsolute(io, path, .{ .exclusive = true });
    file.close(io);
    defer std.Io.Dir.deleteFileAbsolute(io, path) catch |err| std.debug.panic("cleanup {s}: {s}", .{ path, @errorName(err) });
    const src = try std.fmt.allocPrint(std.testing.allocator,
        \\use std::fs::File;
        \\#[test] fn check() {{
        \\    let first = File::open("{s}").unwrap();
        \\    let second = File::open("{s}").unwrap();
        \\    first.lock().unwrap();
        \\    let copy = first.try_clone().unwrap();
        \\    assert_eq!(second.try_lock().unwrap_err().raw_os_error().unwrap(), 35);
        \\    copy.unlock().unwrap();
        \\    second.try_lock().unwrap();
        \\    second.unlock().unwrap();
        \\    first.lock_shared().unwrap();
        \\    second.try_lock_shared().unwrap();
        \\    second.unlock().unwrap();
        \\    first.unlock().unwrap();
        \\    first.sync_data().unwrap();
        \\    first.sync_all().unwrap();
        \\}}
    , .{ path, path });
    defer std.testing.allocator.free(src);
    try run(src);
}

test "child polling, termination and cached exit status" {
    try run(
        \\use std::process::Command;
        \\#[test] fn check() {
        \\    let mut sleeper = Command::new("/bin/sleep").arg("10").spawn().unwrap();
        \\    assert!(sleeper.id() > 0);
        \\    assert!(sleeper.try_wait().unwrap().is_none());
        \\    sleeper.kill().unwrap();
        \\    assert!(!sleeper.wait().unwrap().success());
        \\    assert!(!sleeper.try_wait().unwrap().unwrap().success());
        \\    sleeper.kill().unwrap();
        \\    let mut child = Command::new("/usr/bin/true").spawn().unwrap();
        \\    assert!(child.wait().unwrap().success());
        \\    assert!(child.try_wait().unwrap().unwrap().success());
        \\}
    );
}

test "swarm21c reverse byte iterator ordering and prefix exhaustion" {
    try run(
        \\use std::cmp::Ordering;
        \\fn canonical(bytes: &[u8], modulus: &[u8]) -> bool {
        \\    bytes.iter().rev().lt(modulus.iter().rev())
        \\}
        \\#[test] fn ordering() {
        \\    let a: &[u8] = b"za";
        \\    let b: &[u8] = b"ab";
        \\    let short: &[u8] = b"a";
        \\    assert!(canonical(a, b));
        \\    assert!(!canonical(a, a));
        \\    assert!(!canonical(b, a));
        \\    assert!(canonical(short, a));
        \\    assert!(a.iter().rev().gt(short.iter().rev()));
        \\    assert!(a.iter().rev().ge(a.iter().rev()));
        \\    assert!(a.iter().rev().le(a.iter().rev()));
        \\    assert!(a.iter().rev().eq(a.iter().rev()));
        \\    assert!(a.iter().rev().ne(b.iter().rev()));
        \\    assert_eq!(a.iter().rev().cmp(b.iter().rev()), Ordering::Less);
        \\    assert_eq!(b.iter().rev().partial_cmp(a.iter().rev()).unwrap(), Ordering::Greater);
        \\    assert!(a.iter().gt(b.iter()));
        \\    assert!((1..3).lt(1..4));
        \\    assert!([1, 2].into_iter().le([1, 3]));
        \\    let v = vec![1, 2, 3];
        \\    assert!(v.iter().take(2).lt(v.iter()));
        \\}
    );
}

test "swarm21c integer bit counts across register widths" {
    inline for (.{ "u8", "u16", "u32", "u64", "usize", "u128", "i32", "i64", "i128" }, .{ 8, 16, 32, 64, 64, 128, 32, 64, 128 }) |ty, width| {
        const bits = std.fmt.comptimePrint("{d}", .{width});
        const powers = if (ty[0] == 'u')
            "assert!(!zero.is_power_of_two()); assert!(four.is_power_of_two()); assert!(!three.is_power_of_two()); assert_eq!(three.next_power_of_two(), four); assert_eq!(zero.next_power_of_two(), 1);"
        else
            "";
        errdefer std.debug.print("integer type {s}\n", .{ty});
        try run("#[test] fn counts() { let zero: " ++ ty ++ " = 0; let four: " ++ ty ++ " = 4; let three: " ++ ty ++ " = 3; let bits: u32 = " ++ bits ++ ";" ++ powers ++
            \\    assert_eq!(zero.leading_zeros(), bits);
            \\    assert_eq!(zero.trailing_zeros(), bits);
            \\    assert_eq!(four.leading_zeros(), bits - 3);
            \\    assert_eq!(four.trailing_zeros(), 2);
            \\    assert_eq!(three.count_ones(), 2);
            \\    assert_eq!(three.count_zeros(), bits - 2);
            \\    assert_eq!((!three).leading_ones(), bits - 2);
            \\    assert_eq!(three.trailing_ones(), 2);
            \\}
        );
    }
    try run(
        \\#[test] fn wide() {
        \\    let hi = 1u128 << 91;
        \\    assert!(hi.is_power_of_two());
        \\    assert_eq!((hi - 1).next_power_of_two(), hi);
        \\    assert_eq!(hi.trailing_zeros(), 91);
        \\    assert_eq!(hi.leading_zeros(), 36);
        \\    assert_eq!((hi | 3).count_ones(), 3);
        \\}
    );
}

test "swarm21c hasher writes update state and finish is repeatable" {
    try run(
        \\use std::collections::hash_map::RandomState;
        \\use std::hash::{BuildHasher, Hasher};
        \\#[test] fn hash() {
        \\    let mut h = RandomState::new().build_hasher();
        \\    let empty = h.finish();
        \\    h.write_u64(123);
        \\    let first = h.finish();
        \\    assert!(first != empty);
        \\    h.write(b"abc");
        \\    assert!(first != h.finish());
        \\    assert_eq!(h.finish(), h.finish());
        \\}
    );
}

test "swarm21c default locks and duration arithmetic" {
    try run(
        \\use std::sync::{Mutex, RwLock};
        \\use std::time::Duration;
        \\#[test] fn defaults() {
        \\    let m: Mutex<u32> = Mutex::default();
        \\    let l: RwLock<u32> = RwLock::default();
        \\    assert_eq!(*m.lock().unwrap(), 0);
        \\    assert_eq!(*l.read().unwrap(), 0);
        \\    let d = Duration::from_secs(1);
        \\    assert!(!d.is_zero());
        \\    assert!(d.checked_sub(d).unwrap().is_zero());
        \\    let twice = d.checked_add(d).unwrap();
        \\    assert!(d.checked_sub(twice).is_none());
        \\    assert!(d.saturating_sub(twice).is_zero());
        \\    assert_eq!(d.saturating_add(d).as_secs(), 2);
        \\}
    );
}

test "swarm21c ASCII mapping, comparison and nonoverlapping matches" {
    try run(
        \\#[test] fn text() {
        \\    let s = "Ab!Ab";
        \\    assert_eq!(s.to_ascii_lowercase(), "ab!ab");
        \\    assert_eq!(s.to_ascii_uppercase(), "AB!AB");
        \\    assert_eq!(s.to_uppercase(), "AB!AB");
        \\    assert!(s.eq_ignore_ascii_case("aB!aB"));
        \\    assert!(!s.eq_ignore_ascii_case("aB"));
        \\    assert!(!s.eq_ignore_ascii_case("aB?aB"));
        \\    assert_eq!(s.matches("Ab").next().unwrap(), "Ab");
        \\    assert_eq!("aaaaa".matches("aa").count(), 2);
        \\    let bytes: &[u8] = b"Az";
        \\    let lower = bytes.to_ascii_lowercase();
        \\    assert_eq!(lower[0], b'a');
        \\    assert!(lower.eq_ignore_ascii_case(bytes));
        \\    assert_eq!(lower.to_ascii_uppercase()[1], b'Z');
        \\}
    );
}

test "swarm21c retain compacts maps and preserves value mutations" {
    inline for (.{ "HashMap", "BTreeMap" }) |map| {
        try run("use std::collections::" ++ map ++ "; #[test] fn compact() { let mut m: " ++ map ++ "<u32, u32> = " ++ map ++ "::new();" ++
            \\    m.insert(1, 10);
            \\    m.insert(2, 20);
            \\    m.insert(3, 30);
            \\    m.retain(|k, v| { *v += 1; *k != 2 });
            \\    assert_eq!(m.len(), 2);
            \\    assert!(m.get(&2).is_none());
            \\    assert_eq!(*m.get(&3).unwrap(), 31);
            \\}
        );
    }
}

test "swarm21c ordered removal, deque retention and fallible capacity" {
    try run(
        \\use std::collections::{BTreeMap, BTreeSet, HashSet, VecDeque};
        \\#[test] fn collections() {
        \\    let mut tree: BTreeMap<u32, u32> = BTreeMap::new();
        \\    tree.insert(5, 50);
        \\    tree.insert(1, 10);
        \\    let (k, v) = tree.pop_first().unwrap();
        \\    assert_eq!(k, 1);
        \\    assert_eq!(v, 10);
        \\    let mut set: BTreeSet<u32> = BTreeSet::new();
        \\    set.insert(7);
        \\    set.insert(3);
        \\    set.insert(5);
        \\    set.retain(|x| *x != 3);
        \\    assert_eq!(set.pop_first().unwrap(), 5);
        \\    let mut hash: HashSet<u32> = HashSet::new();
        \\    hash.insert(4);
        \\    hash.insert(6);
        \\    hash.retain(|x| *x == 6);
        \\    assert_eq!(hash.len(), 1);
        \\    assert!(hash.contains(&6));
        \\    let mut q: VecDeque<u32> = VecDeque::new();
        \\    q.push_back(1);
        \\    q.push_back(2);
        \\    q.push_back(3);
        \\    q.pop_front();
        \\    q.retain(|x| *x > 2);
        \\    assert_eq!(q.pop_front().unwrap(), 3);
        \\    assert!(q.is_empty());
        \\    let mut buf: Vec<u8> = Vec::new();
        \\    buf.try_reserve_exact(17).unwrap();
        \\    assert!(buf.capacity() >= 17);
        \\    buf.try_reserve(50).unwrap();
        \\    assert!(buf.capacity() >= 50);
        \\}
    );
}

test "swarm21c mixed-width reversed slice iterator lt, u128 div_ceil, and IPv4 predicates" {
    try run(
        \\use std::net::UdpSocket;
        \\#[test] fn check() {
        \\    let mut modulus = [0xff; 32];
        \\    modulus[0] = 0xed;
        \\    modulus[31] = 0x7f;
        \\    let mut bytes = [0xffu8; 32];
        \\    bytes[0] = 0xec;
        \\    bytes[31] = 0x7f;
        \\    assert!(bytes.iter().rev().lt(modulus.iter().rev()));
        \\    bytes[0] = 0xed;
        \\    assert!(!bytes.iter().rev().lt(modulus.iter().rev()));
        \\    assert!(bytes.iter().rev().le(modulus.iter().rev()));
        \\    assert_eq!((10u128).div_ceil(3u128), 4u128);
        \\    assert_eq!((9u128).div_ceil(3u128), 3u128);
        \\    let s = UdpSocket::bind("127.0.0.1:0").unwrap();
        \\    let ip = s.local_addr().unwrap().ip();
        \\    assert!(ip.is_loopback());
        \\    assert!(!ip.is_unspecified());
        \\    assert!(!ip.is_multicast());
        \\}
    );
}

test {
    _ = @import("swarm21f_tests/mod.zig");
}
