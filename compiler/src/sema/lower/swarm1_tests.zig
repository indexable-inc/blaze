const root = @import("../lower.zig");
const std = root.std;
const workspace = root.workspace;
const resolve = root.resolve;
const typeck = root.typeck;
const lowerWorkspace = root.lowerWorkspace;

fn run(src: []const u8) !void {
    const gpa = std.testing.allocator;
    var loaded = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "swarm1", src, .{ .include_tests = true });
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

test "swarm1 byte scans choose the first or last matching position" {
    try run(
        \\#[test] fn scan() {
        \\    let s: &[u8] = b"abcba";
        \\    assert_eq!(memchr::memchr2(b'c', b'b', s).unwrap(), 1);
        \\    assert_eq!(memchr3(b'x', b'z', b'c', s).unwrap(), 2);
        \\    assert_eq!(memchr::memrchr(b'a', s).unwrap(), 4);
        \\    assert_eq!(memrchr2(b'c', b'b', s).unwrap(), 3);
        \\    assert_eq!(memchr::memrchr3(b'x', b'z', b'a', s).unwrap(), 4);
        \\    assert!(memrchr3(b'a', b'b', b'c', b"").is_none());
        \\    assert!(memchr2(b'x', b'y', s).is_none());
        \\}
    );
}

test "swarm1 encoding hints and ASCII prefix copying" {
    try run(
        \\#[test] fn encoding() {
        \\    assert!(likely(true));
        \\    assert!(!unlikely(false));
        \\    assert!(!core::intrinsics::likely(false));
        \\    assert!(std::hint::unlikely(true));
        \\    assert!(fast_utf8_valid_up_to(b"abc").is_none());
        \\    assert!(ascii_valid_impl(b"abc").is_none());
        \\    let bytes: &[u8] = &[65u8, 127u8, 128u8, 255u8];
        \\    let bad = ascii_valid_impl(bytes).unwrap();
        \\    assert_eq!(bad.0, 128);
        \\    assert_eq!(bad.1, 2);
        \\    let mut dst = [42u8; 4];
        \\    let stop = ascii_to_ascii_impl(bytes, &mut dst[..]).unwrap();
        \\    assert_eq!(stop.0, 128);
        \\    assert_eq!(stop.1, 2);
        \\    assert_eq!(dst[0], 65);
        \\    assert_eq!(dst[1], 127);
        \\    assert_eq!(dst[2], 42);
        \\    assert!(ascii_to_ascii_impl(bytes, &mut dst[..1]).is_none());
        \\}
    );
}

test "swarm1 primitive associated calls resolve Self in a trait impl" {
    try run(
        \\trait Vector {
        \\    fn load_unaligned(x: u32) -> u32;
        \\    fn load(x: u32) -> u32;
        \\}
        \\impl Vector for u32 {
        \\    fn load_unaligned(x: u32) -> u32 { x + 7 }
        \\    fn load(x: u32) -> u32 { Self::load_unaligned(x) }
        \\}
        \\trait I32 { fn from_bits(x: u32) -> i32; }
        \\impl I32 for i32 { fn from_bits(x: u32) -> i32 { x as i32 + 2 } }
        \\#[test] fn associated() {
        \\    assert_eq!(u32::load(35), 42);
        \\    assert_eq!(i32::from_bits(80u32 >> 1), 42);
        \\}
    );
}

test "swarm1 needs_drop follows fields, payloads and explicit destructors" {
    try run(
        \\use std::mem::needs_drop;
        \\struct Plain { x: i32 }
        \\struct Owner { x: String }
        \\struct Guard { x: i32 }
        \\impl Drop for Guard { fn drop(&mut self) { self.x = 0; } }
        \\enum Maybe { Empty, Item(Owner) }
        \\#[test] fn drops() {
        \\    assert!(!core::mem::needs_drop::<i32>());
        \\    assert!(!needs_drop::<&String>());
        \\    assert!(!needs_drop::<Plain>());
        \\    assert!(needs_drop::<Owner>());
        \\    assert!(needs_drop::<Guard>());
        \\    assert!(needs_drop::<Maybe>());
        \\    assert!(std::mem::needs_drop::<Vec<u8>>());
        \\    assert!(needs_drop::<String>());
        \\    assert!(needs_drop::<Box<u32>>());
        \\    assert!(!needs_drop::<[String; 0]>());
        \\    assert!(needs_drop::<[String; 1]>());
        \\    assert!(needs_drop::<Option<String>>());
        \\}
    );
}

test "swarm1 array try_from returns the original vector on mismatch" {
    try run(
        \\#[test] fn arrays() {
        \\    let a = <[u32; 2]>::try_from(vec![11u32, 77u32]).unwrap();
        \\    assert_eq!(a[1], 77);
        \\    let v = <[u32; 1]>::try_from(vec![11u32, 77u32]).unwrap_err();
        \\    assert_eq!(v.len(), 2);
        \\    assert_eq!(v[0], 11);
        \\    let s: &[u8] = b"ab";
        \\    let b = <[u8; 2]>::try_from(s).unwrap();
        \\    assert_eq!(b[1], b'b');
        \\    assert!(<[u8; 3]>::try_from(s).is_err());
        \\    let r = <&[u8; 2]>::try_from(s).unwrap();
        \\    assert_eq!(r[0], b'a');
        \\}
    );
}

test "swarm1 fallible conversions use the target and result hints" {
    try run(
        \\struct Code { value: u32 }
        \\impl TryFrom<u32> for Code {
        \\    type Error = ();
        \\    fn try_from(x: u32) -> Result<Code, ()> { Ok(Code { value: x + 1 }) }
        \\}
        \\#[test] fn conversions() {
        \\    let x: Result<u8, ()> = TryFrom::try_from(255u16);
        \\    assert_eq!(x.unwrap(), 255);
        \\    let y: Result<u8, ()> = TryInto::try_into(256u16);
        \\    assert!(y.is_err());
        \\    assert!(<u8>::try_from(-1i32).is_err());
        \\    assert_eq!(<char>::try_from(65u32).unwrap(), 'A');
        \\    assert!(<char>::try_from(0xd800u32).is_err());
        \\    let c = <Code as TryFrom<u32> >::try_from(41u32).unwrap();
        \\    assert_eq!(c.value, 42);
        \\}
    );
}

test "swarm1 SystemTime epoch, elapsed and reversed duration" {
    try run(
        \\use std::time::SystemTime;
        \\#[test] fn check() {
        \\    let now = SystemTime::now();
        \\    let since = now.duration_since(SystemTime::UNIX_EPOCH).unwrap();
        \\    assert!(since.as_secs() > 1700000000u64);
        \\    assert_eq!(since.subsec_nanos() % 1000u32, 0u32);
        \\    let reverse = SystemTime::duration_since(std::time::UNIX_EPOCH, now).unwrap_err();
        \\    assert_eq!(reverse.as_secs(), since.as_secs());
        \\    assert_eq!(reverse.subsec_nanos(), since.subsec_nanos());
        \\    assert_eq!(now.duration_since(now).unwrap().as_secs(), 0u64);
        \\    assert!(now.elapsed().unwrap().as_secs() < 60u64);
        \\}
    );
}

test "Darwin pid and filesystem mutations" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const io = std.testing.io;
    const pid = std.c.getpid();
    var buf: [96]u8 = undefined;
    const path = try std.fmt.bufPrint(&buf, "/tmp/blaze_swarm1_fs_{d}", .{pid});
    try std.Io.Dir.createDirAbsolute(io, path, .default_dir);
    defer std.Io.Dir.cwd().deleteTree(io, path) catch |err| std.debug.panic("cleanup {s}: {s}", .{ path, @errorName(err) });
    const src = try std.fmt.allocPrint(std.testing.allocator,
        \\#[test] fn check() {{
        \\    assert_eq!(std::process::id(), {d}u32);
        \\    std::fs::create_dir("{s}/a").unwrap();
        \\    assert!(std::fs::create_dir("{s}/a").is_err());
        \\    std::fs::create_dir_all("{s}/a/b/c").unwrap();
        \\    std::fs::create_dir_all("{s}/a/b/c").unwrap();
        \\    std::fs::write("{s}/a/b/c/x", b"abc").unwrap();
        \\    std::fs::rename("{s}/a/b/c/x", "{s}/y").unwrap();
        \\    assert!(std::fs::remove_file("{s}/a/b/c/x").is_err());
        \\    std::fs::remove_file("{s}/y").unwrap();
        \\    assert!(std::fs::remove_file("{s}/y").is_err());
        \\}}
    , .{ pid, path, path, path, path, path, path, path, path, path, path });
    defer std.testing.allocator.free(src);
    try run(src);
}

test "UDP loopback returns source address and byte count" {
    try run(
        \\use std::net::UdpSocket;
        \\use std::time::Duration;
        \\#[test] fn check() {
        \\    let a = std::net::UdpSocket::bind("127.0.0.1:0").unwrap();
        \\    let b = UdpSocket::bind(("127.0.0.1", 0u16)).unwrap();
        \\    let dst = b.local_addr().unwrap();
        \\    assert!(dst.port() > 0);
        \\    assert!(dst.is_ipv4());
        \\    assert!(!dst.is_ipv6());
        \\    assert_eq!(dst.ip(), 16777343u32);
        \\    let mut bytes = [0u8; 8];
        \\    b.set_nonblocking(true).unwrap();
        \\    assert!(b.recv_from(&mut bytes[..]).is_err());
        \\    b.set_nonblocking(false).unwrap();
        \\    b.set_read_timeout(Some(Duration::from_millis(500))).unwrap();
        \\    a.set_write_timeout(Some(Duration::from_nanos(500))).unwrap();
        \\    a.set_write_timeout(None).unwrap();
        \\    assert_eq!(a.send_to(b"abc", dst).unwrap(), 3);
        \\    let (n, src) = b.recv_from(&mut bytes[..]).unwrap();
        \\    assert_eq!(n,3);
        \\    assert_eq!(src.port(),a.local_addr().unwrap().port());
        \\    assert_eq!(bytes[2],99);
        \\}
    );
}
