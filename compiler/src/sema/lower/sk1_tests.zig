const root = @import("../lower.zig");
const std = root.std;
const workspace = root.workspace;
const resolve = root.resolve;
const typeck = root.typeck;
const lowerWorkspace = root.lowerWorkspace;

fn run(src: []const u8) !void {
    const gpa = std.testing.allocator;
    var loaded = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "sk1", src, .{ .include_tests = true });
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

test "SK1 workers allocate independently and publish aggregate results" {
    try run(
        \\use std::time::{Duration, Instant};
        \\fn build(n: usize) -> String {
        \\    let mut s = String::new();
        \\    for _i in 0..n { s.push_str("ab"); }
        \\    s
        \\}
        \\#[test] fn workers() {
        \\    let a = std::thread::spawn(|| -> String { build(4096usize) });
        \\    let b = std::thread::spawn(|| -> String { build(8192usize) });
        \\    let start = Instant::now();
        \\    while !a.is_finished() && start.elapsed().as_millis() < 1000u128 {
        \\        std::thread::sleep(Duration::from_millis(1));
        \\    }
        \\    let finished = a.is_finished();
        \\    let first = a.join().unwrap();
        \\    let second = b.join().unwrap();
        \\    assert!(finished);
        \\    assert_eq!(first.len(), 8192usize);
        \\    assert_eq!(second.len(), 16384usize);
        \\}
    );
}

test "SK1 blocking receive and timed wakeup" {
    try run(
        \\use std::time::{Duration, Instant};
        \\#[test] fn blocking() {
        \\    let (tx, rx) = std::sync::mpsc::channel::<usize>();
        \\    let start = Instant::now();
        \\    assert!(rx.recv_timeout(Duration::from_millis(20)).is_err());
        \\    assert!(start.elapsed().as_millis() >= 15u128);
        \\    let worker = std::thread::spawn(move || -> usize {
        \\        std::thread::sleep(Duration::from_millis(5));
        \\        tx.send(7usize).unwrap();
        \\        std::thread::sleep(Duration::from_millis(5));
        \\        tx.send(9usize).unwrap();
        \\        drop(tx);
        \\        42usize
        \\    });
        \\    assert_eq!(rx.recv().unwrap(), 7usize);
        \\    assert_eq!(rx.recv_timeout(Duration::from_millis(500)).unwrap(), 9usize);
        \\    assert!(rx.recv().is_err());
        \\    assert_eq!(worker.join().unwrap(), 42usize);
        \\}
    );
}

test "SK1 streaming iteration drains wrapped growth after disconnect" {
    try run(
        \\#[test] fn stream() {
        \\    let (tx, rx) = std::sync::mpsc::channel::<usize>();
        \\    for i in 0usize..16usize { tx.send(i).unwrap(); }
        \\    for i in 0usize..8usize { assert_eq!(rx.try_recv().unwrap(), i); }
        \\    for i in 16usize..50usize { tx.send(i).unwrap(); }
        \\    let reader = std::thread::spawn(move || -> usize {
        \\        let mut count = 8usize;
        \\        for item in rx.iter() {
        \\            assert_eq!(item, count);
        \\            count += 1usize;
        \\        }
        \\        count
        \\    });
        \\    std::thread::sleep(std::time::Duration::from_millis(5));
        \\    tx.send(50usize).unwrap();
        \\    drop(tx);
        \\    assert_eq!(reader.join().unwrap(), 51usize);
        \\}
    );
}

test "SK1 OnceLock invokes a single initializer under contention" {
    try run(
        \\use std::sync::OnceLock;
        \\fn shared(n: usize) -> usize {
        \\    static VALUE: OnceLock<usize> = OnceLock::new();
        \\    static STARTED: OnceLock<usize> = OnceLock::new();
        \\    *VALUE.get_or_init(|| {
        \\        assert!(STARTED.set(n).is_ok());
        \\        std::thread::sleep(std::time::Duration::from_millis(5));
        \\        n
        \\    })
        \\}
        \\#[test] fn once() {
        \\    let a = std::thread::spawn(|| -> usize { shared(7usize) });
        \\    let b = std::thread::spawn(|| -> usize { shared(9usize) });
        \\    let x = a.join().unwrap();
        \\    let y = b.join().unwrap();
        \\    assert_eq!(x, y);
        \\    assert!(x == 7usize || x == 9usize);
        \\}
    );
}

test "SK1 TCP and UDP accept both timeout options" {
    try run(
        \\use std::net::{SocketAddr, Ipv4Addr, TcpListener, TcpStream, UdpSocket};
        \\use std::time::Duration;
        \\#[test] fn sockets() {
        \\    let addr = SocketAddr::from((Ipv4Addr::LOCALHOST, 0));
        \\    let udp = UdpSocket::bind(addr).unwrap();
        \\    udp.set_read_timeout(Some(Duration::from_millis(20))).unwrap();
        \\    udp.set_write_timeout(Some(Duration::from_millis(20))).unwrap();
        \\    let listener = TcpListener::bind(addr).unwrap();
        \\    let stream = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
        \\    stream.set_read_timeout(Some(Duration::from_millis(20))).unwrap();
        \\    stream.set_write_timeout(Some(Duration::from_millis(20))).unwrap();
        \\}
    );
}

test "SK1 lowercase preserves multibyte text" {
    try run(
        \\#[test] fn lowercase() {
        \\    assert_eq!("HeLLo 🦀 café".to_lowercase().as_str(), "hello 🦀 café");
        \\}
    );
}

test "SK1 context preserves cause after temporary formatting" {
    try run(
        \\use anyhow::Context;
        \\fn fail() -> anyhow::Result<u8> {
        \\    Err(anyhow::Error::new(std::io::Error::from_raw_os_error(32)))
        \\}
        \\#[test] fn causes() {
        \\    let err = fail().context("inner").context("outer").unwrap_err();
        \\    let mut count = 0usize;
        \\    for cause in err.chain() {
        \\        if let Some(ioerr) = cause.downcast_ref::<std::io::Error>() {
        \\            assert_eq!(ioerr.kind(), std::io::ErrorKind::BrokenPipe);
        \\        }
        \\        count += 1usize;
        \\    }
        \\    assert_eq!(count, 3usize);
        \\    drop(err);
        \\}
    );
}

test "SK1 command environment edits and clear survive cwd changes" {
    try run(
        \\use std::process::Command;
        \\#[test] fn environment() {
        \\    let mut cmd = Command::new("/usr/bin/env");
        \\    cmd.env("SK1_A", "1");
        \\    let a = cmd.output().unwrap();
        \\    assert!(String::from_utf8(a.stdout).unwrap().contains("SK1_A=1\n"));
        \\    cmd.env_remove("SK1_A");
        \\    let b = cmd.output().unwrap();
        \\    assert!(!String::from_utf8(b.stdout).unwrap().contains("SK1_A="));
        \\    cmd.env_clear().env("SK1_ONLY", "yes");
        \\    cmd.current_dir("/");
        \\    let c = cmd.output().unwrap();
        \\    assert_eq!(String::from_utf8(c.stdout).unwrap().as_str(), "SK1_ONLY=yes\n");
        \\    cmd.envs([("SK1_ONLY", "no"), ("SK1_B", "two")]);
        \\    cmd.env_remove("SK1_ONLY");
        \\    let d = cmd.output().unwrap();
        \\    assert_eq!(String::from_utf8(d.stdout).unwrap().as_str(), "SK1_B=two\n");
        \\}
    );
}

// call.zig currently dispatches from_str_radix only for narrow integers.
// Exercise the same parser directly with runtime inputs for both wide types.
test "SK1 wide radix accepts exact bounds and rejects overflow" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "radix", "fn main() {}", .{});
    defer ws.deinit(gpa);
    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var tc = try typeck.checkWorkspace(gpa, &ws, &res);
    defer tc.deinit(gpa);
    var out = try lowerWorkspace(gpa, &ws, &res, &tc, .{});
    defer out.deinit(gpa);
    var ids: [2]u32 = undefined;
    for ([_]typeck.TypeId{ typeck.TY_U128, typeck.TY_I128 }, 0..) |ty, i| {
        var lower = root.FnLowerer{
            .gpa = gpa,
            .ws = &ws,
            .res = &res,
            .tctx = &tc,
            .out = &out,
            .opts = .{},
            .file_id = 0,
            .item_id = root.NONE,
            .self_ty = typeck.TY_ERROR,
            .subst = .{},
            .abi = .{ .item_id = root.NONE, .fn_id = root.NONE, .has_sret = false, .ret_ty = typeck.TY_U64, .ssa_param_count = 3, .ssa_ret_type = .u64 },
            .b = try root.ssa.SsaBuilder.init(gpa, if (i == 0) "parse_u128" else "parse_i128", &.{ .ptr, .u64, .ptr }, .u64),
            .alloca_blk = 0,
            .body_entry = 1,
        };
        defer lower.deinit();
        const b = &lower.b;
        const entry = try b.createBlock();
        const body = try b.createBlock();
        b.switchToBlock(entry);
        try b.sealBlock(entry);
        const input = try b.param(0);
        const len = try b.param(1);
        const words = try b.param(2);
        b.switchToBlock(body);
        try b.sealBlock(body);
        const parsed = try lower.parseInteger(ty, .{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = input, .len = len }, try b.load64(words, 0));
        try b.store64(words, try b.load64(parsed.val, 8), 0);
        try b.store64(words, try b.load64(parsed.val, 16), 8);
        try b.ret(try b.load64(parsed.val, 0));
        b.switchToBlock(entry);
        try b.jump(body);
        ids[i] = try root.appendRuntimeHelper(gpa, &out, try b.finish(), 3, .u64);
    }
    const opt = @import("../../ir/opt.zig");
    _ = try opt.optimizeModule(gpa, &out.module);
    try opt.validateModule(gpa, &out.module);
    var compiled = try @import("../../codegen/aarch64.zig").compileModule(gpa, &out.module, .native);
    defer compiled.deinit(gpa);
    try @import("../../e2e_tests.zig").requireArmImage(&compiled);
    var arena = try @import("../../codegen/jit.zig").JitArena.load(gpa, &compiled);
    defer arena.deinit();
    const Case = struct { signed: bool = false, base: u64 = 16, text: []const u8, expected: ?u128 = null };
    for ([_]Case{
        .{ .text = "ffffffffffffffffffffffffffffffff", .expected = std.math.maxInt(u128) },
        .{ .signed = true, .text = "-80000000000000000000000000000000", .expected = 1 << 127 },
        .{ .signed = true, .text = "80000000000000000000000000000000" },
        .{ .signed = true, .text = "-80000000000000000000000000000001" },
        .{ .base = 2, .text = "11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111", .expected = std.math.maxInt(u128) },
        .{ .base = 2, .text = "100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000" },
        .{ .base = 8, .text = "3777777777777777777777777777777777777777777", .expected = std.math.maxInt(u128) },
        .{ .base = 8, .text = "4000000000000000000000000000000000000000000" },
        .{ .base = 36, .text = "f5lxx1zz5pnorynqglhzmsp33", .expected = std.math.maxInt(u128) },
        .{ .base = 36, .text = "f5lxx1zz5pnorynqglhzmsp34" },
    }) |case| {
        var words = [2]u64{ case.base, 0 };
        const tag = try arena.call3(ids[@intFromBool(case.signed)], @intFromPtr(case.text.ptr), case.text.len, @intFromPtr(&words));
        try std.testing.expectEqual(@as(u64, @intFromBool(case.expected == null)), tag);
        if (case.expected) |value| try std.testing.expectEqual(value, @as(u128, words[1]) << 64 | words[0]);
    }
}

test "SK1 indexed map churn stays below 500 ms for 10000 keys" {
    try run(
        \\use std::collections::HashMap;
        \\use std::time::Instant;
        \\#[test] fn churn() {
        \\    let start = Instant::now();
        \\    let mut m: HashMap<usize, usize> = HashMap::new();
        \\    for i in 0usize..10000usize { m.insert(i, i + 7); }
        \\    assert_eq!(m.len(), 10000usize);
        \\    for i in 0usize..10000usize {
        \\        assert_eq!(*m.get(&i).unwrap(), i + 7);
        \\        assert_eq!(m.insert(i, i + 11).unwrap(), i + 7);
        \\    }
        \\    assert_eq!(m.len(), 10000usize);
        \\    for i in 0usize..5000usize {
        \\        assert_eq!(m.remove(&i).unwrap(), i + 11);
        \\        assert!(!m.contains_key(&i));
        \\    }
        \\    assert_eq!(m.len(), 5000usize);
        \\    for i in 0usize..5000usize { m.insert(i, i + 19); }
        \\    assert_eq!(m.len(), 10000usize);
        \\    for i in 0usize..10000usize {
        \\        let expected = if i < 5000usize { i + 19 } else { i + 11 };
        \\        assert_eq!(*m.get(&i).unwrap(), expected);
        \\    }
        \\    assert!(start.elapsed().as_millis() < 500u128);
        \\}
    );
}

test "SK1 indexed String map uses borrowed keys after clone and compaction" {
    try run(
        \\use std::collections::HashMap;
        \\#[test] fn strings() {
        \\    let mut m: HashMap<String, usize> = HashMap::new();
        \\    for i in 0usize..2000usize { m.insert(format!("key_{}", i), i); }
        \\    assert_eq!(m.len(), 2000usize);
        \\    assert_eq!(*m.get("key_1234").unwrap(), 1234usize);
        \\    assert!(m.contains_key("key_9"));
        \\    assert_eq!(m.remove("key_9").unwrap(), 9usize);
        \\    m.entry("key_1234".to_string()).and_modify(|v| { *v += 2; }).or_insert(0usize);
        \\    let mut copy = m.clone();
        \\    assert_eq!(*copy.get("key_1234").unwrap(), 1236usize);
        \\    assert!(!copy.contains_key("key_9"));
        \\    copy.retain(|_k, v| *v % 2 == 0);
        \\    assert_eq!(copy.len(), 1000usize);
        \\    assert!(!copy.contains_key("key_11"));
        \\    assert_eq!(*copy.get("key_1998").unwrap(), 1998usize);
        \\    let mut sum = 0usize;
        \\    for (k, v) in &copy {
        \\        assert!(k.len() >= 5usize);
        \\        sum += *v;
        \\    }
        \\    assert_eq!(sum, 999002usize);
        \\    copy.clear();
        \\    assert!(copy.is_empty());
        \\    copy.insert("key_11".to_string(), 42usize);
        \\    assert_eq!(*copy.get("key_11").unwrap(), 42usize);
        \\    assert!(!copy.contains_key("key_1234"));
        \\}
    );
}

test "SK1 indexed numeric and String sets preserve membership and set algebra" {
    try run(
        \\use std::collections::HashSet;
        \\#[test] fn sets() {
        \\    let mut nums: HashSet<usize> = HashSet::new();
        \\    let mut words: HashSet<String> = HashSet::new();
        \\    for i in 0usize..2000usize {
        \\        nums.insert(i);
        \\        words.insert(format!("key_{}", i));
        \\    }
        \\    assert_eq!(nums.len(), 2000usize);
        \\    assert_eq!(words.len(), 2000usize);
        \\    assert!(nums.contains(&1234usize));
        \\    assert!(words.contains("key_1234"));
        \\    assert!(nums.remove(&1234usize));
        \\    assert!(words.remove("key_1234"));
        \\    assert!(!nums.contains(&1234usize));
        \\    assert!(!words.contains("key_1234"));
        \\    let mut a: HashSet<usize> = HashSet::new();
        \\    let mut b: HashSet<String> = HashSet::new();
        \\    a.insert(1999usize);
        \\    a.insert(1234usize);
        \\    b.insert("key_1999".to_string());
        \\    b.insert("key_1234".to_string());
        \\    assert_eq!(nums.intersection(&a).count(), 1usize);
        \\    assert_eq!(nums.union(&a).count(), 2000usize);
        \\    assert_eq!(words.intersection(&b).count(), 1usize);
        \\    assert_eq!(words.union(&b).count(), 2000usize);
        \\}
    );
}

test "SK1 indexed reserved map and tree pop rebuild" {
    try run(
        \\use std::collections::{HashMap, BTreeMap};
        \\#[test] fn rebuild() {
        \\    let mut m: HashMap<usize, usize> = HashMap::with_capacity(64usize);
        \\    assert!(!m.contains_key(&0usize));
        \\    for i in 0usize..65usize { m.insert(i, i + 1); }
        \\    for i in 0usize..65usize { assert_eq!(*m.get(&i).unwrap(), i + 1); }
        \\    let mut tree: BTreeMap<usize, usize> = BTreeMap::new();
        \\    tree.insert(5usize, 50usize);
        \\    tree.insert(1usize, 10usize);
        \\    tree.insert(3usize, 30usize);
        \\    let first = tree.pop_first().unwrap();
        \\    assert_eq!(first.0, 1usize);
        \\    assert_eq!(first.1, 10usize);
        \\    assert!(!tree.contains_key(&1usize));
        \\    assert_eq!(*tree.get(&3usize).unwrap(), 30usize);
        \\    assert_eq!(*tree.get(&5usize).unwrap(), 50usize);
        \\}
    );
}

test "SK1 Box and Arc payloads preserve over-alignment for tagged pointers" {
    try run(
        \\use std::sync::Arc;
        \\#[repr(align(128))]
        \\struct Entry { value: usize }
        \\#[test] fn aligned() {
        \\    let raw = Box::into_raw(Box::new(Entry { value: 7usize }));
        \\    let shared = Arc::new(Entry { value: 11usize });
        \\    assert_eq!((raw as usize) & 127usize, 0usize);
        \\    assert_eq!((Arc::as_ptr(&shared) as usize) & 127usize, 0usize);
        \\    let owned = unsafe { Box::from_raw(raw) };
        \\    assert_eq!(owned.value, 7usize);
        \\    assert_eq!(shared.value, 11usize);
        \\}
    );
}

test "SK1 scoped workers share a mutex and initialize once" {
    try run(
        \\use std::sync::{Mutex, Once};
        \\fn work(count: &Mutex<usize>, once: &Once) {
        \\    once.call_once(|| {
        \\        let mut guard = count.lock().unwrap();
        \\        *guard += 10000usize;
        \\    });
        \\    for _i in 0..1024usize {
        \\        let mut guard = count.lock().unwrap();
        \\        *guard += 1usize;
        \\    }
        \\}
        \\#[test] fn workers() {
        \\    let count = Mutex::new(0usize);
        \\    let once = Once::new();
        \\    std::thread::scope(|s| {
        \\        s.spawn(|| { work(&count, &once); });
        \\        let h = s.spawn(|| { work(&count, &once); });
        \\        h.join().unwrap();
        \\    });
        \\    assert!(once.is_completed());
        \\    assert_eq!(*count.lock().unwrap(), 12048usize);
        \\}
    );
}
