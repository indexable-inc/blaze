const std = @import("std");
const testing = std.testing;
const Io = std.Io;
const workspace = @import("../sema/workspace/mod.zig");
const resolve = @import("../sema/resolve/mod.zig");
const typeck = @import("../sema/typeck.zig");
const lower = @import("../sema/lower.zig");
const opt = @import("../ir/opt.zig");
const aarch64 = @import("../codegen/aarch64.zig");
const jit = @import("../codegen/jit.zig");
const elapsedMs = @import("../e2e_tests.zig").elapsedMs;
const checkAndRunWorkspaceWith = @import("../e2e_tests.zig").checkAndRunWorkspaceWith;

test "runtime proof: RuntimeCaps truth table" {
    const caps = @import("../sema/runtime_caps.zig");
    comptime {
        std.debug.assert(caps.CURRENT.parallelEnabled());
        for (0..16) |mask| {
            const c: caps.RuntimeCaps = .{
                .real_threads = mask & 1 != 0,
                .thread_safe_alloc = mask & 2 != 0,
                .real_mutex = mask & 4 != 0,
                .real_arc = mask & 8 != 0,
            };
            std.debug.assert(c.parallelEnabled() == (mask == 15));
        }
    }
}

test "runtime proof: live JIT crash backtrace" {
    if (@import("builtin").os.tag == .windows or @import("builtin").cpu.arch != .aarch64) return error.SkipZigTest;
    var ws = try workspace.Workspace.loadFromSource(testing.allocator, "fault",
        \\#[inline(never)]
        \\fn trigger_fault() -> i64 {
        \\    if std::thread::available_parallelism().unwrap().get() == 0 { return 1; }
        \\    let p: *const i64 = 0 as *const i64;
        \\    unsafe { *p }
        \\}
        \\fn main() -> i64 { trigger_fault() }
    );
    defer ws.deinit(testing.allocator);
    _ = try checkAndRunWorkspaceWith(&ws, captureCrash);
}

fn captureCrash(arena: *jit.JitArena, id: u32) !u64 {
    var pipe: [2]c_int = undefined;
    if (std.c.pipe(&pipe) != 0) return error.PipeFailed;
    defer _ = std.c.close(pipe[0]);
    const start = Io.Clock.Timestamp.now(testing.io, .boot);
    const pid = std.c.fork();
    if (pid == 0) {
        _ = std.c.close(pipe[0]);
        if (std.c.dup2(pipe[1], 2) < 0) std.c._exit(2);
        _ = std.c.close(pipe[1]);
        _ = arena.call0(id) catch std.c._exit(3);
        std.c._exit(0);
    }
    _ = std.c.close(pipe[1]);
    if (pid < 0) return error.ForkFailed;
    var buf: [8192]u8 = undefined;
    var len: usize = 0;
    // Time the backtrace through its final byte. The host may keep the pipe
    // open while it processes the re-raised signal and collects a crash report.
    var trace_end = start;
    while (len < buf.len) {
        const n = std.c.read(pipe[0], buf[len..].ptr, buf.len - len);
        if (n < 0 and std.posix.errno(n) == .INTR) continue;
        if (n <= 0) break;
        len += @intCast(n);
        trace_end = Io.Clock.Timestamp.now(testing.io, .boot);
    }
    var status: c_int = 0;
    while (std.c.waitpid(pid, &status, 0) < 0) if (std.posix.errno(-1) != .INTR) return error.WaitFailed;
    const ms = elapsedMs(start, trace_end);
    const reaped_ms = elapsedMs(start, Io.Clock.Timestamp.now(testing.io, .boot));
    const trace = buf[0..len];
    std.debug.print("{s}fork through trace {d:.3} ms, through wait {d:.3} ms\n", .{ trace, ms, reaped_ms });
    const sig = status & 127;
    try testing.expect(sig == @backingInt(std.posix.SIG.SEGV) or sig == @backingInt(std.posix.SIG.BUS));
    try testing.expect(std.mem.startsWith(u8, trace, "blaze crash: SIG"));
    try testing.expect(std.mem.find(u8, trace, " at 0x") != null);
    try testing.expect(std.mem.find(u8, trace, "\n  #0 0x") != null);
    try testing.expect(std.mem.find(u8, trace, "trigger_fault +0x") != null);
    return 0;
}

test "runtime proof: parallel walker large boxed entries" {
    if (@import("builtin").cpu.arch != .aarch64 or @import("builtin").os.tag == .windows) return error.SkipZigTest;
    var ws = try workspace.Workspace.loadFromSource(testing.allocator, "walker",
        \\use std::sync::{Arc, Mutex};
        \\struct BigEntry { id: u64, buf: [u64; 160], tag: u64 }
        \\fn work(total: &Arc<Mutex<u64>>, id: u64) {
        \\    let entry = Box::new(BigEntry { id: id, buf: [7u64; 160], tag: id + 100 });
        \\    let mut sum = entry.id + entry.tag;
        \\    for i in 0..160usize { sum += entry.buf[i]; }
        \\    let mut guard = total.lock().unwrap();
        \\    *guard += sum;
        \\}
        \\fn main() -> u64 {
        \\    if std::thread::available_parallelism().unwrap().get() < 1 { return 0; }
        \\    let total = Arc::new(Mutex::new(0u64));
        \\    let other = total.clone();
        \\    std::thread::scope(|s| {
        \\        s.spawn(|| { work(&total, 1); });
        \\        s.spawn(|| { work(&other, 2); });
        \\    });
        \\    let result = *total.lock().unwrap();
        \\    result
        \\}
    );
    defer ws.deinit(testing.allocator);
    try testing.expectEqual(2446, try checkAndRunWorkspaceWith(&ws, timedWalker));
}

fn timedWalker(arena: *jit.JitArena, id: u32) !u64 {
    const start = Io.Clock.Timestamp.now(testing.io, .boot);
    const result = try arena.call0(id);
    const ms = elapsedMs(start, Io.Clock.Timestamp.now(testing.io, .boot));
    std.debug.print("walker {d:.3} ms\n", .{ms});
    return result;
}

test "SfiTestPool live Apple Silicon batches reset memory and recover from traps and hangs" {
    if (!@import("../accel/in_daemon_sfi.zig").supported) return error.SkipZigTest;
    const runner = @import("../cli/test_env.zig").sfi_test_runner;
    const Builder = @import("../accel/inproc_sfi_exec.zig").SfiBuilder;
    var pool = try runner.SfiTestPool.init(testing.allocator);
    defer pool.deinit();

    // Each guest requires a clean last byte, stores its marker, checks the
    // write by reading it back and deliberately leaves the page dirty.
    const exit = 0xd61f0300; // br x24
    const load = 0x38644b40; // ldrb w0, [x26, w4, uxtw]
    var storage: [256][9]u32 = undefined;
    var tests: [storage.len]runner.TestEntry = undefined;
    for (&tests, &storage, 0..) |*entry, *words, i| {
        var builder = Builder{ .storage = words };
        try builder.movz(4, 65535);
        try builder.emit(load);
        try builder.storeByte(65535, @intCast(i % 255 + 1));
        try builder.emit(load | 1); // ldrb w1, [x26, w4, uxtw]
        try builder.emit(0x4a050021); // eor w1, w1, w5
        try builder.emit(0x2a010000); // orr w0, w0, w1
        try builder.emit(exit);
        entry.* = builder.words();
    }
    // A synchronous fork/exec runner would charge reaped child work here.
    const before = std.posix.getrusage(std.posix.rusage.CHILDREN);
    const clean = try pool.runBatch(&tests, 50);
    defer clean.deinit();
    try testing.expectEqualDeep(before, std.posix.getrusage(std.posix.rusage.CHILDREN));
    try testing.expectEqual(tests.len, clean.outcomes.len);
    for (clean.outcomes) |outcome| try testing.expectEqual(.passed, outcome);
    const ns: f64 = @floatFromInt(clean.total_ns);
    std.debug.print("SfiTestPool {d} guests total_ms={d:.6} us/test={d:.6} (fork+exec reference ~1600 us/test)\n", .{ tests.len, ns / 1e6, ns / (1e3 * @as(f64, @floatFromInt(tests.len))) });

    // Replace only the exit, so even the interrupted guest dirties memory.
    storage[127][8] = 0xd4200000; // brk #0
    const crash = try pool.runBatch(&tests, 50);
    defer crash.deinit();
    try testing.expectEqual(tests.len, crash.outcomes.len);
    for (crash.outcomes, 0..) |outcome, i| {
        try testing.expectEqual(@as(@TypeOf(outcome), if (i == 127) .trapped else .passed), outcome);
    }

    const guard = [_]u32{ 0xd2a00024, load, exit }; // x4 = 65536
    const fail = [_]u32{ 0xd2800020, exit }; // x0 = 1
    const spin = [_]u32{0x14000000}; // b .
    const conditional = [_]u32{ 0xb4000000, exit }; // cbz x0, .
    try testing.expectError(error.ReservedGate, pool.runBatch(&.{&.{0xd63f0320}}, 10));
    const mixed = try pool.runBatch(&.{ &guard, tests[0], &fail, &spin, tests[1], &conditional }, 10);
    defer mixed.deinit();
    try testing.expectEqualSlices(@TypeOf(mixed.outcomes[0]), &.{ .trapped, .passed, .failed, .timeout, .passed, .timeout }, mixed.outcomes);
}

test "reachable test lowering across files preserves filtered roots and panic metadata" {
    if (@import("builtin").cpu.arch != .aarch64 or @import("builtin").os.tag != .macos) return error.SkipZigTest;
    const io = testing.io;
    const a = testing.allocator;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "lib.rs", .data =
        \\mod math;
        \\fn double(x: u32) -> u32 { math::twice(x) }
        \\fn unused() { absent_macro!(); }
        \\#[test] fn excluded() { unused(); }
        \\#[test] #[ignore] fn selected_ignored() { unused(); }
        \\#[test] #[should_panic] fn selected_panic() { panic!("expected"); }
    });
    var source = Io.Writer.Allocating.init(a);
    defer source.deinit();
    try source.writer.writeAll("pub fn twice(x: u32) -> u32 { x + x }\n");
    // A full lowering wave shares one callee across independently queued roots.
    for (0..16) |n| try source.writer.print(
        "#[test] fn selected_{d}() {{ assert_eq!(crate::double({d}u32), {d}u32); }}\n",
        .{ n, n, 2 * n },
    );
    try tmp.dir.writeFile(io, .{ .sub_path = "math.rs", .data = source.written() });
    const root = try tmp.dir.realPathFileAlloc(io, "lib.rs", a);
    defer a.free(root);
    for ([_][]const u8{ "--jobs=1", "--jobs=2" }) |jobs| {
        var sink = Io.Writer.Allocating.init(a);
        defer sink.deinit();
        const code = try @import("../cli/run_cmd.zig").execute(std.heap.smp_allocator, io, testing.environ, &.{ root, jobs, "--filter=selected_", "--collect-errors=20" }, &sink.writer, true, null);
        try testing.expectEqual(0, code);
        try testing.expect(std.mem.find(u8, sink.written(), "17 passed; 0 failed; 1 ignored") != null);
        try testing.expect(std.mem.find(u8, sink.written(), "selected_panic ... ok") != null);
        try testing.expect(std.mem.find(u8, sink.written(), "selected_ignored ... ignored") != null);
        try testing.expect(std.mem.find(u8, sink.written(), "excluded") == null);
    }
}

test "test watchdog reports timeout even for should_panic and continues" {
    if (@import("builtin").cpu.arch != .aarch64 or @import("builtin").os.tag != .macos) return error.SkipZigTest;
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "lib.rs", .data =
        \\#[test] #[should_panic] fn a_spin() { loop {} }
        \\#[test] fn b_after() { assert!(true); }
    });
    const root = try tmp.dir.realPathFileAlloc(io, "lib.rs", testing.allocator);
    defer testing.allocator.free(root);
    var sink = Io.Writer.Allocating.init(testing.allocator);
    defer sink.deinit();
    const code = try @import("../cli/run_cmd.zig").execute(testing.allocator, io, testing.environ, &.{ root, "--timeout-ms=25" }, &sink.writer, true, null);
    try testing.expectEqual(1, code);
    const timeout = std.mem.find(u8, sink.written(), "a_spin ... TIMEOUT (25 ms)") orelse return error.MissingTimeout;
    try testing.expect(std.mem.find(u8, sink.written()[timeout..], "b_after ... ok") != null);
}

test "demand lowering skips dead dependencies and retains indirect and dyn targets" {
    const io = testing.io;
    // Use the production allocator so the wave path is exercised.
    const gpa = std.heap.smp_allocator;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(io, "src");
    try tmp.dir.createDirPath(io, "dep/src");
    try tmp.dir.writeFile(io, .{ .sub_path = "Cargo.toml", .data =
        \\[package]
        \\name = "app"
        \\[dependencies]
        \\helper = { path = "dep" }
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "dep/Cargo.toml", .data =
        \\[package]
        \\name = "helper"
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "dep/src/lib.rs", .data =
        \\pub fn dead_leaf() -> u64 { 1 }
        \\pub fn dead_root() -> u64 { dead_leaf() }
        \\pub fn double(x: u64) -> u64 { x * 2 }
    });
    const exports = comptime blk: {
        @setEvalBranchQuota(10000);
        var source: []const u8 = "";
        for (0..16) |i| source = source ++ std.fmt.comptimePrint("pub extern \"C\" fn exported{d}() -> usize {{ TABLE.len() }}\n", .{i});
        break :blk source;
    };
    try tmp.dir.writeFile(io, .{ .sub_path = "src/main.rs", .data = exports ++
        \\const TABLE: &[(&str, u64)] = &[("a", 1), ("b", 2), ("c", 3), ("d", 4)];
        \\use helper::double;
        \\trait Score { fn score(&self) -> u64; }
        \\struct Player { value: u64 }
        \\impl Score for Player { fn score(&self) -> u64 { self.value } }
        \\pub extern "C" fn apply(s: &dyn Score, f: fn(u64) -> u64) -> u64 { f(s.score()) }
        \\fn main() -> u64 {
        \\    let player = Player { value: 21 };
        \\    let f: fn(u64) -> u64 = double;
        \\    apply(&player, f) + exported0() as u64
        \\}
    });
    const path = try tmp.dir.realPathFileAlloc(io, "src/main.rs", gpa);
    defer gpa.free(path);
    var ws = try workspace.Workspace.loadFromPath(gpa, io, path);
    defer ws.deinit(gpa);
    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    try testing.expect(ws.interner.lookup("dead_root") != null);
    var tc = try typeck.checkWorkspace(gpa, &ws, &res);
    defer tc.deinit(gpa);
    const driver = @import("../sema/lower/core/driver/mod.zig");
    var profile = driver.Profile{ .io = io };
    var roots: std.ArrayList(lower.FnId) = .empty;
    defer roots.deinit(gpa);
    var out = try driver.lowerWithRoots(gpa, &ws, &res, &tc, .{ .jobs = 2 }, &roots, &profile);
    defer out.deinit(gpa);
    try testing.expectEqual(17, roots.items.len);
    try testing.expect(profile.waves > 0);
    try testing.expectEqual(1, out.const_rodata_cache.count());
    for (out.module.functions.items) |func| try testing.expect(!std.mem.startsWith(u8, func.name, "dead_"));
    try opt.validateModule(gpa, &out.module);
    var compiled = try aarch64.compileModule(gpa, &out.module, .native);
    defer compiled.deinit(gpa);
    // Materializing TABLE can emit a Darwin mmap in the constant initializer.
    try @import("../e2e_tests.zig").requireArmImage(&compiled);
    var arena = try jit.JitArena.loadNamed(gpa, &compiled, &out.module);
    defer arena.deinit();
    try testing.expectEqual(@as(u64, 46), try arena.call0(out.main_fn.?));
}
