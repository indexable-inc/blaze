//! BLAZE_GUEST_FIXTURES=<parent of manytests and crashtest> zig build test -Dfilter='Guest fixtures' -Dfilter=SfiTestPool
const std = @import("std");
const testing = std.testing;
const Workspace = @import("../../sema/workspace/mod.zig").Workspace;
const resolve = @import("../../sema/resolve/mod.zig");
const typeck = @import("../../sema/typeck.zig");
const lower = @import("../../sema/lower.zig");
const opt = @import("../../ir/opt.zig");
const execution = @import("../../cli/execution.zig");
const aarch64 = @import("../../codegen/aarch64.zig");
const jit = @import("../../codegen/jit.zig");
const runner = @import("../sfi_test_runner.zig");
const supported = @import("../in_daemon_sfi.zig").supported;
const now = @import("../platform.zig").now;

fn check(a: std.mem.Allocator, ws: *Workspace, label: []const u8, count: usize, failures: []const []const u8) !void {
    var res = try resolve.resolveWorkspace(a, ws);
    defer res.deinit(a);
    var tc = try typeck.checkWorkspace(a, ws, &res);
    defer tc.deinit(a);
    try @import("../../sema/check/run.zig").checkForEmission(a, ws, &res, &tc);
    var lowered = try lower.lowerWorkspace(a, ws, &res, &tc, .{
        .mode = .native,
        .emit_macho_entry = false,
        .test_mode = true,
        .test_panic_addr = @intFromPtr(&jit.blazeTestPanicUnwind),
    });
    defer lowered.deinit(a);
    try execution.pruneRun(a, &lowered, true);
    _ = try opt.optimizeModuleWithOptions(a, &lowered.module, .{ .level = .release, .hot_cold_layout = true });
    try execution.pruneRun(a, &lowered, true);
    const tests = lowered.test_fns.items;
    try testing.expectEqual(count, tests.len);
    var compiled = try aarch64.compileModule(a, &lowered.module, .guest);
    defer compiled.deinit(a);

    if (failures.len != 0) for (tests) |entry| {
        var scratch = std.heap.ArenaAllocator.init(a);
        defer scratch.deinit();
        const words = try @import("translate.zig").translate(scratch.allocator(), &compiled, entry.fn_id);
        try @import("mutations.zig").check(a, words);
    };
    const start = now();
    const results = try runner.runGuestTests(a, &compiled, tests, 500);
    const ns = now() - start;
    defer results.deinit();
    try testing.expectEqual(count, results.outcomes.len);
    std.debug.print("Guest {s} tests={d} total_ns={d}\n", .{ label, count, ns });
    // Only the embedded, trusted compiler fixtures are native oracles.
    if (std.mem.eql(u8, label, "calls") or std.mem.eql(u8, label, "values")) {
        var native = try aarch64.compileModule(a, &lowered.module, .native);
        defer native.deinit(a);
        var jit_arena = try jit.JitArena.loadNamed(a, &native, &lowered.module);
        defer jit_arena.deinit();
        for (tests, results.outcomes) |entry, outcome| {
            const oracle = try jit_arena.callTest(entry.fn_id);
            const passed = if (entry.should_panic) oracle == .panicked else oracle == .passed;
            try testing.expect(if (passed) outcome == .passed else outcome == .failed);
        }
    }
    var wrong: usize = 0;
    var failed: usize = 0;
    for (tests, results.outcomes) |entry, outcome| {
        const expect_failure = for (failures) |name| {
            if (std.mem.eql(u8, entry.name, name)) break true;
        } else false;
        if (outcome == .failed) failed += 1;
        if (failures.len > 0 or outcome != .passed)
            std.debug.print("Guest {s} {any}\n", .{ entry.name, outcome });
        if (if (expect_failure) outcome != .failed else outcome != .passed) wrong += 1;
    }
    try testing.expectEqual(0, wrong);
    try testing.expectEqual(failures.len, failed);
}

test "e2e_tests. Guest fixtures calls and expected panic" {
    if (comptime !supported) return error.SkipZigTest;
    const a = testing.allocator;
    var ws = try Workspace.loadFromSourceWithOptions(a, testing.io, "calls",
        \\#[inline(never)] fn double(x: u32) -> u32 { x + x }
        \\#[test] fn call() { assert_eq!(double(std::hint::black_box(21)), 42); }
        \\#[test] #[should_panic] fn expected() { panic!("expected"); }
        \\#[test] fn unexpected() { panic!("unexpected"); }
        \\#[test] #[should_panic] fn missing() {}
    , .{ .include_tests = true });
    defer ws.deinit(a);
    try check(a, &ws, "calls", 4, &.{ "unexpected", "missing" });
}

fn external(label: []const u8, count: usize, failures: []const []const u8) !void {
    if (comptime !supported) return error.SkipZigTest;
    const root = testing.environ.getPosix("BLAZE_GUEST_FIXTURES") orelse return error.SkipZigTest;
    const a = std.heap.smp_allocator;
    const path = try std.fs.path.join(a, &.{ root, label, "src/lib.rs" });
    defer a.free(path);
    var ws = try Workspace.loadFromPathWithOptions(a, testing.io, path, .{ .include_tests = true });
    defer ws.deinit(a);
    try check(a, &ws, label, count, failures);
}

test "e2e_tests. Guest fixtures crashtest" {
    try external("crashtest", 5, &.{ "b_null", "d_overflow" });
}

test "e2e_tests. Guest fixtures manytests" {
    try external("manytests", 500, &.{});
}

test "e2e_tests. Guest fixtures heap, floats and trait dispatch" {
    if (comptime !supported) return error.SkipZigTest;
    const a = testing.allocator;
    var ws = try Workspace.loadFromSourceWithOptions(a, testing.io, "values",
        \\trait Score { fn score(&self) -> u64; }
        \\struct Player { value: u64 }
        \\impl Score for Player { fn score(&self) -> u64 { self.value } }
        \\#[inline(never)] fn apply(p: &dyn Score) -> u64 { p.score() }
        \\#[test] fn dynamic() { let p = Player { value: 42 }; assert_eq!(apply(&p), 42); }
        \\#[test] fn heap() { let p = Box::new(std::hint::black_box(41u64)); assert_eq!(*p + 1, 42); }
        \\#[test] fn floats() { let x = std::hint::black_box(21.0f64); assert_eq!(x * 2.0, 42.0); }
        \\#[test] fn bytes() { let x = std::hint::black_box(b"hello"); assert_eq!(x[2], b'l'); }
    , .{ .include_tests = true });
    defer ws.deinit(a);
    try check(a, &ws, "values", 4, &.{});
}
