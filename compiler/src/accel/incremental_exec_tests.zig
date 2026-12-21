const std = @import("std");
const builtin = @import("builtin");
const x = @import("incremental_exec.zig");
const t = std.testing;
const Engine = x.IncrementalExecEngine;
const Id = x.FnId;
const a = t.allocator;

const Fixture = struct {
    nodes: [2000]x.FnNode = undefined,
    edges: [2000][3]Id = undefined,
    tests: [500]Id = undefined,

    fn init(f: *Fixture) void {
        for (&f.nodes, 0..) |*n, i| {
            const id: Id = @intCast(i);
            n.* = .{
                .fn_id = id,
                .body_val_id = x.hash(std.mem.asBytes(&id)),
                .callees = &.{},
                .capability_mask = .{},
                .env_reads = &.{},
                .fs_reads = &.{},
            };
        }
        // Each test calls two helpers sharing a leaf. The first twelve
        // diamonds have one additional edge to a watched dependency.
        for (&f.tests, 0..) |*test_id, i| {
            const id: Id = @intCast(i);
            test_id.* = id;
            f.edges[i] = .{ 500 + id, 1000 + id, if (i < 3) 1500 else if (i < 8) 1503 else 1508 };
            f.nodes[i].callees = f.edges[i][0..if (i < 12) @as(usize, 3) else 2];
            for ([_]usize{ 500 + i, 1000 + i }) |helper| {
                f.edges[helper][0] = 1500 + id;
                f.nodes[helper].callees = f.edges[helper][0..1];
            }
        }
        f.nodes[1503].capability_mask.fs_read = true;
        f.nodes[1503].fs_reads = &.{"settings"};
        f.nodes[1508].capability_mask.env_read = true;
        f.nodes[1508].env_reads = &.{"MODE"};
        f.nodes[1512].callees = &.{1513};
        f.nodes[1513].callees = &.{1514};
        f.nodes[1514].callees = &.{1512};
        f.nodes[1515].callees = &.{1516};
        f.nodes[1516].callees = &.{1515};
        f.nodes[495].capability_mask.clock = true;
        f.nodes[496].capability_mask.random = true;
        f.nodes[1997].capability_mask.net = true;
        f.nodes[1998].capability_mask.unknown_io = true;
        f.nodes[1999].capability_mask.clock = true;
    }

    fn graph(f: *Fixture) x.CallGraph {
        return .{ .nodes = &f.nodes, .target_isa = .aarch64 };
    }
};

const Runner = struct {
    ids: [500]Id = undefined,
    count: usize = 0,

    fn execute(r: *Runner, id: Id) !x.Verdict {
        r.ids[r.count] = id;
        r.count += 1;
        return .{ .stdout_hash = x.hash(std.mem.asBytes(&id)) };
    }
};

fn scenario(name: []const u8, engine: *Engine, f: *Fixture, inputs: *const x.CapInputs, changed: []const Id) !u64 {
    var runner: Runner = .{};
    const start = x.now();
    var report = try engine.runSuite(f.graph(), inputs, &f.tests, &runner, Runner.execute);
    const elapsed = x.now() - start;
    defer report.deinit(a);
    std.debug.print("\n{s}: {d} us, executed {d}, hits {d}, forced {d}\n", .{ name, elapsed / 1000, report.executed_tests, report.cache_hits, report.impure_forced });
    try t.expectEqual(500, report.total_tests);
    try t.expectEqual(5, report.impure_forced);
    try t.expectEqual(changed.len + 5, report.executed_tests);
    try t.expectEqual(495 - changed.len, report.cache_hits);
    try t.expectEqualSlices(Id, changed, report.executed_ids[0..changed.len]);
    try t.expectEqualSlices(Id, f.tests[495..], report.executed_ids[changed.len..]);
    try t.expectEqualSlices(Id, report.executed_ids, runner.ids[0..runner.count]);
    return elapsed;
}

test "500 tests over 2000 functions: isolated edits and capability changes" {
    if (builtin.os.tag == .windows) return error.SkipZigTest;
    var f: Fixture = .{};
    f.init();
    var inputs = x.CapInputs.init(a);
    defer inputs.deinit();
    try inputs.setEnv("MODE", "dev");
    try inputs.setFile("settings", x.hash("v1"));
    var buf: [100]u8 = undefined;
    const path = try std.fmt.bufPrintSentinel(&buf, "/tmp/bxec-suite-{d}-{d}", .{ std.c.getpid(), x.now() }, 0);
    defer _ = std.c.unlink(path);
    {
        var cold = Engine.init(a);
        defer cold.deinit();
        _ = try scenario("cold", &cold, &f, &inputs, f.tests[0..495]);
        try cold.store.saveAtomic(path);
    }
    var engine = Engine.init(a);
    defer engine.deinit();
    try engine.store.reloadMapped(path);
    const warm = try scenario("warm", &engine, &f, &inputs, &.{});
    f.nodes[1500].body_val_id = x.hash("edited");
    const edit = try scenario("leaf", &engine, &f, &inputs, f.tests[0..3]);
    try inputs.setFile("settings", x.hash("v2"));
    _ = try scenario("file", &engine, &f, &inputs, f.tests[3..8]);
    try inputs.setEnv("MODE", "prod");
    _ = try scenario("env", &engine, &f, &inputs, f.tests[8..12]);

    const before = try x.computeAllDigests(a, f.graph(), &inputs);
    defer a.free(before);
    try t.expect(!std.mem.eql(u8, &before[1512].digest, &before[1513].digest));
    f.nodes[1514].body_val_id = x.hash("cycle edit");
    const after = try x.computeAllDigests(a, f.graph(), &inputs);
    defer a.free(after);
    for (before, after, 0..) |old, new, i| {
        const affected = (i % 500 >= 12 and i % 500 < 15);
        try t.expectEqual(affected, !std.mem.eql(u8, &old.digest, &new.digest));
    }
    _ = try scenario("cycle", &engine, &f, &inputs, f.tests[12..15]);
    if (builtin.mode == .fast) {
        try t.expect(warm < 500_000);
        try t.expect(edit < 500_000);
    }
}

fn echo(count: *usize, args: []const u8) ![]const u8 {
    count.* += 1;
    return args;
}

test "memo reuse after remapping, key separation and impure bypass" {
    if (builtin.os.tag == .windows) return error.SkipZigTest;
    var buf: [100]u8 = undefined;
    const path = try std.fmt.bufPrintSentinel(&buf, "/tmp/bxec-memo-{d}-{d}", .{ std.c.getpid(), x.now() }, 0);
    defer _ = std.c.unlink(path);
    var calls: usize = 0;
    var info = x.TransitiveInfo{ .digest = x.hash("fn"), .transitive_caps = .{}, .cacheable = true, .scc_id = 0 };
    {
        var cold = Engine.init(t.allocator);
        defer cold.deinit();
        try cold.store.putVerdict(info.digest, .{ .exit_code = 7 });
        try t.expect(!(try cold.evalPureMemo(info, "abc", &calls, echo)).cache_hit);
        try cold.store.saveAtomic(path);
    }
    {
        var engine = Engine.init(t.allocator);
        defer engine.deinit();
        try engine.store.reloadMapped(path);
        try t.expectEqual(7, engine.store.lookupVerdict(info.digest).?.exit_code);
        const hit = try engine.evalPureMemo(info, "abc", &calls, echo);
        try t.expect(hit.cache_hit);
        try t.expectEqualStrings("abc", hit.output);
        try t.expect(!(try engine.evalPureMemo(info, "def", &calls, echo)).cache_hit);
        info.digest = x.hash("fn edited");
        try t.expect(!(try engine.evalPureMemo(info, "abc", &calls, echo)).cache_hit);
        info.cacheable = false;
        info.transitive_caps.net = true;
        for (0..2) |_| try t.expect(!(try engine.evalPureMemo(info, "xyz", &calls, echo)).cache_hit);
        try t.expect(engine.store.lookupMemo(info.digest, x.hash("xyz")) == null);
        try t.expectEqual(5, calls);
    }
    const fd = std.c.open(path, .{ .ACCMODE = .RDWR });
    try t.expect(fd >= 0);
    defer _ = std.c.close(fd);
    const memo = 64 + @sizeOf(x.VerdictEntry);
    for ([_]i64{ 0, 8, 32, 64, memo, memo + @sizeOf(x.MemoEntry) }) |offset| {
        var byte: [1]u8 = undefined;
        try t.expectEqual(1, @import("../store/os_fast.zig").pread(fd, &byte, 1, offset));
        byte[0] ^= 1;
        try t.expectEqual(1, @import("../store/os_fast.zig").pwrite(fd, &byte, 1, offset));
        try t.expectError(error.IntegrityMismatch, x.MappedCache.openAndVerify(path));
        byte[0] ^= 1;
        try t.expectEqual(1, @import("../store/os_fast.zig").pwrite(fd, &byte, 1, offset));
    }
}

test "invalid edge fails closed even outside requested closure" {
    var f: Fixture = .{};
    f.init();
    var inputs = x.CapInputs.init(t.allocator);
    defer inputs.deinit();
    f.nodes[1999].callees = &.{2000};
    try t.expectError(error.InvalidCallee, x.computeTransitiveDigest(t.allocator, f.graph(), &inputs, 0));
}

test "overlay preserves mapped entries and lookup rechecks tags independently of file seal" {
    if (builtin.os.tag == .windows) return error.SkipZigTest;
    var buf: [100]u8 = undefined;
    const path = try std.fmt.bufPrintSentinel(&buf, "/tmp/bxec-merge-{d}-{d}", .{ std.c.getpid(), x.now() }, 0);
    defer _ = std.c.unlink(path);
    var store = x.CacheStore.init(t.allocator);
    defer store.deinit();
    const d = x.hash("entry");
    const k = x.hash("args");
    try store.putVerdict(d, .{ .exit_code = 1 });
    try store.putMemo(d, k, "first");
    try store.saveAtomic(path);
    try store.reloadMapped(path);
    try store.putVerdict(d, .{ .exit_code = 2 });
    try store.putMemo(d, d, "second");
    try store.saveAtomic(path);
    try store.reloadMapped(path);
    try t.expectEqual(2, store.lookupVerdict(d).?.exit_code);
    try t.expectEqualStrings("first", store.lookupMemo(d, k).?);
    try t.expectEqualStrings("second", store.lookupMemo(d, d).?);
    var mapped = store.mapped.?;
    var vs = [_]x.VerdictEntry{mapped.vs[0]};
    vs[0].exit_code ^= 1;
    mapped.vs = &vs;
    try t.expect(mapped.lookupVerdict(d) == null);
    var ms = mapped.ms[0..2].*;
    for (&ms) |*entry| entry.verified_tag[0] ^= 1;
    mapped.ms = &ms;
    try t.expect(mapped.lookupMemo(d, k) == null);
}

test "canonical dependency order, absent versus empty input, ISA and dense IDs" {
    const alloc = t.allocator;
    var inputs = x.CapInputs.init(alloc);
    defer inputs.deinit();
    var nodes = [_]x.FnNode{
        .{ .fn_id = 0, .body_val_id = x.hash("root"), .callees = &.{ 2, 1 }, .env_reads = &.{ "Z", "A" }, .capability_mask = .{ .env_read = true } },
        .{ .fn_id = 1, .body_val_id = x.hash("a") },
        .{ .fn_id = 2, .body_val_id = x.hash("b") },
    };
    var g = x.CallGraph{ .nodes = &nodes, .target_isa = .wasm32 };
    const first = try x.computeTransitiveDigest(alloc, g, &inputs, 0);
    nodes[0].callees = &.{ 1, 2 };
    nodes[0].env_reads = &.{ "A", "Z" };
    try t.expectEqual(first.digest, (try x.computeTransitiveDigest(alloc, g, &inputs, 0)).digest);
    try inputs.setEnv("A", "");
    const second = try x.computeTransitiveDigest(alloc, g, &inputs, 0);
    try t.expect(!std.mem.eql(u8, &first.digest, &second.digest));
    g.target_isa = .riscv64;
    try t.expect(!std.mem.eql(u8, &second.digest, &(try x.computeTransitiveDigest(alloc, g, &inputs, 0)).digest));
    nodes[2].fn_id = 1;
    try t.expectError(error.InvalidFnId, x.computeAllDigests(alloc, g, &inputs));
}
