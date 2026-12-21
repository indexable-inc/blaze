const std = @import("std");
const builtin = @import("builtin");
const spec = @import("lazy_speculative.zig");
const Jit = spec.LazySpeculativeJit;
const Fn = spec.FnSpec;
const allocator = std.testing.allocator;
const equal = std.testing.expectEqual;
const expect = std.testing.expect;

fn checkGraph(graph: []const Fn, depth: u64) !void {
    const jit = try Jit.init(allocator, graph, .{});
    defer jit.deinit();
    try equal(0, jit.stats().compiled_total);
    const x = 0xffff_ffff_ffff_fffb;
    const run = try jit.runEntry(0, x, depth);
    try equal(spec.evalReference(graph, 0, x, depth), run.result);
    jit.stopSpeculation();
    const stats = jit.stats();
    try equal(stats.compiled_total + stats.hot_swaps, jit.emissions.load(.acquire));
    try equal(graph.len, stats.executed_fns);
    try equal(graph.len, stats.compiled_total);
    try equal(stats.compiled_total, stats.compiled_demand + stats.compiled_background);
}

test "diamond shares a single compiled leaf" {
    try checkGraph(&.{
        .{ .callees = &.{ 1, 2 }, .work_iters = 4 },
        .{ .callees = &.{3}, .add_const = 0x1234_5678_9abc_def0 },
        .{ .callees = &.{3}, .work_iters = 17 },
        .{ .add_const = 8 },
    }, 7);
}

test "recursive calls keep their argument and return address" {
    try checkGraph(&.{.{ .kind = .recurse, .callees = &.{0}, .add_const = 9 }}, 1000);
}

test "mutual recursion reuses two slots" {
    try checkGraph(&.{
        .{ .kind = .recurse, .add_const = 13, .callees = &.{1} },
        .{ .kind = .recurse, .add_const = 5, .callees = &.{0} },
    }, 500);
}

test "both branch arms and missing edges" {
    const graph = [_]Fn{
        .{ .kind = .branch, .work_iters = 11, .callees = &.{ 1, 2 } },
        .{ .add_const = 21 },
        .{ .kind = .branch, .add_const = 55, .callees = &.{1} },
    };
    const jit = try Jit.init(allocator, &graph, .{ .mode = .lazy });
    defer jit.deinit();
    for (0..2) |depth| {
        const run = try jit.runEntry(0, 77, depth);
        try equal(spec.evalReference(&graph, 0, 77, depth), run.result);
    }
    try equal(3, jit.stats().compiled_total);
}

// Number the cold subtree breadth first. Each slot owns up to eight children.
fn coldTree(graph: []Fn, ids: []u32, root: usize, ops: u16) void {
    for (ids, 0..) |*id, i| id.* = @intCast(i);
    for (graph[root..], 0..) |*f, i| {
        const start = @min(root + 1 + 8 * i, graph.len);
        f.* = .{ .add_const = i, .compile_ir_ops = ops, .callees = ids[start..@min(start + 8, graph.len)] };
    }
}

test "swap a live callee while the pool compiles the cold subtree" {
    var graph: [2048]Fn = undefined;
    var ids: [graph.len]u32 = undefined;
    coldTree(&graph, &ids, 2, 8192);
    graph[0] = .{ .kind = .branch, .callees = &.{ 1, 2 } };
    graph[1] = .{};
    const jit = try Jit.init(allocator, &graph, .{});
    defer jit.deinit();
    try equal(12, (try jit.runEntry(0, 10, 0)).result);
    const before = jit.stats().compiled_background;
    for (0..128) |i| {
        const replacement: Fn = .{ .add_const = i * 37 };
        try jit.hotSwap(1, replacement);
        try equal(11 + i * 37, (try jit.runEntry(0, 10, 0)).result);
    }
    jit.stopSpeculation();
    const stats = jit.stats();
    try equal(stats.compiled_total + jit.reemissions.load(.acquire), jit.emissions.load(.acquire));
    try equal(128, stats.hot_swaps);
    try expect(stats.compiled_background > before);
    try equal(2, stats.executed_fns);
    try expect(stats.compiled_total <= graph.len);
}

test "hot-swap of an uncompiled slot publishes cleanly before first call" {
    const graph = [_]Fn{
        .{ .callees = &.{1}, .add_const = 2 },
        .{ .add_const = 5 },
    };
    const jit = try Jit.init(allocator, &graph, .{ .mode = .lazy });
    defer jit.deinit();
    try jit.hotSwap(1, .{ .add_const = 100 });
    const run = try jit.runEntry(0, 10, 0);
    // fn 0: acc = 12, calls fn 1(12) -> 112, acc = 12 + 112 = 124
    try equal(@as(u64, 124), run.result);
    const stats = jit.stats();
    try equal(2, stats.compiled_total);
    try equal(1, stats.hot_swaps);
    try equal(0, jit.reemissions.load(.acquire));
    try equal(stats.compiled_total + jit.reemissions.load(.acquire), jit.emissions.load(.acquire));
}

test "demand races speculative traversal of a shared call graph" {
    var graph: [513]Fn = undefined;
    var ids: [graph.len]u32 = undefined;
    coldTree(&graph, &ids, 0, 64);
    // Add a second route to the same eight subtrees.
    graph[0].callees = ids[1..17];
    const jit = try Jit.init(allocator, &graph, .{});
    defer jit.deinit();
    const run = try jit.runEntry(0, 3, 0);
    try equal(spec.evalReference(&graph, 0, 3, 0), run.result);
    jit.stopSpeculation();
    const stats = jit.stats();
    try equal(stats.compiled_total + stats.hot_swaps, jit.emissions.load(.acquire));
    try equal(stats.compiled_total, stats.compiled_demand + stats.compiled_background);
    try expect(stats.compiled_total <= graph.len);
    try equal(stats.executed_fns, stats.compiled_total);
}

fn ms(ns: u64) f64 {
    return @as(f64, @floatFromInt(ns)) / 1e6;
}

fn benchmark(hot: usize, label: []const u8) !void {
    const ir_ops: u16 = 1024;
    var graph: [3000]Fn = undefined;
    var ids: [graph.len]u32 = undefined;
    coldTree(&graph, &ids, hot, ir_ops);
    // Dispatch, sixteen stages, then per-stage handlers. Only the final
    // handler has an edge to the cold error-reporting subtree.
    const search = hot == 250;
    graph[0] = .{ .callees = ids[1..17], .work_iters = if (search) 32000 else 0, .compile_ir_ops = ir_ops };
    for (graph[1..17], 0..) |*stage, i| {
        const start = 17 + (hot - 17) * i / 16;
        const end = 17 + (hot - 17) * (i + 1) / 16;
        stage.* = .{ .callees = ids[start..end], .work_iters = if (search) 16000 else 0, .compile_ir_ops = ir_ops };
    }
    for (graph[17 .. hot - 1], 17..) |*f, i| {
        f.* = .{ .add_const = i, .work_iters = if (search) 4096 else 0, .compile_ir_ops = ir_ops };
    }
    graph[hot - 1] = .{ .kind = .branch, .callees = ids[hot - 2 .. hot + 1], .compile_ir_ops = ir_ops };
    const expected = spec.evalReference(&graph, 0, 99, 0);
    std.debug.print("\n{s} ({d}/3000 hot)\n{s: <20} time-to-first-output (ms)  total execution time (ms)  functions actually compiled  speculative hit rate (%)  demand-fault latency (µs, avg/max)\n", .{ label, hot, "mode" });
    for ([_]spec.Mode{ .eager, .lazy, .lazy_speculative }) |mode| {
        const jit = try Jit.init(allocator, &graph, .{ .mode = mode });
        defer jit.deinit();
        const run = try jit.runEntry(0, 99, 0);
        jit.stopSpeculation();
        const s = jit.stats();
        std.debug.print("{s: <20} {d:25.3}  {d:25.3}  {d:27}  {d:24.1}  {d:15.3}/{d:.3}\n", .{ @tagName(mode), ms(run.first_output_ns), ms(run.total_ns), s.compiled_total, s.speculative_hit_rate_pct, s.avg_demand_fault_us, s.p50_or_max_demand_fault_us });
        try equal(expected, run.result);
        try equal(hot, s.executed_fns);
        try expect(run.first_output_ns <= run.total_ns);
        try expect(s.compiled_total <= graph.len);
        switch (mode) {
            .eager => try equal(graph.len, s.compiled_total),
            .lazy => try equal(hot, s.compiled_total),
            .lazy_speculative => if (search) try expect(s.speculative_hit_rate_pct >= 80),
        }
        if (builtin.mode == .fast and s.demand_faults != 0) {
            try expect(s.avg_demand_fault_us < 30);
            if (mode == .lazy) try expect(s.p50_or_max_demand_fault_us < 30);
        }
    }
}

test "3000 functions, short and sustained workloads" {
    try benchmark(40, "rg --version");
    try benchmark(250, "rg search");
}
