const root = @import("../lower.zig");
const std = root.std;
const workspace = root.workspace;
const resolve = root.resolve;
const typeck = root.typeck;
const lowerWorkspace = root.lowerWorkspace;

pub fn runLoweredTests(ws: *workspace.Workspace, filter: []const u8, expected: usize) !void {
    const jit = @import("../../codegen/jit.zig");
    const arm = @import("../../codegen/aarch64.zig");
    const opt = @import("../../ir/opt.zig");
    const gpa = std.testing.allocator;
    var res = try resolve.resolveWorkspace(gpa, ws);
    defer res.deinit(gpa);
    var tc = try typeck.checkWorkspace(gpa, ws, &res);
    defer tc.deinit(gpa);
    var empty = try lowerWorkspace(gpa, ws, &res, &tc, .{ .test_mode = true, .test_filter = "absent" });
    defer empty.deinit(gpa);
    try std.testing.expectEqual(0, empty.module.functions.items.len);
    var out = try lowerWorkspace(gpa, ws, &res, &tc, .{
        .test_mode = true,
        .test_filter = filter,
        .test_panic_addr = @intFromPtr(&jit.blazeTestPanicUnwind),
    });
    defer out.deinit(gpa);
    try std.testing.expectEqual(expected, out.test_fns.items.len);
    _ = try opt.optimizeModule(gpa, &out.module);
    try opt.validateModule(gpa, &out.module);
    var compiled = try arm.compileModule(gpa, &out.module, .native);
    defer compiled.deinit(gpa);
    try @import("../../e2e_tests.zig").requireArmImage(&compiled);
    var arena = try jit.JitArena.load(gpa, &compiled);
    defer arena.deinit();
    // Mirror process startup with a deterministic environment, independent of the host.
    const argv = [_]?[*:0]const u8{ "test", null, "KEY_EXTRA=wrong", "KEY=a=b", "EMPTY=", "BAD=\xff", "HOME=/home/test", "TMPDIR=", null };
    std.mem.writeInt(u64, arena.globals[0..8], 1, .little);
    std.mem.writeInt(u64, arena.globals[8..16], @intFromPtr(&argv), .little);
    for (out.test_fns.items) |entry| {
        const result = try arena.callTest(entry.fn_id);
        errdefer std.debug.print("failed {s}\n", .{entry.name});
        if (entry.should_panic) {
            try std.testing.expectEqual(jit.TestOutcome{ .panicked = 101 }, result);
        } else {
            try std.testing.expect(result == .passed);
        }
    }
}

comptime {
    _ = @import("tests/entry_exit.zig");
    _ = @import("tests/strings_slices.zig");
    _ = @import("tests/collections.zig");
    _ = @import("tests/iterators.zig");
    _ = @import("tests/io_fmt.zig");
    _ = @import("tests/errors_result.zig");
    _ = @import("tests/sync_threads.zig");
    _ = @import("tests/fs_path_process.zig");
    _ = @import("tests/traits_dispatch.zig");
    _ = @import("tests/generic_inference.zig");
    _ = @import("tests/pointers_cells.zig");
    _ = @import("tests/patterns_closures.zig");
    _ = @import("tests/numbers_ranges.zig");
    _ = @import("tests/stdlib.zig");
}

test "lower wavefront and on-demand bodies preserve serial SSA and discovery order" {
    const gpa = std.heap.smp_allocator;
    const source =
        \\fn main() -> i32 { a()+b()+c()+d()+e()+f()+g()+h()+i()+j()+k()+l()+m()+n()+o()+p() }
        \\fn i() -> i32 { shared() } fn j() -> i32 { let n = 10; let add = |x: i32| x+n; add(2) } fn k() -> i32 { let dec = |x: i32| x-1; dec(12) } fn l() -> i32 { 12 }
        \\fn m() -> i32 { "alpha".len() as i32 } fn n() -> i32 { "beta".len() as i32 } fn o() -> i32 { 15 } fn p() -> i32 { 16 }
        \\fn a() -> i32 { let mut x = 1; x = x + 2; x }
        \\fn b() -> i32 { shared() } fn c() -> i32 { shared() }
        \\fn d() -> i32 { 4 } fn e() -> i32 { 5 } fn f() -> i32 { 6 }
        \\fn g() -> i32 { 7 } fn h() -> i32 { 8 } fn shared() -> i32 { 9 }
    ;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "wave", source, .{});
    defer ws.deinit(gpa);
    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var tc = try typeck.checkWorkspace(gpa, &ws, &res);
    defer tc.deinit(gpa);
    var serial = try lowerWorkspace(gpa, &ws, &res, &tc, .{ .jobs = 1 });
    defer serial.deinit(gpa);
    var parallel = try lowerWorkspace(gpa, &ws, &res, &tc, .{ .jobs = 2 });
    defer parallel.deinit(gpa);
    var lazy: root.LoweredModule = .{};
    defer lazy.deinit(gpa);
    _ = try root.ensureMonoFn(gpa, &ws, &res, &tc, &lazy, serial.fn_specs.items[serial.main_fn.?].item_id, typeck.TY_ERROR, @splat(typeck.TY_ERROR));
    var next: usize = 0;
    while (next < lazy.work_queue.items.len) : (next += 1)
        try @import("core/driver/mod.zig").lowerSingleFunction(gpa, &ws, &res, &tc, &lazy, .{}, lazy.work_queue.items[next]);
    try std.testing.expect(serial.work_queue.items.len >= 18);
    for ([_]*root.LoweredModule{ &parallel, &lazy }) |out| {
        try std.testing.expectEqualSlices(u8, serial.module.rodata.items, out.module.rodata.items);
        try std.testing.expectEqual(serial.closures.items.len, out.closures.items.len);
        try std.testing.expectEqualSlices(root.FnId, serial.work_queue.items, out.work_queue.items);
        for (serial.module.functions.items, out.module.functions.items) |a, b| {
            try std.testing.expectEqualStrings(a.name, b.name);
            try std.testing.expectEqual(a.insts.len, b.insts.len);
            for (0..a.insts.len) |i| try std.testing.expectEqualDeep(a.insts.get(i), b.insts.get(i));
        }
    }
}
