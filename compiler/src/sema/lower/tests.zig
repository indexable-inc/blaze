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
