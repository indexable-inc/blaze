const std = @import("std");
const testing = std.testing;
const Io = std.Io;
const workspace = @import("../sema/workspace/mod.zig");
const resolve = @import("../sema/resolve/mod.zig");
const typeck = @import("../sema/typeck.zig");
const jit = @import("../codegen/jit.zig");
const valid_store = @import("../valid_store.zig");
const ripgrep_root = @import("../e2e_tests.zig").ripgrep_root;
const elapsedMs = @import("../e2e_tests.zig").elapsedMs;
const runUpstreamTests = @import("../e2e_tests.zig").runUpstreamTests;
const checkAndRunWorkspaceWith = @import("../e2e_tests.zig").checkAndRunWorkspaceWith;

const Cache = struct {
    const key = "BLAZE_CACHE_DIR";
    extern "c" fn setenv([*:0]const u8, [*:0]const u8, c_int) c_int;
    extern "c" fn unsetenv([*:0]const u8) c_int;

    fn install(root: [:0]const u8) !?[:0]u8 {
        const old = if (std.c.getenv(key)) |p| try testing.allocator.dupeSentinel(u8, std.mem.span(p), 0) else null;
        errdefer if (old) |p| testing.allocator.free(p);
        if (setenv(key, root.ptr, 1) != 0) return error.CacheSetupFailed;
        return old;
    }

    fn restore(old: ?[:0]u8) void {
        defer if (old) |p| testing.allocator.free(p);
        const rc = if (old) |p| setenv(key, p.ptr, 1) else unsetenv(key);
        if (rc != 0) @panic("failed to restore BLAZE_CACHE_DIR");
    }
};

fn runValId(id: valid_store.ValId) !u64 {
    const gpa = testing.allocator;
    const parsed = valid_store.parseValId(&valid_store.formatValId(id)) orelse return error.InvalidValId;
    try testing.expectEqual(id, parsed);
    var ws = try valid_store.loadWorkspace(gpa, testing.io, parsed, false);
    defer ws.deinit(gpa);
    return checkAndRunWorkspaceWith(&ws, jit.JitArena.call0);
}

test "e2e 22: unified ValId roundtrip (import -> check b3:... -> run b3:... -> patch -> export --rs)" {
    const gpa = testing.allocator;
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    const root = try tmp.dir.realPathFileAlloc(io, ".", gpa);
    defer gpa.free(root);
    const old = try Cache.install(root);
    defer Cache.restore(old);
    const dir = tmp.dir;
    try dir.createDirPath(io, "app/src");
    try dir.writeFile(io, .{ .sub_path = "app/Cargo.toml", .data = "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n" });
    const prefix = "mod child;\n";
    const suffix = "\nfn main() -> u64 { compute() }\n";
    const replacement = "fn compute() -> u64 { 132 }";
    try dir.writeFile(io, .{ .sub_path = "app/src/main.rs", .data = prefix ++ "fn compute() -> u64 { 42 }" ++ suffix });
    try dir.writeFile(io, .{ .sub_path = "app/src/child.rs", .data = "pub fn other() -> u64 { 7 }\n" });
    try dir.writeFile(io, .{ .sub_path = "delta.rs", .data = replacement });
    const app = try dir.realPathFileAlloc(io, "app", gpa);
    defer gpa.free(app);
    const delta = try dir.realPathFileAlloc(io, "delta.rs", gpa);
    defer gpa.free(delta);
    const output = try std.fs.path.join(gpa, &.{ root, "export" });
    defer gpa.free(output);
    const saved = try valid_store.importPath(gpa, io, app, .{ .jobs = 1 });
    defer gpa.free(saved.cache_path);
    try testing.expectEqual(2, saved.file_count);
    try testing.expectEqual(42, try runValId(saved.val_id));
    const patch = try valid_store.patchValId(gpa, io, saved.val_id, delta);
    try testing.expectEqual(1, patch.patched_files);
    try testing.expectEqual(1, patch.untouched_files);
    try testing.expect(!std.mem.eql(u8, &saved.val_id, &patch.new_val_id));
    try testing.expectEqual(132, try runValId(patch.new_val_id));
    const exported = try valid_store.exportRs(gpa, io, patch.new_val_id, output);
    try testing.expectEqual(2, exported.file_count);
    const src = try dir.readFileAlloc(io, "export/src/main.rs", gpa, .limited(4096));
    defer gpa.free(src);
    try testing.expectEqualStrings(prefix ++ replacement ++ suffix, src);
}

fn checkRipgrep(ws: *workspace.Workspace) !void {
    const gpa = testing.allocator;
    var res = try resolve.resolveWorkspace(gpa, ws);
    defer res.deinit(gpa);
    var ctx = try typeck.checkWorkspace(gpa, ws, &res);
    defer ctx.deinit(gpa);
    try testing.expectEqual(105, ws.sourceFileCount());
    // The resolver includes crate root modules, extern items, and block-local items (including in const/static initializers).
    var source_items: usize = 0;
    for (res.items.items(.file_id)) |file| {
        if (file != ws.library_file) source_items += 1;
    }
    try testing.expectEqual(3213, source_items);
    const generated = if (ws.library_file) |fi| ws.files.items(.ast)[fi].summary.fn_count else 0;
    try testing.expectEqual(3044, ws.totalFns() - generated);
    try testing.expectEqual(0, ws.totalParseErrors() + ws.totalInvalidTokens() + res.error_count + ctx.error_count);
}

test "e2e 24: 105-file ripgrep check cold vs ValId warm load (0.00ms parse)" {
    const gpa = testing.allocator;
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    const root = try tmp.dir.realPathFileAlloc(io, ".", gpa);
    defer gpa.free(root);
    const old = try Cache.install(root);
    defer Cache.restore(old);
    const start = Io.Clock.Timestamp.now(io, .boot);
    var cold = try workspace.Workspace.loadFromPathWithOptions(gpa, io, ripgrep_root, .{});
    defer cold.deinit(gpa);
    try checkRipgrep(&cold);
    const cold_ms = elapsedMs(start, Io.Clock.Timestamp.now(io, .boot));
    const saved = try valid_store.saveWorkspace(gpa, io, &cold, false);
    defer gpa.free(saved.cache_path);
    const reload = Io.Clock.Timestamp.now(io, .boot);
    var warm = try valid_store.loadWorkspace(gpa, io, saved.val_id, false);
    defer warm.deinit(gpa);
    try checkRipgrep(&warm);
    const warm_ms = elapsedMs(reload, Io.Clock.Timestamp.now(io, .boot));
    std.debug.print("[E2E-24] ripgrep 105-file: cold={d:.2}ms valid_warm={d:.2}ms\n", .{ cold_ms, warm_ms });
}

test "multi-file .bl crate runs, tests, patches and exports with source paths intact" {
    const gpa = testing.allocator;
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    const dir = tmp.dir;
    const root = try dir.realPathFileAlloc(io, ".", gpa);
    defer gpa.free(root);
    const old = try Cache.install(root);
    defer Cache.restore(old);

    try dir.createDirPath(io, "app/src");
    try dir.writeFile(io, .{ .sub_path = "app/Cargo.toml", .data = "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n" });
    // Return a value to the JIT caller. FD 1 belongs to the Zig test protocol.
    const source = "mod math;\nfn main() -> u64 { math::answer() }\n";
    const suite = "\n#[test] fn positive() { assert!(answer() > 0); }\n";
    const replacement = "pub fn answer() -> u64 { 73 }";
    try dir.writeFile(io, .{ .sub_path = "app/src/main.bl", .data = source });
    try dir.writeFile(io, .{ .sub_path = "app/src/math.bl", .data = "pub fn answer() -> u64 { 42 }" ++ suite });
    try dir.writeFile(io, .{ .sub_path = "delta.bl", .data = replacement });
    const app = try dir.realPathFileAlloc(io, "app", gpa);
    defer gpa.free(app);
    const delta = try dir.realPathFileAlloc(io, "delta.bl", gpa);
    defer gpa.free(delta);
    const output = try std.fs.path.join(gpa, &.{ root, "export" });
    defer gpa.free(output);

    {
        var ws = try workspace.Workspace.loadFromPathWithOptions(gpa, io, app, .{ .include_tests = true });
        defer ws.deinit(gpa);
        try testing.expectEqual(1, (try runUpstreamTests(&ws, null)).passed);
    }
    const saved = try valid_store.importPath(gpa, io, app, .{ .jobs = 1 });
    defer gpa.free(saved.cache_path);
    try testing.expectEqual(2, saved.file_count);
    try testing.expectEqual(42, try runValId(saved.val_id));
    const patch = try valid_store.patchValId(gpa, io, saved.val_id, delta);
    try testing.expectEqual(1, patch.patched_files);
    try testing.expectEqual(73, try runValId(patch.new_val_id));

    var buffer: [4096]u8 = undefined;
    var writer = std.Io.Writer.fixed(&buffer);
    const id = valid_store.formatValId(patch.new_val_id);
    try testing.expectEqual(0, try @import("../main.zig").cmdExport(gpa, io, &.{ &id, "--bl", output }, &writer));
    const main_src = try dir.readFileAlloc(io, "export/src/main.bl", gpa, .limited(4096));
    defer gpa.free(main_src);
    try testing.expectEqualStrings(source, main_src);
    const math_src = try dir.readFileAlloc(io, "export/src/math.bl", gpa, .limited(4096));
    defer gpa.free(math_src);
    try testing.expectEqualStrings(replacement ++ suite, math_src);

    try dir.writeFile(io, .{ .sub_path = "app/src/math.rs", .data = "pub fn answer() -> u64 { 99 }" });
    const entry = try dir.realPathFileAlloc(io, "app/src/main.bl", gpa);
    defer gpa.free(entry);
    var ws = try workspace.Workspace.loadFromPath(gpa, io, entry);
    defer ws.deinit(gpa);
    try testing.expectEqual(42, try checkAndRunWorkspaceWith(&ws, jit.JitArena.call0));
}
