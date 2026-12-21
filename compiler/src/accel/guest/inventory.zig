//! BLAZE_GUEST_INVENTORY=1 zig build test -Dfilter='Guest fixtures inventory' -Dfilter=SfiTestPool
//! Run eligible tests in Guest. Upstream e2e selections may overlap the full leaves.
const std = @import("std");
const t = std.testing;
const Workspace = @import("../../sema/workspace/mod.zig").Workspace;
const ripgrep = @import("fixtures").ripgrep_root;
const Bytes = []const u8;
const a = std.heap.smp_allocator;

const Counts = struct {
    discovered: usize = 0,
    compiled: usize = 0,
    eligible: usize = 0,
    passed: usize = 0,
    timeout: usize = 0,
    blocked: usize = 0,
    reasons: std.array_hash_map.String(usize) = .empty,

    fn report(c: *Counts, label: Bytes) void {
        std.debug.print("Guest {s} discovered={d} compiled={d} eligible={d} passed={d} timeout={d} blocked_suites={d}", .{ label, c.discovered, c.compiled, c.eligible, c.passed, c.timeout, c.blocked });
        for (c.reasons.keys(), c.reasons.values()) |reason, n| std.debug.print(" {s}={d}", .{ reason, n });
        std.debug.print("\n", .{});
        c.reasons.deinit(a);
    }
    fn failure(c: *Counts, name: Bytes, err: anyerror) void {
        c.blocked += 1;
        std.debug.print("Guest {s} blocked {t}\n", .{ name, err });
    }
    fn scan(c: *Counts, name: Bytes, ws: *Workspace, filter: ?Bytes) !void {
        var res = try @import("../../sema/resolve/mod.zig").resolveWorkspace(a, ws);
        defer res.deinit(a);
        var n: usize = 0;
        for (res.test_items.items) |entry| {
            if (entry.ignored) continue;
            const owner = ws.files.items(.crate_id)[res.items.items(.file_id)[entry.item_id]];
            const root = ws.crates.items(.root_file)[owner];
            if (owner != 0 and root != @import("../../sema/workspace/mod.zig").NONE and std.fs.path.isAbsolute(ws.interner.get(ws.files.items(.path)[root]))) continue;
            if (filter) |f| if (std.mem.find(u8, entry.qualified_name, f) == null) continue;
            n += 1;
        }
        c.discovered += n;
        std.debug.print("Guest {s} filter={s} discovered={d}\n", .{ name, filter orelse "*", n });
        if (n == 0) return;
        var tc = try @import("../../sema/typeck.zig").checkWorkspace(a, ws, &res);
        defer tc.deinit(a);
        try @import("../../sema/check/run.zig").checkForEmission(a, ws, &res, &tc);
        var lowered = try @import("../../sema/lower.zig").lowerWorkspace(a, ws, &res, &tc, .{
            .mode = .native,
            .emit_macho_entry = false,
            .test_mode = true,
            .test_filter = filter,
            .test_panic_addr = @intFromPtr(&@import("../../codegen/jit.zig").blazeTestPanicUnwind),
            .print_error = false,
        });
        defer lowered.deinit(a);
        if (lowered.diagnostics.items.len != 0) return error.LoweringDiagnostics;
        const execution = @import("../../cli/execution.zig");
        try execution.pruneRun(a, &lowered, true);
        _ = try @import("../../ir/opt.zig").optimizeModuleWithOptions(a, &lowered.module, .{ .level = .release, .hot_cold_layout = true });
        try execution.pruneRun(a, &lowered, true);
        var compiled = try @import("../../codegen/aarch64.zig").compileModule(a, &lowered.module, .guest);
        defer compiled.deinit(a);
        const report_data = try @import("../sfi_test_runner.zig").runGuestTests(a, &compiled, lowered.test_fns.items, 1000);
        defer report_data.deinit();
        for (lowered.test_fns.items, report_data.outcomes) |entry, outcome| {
            c.compiled += 1;
            switch (outcome) {
                .worker => |err| {
                    const value = try c.reasons.getOrPut(a, @errorName(err));
                    if (!value.found_existing) value.value_ptr.* = 0;
                    value.value_ptr.* += 1;
                    continue;
                },
                .passed => c.passed += 1,
                .timeout => c.timeout += 1,
                .failed => std.debug.print("Guest mismatch {s} {s}\n", .{ name, entry.name }),
                .ignored => return error.UnexpectedIgnore,
            }
            c.eligible += 1;
        }
    }
    fn path(c: *Counts, name: Bytes, src: ?Bytes, filter: ?Bytes) !void {
        var ws = try Workspace.loadFromPathWithOptions(a, t.io, src orelse return error.MissingEntry, .{ .include_tests = true, .resolve_cargo_lock = true, .environ = t.environ });
        defer ws.deinit(a);
        try c.scan(name, &ws, filter);
    }
};

// The e2e fixtures are private Zig multiline strings. Keep their Rust source
// in one place and fail loudly when the fixture boundaries change.
fn fixture(alloc: std.mem.Allocator, file: Bytes, marker: Bytes) !Bytes {
    const start = std.mem.find(u8, file, marker) orelse return error.MissingFixture;
    var lines = std.mem.splitScalar(u8, file[start..], '\n');
    _ = lines.next();
    var result: std.ArrayList(u8) = .empty;
    while (lines.next()) |line| {
        const trimmed = std.mem.trimStart(u8, line, " ");
        if (!std.mem.startsWith(u8, trimmed, "\\\\")) break;
        try result.appendSlice(alloc, trimmed[2..]);
        try result.append(alloc, '\n');
    }
    if (result.items.len == 0) return error.MissingFixture;
    return result.items;
}

test "Guest fixtures inventory" {
    if (comptime !@import("../in_daemon_sfi.zig").supported) return error.SkipZigTest;
    if (!std.mem.eql(u8, t.environ.getPosix("BLAZE_GUEST_INVENTORY") orelse "", "1")) return error.SkipZigTest;
    var scratch = std.heap.ArenaAllocator.init(a);
    defer scratch.deinit();
    const tmp = scratch.allocator();
    const cargo = try t.environ.getAlloc(tmp, "CARGO_HOME");
    var dag = try @import("../../climb/mod.zig").buildCrateDag(a, t.io, ripgrep, .{ .cargo_home = cargo });
    defer dag.deinit(a);
    var upstream = Counts{};
    defer upstream.report("upstream");
    const matcher = @embedFile("../../e2e_tests/matcher.zig");
    const root = ripgrep ++ "/crates/searcher/src/";
    const source = try std.mem.concat(tmp, u8, &.{
        try fixture(tmp, matcher, "const driver_src ="),                                                  "\nmod lines {\n",
        try std.Io.Dir.cwd().readFileAlloc(t.io, root ++ "lines.rs", tmp, .limited(1024 * 1024)),         "\n}\nmod mmap {\n",
        try std.Io.Dir.cwd().readFileAlloc(t.io, root ++ "searcher/mmap.rs", tmp, .limited(1024 * 1024)), "\n}\n",
        try fixture(tmp, matcher, "const cases ="),
    });
    var ws = try Workspace.loadFromSourceWithOptions(a, t.io, "searcher", source, .{
        .include_tests = true,
        .deps = &.{.{ .name = "grep_matcher", .path = ripgrep ++ "/crates/matcher/src/lib.rs" }},
    });
    defer ws.deinit(a);
    upstream.scan("searcher", &ws, null) catch |err| upstream.failure("searcher", err);
    const cfg = try fixture(tmp, @embedFile("../../e2e_tests/workspace_graph.zig"), "\"cfg_parse\",");
    var parsed = try Workspace.loadFromSourceWithOptions(a, t.io, "cfg_parse", cfg, .{ .include_tests = true });
    defer parsed.deinit(a);
    upstream.scan("cfg_parse", &parsed, null) catch |err| upstream.failure("cfg_parse", err);
    inline for (.{ "cfg-if-1.0.5", "termcolor-1.4.1", "lexopt-0.3.2", "lexopt-0.3.2", "lexopt-0.3.2" }, .{ null, null, "test_first_codepoint", "test_value_ext", "test_errors" }) |pkg, filter| {
        const path = try std.fs.path.join(tmp, &.{ cargo, "registry/src/blaze-crates-io/" ++ pkg ++ "/src/lib.rs" });
        upstream.path(pkg, path, filter) catch |err| upstream.failure(pkg, err);
    }
    const runtime = @embedFile("../../e2e_tests/runtime.zig");
    var selected: std.Io.Writer.Allocating = .init(tmp);
    try selected.writer.writeAll("fn double(x:u32)->u32{x+x}\n#[test] #[should_panic] fn selected_panic(){panic!(\"expected\");}\n");
    for (0..16) |i| try selected.writer.print("#[test] fn selected_{d}() {{ assert_eq!(double({d}u32),{d}u32); }}\n", .{ i, i, i * 2 });
    try selected.writer.writeAll(try fixture(tmp, runtime[std.mem.find(u8, runtime, "test watchdog reports timeout") orelse return error.MissingFixture ..], ".sub_path = \"lib.rs\", .data ="));
    var live = try Workspace.loadFromSourceWithOptions(a, t.io, "runtime", selected.written(), .{ .include_tests = true });
    defer live.deinit(a);
    upstream.scan("runtime", &live, null) catch |err| upstream.failure("runtime", err);
    try t.expectEqual(upstream.eligible, upstream.passed + upstream.timeout);
    try t.expectEqual(1, upstream.timeout);
    var leaves = Counts{};
    defer leaves.report("leaves");
    std.debug.print("Guest DAG leaves={d}\n", .{dag.leafCount()});
    for (dag.nodes) |node| {
        if (node.deps.len != 0) continue;
        leaves.path(node.name, node.dir_path, null) catch |err| leaves.failure(node.name, err);
    }
}
