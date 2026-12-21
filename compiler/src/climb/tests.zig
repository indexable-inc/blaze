const std = @import("std");
const c = @import("mod.zig");
const t = std.testing;
const gpa = t.allocator;
const io = t.io;
const ripgrep = @import("fixtures").ripgrep_root;

fn nativePath(comptime path: []const u8) []const u8 {
    return comptime blk: {
        var bytes = path[0..path.len].*;
        for (&bytes) |*byte| {
            if (byte.* == '/') byte.* = std.fs.path.sep;
        }
        const result = bytes;
        break :blk &result;
    };
}

pub fn write(dir: std.Io.Dir, path: []const u8, data: []const u8) !void {
    try dir.writeFile(io, .{ .sub_path = path, .data = data });
}

fn verifyDepths(dag: *const c.CrateDag) !void {
    try t.expectEqual(dag.nodes.len, dag.topo_order.len);
    for (dag.nodes) |node| {
        try t.expect(!node.in_cycle);
        var expected: u32 = 0;
        for (node.deps) |dep| {
            try t.expect(dag.nodes[dep].depth < node.depth);
            expected = @max(expected, dag.nodes[dep].depth + 1);
            try t.expect(std.mem.findScalar(usize, dag.nodes[dep].dependents, node.id) != null);
        }
        try t.expectEqual(expected, node.depth);
    }
}

test "lockless workspace resolves local edges once across dependency sections" {
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const root = try tmp.dir.realPathFileAlloc(io, ".", gpa);
    defer gpa.free(root);
    try write(tmp.dir, "Cargo.toml", "[workspace]\nmembers = [\"crates/*\"]\n");
    inline for (.{ "a", "b", "c" }, .{ "bl", "rs", "bl" }, .{
        "[dependencies]\nb = { path = \"../b\" }\n[dev-dependencies]\nb = \"1\"\n",
        "[build-dependencies]\nc = { path = \"../c\" }\n",
        "",
    }) |name, ext, deps| {
        const dir = "crates/" ++ name ++ "/";
        try tmp.dir.createDirPath(io, dir ++ "src");
        try write(tmp.dir, dir ++ "src/lib." ++ ext, "");
        try write(tmp.dir, dir ++ "Cargo.toml", "[package]\nname = \"" ++ name ++ "\"\nversion = \"1.0.0\"\n" ++ deps);
    }
    var dag = try c.buildCrateDag(gpa, io, root, .{});
    defer dag.deinit(gpa);
    try verifyDepths(&dag);
    try t.expectEqual(3, dag.nodes.len);
    const order = dag.topo_order;
    inline for (.{ "c", "b", "a" }, .{ "bl", "rs", "bl" }, 0..) |name, ext, depth| {
        const node = dag.nodes[order[depth]];
        try t.expectEqualStrings(name, node.name);
        try t.expectEqualStrings("1.0.0", node.version);
        try t.expect(node.is_workspace_member and node.source == null);
        try t.expectEqual(depth, node.depth);
        try t.expectEqual(@field(c.SourceKind, ext), node.source_kind);
        try t.expect(std.mem.endsWith(u8, node.entry_path orelse return error.MissingEntry, nativePath("/crates/" ++ name ++ "/src/lib." ++ ext)));
        try t.expectEqualSlices(usize, if (depth == 0) &.{} else order[depth - 1 .. depth], node.deps);
        try t.expectEqualSlices(usize, if (depth == 2) &.{} else order[depth + 1 .. depth + 2], node.dependents);
    }
}

test "lockless single Blaze binary defaults the package version" {
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const root = try tmp.dir.realPathFileAlloc(io, ".", gpa);
    defer gpa.free(root);
    try write(tmp.dir, "Cargo.toml", "[package]\nname = \"hello\"\n");
    try tmp.dir.createDirPath(io, "src");
    try write(tmp.dir, "src/main.bl", "fn main() {}");
    var dag = try c.buildCrateDag(gpa, io, root, .{});
    defer dag.deinit(gpa);
    try verifyDepths(&dag);
    try t.expectEqual(1, dag.nodes.len);
    const node = dag.nodes[0];
    try t.expectEqualStrings("hello", node.name);
    try t.expectEqualStrings("0.0.0", node.version);
    try t.expectEqual(0, node.depth);
    try t.expect(node.is_workspace_member and node.source_kind == .bl);
    try t.expect(std.mem.endsWith(u8, node.entry_path orelse return error.MissingEntry, nativePath("/src/main.bl")));
}

test "lockless package discovers transitive path dependencies outside members" {
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const root = try tmp.dir.realPathFileAlloc(io, ".", gpa);
    defer gpa.free(root);
    try tmp.dir.createDirPath(io, "middle");
    try tmp.dir.createDirPath(io, "leaf");
    try write(tmp.dir, "Cargo.toml", "[package]\nname = \"root\"\n[dev-dependencies]\nmiddle = { path = \"middle\" }\n");
    try write(tmp.dir, "middle/Cargo.toml", "[package]\nname = \"middle\"\n[dependencies]\nalias = { package = \"leaf\", path = \"../leaf\" }\n");
    try write(tmp.dir, "leaf/Cargo.toml", "[package]\nname = \"leaf\"\n");
    var dag = try c.buildCrateDag(gpa, io, root, .{});
    defer dag.deinit(gpa);
    try verifyDepths(&dag);
    try t.expectEqual(3, dag.nodes.len);
    try t.expectEqual(2, dag.maxDepth());
    try t.expectEqualStrings("leaf", dag.nodes[dag.topo_order[0]].name);
}

test "diamond, version and source qualifiers, mixed workspace languages" {
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const root = try tmp.dir.realPathFileAlloc(io, ".", gpa);
    defer gpa.free(root);
    try tmp.dir.createDirPath(io, "src");
    try write(tmp.dir, "src/main.rs", "fn main() {}");
    try write(tmp.dir, "Cargo.toml",
        \\[package]
        \\name = "app"
        \\version = "1.0.0"
        \\[workspace]
        \\members = ["crates/*"]
        \\[dependencies]
        \\join = { path = "crates/join" }
    );
    inline for (.{ "left", "right", "join" }, .{ "bl", "rs", "rs" }) |name, ext| {
        const dir = "crates/" ++ name ++ "/";
        try tmp.dir.createDirPath(io, dir ++ "src");
        try write(tmp.dir, dir ++ "src/lib." ++ ext, "");
        try write(tmp.dir, dir ++ "Cargo.toml", "[package]\nname = \"" ++ name ++ "\"\nversion = \"1.0.0\"\n");
    }
    try write(tmp.dir, "Cargo.lock",
        \\version = 4
        \\[[package]]
        \\name = "app"
        \\version = "1.0.0"
        \\dependencies = ["join"]
        \\[[package]]
        \\name = "right"
        \\version = "1.0.0"
        \\dependencies = ["base 1.0.0", "base 2.0.0 (registry+https://example.org)"]
        \\[[package]]
        \\name = "base"
        \\version = "2.0.0"
        \\source = "registry+https://example.org"
        \\[[package]]
        \\name = "left"
        \\version = "1.0.0"
        \\dependencies = ["base 1.0.0"]
        \\[[package]]
        \\name = "join"
        \\version = "1.0.0"
        \\dependencies = ["right", "left"]
        \\[[package]]
        \\name = "base"
        \\version = "1.0.0"
        \\source = "registry+https://example.org"
    );
    var dag = try c.buildCrateDag(gpa, io, root, .{ .cargo_home = root });
    defer dag.deinit(gpa);
    try verifyDepths(&dag);
    const counts = try dag.depthCounts(gpa);
    defer gpa.free(counts);
    try t.expectEqualSlices(usize, &.{ 2, 2, 1, 1 }, counts);
    const names = [_][]const u8{ "base", "base", "left", "right", "join", "app" };
    try t.expectEqual(names.len, dag.nodes.len);
    for (dag.topo_order, names) |id, name| try t.expectEqualStrings(name, dag.nodes[id].name);
    try t.expectEqualSlices(usize, &.{ 5, 2 }, dag.topo_order[0..2]);
    try t.expectEqualSlices(usize, &.{5}, dag.nodes[3].deps);
    try t.expectEqual(2, dag.nodes[1].deps.len);
    try t.expect(dag.nodes[3].is_workspace_member and dag.nodes[3].source_kind == .bl);
    try t.expect(dag.nodes[1].is_workspace_member and dag.nodes[1].source_kind == .rs);
}

test "ripgrep lock resolves workspace and registry and obeys every edge" {
    var dag = try c.buildCrateDag(gpa, io, ripgrep, .{});
    defer dag.deinit(gpa);
    try t.expect(dag.nodes.len >= 35);
    try verifyDepths(&dag);
    var members: usize = 0;
    var registry: usize = 0;
    var root_found = false;
    for (dag.nodes) |node| {
        if (node.is_workspace_member) {
            members += 1;
            try t.expect(node.entry_path != null);
            if (std.mem.eql(u8, node.name, "ripgrep")) {
                root_found = true;
                try t.expectEqual(dag.maxDepth(), node.depth);
                try t.expect(std.mem.endsWith(u8, node.entry_path.?, nativePath("/crates/core/main.rs")));
            }
        } else if (node.dir_path) |dir| {
            if (std.mem.find(u8, dir, nativePath("/registry/src/")) != null and node.entry_path != null) registry += 1;
        }
    }
    try t.expect(root_found and members > 1 and registry > 0);
}

test "watchdog kills and reaps a busy shell" {
    const windows = @import("builtin").os.tag == .windows;
    const res = try c.runSubprocessWithWatchdog(gpa, io, if (windows)
        &.{ "cmd.exe", "/D", "/C", "for /L %i in (1,1,2147483647) do @rem spin" }
    else
        &.{ "/bin/sh", "-c", "while :; do :; done" }, 200);
    defer res.deinit(gpa);
    try t.expect(res.timed_out);
    if (windows) return; // Windows closes the process handle during kill.
    var st: c_int = 0;
    try t.expect(std.c.waitpid(res.child_pid, &st, std.posix.W.NOHANG) == -1);
    try t.expect(std.c.errno(-1) == .CHILD);
}

test "deduplicated blocker economics and JSON report" {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = c.CrateError{ .error_class = "UnknownFunction", .symbol_or_construct = "foo" };
    const b = c.CrateError{ .error_class = "UnknownMethod", .symbol_or_construct = ".bar" };
    var only = [_]c.CrateError{ a, a };
    var both = [_]c.CrateError{ b, a, b };
    var results = [_]c.CrateRunResult{
        .{ .crate_id = 0, .name = "one", .status = .BLOCKED_LOWER, .errors = &only },
        .{ .crate_id = 1, .name = "two", .status = .BLOCKED_LOWER, .errors = &both },
    };
    const ranked = try c.rankBlockers(arena.allocator(), &results);
    try t.expectEqual(2, ranked.len);
    try t.expectEqual(1203, ranked[0].bellman_ev);
    try t.expectEqual(1, ranked[0].crates_exclusively_blocked_count);
    try t.expectEqual(2, ranked[0].crates_affected.len);
    try t.expectEqual(102, ranked[1].bellman_ev);
    try t.expectEqual(0, ranked[1].crates_exclusively_blocked_count);

    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const root = try tmp.dir.realPathFileAlloc(io, ".", gpa);
    defer gpa.free(root);
    try write(tmp.dir, "Cargo.toml", "[workspace]\nmembers = []\n");
    try write(tmp.dir, "Cargo.lock", "[[package]]\nname = \"one\"\nversion = \"1\"\n[[package]]\nname = \"two\"\nversion = \"1\"\n");
    var dag = try c.buildCrateDag(gpa, io, root, .{ .cargo_home = root });
    defer dag.deinit(gpa);
    const report = c.ClimbReport{ .results = &results, .blockers = ranked };
    var out: std.Io.Writer.Allocating = .init(gpa);
    defer out.deinit();
    try c.writeReportJson(&out.writer, &dag, &report);
    const parsed = try std.json.parseFromSlice(std.json.Value, gpa, out.written(), .{});
    defer parsed.deinit();
    const obj = parsed.value.object;
    try t.expectEqual(2, obj.get("results").?.array.items.len);
    try t.expectEqual(1203, obj.get("blockers").?.array.items[0].object.get("bellman_ev").?.integer);
    try t.expectEqual(2, obj.get("summary").?.object.get("blocked_lower").?.integer);

    var table: std.Io.Writer.Allocating = .init(gpa);
    defer table.deinit();
    try c.writeReportTable(&table.writer, &dag, &report);
    try t.expect(std.mem.find(u8, table.written(), "lower/call.zig") != null);
    try t.expect(std.mem.find(u8, table.written(), "LOWER=2") != null);
}

test "route six lowering modules" {
    inline for (.{
        .{ "UnknownFunction", "foo", c.LowerModule.call },
        .{ "UnknownMethod", ".foo", c.LowerModule.methods },
        .{ "UnknownMethod", ".collect", c.LowerModule.iter },
        .{ "MissingTrait", "Display", c.LowerModule.traits },
        .{ "UnresolvedPath", "std::io", c.LowerModule.stdlib },
        .{ "UnsupportedExpr", "await", c.LowerModule.expr },
    }) |case| {
        const route = c.routeLowerModule(case[0], case[1]);
        try t.expectEqual(case[2], route);
        try t.expectEqualStrings("lower/" ++ @tagName(case[2]) ++ ".zig", route.path());
    }
}

test "JSON envelopes, arrays and newline diagnostics" {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const item = "{\"kind\":\"UnknownMethod\",\"construct\":\".foo\",\"file\":\"a.rs\",\"message\":\"detail\"}";
    for ([_][]const u8{ "[" ++ item ++ "]", "{\"errors\":[" ++ item ++ "]}", item }) |input| {
        const errors = try c.parseJsonErrors(arena.allocator(), input);
        try t.expectEqual(1, errors.len);
        try t.expectEqualStrings("UnknownMethod", errors[0].error_class);
        try t.expectEqualStrings(".foo", errors[0].symbol_or_construct);
        try t.expectEqualStrings("a.rs", errors[0].file.?);
        try t.expectEqualStrings("detail", errors[0].message);
    }
    const lines = try c.parseJsonErrors(arena.allocator(),
        \\{"error_class":"A","symbol":"x"}
        \\{"error":"B","name":"y"}
    );
    try t.expectEqual(2, lines.len);
    try t.expectEqualStrings("y", lines[1].symbol_or_construct);
}

test "stderr details consume their lower summary and suppress generic errors" {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const errors = try c.parseStderrErrors(arena.allocator(),
        \\  -> unknown call: f (segs=1) in a.rs
        \\blaze: lower error Unsupported in a.rs
        \\  -> unknown method: .bar on type tag=2 in b.rs
        \\blaze: lower error Unsupported in b.rs
        \\  -> unresolved path ending in A in c.rs
        \\blaze: lower error Unsupported in c.rs
        \\  -> unexpanded macro: say! in d.rs
        \\blaze: lower error Unsupported in d.rs
        \\  -> default for Thing.x in e.rs
        \\blaze: lower error Unsupported in e.rs
        \\f.rs:3:4: await at token 5
        \\blaze: lower error UnsupportedExpr in f.rs
        \\blaze: error: LowerFailed
    );
    const classes = [_][]const u8{ "UnknownFunction", "UnknownMethod", "UnresolvedPath", "UnexpandedMacro", "MissingDefault", "UnsupportedExpr" };
    const symbols = [_][]const u8{ "f", ".bar", "A", "say!", "Thing.x", "await" };
    try t.expectEqual(classes.len, errors.len);
    for (errors, classes, symbols) |err, class, symbol| {
        try t.expectEqualStrings(class, err.error_class);
        try t.expectEqualStrings(symbol, err.symbol_or_construct);
    }
    const fallback = try c.parseStderrErrors(arena.allocator(), "blaze: error: ParseFailed");
    try t.expectEqualStrings("ParseFailed", fallback[0].error_class);
}

test "oracle detects differing pass counts even when both commands exit successfully" {
    const result = c.CrateRunResult{ .crate_id = 0, .name = "tiny", .status = .PASS, .exit_code = 0, .passed_tests = 1 };
    var output = "test result: ok. 2 passed; 0 failed; 0 ignored\n".*;
    const oracle = c.SubprocessResult{
        .stdout = &output,
        .stderr = &.{},
        .exit_code = 0,
        .signal = null,
        .timed_out = false,
        .elapsed_ms = 0,
        .child_pid = if (@import("builtin").os.tag == .windows) @ptrFromInt(1) else 1,
    };
    try t.expectEqual(c.DiffStatus.mismatch, c.classifyDiff(result, oracle));
}

test "oracle compiles and runs a passing Rust leaf after unsupported options retry" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const probe = c.runSubprocessWithWatchdog(gpa, io, &.{ "rustc", "--version" }, 10_000) catch |err| switch (err) {
        error.FileNotFound => return error.SkipZigTest,
        else => return err,
    };
    defer probe.deinit(gpa);
    if (probe.exit_code != 0) return error.SkipZigTest;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const root = try tmp.dir.realPathFileAlloc(io, ".", gpa);
    defer gpa.free(root);
    try tmp.dir.createDirPath(io, "src");
    try write(tmp.dir, "src/lib.rs", "#[test] fn works() { assert_eq!(1 + 1, 2); }\n");
    const package = "name = \"tiny\"\nversion = \"1.0.0\"\n";
    try write(tmp.dir, "Cargo.toml", "[package]\n" ++ package);
    try write(tmp.dir, "Cargo.lock", "[[package]]\n" ++ package);
    // Fix the Blaze side of the comparison so this exercises the real rustc
    // oracle independently of which compiler build is installed on the host.
    try write(tmp.dir, "fixture",
        \\#!/bin/sh
        \\[ "$1" = test ] || exit 2
        \\if [ "$#" -gt 2 ]; then
        \\    echo 'blaze: unknown option --json-errors' >&2
        \\    exit 2
        \\fi
        \\[ -d "$2" ] || exit 2
        \\echo 'test result: ok. 1 passed; 0 failed; 0 ignored'
        \\
    );
    try tmp.dir.setFilePermissions(io, "fixture", .fromMode(0o755), .{});
    const fixture = try tmp.dir.realPathFileAlloc(io, "fixture", gpa);
    defer gpa.free(fixture);
    var dag = try c.buildCrateDag(gpa, io, root, .{ .cargo_home = root });
    defer dag.deinit(gpa);
    const report = try c.runClimb(gpa, io, &dag, .{ .blaze_bin = fixture, .diff_rustc = true });
    defer report.deinit(gpa);
    try t.expectEqual(1, report.results.len);
    const result = report.results[0];
    try t.expectEqual(c.CrateStatus.PASS, result.status);
    try t.expectEqual(1, result.passed_tests);
    try t.expectEqual(1, result.rustc_passed);
    try t.expectEqual(c.DiffStatus.match, result.diff_status);
}

test "live ripgrep leaf climb" {
    // Test this tree, never an installed compiler.
    const blaze = try std.Io.Dir.cwd().realPathFileAlloc(io, comptime "zig-out/bin/blaze" ++ @import("builtin").target.exeFileExt(), gpa);
    defer gpa.free(blaze);
    var dag = try c.buildCrateDag(gpa, io, ripgrep, .{});
    defer dag.deinit(gpa);
    const counts = try dag.depthCounts(gpa);
    defer gpa.free(counts);
    for (counts, 0..) |count, depth| std.debug.print("depth {d}: {d} crates\n", .{ depth, count });
    const start = std.Io.Clock.Timestamp.now(io, .boot);
    const report = try c.runClimb(gpa, io, &dag, .{ .blaze_bin = blaze, .max_depth = 0, .timeout_ms = 1_500 });
    defer report.deinit(gpa);
    const elapsed = @divTrunc(start.durationTo(.now(io, .boot)).raw.nanoseconds, std.time.ns_per_ms);
    const summary = c.StatusSummary.fromResults(report.results);
    std.debug.print(
        "ripgrep dry run: {d} leaves in {d} ms (PASS={d} FAIL_EXEC={d} LOWER={d} TYPECK={d} PARSE={d} TIMEOUT={d} UNRESOLVED={d})\n",
        .{ report.results.len, elapsed, summary.pass, summary.fail_exec, summary.blocked_lower, summary.blocked_typeck, summary.blocked_parse, summary.timeout, summary.unresolved },
    );
    for (report.blockers[0..@min(report.blockers.len, 5)], 1..) |b, rank| {
        std.debug.print("  #{d} EV={d} excl={d} crates={d} hits={d} [{s}] {s} {s}\n", .{
            rank, b.bellman_ev, b.crates_exclusively_blocked_count, b.crates_affected.len, b.total_hits, b.suggested_lower_module.path(), b.error_class, b.symbol_or_construct,
        });
    }
    try t.expectEqual(dag.leafCount(), report.results.len);
    var ran = false;
    for (report.results) |result| {
        try t.expectEqual(0, result.depth);
        if (result.status != .UNRESOLVED) ran = true;
    }
    try t.expect(ran);
}

test "cycle flags distinguish a cycle from a crate that depends on it" {
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const root = try tmp.dir.realPathFileAlloc(io, ".", gpa);
    defer gpa.free(root);
    try write(tmp.dir, "Cargo.toml", "[workspace]\nmembers = []\n");
    try write(tmp.dir, "Cargo.lock",
        \\[[package]]
        \\name = "one"
        \\version = "1"
        \\dependencies = ["two"]
        \\[[package]]
        \\name = "two"
        \\version = "1"
        \\dependencies = ["one"]
        \\[[package]]
        \\name = "consumer"
        \\version = "1"
        \\dependencies = ["two"]
    );
    var dag = try c.buildCrateDag(gpa, io, root, .{ .cargo_home = root });
    defer dag.deinit(gpa);
    try t.expectEqual(3, dag.topo_order.len);
    try t.expect(dag.nodes[0].in_cycle and dag.nodes[1].in_cycle);
    try t.expect(!dag.nodes[2].in_cycle);
}

test "watchdog drains both pipes beyond their capture limits" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const script =
        \\head -c 2200000 /dev/zero
        \\head -c 2200000 /dev/zero >&2
        \\exit 7
    ;
    const res = try c.runSubprocessWithWatchdog(gpa, io, &.{ "/bin/sh", "-c", script }, 5000);
    defer res.deinit(gpa);
    try t.expect(!res.timed_out);
    try t.expectEqual(@as(?u8, 7), res.exit_code);
    try t.expectEqual(2 * 1024 * 1024, res.stdout.len);
    try t.expectEqual(2 * 1024 * 1024, res.stderr.len);
}

test "CLI forwards timeout with both option spellings and retries older binaries" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const root = try tmp.dir.realPathFileAlloc(io, ".", gpa);
    defer gpa.free(root);
    try tmp.dir.createDirPath(io, "src");
    try write(tmp.dir, "src/lib.rs", "fn works() {}\n");
    const package = "name = \"tiny\"\nversion = \"1.0.0\"\n";
    try write(tmp.dir, "Cargo.toml", "[package]\n" ++ package);
    try write(tmp.dir, "Cargo.lock", "[[package]]\n" ++ package);
    try write(tmp.dir, "fixture",
        \\#!/bin/sh
        \\[ "$1" = test ] && [ -d "$2" ] || exit 2
        \\if [ "$#" -gt 2 ]; then
        \\    [ "$3 $4 $5" = "--collect-errors=200 --json-errors --timeout-ms=2345" ] || exit 2
        \\    echo 'unknown option --timeout-ms' >&2
        \\    exit 2
        \\fi
        \\echo 'test result: ok. 1 passed; 0 failed; 0 ignored'
        \\
    );
    try tmp.dir.setFilePermissions(io, "fixture", .fromMode(0o755), .{});
    const fixture = try tmp.dir.realPathFileAlloc(io, "fixture", gpa);
    defer gpa.free(fixture);
    const opt = try std.fmt.allocPrint(gpa, "--blaze={s}", .{fixture});
    defer gpa.free(opt);
    var out: std.Io.Writer.Allocating = .init(gpa);
    defer out.deinit();
    try t.expectEqual(0, try c.runCli(gpa, io, &.{ root, opt, "--jobs=1", "--max-depth=0", "--timeout-ms=2345", "--json" }, &out.writer));
    try t.expectEqual(0, try c.runCli(gpa, io, &.{ root, "--blaze", fixture, "--jobs", "1", "--max-depth", "0", "--timeout-ms", "2345" }, &out.writer));
}

test "lockfile resolves renamed workspace and config patches before vendor without Cargo cache" {
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const root = try tmp.dir.realPathFileAlloc(io, ".", gpa);
    defer gpa.free(root);
    try tmp.dir.createDirPath(io, ".cargo");
    try write(tmp.dir, "Cargo.toml",
        \\[workspace]
        \\members = []
        \\[patch.crates-io]
        \\alias = { package = 'shim', path = 'local' }
        \\platform = { path = 'platform-fix' }
    );
    try write(tmp.dir, ".cargo/config.toml",
        \\[patch.crates-io]
        \\other = { package = 'extra', path = 'configured' }
        \\[source.crates-io]
        \\replace-with = "vendored-sources"
        \\[source.vendored-sources]
        \\directory = "third-party"
    );
    try write(tmp.dir, "Cargo.lock",
        \\version = 4
        \\[[package]]
        \\name = "shim"
        \\version = "1.0.0"
        \\[[package]]
        \\name = "platform"
        \\version = "1.0.0"
        \\source = "registry+https://github.com/rust-lang/crates.io-index"
        \\[[package]]
        \\name = "extra"
        \\version = "1.0.0"
        \\source = "sparse+https://index.crates.io/"
    );
    inline for (.{ "local", "platform-fix", "configured", "third-party/platform" }, .{ "shim", "platform", "extra", "platform" }) |dir, name| {
        try tmp.dir.createDirPath(io, dir ++ "/src");
        try write(tmp.dir, dir ++ "/src/lib.rs", "");
        try write(tmp.dir, dir ++ "/Cargo.toml", "[package]\nname = \"" ++ name ++ "\"\nversion = \"1.0.0\"\n");
    }
    var dag = try c.buildCrateDag(gpa, io, root, .{ .cargo_home = root });
    defer dag.deinit(gpa);
    try t.expectEqual(3, dag.nodes.len);
    inline for (.{ "/local", "/platform-fix", "/configured" }, 0..) |suffix, i| {
        try t.expect(std.mem.endsWith(u8, dag.nodes[i].entry_path orelse return error.UnresolvedPatch, nativePath(suffix ++ "/src/lib.rs")));
    }
}

test "vendor discovery validates package identity in versioned and bare directories without Cargo cache" {
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const root = try tmp.dir.realPathFileAlloc(io, ".", gpa);
    defer gpa.free(root);
    try tmp.dir.createDirPath(io, ".cargo");
    try write(tmp.dir, "Cargo.toml", "[workspace]\nmembers = []\n");
    try write(tmp.dir, ".cargo/config.toml",
        \\[source.crates-io]
        \\replace-with = "vendored-sources"
        \\[source.vendored-sources]
        \\directory = "deps"
    );
    try write(tmp.dir, "Cargo.lock",
        \\version = 4
        \\[[package]]
        \\name = "one"
        \\version = "1.0.0"
        \\source = "registry+https://github.com/rust-lang/crates.io-index"
        \\[[package]]
        \\name = "two"
        \\version = "1.0.0"
        \\source = "sparse+https://index.crates.io/"
    );
    inline for (.{ "one-1.0.0", "two-1.0.0", "two" }, .{ "one", "two", "two" }, .{ "1.0.0", "2.0.0", "1.0.0" }) |dir, name, version| {
        const prefix = "deps/" ++ dir ++ "/";
        try tmp.dir.createDirPath(io, prefix ++ "src");
        try write(tmp.dir, prefix ++ "src/lib.rs", "");
        try write(tmp.dir, prefix ++ "Cargo.toml", "[package]\nname = \"" ++ name ++ "\"\nversion = \"" ++ version ++ "\"\n");
    }
    try t.expectError(error.RegistryPackageMismatch, c.buildCrateDag(gpa, io, root, .{ .cargo_home = root }));
    try tmp.dir.deleteTree(io, "deps/two-1.0.0");
    var dag = try c.buildCrateDag(gpa, io, root, .{ .cargo_home = root });
    defer dag.deinit(gpa);
    try t.expectEqual(2, dag.nodes.len);
    inline for (.{ "/deps/one-1.0.0", "/deps/two" }, 0..) |suffix, i| {
        try t.expect(std.mem.endsWith(u8, dag.nodes[i].entry_path orelse return error.UnresolvedVendor, nativePath(suffix ++ "/src/lib.rs")));
    }
}

test "climb preserves a named test timeout after the compilation budget" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const root = try tmp.dir.realPathFileAlloc(io, ".", gpa);
    defer gpa.free(root);
    try tmp.dir.createDirPath(io, "src");
    try write(tmp.dir, "src/lib.rs", "");
    const package = "name = \"tiny\"\nversion = \"1.0.0\"\n";
    try write(tmp.dir, "Cargo.toml", "[package]\n" ++ package);
    try write(tmp.dir, "Cargo.lock", "[[package]]\n" ++ package);
    try write(tmp.dir, "fixture", "#!/bin/sh\nprintf '%s' '" ++ c.test_start ++ "' >&2\n" ++
        \\sleep 0.3
        \\echo '{"kind":"TestTimeout","symbol":"slow"}' >&2
        \\exit 1
        \\
    );
    try tmp.dir.setFilePermissions(io, "fixture", .fromMode(0o755), .{});
    const fixture = try tmp.dir.realPathFileAlloc(io, "fixture", gpa);
    defer gpa.free(fixture);
    var dag = try c.buildCrateDag(gpa, io, root, .{ .cargo_home = root });
    defer dag.deinit(gpa);
    const report = try c.runClimb(gpa, io, &dag, .{ .blaze_bin = fixture, .timeout_ms = 200 });
    defer report.deinit(gpa);
    const result = report.results[0];
    try t.expectEqual(c.CrateStatus.TIMEOUT, result.status);
    try t.expectEqualStrings("slow", result.errors[0].symbol_or_construct);
}
test {
    _ = @import("integration_tests.zig");
}
