const std = @import("std");
const testing = std.testing;
const Io = std.Io;
const workspace = @import("../sema/workspace/mod.zig");
const resolve = @import("../sema/resolve/mod.zig");
const typeck = @import("../sema/typeck.zig");
const ripgrep_root = @import("../e2e_tests.zig").ripgrep_root;
const elapsedMs = @import("../e2e_tests.zig").elapsedMs;
const runUpstreamTests = @import("../e2e_tests.zig").runUpstreamTests;

// ============================================================================
// Test 4: Real Upstream 105-File `ripgrep` Workspace Full Sema Check
// ============================================================================

test "e2e 4: upstream 105-file ripgrep workspace lex + parse + resolve + typeck (0 crashes)" {
    const gpa = testing.allocator;
    const io = testing.io;

    const t0 = Io.Clock.Timestamp.now(io, .boot);
    var ws = try workspace.Workspace.loadFromPath(gpa, io, ripgrep_root);
    defer ws.deinit(gpa);
    const t1 = Io.Clock.Timestamp.now(io, .boot);

    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);

    var tctx = try typeck.checkWorkspace(gpa, &ws, &res);
    defer tctx.deinit(gpa);
    const t2 = Io.Clock.Timestamp.now(io, .boot);

    try testing.expectEqual(@as(usize, 105), ws.sourceFileCount());
    try testing.expectEqual(@as(u32, 0), ws.totalParseErrors());
    try testing.expectEqual(@as(u32, 0), ws.totalInvalidTokens());
    try testing.expect(res.items.len > 3000);
    try testing.expect(ws.totalFns() > 2500);
    try testing.expect(tctx.structs.len > 250);
    try testing.expect(ws.sysrootCrateCount() <= 3);

    std.debug.print(
        "\n[E2E-4] ripgrep 105-file workspace: crates={d} files={d} items={d} fns={d} structs={d} lex_parse={d:.2}ms sema={d:.2}ms total={d:.2}ms\n",
        .{
            ws.crates.len,
            ws.sourceFileCount(),
            res.items.len,
            ws.totalFns(),
            tctx.structs.len,
            elapsedMs(t0, t1),
            elapsedMs(t1, t2),
            elapsedMs(t0, t2),
        },
    );
}

// ============================================================================
// Test 11: Cargo path dependency discovery and serial vs parallel workspace checks
// ============================================================================

test "e2e 11: automatic Cargo.toml dep DAG on ripgrep/crates/searcher + multi-core vs 1-core ripgrep check" {
    const gpa = std.heap.smp_allocator;
    const io = testing.io;
    {
        var searcher = try workspace.Workspace.loadFromPath(gpa, io, ripgrep_root ++ "/crates/searcher/src/lines.rs");
        defer searcher.deinit(gpa);
        const matcher = searcher.interner.lookup("grep_matcher") orelse return error.MissingMatcher;
        for (searcher.crate_dep_edges.items) |edge| {
            if (edge.from == 0 and searcher.crates.items(.name)[edge.to] == matcher) break;
        } else return error.MissingMatcherDependency;
    }

    var cold_ms: [2]f64 = undefined;
    for ([_]u32{ 1, 0 }, &cold_ms) |jobs, *ms| {
        const start = Io.Clock.Timestamp.now(io, .boot);
        var ws = try workspace.Workspace.loadFromPathWithOptions(gpa, io, ripgrep_root, .{ .jobs = jobs });
        defer ws.deinit(gpa);
        var res = try resolve.resolveWorkspace(gpa, &ws);
        defer res.deinit(gpa);
        var tctx = try typeck.checkWorkspace(gpa, &ws, &res);
        defer tctx.deinit(gpa);
        ms.* = elapsedMs(start, Io.Clock.Timestamp.now(io, .boot));

        try testing.expectEqual(105, ws.sourceFileCount());
        try testing.expectEqual(0, ws.totalParseErrors());
        try testing.expectEqual(0, ws.totalInvalidTokens());
        try testing.expect(ws.totalFns() >= 3034);
    }
    std.debug.print("\n[E2E-11] ripgrep 105 files, 3034 fns: 1-core cold={d:.3}ms multi-core cold={d:.3}ms\n", .{ cold_ms[0], cold_ms[1] });
}

test "Cargo test root imports a renamed dev dependency without its dev back-edge" {
    const io = testing.io;
    const gpa = testing.allocator;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(io, "src");
    try tmp.dir.createDirPath(io, "dep/src");
    try tmp.dir.writeFile(io, .{ .sub_path = "Cargo.toml", .data =
        \\[package]
        \\name = "app"
        \\[dev-dependencies]
        \\test-lib = { path = "dep", package = "helper" }
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "src/lib.rs", .data = "use test_lib::answer;" });
    try tmp.dir.writeFile(io, .{ .sub_path = "dep/Cargo.toml", .data =
        \\[package]
        \\name = "helper"
        \\[lib]
        \\name = "helper"
        \\[dev-dependencies]
        \\app = { path = ".." }
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "dep/src/lib.rs", .data = "pub fn answer() -> u64 { 42 }" });
    const path = try tmp.dir.realPathFileAlloc(io, "src/lib.rs", gpa);
    defer gpa.free(path);
    var ws = try workspace.Workspace.loadFromPathWithOptions(gpa, io, path, .{ .include_tests = true });
    defer ws.deinit(gpa);
    try testing.expectEqual(1, ws.crate_dep_edges.items.len);
    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    for (res.items.items(.kind), res.items.items(.flags)) |kind, flags| {
        if (kind == .use_import) return testing.expect(flags.resolved);
    }
    return error.MissingImport;
}

test "e2e 25: ripgrep Cargo.lock registry dependencies reuse verified .zbp interfaces" {
    const gpa = std.heap.smp_allocator;
    const io = testing.io;
    const locked: workspace.LoadOptions = .{ .resolve_cargo_lock = true, .dep_interface_only = true, .environ = testing.environ };
    var prime = try workspace.Workspace.loadFromPathWithOptions(gpa, io, ripgrep_root, locked);
    const count = prime.dep_packs.count();
    prime.deinit(gpa);
    try testing.expect(count > 0);

    // Alternate order to limit drift and compare the median paired load overhead.
    var deltas: [7]f64 = undefined;
    for (&deltas, 0..) |*delta, i| {
        var times: [2]f64 = undefined;
        for (0..2) |j| {
            const index = (i + j) % 2;
            const start = Io.Clock.Timestamp.now(io, .boot);
            var ws = try workspace.Workspace.loadFromPathWithOptions(gpa, io, ripgrep_root, if (index == 1) locked else .{});
            defer ws.deinit(gpa);
            times[index] = elapsedMs(start, Io.Clock.Timestamp.now(io, .boot));
            try testing.expectEqual(105, ws.sourceFileCount());
            try testing.expectEqual(if (index == 1) count else 0, ws.dep_pack_hits);
            try testing.expectEqual(0, ws.dep_pack_misses);
        }
        delta.* = times[1] - times[0];
    }
    std.mem.sort(f64, &deltas, {}, std.sort.asc(f64));
    if (@import("builtin").mode == .fast or @import("builtin").mode == .safe)
        try testing.expect(deltas[deltas.len / 2] < 2.0);
}

test "e2e small resolved source skips automatic structural lexing" {
    var ws = try workspace.Workspace.loadFromSourceWithOptions(testing.allocator, testing.io, "tiny", "fn main() {}", .{});
    defer ws.deinit(testing.allocator);
    try testing.expectEqual(1, ws.totalFns());
    try testing.expect(ws.lex_telemetry == null);
}

test "e2e global registry shares a locked dependency across workspaces with identical binaries" {
    const build = @import("../cli/build_cmd.zig");
    const io = testing.io;
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var first: ?[]const u8 = null;
    for (0..2) |i| {
        var tmp = testing.tmpDir(.{});
        defer tmp.cleanup();
        try tmp.dir.writeFile(io, .{ .sub_path = "Cargo.toml", .data =
            \\[package]
            \\name = "consumer"
            \\version = "0.1.0"
            \\[dependencies]
            \\cfg-if = "1.0.5"
        });
        try tmp.dir.writeFile(io, .{ .sub_path = "Cargo.lock", .data =
            \\version = 4
            \\[[package]]
            \\name = "consumer"
            \\version = "0.1.0"
            \\dependencies = ["cfg-if"]
            \\[[package]]
            \\name = "cfg-if"
            \\version = "1.0.5"
            \\source = "registry+https://github.com/rust-lang/crates.io-index"
            \\checksum = "4e7648175b45a9a48536d676f68d918270699102aa8dab5496df06904c914600"
        });
        try tmp.dir.createDirPath(io, "src");
        try tmp.dir.writeFile(io, .{ .sub_path = "src/main.rs", .data =
            \\cfg_if::cfg_if! {
            \\    if #[cfg(unix)] { fn answer() -> i32 { 42 } }
            \\    else { fn answer() -> i32 { 1 } }
            \\}
            \\fn main() -> i32 { answer() }
        });
        const root = try tmp.dir.realPathFileAlloc(io, ".", a);
        var sink = Io.Writer.Allocating.init(a);
        defer sink.deinit();
        // Bypass executable restoration so both builds exercise the dependency loader.
        try testing.expectEqual(0, try build.emitBuild(testing.allocator, io, &sink.writer, .{
            .target = .{ .positional = root, .refresh = true, .quiet = true },
            .out = try std.fs.path.join(a, &.{ root, "consumer" }),
            .stats = true,
            .load = .{ .resolve_cargo_lock = true, .environ = testing.environ },
        }));
        const bytes = try tmp.dir.readFileAlloc(io, "consumer", a, .limited(1024 * 1024));
        try testing.expect(bytes.len > 0);
        if (i == 0) {
            first = bytes;
        } else {
            try testing.expect(std.mem.indexOf(u8, sink.written(), "global_registry_hits=1") != null);
            try testing.expectEqualSlices(u8, first.?, bytes);
        }
    }
}

test "e2e 26: blaze test executes both upstream cfg-if 1.0.5 tests from ripgrep's lockfile" {
    try expectLockedTests("cfg-if", "1.0.5", null, 2);
}

test "e2e 27: blaze test executes all 14 upstream termcolor 1.4.1 tests from ripgrep's lockfile" {
    try expectLockedTests("termcolor", "1.4.1", null, 14);
}

test "e2e 28: blaze test executes upstream lexopt 0.3.2 test_first_codepoint" {
    try expectLockedTests("lexopt", "0.3.2", "test_first_codepoint", 1);
}

fn expectLockedTests(comptime name: []const u8, comptime version: []const u8, filter: ?[]const u8, expected: usize) !void {
    const gpa = testing.allocator;
    const io = testing.io;
    var scratch = std.heap.ArenaAllocator.init(gpa);
    defer scratch.deinit();
    const tmp = scratch.allocator();
    const lock = try @import("../front/manifest.zig").parseCargoLock(tmp, try Io.Dir.cwd().readFileAlloc(io, ripgrep_root ++ "/Cargo.lock", tmp, .limited(1024 * 1024)));
    const pkg = lock.findPackage(name, version) orelse return error.MissingLockedPackage;
    try testing.expectEqualStrings(version, pkg.version);
    const cargo = try testing.environ.getAlloc(tmp, "CARGO_HOME");
    const lib = try std.fs.path.join(tmp, &.{ cargo, "registry/src/blaze-crates-io/" ++ name ++ "-" ++ version ++ "/src/lib.rs" });
    var ws = try workspace.Workspace.loadFromPathWithOptions(gpa, io, lib, .{ .include_tests = true, .resolve_cargo_lock = true, .environ = testing.environ });
    defer ws.deinit(gpa);
    const result = try runUpstreamTests(&ws, filter);
    try testing.expectEqual(expected, result.passed);
}

test "e2e 29: cfg removes unresolved statements and match arms before integer parsing" {
    const gpa = testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, testing.io, "cfg_parse",
        \\use std::str::FromStr;
        \\#[test]
        \\fn parse_enabled_arm() {
        \\    #[cfg(any())]
        \\    missing_statement();
        \\    let value = match 1 {
        \\        #[cfg(any())]
        \\        1 => missing_arm(),
        \\        _ => i32::from_str("-42").unwrap(),
        \\    };
        \\    assert_eq!(value, -42);
        \\    assert_eq!(u32::from_str("42").unwrap(), 42);
        \\    let input: Result<&str, std::num::ParseIntError> = Ok("42");
        \\    let parsed: Result<u32, std::num::ParseIntError> = input.and_then(u32::from_str);
        \\    assert_eq!(parsed.unwrap(), 42);
        \\    let inferred: Result<i32, std::num::ParseIntError> = FromStr::from_str("-17");
        \\    assert_eq!(inferred.unwrap(), -17);
        \\    let size: Result<usize, std::num::ParseIntError> = str::parse("23");
        \\    assert_eq!(size.unwrap(), 23);
        \\    assert!(usize::from_str("-1").is_err());
        \\    let callback = i32::from_str;
        \\    assert_eq!(callback("-7").unwrap(), -7);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    const result = try runUpstreamTests(&ws, null);
    try testing.expectEqual(1, result.passed);
}

test "e2e 32: blaze test executes upstream lexopt 0.3.2 ValueExt and Error tests" {
    const Case = struct { filter: []const u8, passed: usize };
    for ([_]Case{
        .{ .filter = "test_value_ext", .passed = 2 },
        .{ .filter = "test_errors", .passed = 1 },
    }) |case| {
        errdefer std.debug.print("lexopt filter {s}\n", .{case.filter});
        try expectLockedTests("lexopt", "0.3.2", case.filter, case.passed);
    }
}

test "e2e 11: package facts reach dependencies, and missing ones are errors" {
    const io = testing.io;
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const exe = try Io.Dir.cwd().realPathFileAlloc(io, if (@import("builtin").os.tag == .windows) "zig-out/bin/blaze.exe" else "zig-out/bin/blaze", a);
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    const dep_manifest = "[package]\nname = 'dep'\nversion.workspace = true\nauthors = { workspace = true }\n";
    for ([_][]const u8{ "app/src", "dep/src" }) |dir| try tmp.dir.createDirPath(io, dir);
    for ([_][2][]const u8{
        .{ "Cargo.toml", "[workspace]\nmembers = ['app', 'dep']\n[workspace.package]\nversion = '3.4.5-rc.1'\nauthors = ['Ada', 'Bob']\n" },
        .{ "app/Cargo.toml", "[package]\nname = 'app'\nversion = '0.1.0'\n[dependencies]\ndep = { path = '../dep' }\n" },
        .{ "app/src/main.rs", "fn main() { println!(\"{} {}\", dep::facts(), env!(\"CARGO_PKG_NAME\")); }\n" },
        .{ "dep/Cargo.toml", dep_manifest },
        .{ "dep/src/lib.rs", "pub fn facts() -> &'static str { concat!(env!(\"CARGO_PKG_NAME\"), \" \", env!(\"CARGO_PKG_VERSION_PRE\"), \" \", env!(\"CARGO_PKG_AUTHORS\")) }\n" },
    }) |file| try tmp.dir.writeFile(io, .{ .sub_path = file[0], .data = file[1] });
    const run = struct {
        fn run(gpa: std.mem.Allocator, bin: []const u8, dir: Io.Dir) !std.process.RunResult {
            return std.process.run(gpa, testing.io, .{ .argv = &.{ bin, "run", "app" }, .cwd = .{ .dir = dir } });
        }
    }.run;
    if (@import("builtin").cpu.arch == .aarch64) try testing.expectEqualStrings("dep rc.1 Ada:Bob app\n", (try run(a, exe, tmp.dir)).stdout);

    try tmp.dir.writeFile(io, .{ .sub_path = "dep/Cargo.toml", .data = dep_manifest ++ "homepage.workspace = true\n" });
    const field = try run(a, exe, tmp.dir);
    try testing.expectEqual(std.process.Child.Term{ .exited = 1 }, field.term);
    try testing.expect(std.mem.find(u8, field.stderr, "`homepage.workspace = true`") != null);

    try tmp.dir.writeFile(io, .{ .sub_path = "dep/Cargo.toml", .data = dep_manifest });
    try tmp.dir.writeFile(io, .{ .sub_path = "dep/build.rs", .data = "fn main() {}\n" });
    try tmp.dir.writeFile(io, .{ .sub_path = "dep/src/lib.rs", .data = "pub fn facts() -> &'static str { env!(\"BLAZE_TEST_NEVER_SET\") }\n" });
    const unset = try run(a, exe, tmp.dir);
    try testing.expectEqual(std.process.Child.Term{ .exited = 1 }, unset.term);
    try testing.expect(std.mem.find(u8, unset.stderr, "env!(\"BLAZE_TEST_NEVER_SET\"): not set") != null);
    try testing.expect(std.mem.find(u8, unset.stderr, "build scripts are not run yet") != null);
}
