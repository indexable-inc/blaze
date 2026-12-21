const state = @import("state.zig");
const builtin = @import("builtin");
const std = @import("std");
const Allocator = std.mem.Allocator;
const Io = std.Io;
const manifest = @import("../front/manifest.zig");
const graph = @import("graph.zig");
const CrateNode = graph.CrateNode;
const CrateDag = graph.CrateDag;
const watchdog = @import("watchdog.zig");
const diagnostics = @import("diagnostics.zig");
const CrateError = diagnostics.CrateError;
const CrateRunResult = diagnostics.CrateRunResult;
const DiffStatus = diagnostics.DiffStatus;
pub const RunOptions = struct {
    inputs: []const state.Input = &.{},
    emit_repros_dir: ?[]const u8 = null,
    blaze_bin: []const u8,
    jobs: usize = 18,
    timeout_ms: u64 = 5_000,
    max_depth: ?u32 = null,
    collect_errors_limit: u32 = 200,
    try_json_errors: bool = true,
    diff_rustc: bool = false,
    rustc_bin: []const u8 = "rustc",
    rustc_timeout_ms: u64 = 10_000,
};

fn testCount(output: []const u8, label: []const u8) u32 {
    const end = std.mem.findLast(u8, output, label) orelse return 0;
    var start = end;
    while (start > 0 and std.ascii.isDigit(output[start - 1])) start -= 1;
    return std.fmt.parseInt(u32, output[start..end], 10) catch 0;
}

pub fn classifyDiff(blaze: CrateRunResult, oracle: watchdog.SubprocessResult) DiffStatus {
    if (oracle.timed_out) return .rustc_timeout;
    if (oracle.exit_code == null or oracle.exit_code != blaze.exit_code or
        testCount(oracle.stdout, " passed") != blaze.passed_tests or
        testCount(oracle.stdout, " failed") != blaze.failed_tests) return .mismatch;
    return .match;
}

fn oracleRun(io: Io, opts: RunOptions, entry: []const u8, result: *CrateRunResult) !DiffStatus {
    if (builtin.os.tag == .windows) return error.UnsupportedPlatform;
    const a = std.heap.page_allocator;
    var nonce: u128 = undefined;
    try io.randomSecure(std.mem.asBytes(&nonce));
    var buf: [96]u8 = undefined;
    const suffix = "/tests";
    const bin = try std.fmt.bufPrint(&buf, "/tmp/blaze-climb-{x}" ++ suffix, .{nonce});
    const dir = bin[0 .. bin.len - suffix.len];
    try Io.Dir.cwd().createDir(io, dir, .fromMode(0o700));
    defer Io.Dir.cwd().deleteTree(io, dir) catch |err| {
        std.log.err("cleanup {s}: {t}", .{ dir, err });
    };
    const build = watchdog.runSubprocessWithWatchdog(a, io, &.{ opts.rustc_bin, "--test", entry, "-o", bin }, opts.rustc_timeout_ms) catch |err| switch (err) {
        error.FileNotFound => return .rustc_failed,
        else => return err,
    };
    defer build.deinit(a);
    if (build.timed_out) return .rustc_timeout;
    if (build.exit_code != 0) return .rustc_failed;
    const run = try watchdog.runSubprocessWithWatchdog(a, io, &.{bin}, opts.rustc_timeout_ms);
    defer run.deinit(a);
    result.rustc_passed = testCount(run.stdout, " passed");
    result.rustc_failed = testCount(run.stdout, " failed");
    return classifyDiff(result.*, run);
}

pub const ClimbReport = struct {
    delta: state.Delta = .{},
    tracks: []const state.Track = &.{},
    results: []CrateRunResult,
    blockers: []diagnostics.BlockerCluster,
    arena_state: std.heap.ArenaAllocator.State = .init,

    pub fn deinit(self: ClimbReport, gpa: Allocator) void {
        self.arena_state.promote(gpa).deinit();
    }
};

fn rejectedOptions(s: []const u8) bool {
    return (std.mem.find(u8, s, "unexpected or incomplete option") != null or std.mem.find(u8, s, "unknown option") != null) and
        (std.mem.find(u8, s, "--collect-errors") != null or std.mem.find(u8, s, "--json-errors") != null or std.mem.find(u8, s, "--timeout-ms") != null or std.mem.find(u8, s, "--climb-progress") != null);
}

fn dependencyAliases(tmp: Allocator, package: manifest.Manifest) !std.StringHashMapUnmanaged(std.ArrayList([]const u8)) {
    const macro = @import("../front/macro/mod.zig");
    const options = @import("../sema/workspace/mod.zig").LoadOptions{ .include_tests = true };
    const cfg = macro.CfgEnv{ .is_test = options.include_tests };
    var aliases: std.StringHashMapUnmanaged(std.ArrayList([]const u8)) = .empty;
    for ([_][]const manifest.Dependency{ package.dependencies.items, package.dev_dependencies.items, package.build_dependencies.items }) |group| {
        for (group) |dep| {
            const entry = try aliases.getOrPut(tmp, dep.package orelse dep.name);
            if (!entry.found_existing) entry.value_ptr.* = .empty;
            // CargoGraph activates optional dependencies from the feature closure.
            // An unconditional override would load them even when disabled.
            if (dep.optional) continue;
            if (dep.target) |target| {
                if (!std.mem.eql(u8, target, options.target) and !try macro.evalCfg(tmp, &cfg, target)) continue;
            }
            try entry.value_ptr.append(tmp, dep.name);
        }
    }
    return aliases;
}

const ClimbPool = struct {
    io: Io,
    opts: RunOptions,
    results: []CrateRunResult,
    dag: *const CrateDag,
    cursor: std.atomic.Value(usize) = .init(0),
    json: std.atomic.Value(bool),
    timeout: []const u8,
    collect: []const u8,
    alloc: Allocator,
    mutex: @import("../fast/sync.zig").Lock = .{},

    fn worker(pool: *ClimbPool, failure: *?anyerror) void {
        while (true) {
            const index = pool.cursor.fetchAdd(1, .monotonic);
            if (index >= pool.results.len) return;
            const node = pool.dag.nodes[pool.dag.topo_order[index]];
            pool.results[index] = pool.run(node) catch |err| {
                failure.* = err;
                return;
            };
        }
    }

    fn run(pool: *ClimbPool, node: CrateNode) !CrateRunResult {
        const opts = pool.opts;
        const a = pool.alloc;
        var r: CrateRunResult = .{ .crate_id = node.id, .name = node.name, .version = node.version, .depth = node.depth, .status = .UNRESOLVED };
        if (opts.inputs.len != 0 and opts.inputs[node.id].plan == .reuse) {
            const old = opts.inputs[node.id].plan.reuse;
            r.status = .PASS;
            r.exit_code = 0;
            r.elapsed_ms = old.elapsed_ms;
            r.passed_tests = old.pass_count;
            return r;
        }
        const dir = node.dir_path orelse return r;
        const entry = node.entry_path orelse return r;
        const scratch = std.heap.page_allocator;
        var arena = std.heap.ArenaAllocator.init(scratch);
        defer arena.deinit();
        const tmp = arena.allocator();
        var args: std.ArrayList([]const u8) = .empty;
        try args.appendSlice(tmp, &.{ opts.blaze_bin, "test", dir });
        if (!node.is_workspace_member and node.source != null) {
            // Cargo.lock contains edges for every platform. Explicit overrides
            // bypass CargoGraph's target selection, so apply it before injection.
            const package = try graph.cargoManifest(tmp, pool.io, dir) orelse return error.MissingDependencyManifest;
            const aliases = try dependencyAliases(tmp, package);
            for (node.deps) |id| {
                const dep = pool.dag.nodes[id];
                // CargoGraph.resolve loads the root source file directly for overrides.
                const path = dep.entry_path orelse continue;
                // An empty list means all declarations were target-disabled.
                // Keep lock-only edges that have no declaration in this manifest.
                const names: []const []const u8 = if (aliases.get(dep.name)) |list| list.items else &.{dep.name};
                for (names) |name| try args.appendSlice(tmp, &.{ "--dep", try std.fmt.allocPrint(tmp, "{s}={s}", .{ name, path }) });
            }
        }
        const legacy_len = args.items.len;
        try args.appendSlice(tmp, &.{ pool.collect, "--json-errors", pool.timeout, "--climb-progress" });
        while (true) {
            const json = pool.json.load(.acquire);
            const proc = try watchdog.watchProcess(scratch, pool.io, if (json) args.items else args.items[0..legacy_len], opts.timeout_ms, if (json) .per_test else .fixed);
            defer proc.deinit(scratch);
            r.elapsed_ms += proc.elapsed_ms;
            if (json and !proc.timed_out and rejectedOptions(proc.stderr)) {
                pool.json.store(false, .release);
                continue;
            }
            r.exit_code = proc.exit_code;
            r.signal = proc.signal;
            r.passed_tests = testCount(proc.stdout, " passed");
            r.failed_tests = testCount(proc.stdout, " failed");
            r.status = if (proc.timed_out) .TIMEOUT else if (proc.exit_code == 0 and r.failed_tests == 0) .PASS else diagnostics.classifyFailure(proc.stderr);
            if (r.status == .PASS and opts.diff_rustc and node.depth == 0)
                r.diff_status = try oracleRun(pool.io, opts, entry, &r);

            // Only report storage is shared. Never hold this lock while waiting on a child.
            pool.mutex.lock();
            defer pool.mutex.unlock();
            r.raw_stderr_snippet = try a.dupe(u8, proc.stderr[0..@min(2048, proc.stderr.len)]);
            switch (r.status) {
                .PASS => {},
                .TIMEOUT => r.errors = try a.dupe(CrateError, &.{.{
                    .error_class = "Timeout",
                    .symbol_or_construct = "watchdog_timeout",
                    .message = "exceeded per-crate wall watchdog",
                }}),
                .UNRESOLVED => unreachable,
                .BLOCKED_PARSE, .BLOCKED_TYPECK, .BLOCKED_LOWER, .FAIL_EXEC => {
                    var names: std.ArrayList([]const u8) = .empty;
                    var lines = std.mem.tokenizeScalar(u8, proc.stdout, '\n');
                    while (lines.next()) |line| {
                        const suffix = " ... FAILED";
                        if (std.mem.startsWith(u8, line, "test ") and std.mem.endsWith(u8, line, suffix) and line.len > 5 + suffix.len) try names.append(a, try a.dupe(u8, line[5 .. line.len - suffix.len]));
                    }
                    r.failing_tests = names.items;
                    if (json) {
                        r.errors = try diagnostics.parseJsonErrors(a, proc.stderr);
                        if (r.errors.len == 0) r.errors = try diagnostics.parseJsonErrors(a, proc.stdout);
                        for (r.errors) |diag| {
                            if (std.mem.eql(u8, diag.error_class, "TestTimeout")) {
                                r.status = .TIMEOUT;
                                break;
                            }
                        }
                    }
                    if (r.errors.len == 0) r.errors = try diagnostics.parseStderrErrors(a, try a.dupe(u8, proc.stderr));
                    if (r.status == .FAIL_EXEC and r.errors.len != 0) r.status = diagnostics.classifyFailure(r.errors[0].error_class);
                },
            }
            return r;
        }
    }
};

/// Result names borrow the DAG. As with std.heap.ArenaAllocator, the backing
/// allocator must support concurrent allocations when jobs > 1.
pub fn runClimb(gpa: Allocator, io: Io, dag: *const CrateDag, opts: RunOptions) !ClimbReport {
    if (opts.jobs == 0) return error.InvalidJobs;
    var arena = std.heap.ArenaAllocator.init(gpa);
    errdefer arena.deinit();
    const a = arena.allocator();
    var count: usize = 0;
    for (dag.topo_order) |id| {
        if (dag.nodes[id].depth > (opts.max_depth orelse std.math.maxInt(u32))) break;
        count += 1;
    }
    const jobs = @min(count, opts.jobs);
    var pool: ClimbPool = .{
        .io = io,
        .opts = opts,
        .dag = dag,
        .alloc = a,
        .results = try a.alloc(CrateRunResult, count),
        .json = .init(opts.try_json_errors),
        .timeout = try std.fmt.allocPrint(a, "--timeout-ms={d}", .{opts.timeout_ms}),
        .collect = try std.fmt.allocPrint(a, "--collect-errors={d}", .{opts.collect_errors_limit}),
    };
    const threads = try gpa.alloc(std.Thread, jobs);
    defer gpa.free(threads);
    const failures = try gpa.alloc(?anyerror, jobs);
    defer gpa.free(failures);
    @memset(failures, null);
    {
        var started: usize = 0;
        defer for (threads[0..started]) |t| t.join();
        for (threads, failures) |*t, *failure| {
            t.* = try std.Thread.spawn(.{}, ClimbPool.worker, .{ &pool, failure });
            started += 1;
        }
    }
    for (failures) |failure| if (failure) |err| return err;
    for (pool.results) |*r| {
        if (r.status == .PASS or r.errors.len != 0) continue;
        r.errors = try a.alloc(CrateError, @max(1, r.failing_tests.len));
        for (r.errors, 0..) |*e, i| e.* = .{ .error_class = @tagName(r.status), .symbol_or_construct = if (r.failing_tests.len != 0) r.failing_tests[i] else r.name };
    }
    const blockers = try diagnostics.rankBlockers(a, pool.results);
    return .{ .results = pool.results, .blockers = blockers, .arena_state = arena.state };
}

test "climb registry overrides respect target selection and dependency aliases" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const tmp = arena.allocator();
    const package = try manifest.parse(tmp,
        \\[package]
        \\name = "sample"
        \\version = "0.1.0"
        \\[dependencies]
        \\renamed = { package = "actual", version = "1" }
        \\extra = { version = "1", optional = true }
        \\[target.'cfg(windows)'.dependencies]
        \\windows-only = "1"
    );
    const aliases = try dependencyAliases(tmp, package);
    try std.testing.expectEqualStrings("renamed", aliases.get("actual").?.items[0]);
    try std.testing.expectEqual(0, aliases.get("extra").?.items.len);
    try std.testing.expectEqual(0, aliases.get("windows-only").?.items.len);
}
