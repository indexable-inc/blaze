//! Cargo lockfile and manifest traversal, test execution and blocker prioritization.
const state = @import("state.zig");
const builtin = @import("builtin");
const std = @import("std");
const Allocator = std.mem.Allocator;
const Io = std.Io;

const graph = @import("graph.zig");
pub const SourceKind = graph.SourceKind;
pub const DagOptions = graph.DagOptions;
pub const CrateNode = graph.CrateNode;
pub const CrateDag = graph.CrateDag;
pub const buildCrateDag = graph.buildCrateDag;

const watchdog = @import("watchdog.zig");
pub const SubprocessResult = watchdog.SubprocessResult;
pub const test_start = watchdog.test_start;
pub const runSubprocessWithWatchdog = watchdog.runSubprocessWithWatchdog;

const diagnostics = @import("diagnostics.zig");
pub const CrateStatus = diagnostics.CrateStatus;
pub const CrateError = diagnostics.CrateError;
pub const DiffStatus = diagnostics.DiffStatus;
pub const CrateRunResult = diagnostics.CrateRunResult;
pub const parseJsonErrors = diagnostics.parseJsonErrors;
pub const parseStderrErrors = diagnostics.parseStderrErrors;
pub const LowerModule = diagnostics.LowerModule;
pub const routeLowerModule = diagnostics.routeLowerModule;
pub const BlockerCluster = diagnostics.BlockerCluster;
pub const rankBlockers = diagnostics.rankBlockers;

const runner = @import("runner.zig");
pub const RunOptions = runner.RunOptions;
pub const classifyDiff = runner.classifyDiff;
pub const ClimbReport = runner.ClimbReport;
pub const runClimb = runner.runClimb;

pub const StatusSummary = struct {
    pass: usize = 0,
    fail_exec: usize = 0,
    blocked_lower: usize = 0,
    blocked_typeck: usize = 0,
    blocked_parse: usize = 0,
    timeout: usize = 0,
    unresolved: usize = 0,

    pub fn fromResults(results: []const CrateRunResult) StatusSummary {
        var s: StatusSummary = .{};
        for (results) |r| switch (r.status) {
            .PASS => s.pass += 1,
            .FAIL_EXEC => s.fail_exec += 1,
            .BLOCKED_LOWER => s.blocked_lower += 1,
            .BLOCKED_TYPECK => s.blocked_typeck += 1,
            .BLOCKED_PARSE => s.blocked_parse += 1,
            .TIMEOUT => s.timeout += 1,
            .UNRESOLVED => s.unresolved += 1,
        };
        return s;
    }
};

pub fn writeReportTable(writer: anytype, dag: *const CrateDag, report: *const ClimbReport) !void {
    const s = StatusSummary.fromResults(report.results);
    try writer.print(
        "{d} crates, {d} leaves, max depth {d} | PASS={d} FAIL_EXEC={d} LOWER={d} TYPECK={d} PARSE={d} TIMEOUT={d} UNRESOLVED={d}\nDEPTH  STATUS  MS  PASS/FAIL  DIFF  CRATE\n",
        .{ dag.nodes.len, dag.leafCount(), dag.maxDepth(), s.pass, s.fail_exec, s.blocked_lower, s.blocked_typeck, s.blocked_parse, s.timeout, s.unresolved },
    );
    for (report.results) |r| try writer.print("{d}  {t}  {d}  {d}/{d}  {t}  {s} {s}\n", .{ r.depth, r.status, r.elapsed_ms, r.passed_tests, r.failed_tests, r.diff_status, r.name, r.version });
    try writer.writeAll("EV  HITS  EXCLUSIVE/TOTAL  MODULE  BLOCKER\n");
    for (report.blockers) |b| try writer.print("{d}  {d}  {d}/{d}  {s}  {s} {s}\n", .{ b.bellman_ev, b.total_hits, b.crates_exclusively_blocked_count, b.crates_affected.len, b.owner, b.error_class, b.symbol_or_construct });
}

pub fn writeReportJson(writer: anytype, dag: *const CrateDag, report: *const ClimbReport) !void {
    const s = StatusSummary.fromResults(report.results);
    try std.json.Stringify.value(.{
        .crate_count = dag.nodes.len,
        .leaf_count = dag.leafCount(),
        .max_depth = dag.maxDepth(),
        .summary = s,
        .results = report.results,
        .blockers = report.blockers,
        .tracks = report.tracks,
        .delta = .{ .newly_pass = report.delta.newly_pass.items, .regressions = report.delta.regressions, .unchanged = report.delta.unchanged, .blocked = report.delta.blocked, .reused = report.delta.reused },
    }, .{}, writer);
    try writer.writeAll("\n");
}

const ui = @import("../report/mod.zig");

/// The caller owns the arena and keeps the climb results alive through rendering.
pub fn buildUnifiedReport(a: Allocator, subject: []const u8, dag: *const CrateDag, r: *const ClimbReport) !ui.Report {
    const rows = try a.alloc(ui.ClimbRow, r.results.len);
    var aggregate_ms: f64 = 0;
    var diff_failed = false;
    for (r.results, rows) |result, *row| {
        row.* = .{
            .depth = result.depth,
            .name = result.name,
            .version = result.version,
            .status = switch (result.status) {
                .PASS => .pass,
                .FAIL_EXEC => .exec,
                .BLOCKED_LOWER => .lower,
                .BLOCKED_TYPECK => .sema,
                .BLOCKED_PARSE => .parse,
                .TIMEOUT => .timeout,
                .UNRESOLVED => .skipped,
            },
            .elapsed_ms = @floatFromInt(result.elapsed_ms),
            .passed_tests = result.passed_tests,
            .failed_tests = result.failed_tests,
            .diff_status = @tagName(result.diff_status),
        };
        aggregate_ms += row.elapsed_ms;
        if (result.diff_status != .skipped and result.diff_status != .match) diff_failed = true;
    }
    const blockers = try a.alloc(ui.BlockerRow, r.blockers.len);
    for (r.blockers, blockers) |b, *row| row.* = .{
        .bellman_ev = b.bellman_ev,
        .hits = std.math.cast(u32, b.total_hits) orelse return error.Overflow,
        .exclusive_crates = std.math.cast(u32, b.crates_exclusively_blocked_count) orelse return error.Overflow,
        .affected_crates = std.math.cast(u32, b.crates_affected.len) orelse return error.Overflow,
        .module_path = b.owner,
        .error_class = b.error_class,
        .symbol = b.symbol_or_construct,
    };
    var rep = ui.climbReport(subject, aggregate_ms, rows, blockers);
    if (diff_failed) {
        rep.header.status = .err;
        rep.header.summary = "Differential check failed";
    }
    const s = StatusSummary.fromResults(r.results);
    rep.metrics = try a.dupe(ui.MetricChip, &.{
        .{ .label = "Crates", .value = try std.fmt.allocPrint(a, "{d}", .{dag.nodes.len}) },
        .{ .label = "Leaves", .value = try std.fmt.allocPrint(a, "{d}", .{dag.leafCount()}) },
        .{ .label = "Max depth", .value = try std.fmt.allocPrint(a, "{d}", .{dag.maxDepth()}) },
        .{ .label = "Passed", .value = try std.fmt.allocPrint(a, "{d}", .{s.pass}), .tone = .ok },
        .{ .label = "Blockers", .value = try std.fmt.allocPrint(a, "{d}", .{blockers.len}), .tone = if (blockers.len == 0) .ok else .err },
    });
    return rep;
}

pub fn runCli(gpa: Allocator, io: Io, args: []const []const u8, stdout: anytype) !u8 {
    var buf: [4096]u8 = undefined;
    var stderr: Io.File.Writer = .initStreaming(.stderr(), io, &buf);
    const status = try runCliWithOutput(gpa, io, args, stdout, &stderr.interface, null, null);
    try stderr.interface.flush();
    return status;
}

const Option = enum { state_file, top, blaze, emit_repros, jobs, timeout_ms, max_depth };
const options = std.StaticStringMap(Option).initComptime(.{
    .{ "--state", .state_file },
    .{ "--top", .top },
    .{ "--blaze", .blaze },
    .{ "--emit-repros", .emit_repros },
    .{ "--jobs", .jobs },
    .{ "--timeout-ms", .timeout_ms },
    .{ "--max-depth", .max_depth },
});

pub fn runCliWithOutput(gpa: Allocator, io: Io, args: []const []const u8, stdout: anytype, stderr: anytype, explicit_format: ?ui.Format, report_html: ?[]const u8) !u8 {
    var cfg: ui.OutputConfig = .{ .explicit_format = explicit_format, .report_html = report_html };
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const tmp = arena.allocator();
    var opts: RunOptions = .{ .blaze_bin = "" };
    var root: ?[]const u8 = null;
    var state_path: ?[]const u8 = null;
    var failed_only = false;
    var top: usize = 8;
    var json = false;
    var i: usize = 0;
    while (i < args.len) : (i += 1) {
        const arg = args[i];
        const eq = std.mem.eql;
        if (try cfg.consume(args, &i)) continue;
        if (eq(u8, arg, "--failed-only")) {
            failed_only = true;
        } else if (eq(u8, arg, "--json")) {
            json = true;
        } else if (eq(u8, arg, "--diff-rustc")) {
            opts.diff_rustc = true;
        } else if (std.mem.startsWith(u8, arg, "-")) {
            const end = std.mem.findScalar(u8, arg, '=') orelse arg.len;
            const key = arg[0..end];
            const value = if (end < arg.len) arg[end + 1 ..] else blk: {
                i += 1;
                if (i >= args.len) return error.MissingOptionValue;
                break :blk args[i];
            };
            if (value.len == 0) return error.MissingOptionValue;
            switch (options.get(key) orelse return error.UnknownOption) {
                .state_file => state_path = value,
                .top => top = try std.fmt.parseInt(usize, value, 10),
                .blaze => opts.blaze_bin = value,
                .emit_repros => opts.emit_repros_dir = value,
                .jobs => opts.jobs = try std.fmt.parseInt(usize, value, 10),
                .timeout_ms => opts.timeout_ms = try std.fmt.parseInt(u64, value, 10),
                .max_depth => opts.max_depth = try std.fmt.parseInt(u32, value, 10),
            }
        } else if (root == null) {
            root = arg;
        } else return error.MultipleRoots;
    }
    if (opts.blaze_bin.len == 0) opts.blaze_bin = std.process.executablePathAlloc(io, tmp) catch "blaze-zig";
    var dag = try buildCrateDag(gpa, io, root orelse return error.MissingRoot, .{});
    defer dag.deinit(gpa);
    const start = Io.Clock.Timestamp.now(io, .boot);
    const ledger_path = state_path orelse try std.fs.path.join(tmp, &.{ root.?, ".blaze", "climb-state.json" });
    const prev = try state.Ledger.load(tmp, io, ledger_path);
    opts.inputs = try state.prepare(tmp, io, &dag, prev, failed_only and !opts.diff_rustc, opts.max_depth);
    var report = try runClimb(gpa, io, &dag, opts);
    defer report.deinit(gpa);
    const next = try state.finish(tmp, &dag, opts.inputs, prev.epoch + 1, &report, top);
    try next.save(tmp, io, ledger_path);
    try report.delta.print(stderr);
    if (!json) for (report.tracks) |track| {
        try stderr.print("Track {s}\n", .{track.file});
        for (track.blockers) |b| try stderr.print("  EV={d} unlock={d} hits={d} {s} {s}\n", .{ b.bellman_ev, b.crates_unlocked, b.hits, b.kind, b.symbol });
    };
    const elapsed = watchdog.watchElapsed(io, start);
    if (opts.emit_repros_dir) |dir| _ = try emitRepros(gpa, io, dir, &dag, &report);
    const is_tty = if (builtin.os.tag == .windows) false else std.c.isatty(1) != 0;
    cfg.format = ui.detectFormatFromEnv(is_tty, cfg.explicit_format);
    const unified = !json and cfg.unified();
    if (unified or cfg.report_html != null) {
        var rep = try buildUnifiedReport(tmp, root orelse return error.MissingRoot, &dag, &report);
        rep.header.total_ms = @floatFromInt(elapsed);
        if (cfg.report_html) |path| try ui.writeHtmlReport(io, path, rep);
        if (unified) switch (cfg.format) {
            .plain, .tty => try ui.render(rep, cfg.format, stderr),
            .json, .agent, .html => try ui.render(rep, cfg.format, stdout),
        };
    }
    if (json) try writeReportJson(stdout, &dag, &report) else if (!unified) try writeReportTable(stdout, &dag, &report);
    for (report.results) |r| {
        if (r.status != .PASS or (r.diff_status != .skipped and r.diff_status != .match)) return 1;
    }
    return 0;
}

fn reproStem(buf: *[32]u8, text: []const u8) []const u8 {
    const stem = buf[0..@min(buf.len, text.len)];
    for (stem, text[0..stem.len]) |*out, c| out.* = if (std.ascii.isAlphanumeric(c)) c else '_';
    return stem;
}

fn reproContext(a: Allocator, io: Io, writer: *Io.Writer, dir: ?[]const u8, file: []const u8, symbol: []const u8) !void {
    const path = if (std.fs.path.isAbsolute(file) or dir == null) file else try std.fs.path.join(a, &.{ dir.?, file });
    const source = Io.Dir.cwd().readFileAlloc(io, path, a, .limited(256 * 1024)) catch |err| switch (err) {
        error.OutOfMemory, error.Canceled => return err,
        else => return writer.print("// Source unavailable ({s})\n", .{@errorName(err)}),
    };
    const pos = std.mem.find(u8, source, symbol) orelse 0;
    const start = std.mem.countScalar(u8, source[0..pos], '\n') -| 14;
    var lines = std.mem.splitScalar(u8, source, '\n');
    for (0..start) |_| _ = lines.next();
    for (0..30) |_| {
        const line = lines.next() orelse break;
        try writer.print("// {s}\n", .{std.mem.trimEnd(u8, line, "\r")});
    }
}

pub fn emitRepros(gpa: Allocator, io: Io, dir_path: []const u8, dag: *const CrateDag, report: *const ClimbReport) !usize {
    try Io.Dir.cwd().createDirPath(io, dir_path);
    var dir = try Io.Dir.cwd().openDir(io, dir_path, .{});
    defer dir.close(io);
    var index: Io.Writer.Allocating = .init(gpa);
    defer index.deinit();
    try index.writer.writeByte('[');
    const count = @min(50, report.blockers.len);
    for (report.blockers[0..count], 1..) |b, rank| {
        var arena = std.heap.ArenaAllocator.init(gpa);
        defer arena.deinit();
        const a = arena.allocator();
        var class: [32]u8 = undefined;
        var sym: [32]u8 = undefined;
        const file = try std.fmt.allocPrint(a, "repro_{d:0>3}_{s}_{s}.rs", .{ rank, reproStem(&class, b.error_class), reproStem(&sym, b.symbol_or_construct) });
        const match = search: for (report.results) |r| {
            if (r.status == .PASS) continue;
            for (r.errors) |e| {
                if (std.mem.eql(u8, e.error_class, b.error_class) and std.mem.eql(u8, e.symbol_or_construct, b.symbol_or_construct)) {
                    break :search .{ .diag = e, .node = dag.nodes[r.crate_id] };
                }
            }
        } else return error.MissingBlockerDiagnostic;
        const diag = match.diag;
        const node = match.node;
        const source = diag.file orelse node.entry_path;
        const metadata = try std.json.Stringify.valueAlloc(a, .{
            .rank = rank,
            .file = file,
            .bellman_ev = b.bellman_ev,
            .error_class = b.error_class,
            .symbol_or_construct = b.symbol_or_construct,
            .suggested_lower_module = b.suggested_lower_module,
            .crates_affected = b.crates_affected,
            .source_file = source,
            .message = diag.message,
            .crate_dir = node.dir_path,
        }, .{});
        if (rank > 1) try index.writer.writeByte(',');
        try index.writer.writeAll(metadata);
        var out: Io.Writer.Allocating = .init(a);
        try out.writer.print("// {s}\n// Quick repro (<1s target): blaze test {s}\n// Source context\n", .{ metadata, file });
        if (source) |path| try reproContext(a, io, &out.writer, node.dir_path, path, b.symbol_or_construct);
        try out.writer.writeAll("\n#[test]\nfn repro_blocker() {}\n");
        try dir.writeFile(io, .{ .sub_path = file, .data = out.written() });
    }
    try index.writer.writeAll("]\n");
    try dir.writeFile(io, .{ .sub_path = "index.json", .data = index.written() });
    return count;
}

test "emitRepros through --emit-repros=<dir> writes ranked context and index" {
    if (builtin.os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    const gpa = t.allocator;
    const io = t.io;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const root = try tmp.dir.realPathFileAlloc(io, ".", gpa);
    defer gpa.free(root);
    try tmp.dir.createDirPath(io, "src");
    try tmp.dir.writeFile(io, .{ .sub_path = "src/lib.rs", .data = @as([40]u8, @splat(10)) ++ "fn example() { foo::bar(); }\n" });
    const package = "name = \"tiny\"\nversion = \"1.0.0\"\n";
    try tmp.dir.writeFile(io, .{ .sub_path = "Cargo.toml", .data = "[package]\n" ++ package });
    try tmp.dir.writeFile(io, .{ .sub_path = "fixture", .data =
        \\#!/bin/sh
        \\echo '{"error_class":"Bad/Call","symbol":"foo::bar","file":"src/lib.rs","message":"missing"}' >&2
        \\exit 1
        \\
    });
    try tmp.dir.setFilePermissions(io, "fixture", .fromMode(0o755), .{});
    const fixture = try tmp.dir.realPathFileAlloc(io, "fixture", gpa);
    defer gpa.free(fixture);
    const opt = try std.fmt.allocPrint(gpa, "--emit-repros={s}/out", .{root});
    defer gpa.free(opt);
    var out: Io.Writer.Allocating = .init(gpa);
    defer out.deinit();
    try t.expectEqual(1, try runCli(gpa, io, &.{ root, "--blaze", fixture, "--jobs=1", opt }, &out.writer));
    const name = "repro_001_Bad_Call_foo__bar.rs";
    const index = try tmp.dir.readFileAlloc(io, "out/index.json", gpa, .limited(4096));
    defer gpa.free(index);
    const parsed = try std.json.parseFromSlice(std.json.Value, gpa, index, .{});
    defer parsed.deinit();
    try t.expectEqual(1, parsed.value.array.items.len);
    try t.expectEqualStrings(name, parsed.value.array.items[0].object.get("file").?.string);
    const repro = try tmp.dir.readFileAlloc(io, "out/" ++ name, gpa, .limited(4096));
    defer gpa.free(repro);
    try t.expect(std.mem.find(u8, repro, "// fn example() { foo::bar(); }") != null);
    try t.expect(std.mem.endsWith(u8, repro, "#[test]\nfn repro_blocker() {}\n"));
}

test {
    _ = @import("tests.zig");
    _ = runner;
    _ = state;
}
