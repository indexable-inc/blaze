const std = @import("std");
const Allocator = std.mem.Allocator;
const Io = std.Io;
const manifest = @import("../front/manifest.zig");
const typeck = @import("../sema/typeck.zig");
const report = @import("../report/mod.zig");

pub const OutputConfig = report.OutputConfig;
pub var cfg: OutputConfig = .{};
pub var command: Bytes = "blaze";

pub fn emitReport(io: Io, rep: report.Report) !void {
    if (cfg.report_html) |path| try report.writeHtmlReport(io, path, rep);
    const machine = switch (cfg.format) {
        .json, .agent, .html => true,
        .tty, .plain => false,
    };
    var buf: [4096]u8 = undefined;
    var file: Io.File.Writer = .initStreaming(if (machine and !eq(command, "run")) .stdout() else .stderr(), io, &buf);
    try report.render(rep, cfg.format, &file.interface);
    try file.interface.flush();
}

pub fn legacyHint(io: Io, h: report.Hint) !void {
    var buf: [1024]u8 = undefined;
    var file: Io.File.Writer = .initStreaming(.stderr(), io, &buf);
    try report.renderHint(h, cfg.format, &file.interface);
    try file.interface.flush();
}

pub fn printError(message: Bytes) void {
    if (cfg.format != .plain or cfg.report_html != null) {
        const fix: report.FixOption = if (std.mem.startsWith(u8, message, "missing -o"))
            .{ .title = "Choose an output file", .command = "blaze build -o app" }
        else if (eq(command, "run") and std.mem.startsWith(u8, message, "unknown target"))
            .{ .title = "Pass arguments to the program", .command = "blaze run -- <args>" }
        else
            .{ .title = "Review available commands and options", .command = "blaze --help" };
        var rep = report.errorReport(command, "", message, &.{});
        const options: []const report.FixOption = if (std.mem.find(u8, message, "remote spec") != null)
            &.{
                .{ .title = "Use the default branch", .command = "blaze run gh:burntsushi/ripgrep" },
                .{ .title = "Choose a release", .command = "blaze run gh:BurntSushi/ripgrep@14.1.1" },
            }
        else if (std.mem.find(u8, message, "does not exist") != null or std.mem.find(u8, message, "not found") != null or std.mem.find(u8, message, "no '") != null)
            &.{
                .{ .title = "Run directly from GitHub", .command = "blaze run gh:burntsushi/ripgrep -- --version" },
                .{ .title = "Initialize a project", .command = "blaze init" },
                .{ .title = "Check the path", .command = "blaze check <path>" },
            }
        else
            &.{fix};
        rep.fixes = &.{.{ .title = "Next step", .options = options }};
        emitReport(std.Options.debug_io, rep) catch |err| {
            std.debug.print("blaze: error: {s} (report: {s})\n", .{ message, @errorName(err) });
        };
        return;
    }
    std.debug.print("blaze: error: {s}\n", .{message});
}

pub fn diagnose(comptime fmt: []const u8, values: anytype) error{Diagnosed} {
    var buf: [4096]u8 = undefined;
    printError(std.fmt.bufPrint(&buf, fmt, values) catch "command error (message too long)");
    return error.Diagnosed;
}

pub fn readManifest(tmp: Allocator, io: Io, dir: []const u8) !manifest.Manifest {
    const path = try std.fs.path.join(tmp, &.{ dir, "Cargo.toml" });
    const src = Io.Dir.cwd().readFileAlloc(io, path, tmp, .limited(32 * 1024 * 1024)) catch |err|
        return diagnose("cannot read '{s}' ({s})", .{ path, @errorName(err) });
    return manifest.parse(tmp, src);
}

pub fn positiveOption(comptime name: Bytes, args: []const Bytes, i: *usize) !?u32 {
    const arg = args[i.*];
    const value = if (eq(arg, name)) try nextValue(args, i) else if (std.mem.startsWith(u8, arg, name ++ "=")) arg[name.len + 1 ..] else return null;
    const n = std.fmt.parseInt(u32, value, 10) catch return diagnose("expected a positive integer for {s}", .{name});
    if (n == 0) return diagnose("expected a positive integer for {s}", .{name});
    return n;
}

pub fn emitDiagnostics(io: Io, diags: []const typeck.Diagnostic, json_errors: bool) !void {
    if (diags.len == 0) return;
    var buf: [4096]u8 = undefined;
    var stderr: Io.File.Writer = .initStreaming(.stderr(), io, &buf);
    const w = &stderr.interface;
    for (diags) |diag| {
        if (json_errors) {
            try typeck.writeJsonDiagnostic(w, diag);
        } else {
            try w.print("{s}:{d}:{d}: {s}", .{ diag.file, diag.line, diag.col, diag.kind });
            if (diag.symbol.len != 0) try w.print(" {s}", .{diag.symbol});
            if (diag.fn_name.len != 0) try w.print(" (in {s})", .{diag.fn_name});
            if (diag.message.len != 0) try w.print(": {s}", .{diag.message});
            try w.writeByte('\n');
        }
    }
    try w.flush();
}

pub inline fn elapsedMs(t0: Io.Clock.Timestamp, t1: Io.Clock.Timestamp) f64 {
    const ns: i96 = @max(@as(i96, 1), t0.durationTo(t1).raw.nanoseconds);
    return @as(f64, @floatFromInt(ns)) / @as(f64, std.time.ns_per_ms);
}

pub const Bytes = []const u8;

pub fn eq(a: Bytes, b: Bytes) bool {
    return std.mem.eql(u8, a, b);
}
pub fn nextValue(args: []const Bytes, i: *usize) !Bytes {
    const flag = args[i.*];
    i.* += 1;
    if (i.* >= args.len or args[i.*].len == 0 or std.mem.startsWith(u8, args[i.*], "-")) return diagnose("missing value for {s}", .{flag});
    return args[i.*];
}

pub const PatchOptions = struct {
    names: [manifest.patches.entries.len]Bytes = undefined,
    len: usize = 0,
    all: bool = false,

    pub fn init(env: ?Bytes) !PatchOptions {
        var result: PatchOptions = .{};
        var names = std.mem.tokenizeScalar(u8, env orelse "", ',');
        while (names.next()) |part| {
            const name = std.mem.trim(u8, part, " \t\r\n");
            if (name.len != 0) try result.disable(name);
        }
        return result;
    }

    fn disable(self: *PatchOptions, name: Bytes) !void {
        const one: manifest.patches.PatchPolicy = .{ .disabled_crates = &.{name} };
        for (manifest.patches.entries) |entry| {
            if (!one.disabled(entry.name)) continue;
            if (!self.policy().disabled(entry.name)) {
                self.names[self.len] = entry.name;
                self.len += 1;
            }
            return;
        }
        return diagnose("unknown build-script patch '{s}', see blaze patches", .{name});
    }

    pub fn consume(self: *PatchOptions, args: []const Bytes, i: *usize) !bool {
        const arg = args[i.*];
        if (eq(arg, "--no-patches")) {
            self.all = true;
        } else if (eq(arg, "--disable-patch")) {
            try self.disable(try nextValue(args, i));
        } else if (std.mem.startsWith(u8, arg, "--disable-patch=")) {
            try self.disable(arg["--disable-patch=".len..]);
        } else return false;
        return true;
    }

    pub fn policy(self: *const PatchOptions) manifest.patches.PatchPolicy {
        return .{ .disable_all = self.all, .disabled_crates = self.names[0..self.len] };
    }
};
