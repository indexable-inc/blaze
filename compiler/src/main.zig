//! `blaze` — Sub-20ms Cold Rust-to-Apple-Silicon Native Compiler CLI.

const wire = @import("cli_ood_wire.zig");
const builtin = @import("builtin");
const std = @import("std");
const Allocator = std.mem.Allocator;
const Io = std.Io;

pub const ixtb = @import("ir/ixtb.zig");
pub const ixtv1 = @import("ir/ixtv1.zig");
pub const valid_store = @import("valid_store.zig");
pub const store_slice = @import("store/item_slice.zig");
pub const store_cache = @import("store/item_store.zig");
pub const store_daemon = @import("store/daemon.zig");
pub const tier0_aarch64 = @import("tier0/tier0_aarch64.zig");
pub const fast_simd_lex = @import("fast/simd_lex.zig");
pub const fast_work_pool = @import("fast/work_pool.zig");
pub const fast_parallel_macho = @import("fast/parallel_macho.zig");
pub const ood_binary_ast = @import("ood/binary_ast.zig");
pub const ood_pgo_tier_up = @import("ood/pgo_tier_up.zig");
pub const cas = @import("cas.zig");
pub const lexer = @import("front/lexer.zig");
pub const parser = @import("front/parser.zig");
pub const manifest = @import("front/manifest.zig");
pub const macro = @import("front/macro.zig");
pub const workspace = @import("sema/workspace.zig");
pub const resolve = @import("sema/resolve.zig");
pub const typeck = @import("sema/typeck.zig");
pub const lower = @import("sema/lower.zig");
pub const ssa = @import("ir/ssa.zig");
pub const l1_frontier = @import("l1_frontier.zig");
pub const opt = @import("ir/opt.zig");
pub const aarch64 = @import("codegen/aarch64.zig");
pub const gh_fetch = @import("store/gh_fetch.zig");
pub const climb = @import("climb.zig");
pub const jit = @import("codegen/jit.zig");
pub const macho = @import("codegen/macho.zig");
pub const x86_64 = @import("codegen/x86_64.zig");
pub const elf64 = @import("codegen/elf64.zig");

pub const report = @import("report/mod.zig");
const OutputConfig = report.OutputConfig;
var cfg: OutputConfig = .{};
var cli_io: Io = undefined;
var command: Bytes = "blaze";

fn emitReport(rep: report.Report) !void {
    if (cfg.report_html) |path| try report.writeHtmlReport(cli_io, path, rep);
    const machine = switch (cfg.format) {
        .json, .agent, .html => true,
        .tty, .plain => false,
    };
    var buf: [4096]u8 = undefined;
    var file: Io.File.Writer = .init(if (machine and !eq(command, "run")) .stdout() else .stderr(), cli_io, &buf);
    try report.render(rep, cfg.format, &file.interface);
    try file.interface.flush();
}

fn legacyHint(h: report.Hint) !void {
    var buf: [1024]u8 = undefined;
    var file: Io.File.Writer = .init(.stderr(), cli_io, &buf);
    try report.renderHint(h, cfg.format, &file.interface);
    try file.interface.flush();
}

// The POSIX fork reporter reads sigaction, which Windows does not provide.
pub const std_options: std.Options = if (builtin.os.tag == .windows) .{ .enable_segfault_handler = false } else .{};

pub fn main(init: std.process.Init) u8 {
    cli_io = init.io;
    cfg = OutputConfig.init(null, null);
    return dispatch(init) catch |err| {
        if (err != error.Diagnosed) {
            const message = switch (err) {
                error.FileNotFound => "source file or manifest not found",
                error.AccessDenied => "permission denied while accessing project files",
                error.OutOfMemory => "out of memory",
                else => @errorName(err),
            };
            printError(message);
        }
        return 1;
    };
}

fn dispatch(init: std.process.Init) !u8 {
    const io = init.io;
    const args = try init.minimal.args.toSlice(init.arena.allocator());

    var stdout_buf: [4096]u8 = undefined;
    var stdout_fw: Io.File.Writer = .init(.stdout(), io, &stdout_buf);
    const stdout = &stdout_fw.interface;

    const filtered = try init.arena.allocator().alloc(Bytes, args.len);
    var n: usize = 0;
    var json_errors = false;
    var i: usize = 1;
    while (i < args.len) : (i += 1) {
        if (eq(args[i], "--")) {
            @memcpy(filtered[n..][0 .. args.len - i], args[i..]);
            n += args.len - i;
            break;
        }
        if (cfg.consume(args, &i) catch |err| return diagnose("{s}", .{if (err == error.InvalidFormat) "invalid --format, expected tty, plain, json, agent or html" else "missing --report-html path"})) continue;
        if (eq(args[i], "--json-errors")) json_errors = true;
        if (n == 0) command = args[i];
        filtered[n] = args[i];
        n += 1;
    }
    if (n == 0) return diagnose("missing command, see blaze --help", .{});
    if (json_errors and cfg.explicit_format == null) cfg.format = .plain;
    var err_buf: [4096]u8 = undefined;
    var err_fw: Io.File.Writer = .init(.stderr(), io, &err_buf);
    const rc = try execute(init, command, filtered[1..n], stdout, &err_fw.interface);
    try err_fw.interface.flush();
    try stdout.flush();
    return rc;
}

fn execute(init: std.process.Init, cmd: Bytes, args: []const Bytes, stdout: anytype, stderr: *Io.Writer) !u8 {
    const gpa = init.gpa;
    const io = init.io;
    if (eq(cmd, "ood-info") or eq(cmd, "bench-ood")) {
        if (args.len != 0) return diagnose("{s} takes no arguments", .{cmd});
        if (eq(cmd, "ood-info") and cfg.unified()) try emitReport(try wire.buildOodInfoReport(init.arena.allocator())) else if (eq(cmd, "ood-info")) try wire.cmdOodInfo(stdout) else try wire.cmdBenchOod(gpa, io, stdout);
        return 0;
    }
    if (eq(cmd, "explain")) return cmdExplain(args, stdout);
    if (eq(cmd, "import")) return cmdImport(init, args, stdout);
    if (eq(cmd, "patch")) return cmdPatch(gpa, io, args, stdout);
    if (eq(cmd, "export")) return cmdExport(gpa, io, args, stdout);
    if (eq(cmd, "daemon")) return cmdDaemon(init, args, stdout);
    if (eq(cmd, "climb")) {
        if (builtin.os.tag == .windows) return error.UnsupportedPlatform;
        const tmp = init.arena.allocator();
        const filtered = try tmp.alloc(Bytes, args.len);
        var count: usize = 0;
        var refresh = false;
        var root: ?usize = null;
        var value = false;
        for (args) |arg| {
            if (value) {
                value = false;
            } else if (refreshFlag(arg)) {
                refresh = true;
                continue;
            } else if (std.mem.startsWith(u8, arg, "-")) {
                value = !eq(arg, "--json") and !eq(arg, "--diff-rustc") and std.mem.findScalar(u8, arg, '=') == null;
            } else if (root == null) root = count else return error.MultipleRoots;
            filtered[count] = arg;
            count += 1;
        }
        if (root) |index| {
            if (try remoteInput(tmp, io, init.minimal.environ, filtered[index], refresh)) |remote| filtered[index] = remote.path;
        }
        return climb.runCliWithOutput(gpa, io, filtered[0..count], stdout, stderr, cfg.explicit_format, cfg.report_html);
    }
    if (eq(cmd, "check")) return cmdCheck(init, args, stdout);
    if (eq(cmd, "build")) return cmdBuild(init, args, stdout);
    if (eq(cmd, "run") or eq(cmd, "test")) return cmdRun(init, args, if (eq(cmd, "run")) stderr else stdout, eq(cmd, "test"));
    if (eq(cmd, "--help") or eq(cmd, "-h") or eq(cmd, "help")) {
        try printUsage(stdout);
        return 0;
    }
    return diagnose("unknown command '{s}', see blaze --help", .{cmd});
}

fn printUsage(w: anytype) !void {
    try w.print(
        \\blaze — native Rust-to-Apple-Silicon compiler (zero C / zero LLVM / zero ld64)
        \\
        \\Remote paths: gh:owner/repo[@ref][/sub]  --refresh (fetch again)
        \\Global options: --format=tty|plain|json|agent|html  --report-html <path>
        \\Usage:
        \\  blaze ood-info                    Probe host acceleration and sandbox support
        \\  blaze bench-ood                   Run synthetic OOD microbenchmarks
        \\  blaze explain [fast-run|inc-test|superopt|all]  Show quantified speedup workflows
        \\  blaze import <dir|file> [--dep name=path]... [--test] [--jobs <N> | -j <N>] [--stats]
        \\  blaze patch <b3:val_id> <delta_file> [--stats]
        \\  blaze export <b3:val_id> [--bl <out_dir> | --rs <out_dir>] [--macho <out_bin>] [--stats]
        \\  blaze daemon [start|status|stop] [--dir <path>] [--socket <path>] [--foreground]
        \\
        \\  ValIds use b3: followed by 64 hex digits. Export requires --bl, --rs or --macho. Both source flags preserve filenames.
        \\  blaze climb <workspace> [--json] [--timeout-ms <N>] [--emit-repros <dir>]
        \\  check, run, test and build accept --collect-errors=<N> and --json-errors (JSONL on stderr).
        \\  Build requires -o, --emit-ixtv, or --emit-ixtb unless N > 1 or --json-errors is set. Use distinct output paths. AArch64 bundles with -o require --sfi.
        \\  test accepts --timeout-ms <N> per JIT test (default 5000).
        \\  blaze check [path|target|b3:<val_id>] [-q | --quiet] [-p <pkg> | --package <pkg>] [--bin <name>] [--dep name=path]... [--test] [--cargo-lock | --resolve-deps] [--jobs <N> | -j <N>] [--stats]
        \\  blaze test [--inc | --inc-cache <path> | --no-cache] [path|target|b3:<val_id>] [-q | --quiet] [-p <pkg> | --package <pkg>] [--bin <name>] [--dep name=path]... [--filter <pat>]... [--exact] [--ignored | --include-ignored] [--list] [--nocapture | --show-output] [--jobs <N> | -j <N>] [--release] [--stats]
        \\  blaze run [--sfi-fast] [path|target|b3:<val_id>] [-q | --quiet] [-p <pkg> | --package <pkg>] [--bin <name>] [--dep name=path]... [--test] [--jobs <N> | -j <N>] [--release] [--stats] [-- <args>...]
        \\  blaze build [path|target|b3:<val_id>] [-q | --quiet] [-p <pkg> | --package <pkg>] [--bin <name>] [--target aarch64-macos|x86_64-sfi|x86_64-linux|x86_64-windows] [--superopt] [--superopt-cache <path>] [--cargo-lock | --resolve-deps] [-o <out>] [--emit-ixtv <path.ixtv1>] [--emit-ixtb <path.ixtb1> | --emit-ixtb=<path.ixtb1>] [--dep name=path]... [--sfi | --sfi=bti] [--test] [--jobs <N> | -j <N>] [--release] [--function-map] [--stats]
        \\
    , .{});
}

fn cmdExplain(args: []const Bytes, stdout: *Io.Writer) !u8 {
    if (args.len > 1) return diagnose("explain takes at most one topic (fast-run, inc-test, superopt, or all)", .{});
    const topic = if (args.len == 0) "all" else args[0];
    const rep = report.explainReport(topic) orelse return diagnose("unknown explain topic '{s}' (expected fast-run, inc-test, superopt, or all)", .{topic});
    if (cfg.report_html) |path| try report.writeHtmlReport(cli_io, path, rep);
    try report.render(rep, cfg.format, stdout);
    return 0;
}

fn printError(message: Bytes) void {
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
        emitReport(rep) catch |err| {
            std.debug.print("blaze: error: {s} (report: {s})\n", .{ message, @errorName(err) });
        };
        return;
    }
    std.debug.print("blaze: error: {s}\n", .{message});
}

fn diagnose(comptime fmt: []const u8, values: anytype) error{Diagnosed} {
    var buf: [4096]u8 = undefined;
    printError(std.fmt.bufPrint(&buf, fmt, values) catch "command error (message too long)");
    return error.Diagnosed;
}

fn readManifest(tmp: Allocator, io: Io, dir: []const u8) !manifest.Manifest {
    const path = try std.fs.path.join(tmp, &.{ dir, "Cargo.toml" });
    const src = Io.Dir.cwd().readFileAlloc(io, path, tmp, .limited(32 * 1024 * 1024)) catch |err|
        return diagnose("cannot read '{s}' ({s})", .{ path, @errorName(err) });
    return manifest.parse(tmp, src);
}

fn positiveOption(comptime name: Bytes, args: []const Bytes, i: *usize) !?u32 {
    const arg = args[i.*];
    const value = if (eq(arg, name)) try nextValue(args, i) else if (std.mem.startsWith(u8, arg, name ++ "=")) arg[name.len + 1 ..] else return null;
    const n = std.fmt.parseInt(u32, value, 10) catch return diagnose("expected a positive integer for {s}", .{name});
    if (n == 0) return diagnose("expected a positive integer for {s}", .{name});
    return n;
}

fn emitDiagnostics(io: Io, diags: []const typeck.Diagnostic, json_errors: bool) !void {
    if (diags.len == 0) return;
    var buf: [4096]u8 = undefined;
    var stderr: Io.File.Writer = .init(.stderr(), io, &buf);
    const w = &stderr.interface;
    for (diags) |diag| {
        if (json_errors) {
            try typeck.writeJsonDiagnostic(w, diag);
        } else {
            try w.print("{s}:{d}:{d}: {s} {s} (in {s})\n", .{ diag.file, diag.line, diag.col, diag.kind, diag.symbol, diag.fn_name });
        }
    }
    try w.flush();
}

fn refreshFlag(arg: Bytes) bool {
    return eq(arg, "--refresh") or eq(arg, "--no-cache");
}

fn remoteInput(tmp: Allocator, io: Io, environ: std.process.Environ, arg: Bytes, refresh: bool) !?gh_fetch.ResolvedRemote {
    const spec = (gh_fetch.parseRemoteSpec(arg) catch return diagnose("invalid remote spec '{s}'", .{arg})) orelse return null;
    return gh_fetch.resolve(tmp, io, environ, spec, .{ .refresh = refresh }) catch |err| {
        if (err == error.MissingSubpath) return diagnose("path '{s}' does not exist in the repository", .{arg});
        return diagnose("could not fetch '{s}': {s}", .{ arg, @errorName(err) });
    };
}

const Target = struct {
    refresh: bool = false,
    collect_errors: u32 = 1,
    json_errors: bool = false,

    quiet: bool = false,
    positional: ?[]const u8 = null,
    pkg: ?[]const u8 = null,
    bin: ?[]const u8 = null,

    fn reporting(self: Target) bool {
        return self.json_errors or self.collect_errors > 1;
    }

    fn option(self: *Target, args: []const []const u8, i: *usize) !bool {
        const arg = args[i.*];
        if (refreshFlag(arg)) {
            self.refresh = true;
            return true;
        }
        if (eq(arg, "--json-errors")) {
            self.json_errors = true;
            self.quiet = true;
            return true;
        }
        if (try positiveOption("--collect-errors", args, i)) |n| {
            self.collect_errors = n;
            return true;
        }
        if (eq(arg, "-q") or eq(arg, "--quiet")) {
            self.quiet = true;
            return true;
        }
        const slot = if (std.mem.eql(u8, arg, "-p") or std.mem.eql(u8, arg, "--package"))
            &self.pkg
        else if (std.mem.eql(u8, arg, "--bin"))
            &self.bin
        else
            return false;
        if (slot.* != null) return diagnose("duplicate option '{s}'", .{arg});
        i.* += 1;
        if (i.* == args.len or std.mem.startsWith(u8, args[i.*], "-"))
            return diagnose("expected a name after '{s}'", .{arg});
        slot.* = args[i.*];
        return true;
    }

    const Package = struct {
        dir: []const u8,
        data: manifest.Manifest,

        fn defaultPath(self: Package, tmp: Allocator, io: Io) ![]const u8 {
            return switch (self.data.bins.items.len) {
                0 => if (self.data.lib_path) |rel|
                    (try workspace.implicitSource(tmp, io, self.dir, "src/main")) orelse try std.fs.path.join(tmp, &.{ self.dir, rel })
                else
                    try defaultEntry(tmp, io, self.dir),
                1 => try self.binary(tmp, io, self.data.bins.items[0]),
                else => return diagnose("multiple binaries in '{s}', select one with --bin <name>", .{self.dir}),
            };
        }

        fn binary(self: Package, tmp: Allocator, io: Io, entry: manifest.TargetEntry) ![]const u8 {
            if (entry.path) |rel| return std.fs.path.join(tmp, &.{ self.dir, rel });
            if (try self.implicitBinary(tmp, io, entry.name)) |path| return path;
            return diagnose("no source found for binary '{s}' in '{s}'", .{ entry.name, self.dir });
        }

        fn implicitBinary(self: Package, tmp: Allocator, io: Io, name: Bytes) !?Bytes {
            if (name.len == 0 or eq(name, ".") or eq(name, "..") or !eq(name, std.fs.path.basename(name))) return null;
            for (workspace.source_extensions) |ext| {
                if (eq(name, self.data.package.name)) {
                    const main_path = try std.fmt.allocPrint(tmp, "{s}/src/main{s}", .{ self.dir, ext });
                    if (try workspace.pathExists(io, main_path)) return main_path;
                }
                const flat = try std.fmt.allocPrint(tmp, "{s}/src/bin/{s}{s}", .{ self.dir, name, ext });
                if (try workspace.pathExists(io, flat)) return flat;
                const nested = try std.fmt.allocPrint(tmp, "{s}/src/bin/{s}/main{s}", .{ self.dir, name, ext });
                if (try workspace.pathExists(io, nested)) return nested;
            }
            return null;
        }
    };

    fn defaultEntry(tmp: Allocator, io: Io, dir: Bytes) !Bytes {
        if (try workspace.implicitSource(tmp, io, dir, "src/main")) |path| return path;
        return (try workspace.implicitSource(tmp, io, dir, "src/lib")) orelse dir;
    }

    fn selectPath(self: Target, tmp: Allocator, io: Io, executable: bool) ![]const u8 {
        var base: []const u8 = ".";
        var name: ?[]const u8 = null;
        if (self.positional) |arg| {
            if (try workspace.pathExists(io, arg)) {
                if (self.pkg == null and self.bin == null and (!executable or workspace.isSource(arg))) return arg;
                base = arg;
            } else {
                name = arg;
            }
        }
        const cargo = try std.fs.path.join(tmp, &.{ base, "Cargo.toml" });
        if (!try workspace.pathExists(io, cargo)) {
            if (name) |arg| return diagnose("path '{s}' does not exist and no Cargo.toml was found", .{arg});
            if (self.pkg == null and self.bin == null) return if (executable) defaultEntry(tmp, io, base) else base;
            return diagnose("no '{s}' found, specify a source path", .{cargo});
        }
        if (name == null and self.pkg == null and self.bin == null and !executable) return base;

        const root = try readManifest(tmp, io, base);
        const packages = try tmp.alloc(Package, root.workspace_members.items.len + 1);
        packages[0] = .{ .dir = base, .data = root };
        if (name == null and self.pkg == null and self.bin == null) {
            return packages[0].defaultPath(tmp, io);
        }
        for (root.workspace_members.items, 1..) |member, index| {
            const dir = try std.fs.path.join(tmp, &.{ base, member });
            packages[index] = .{ .dir = dir, .data = try readManifest(tmp, io, dir) };
        }

        var selected: ?Package = null;
        var binary_path: ?[]const u8 = null;
        var available: std.ArrayListUnmanaged([]const u8) = .empty;
        for (packages) |pkg| {
            const pkg_name = pkg.data.package.name;
            if (pkg_name.len != 0 and available.items.len < 12) try available.append(tmp, pkg_name);
            const matches = self.pkg == null or std.mem.eql(u8, self.pkg.?, pkg_name);
            const named_pkg = name != null and std.mem.eql(u8, name.?, pkg_name);
            if (matches and (name == null or named_pkg)) selected = pkg;
            for (pkg.data.bins.items) |entry| {
                if (available.items.len < 12) try available.append(tmp, entry.name);
                if (!matches or (self.bin != null and name != null and !named_pkg)) continue;
                const wanted = self.bin orelse name orelse continue;
                if (!std.mem.eql(u8, entry.name, wanted)) continue;
                if (binary_path != null) return diagnose("multiple binaries named '{s}', select one with -p", .{wanted});
                binary_path = try pkg.binary(tmp, io, entry);
            }
        }
        if (binary_path) |path| return path;
        if (self.bin) |wanted| {
            for (packages) |pkg| {
                if (self.pkg) |package| if (!eq(package, pkg.data.package.name)) continue;
                if (name) |arg| if (!eq(arg, pkg.data.package.name)) continue;
                const path = try pkg.implicitBinary(tmp, io, wanted) orelse continue;
                if (binary_path != null) return diagnose("multiple binaries named '{s}', select one with -p", .{wanted});
                binary_path = path;
            }
            if (binary_path) |path| return path;
        }
        if (self.bin == null) {
            if (selected) |pkg| {
                if (executable) return pkg.defaultPath(tmp, io);
                return pkg.dir;
            }
        }
        const targets = if (available.items.len == 0) "(none)" else try std.mem.join(tmp, ", ", available.items);
        return diagnose("unknown target '{s}' (available: {s})\nhint: to pass arguments to the binary, use: blaze run -- <args>", .{
            self.bin orelse name orelse self.pkg.?, targets,
        });
    }
};

fn tryJobs(args: []const []const u8, i: *usize, jobs: *u32) !bool {
    const arg = args[i.*];
    const value = if (std.mem.startsWith(u8, arg, "--jobs=")) arg[7..] else if (std.mem.eql(u8, arg, "-j") or std.mem.eql(u8, arg, "--jobs")) blk: {
        i.* += 1;
        if (i.* == args.len) {
            return diagnose("missing --jobs value", .{});
        }
        break :blk args[i.*];
    } else return false;
    jobs.* = std.fmt.parseInt(u32, value, 10) catch {
        return diagnose("invalid --jobs '{s}'", .{value});
    };
    return true;
}

fn parseDepSpec(arg: []const u8) ?workspace.DepSpec {
    const eq_pos = std.mem.indexOfScalar(u8, arg, '=') orelse return null;
    if (eq_pos == 0 or eq_pos + 1 >= arg.len) return null;
    return .{
        .name = arg[0..eq_pos],
        .path = arg[eq_pos + 1 ..],
    };
}

inline fn elapsedMs(t0: Io.Clock.Timestamp, t1: Io.Clock.Timestamp) f64 {
    const ns: i96 = @max(@as(i96, 1), t0.durationTo(t1).raw.nanoseconds);
    return @as(f64, @floatFromInt(ns)) / @as(f64, std.time.ns_per_ms);
}

fn cmdCheck(init: std.process.Init, args: []const []const u8, stdout: anytype) !u8 {
    const gpa = init.gpa;
    const io = init.io;
    var scratch = std.heap.ArenaAllocator.init(gpa);
    defer scratch.deinit();
    var target: Target = .{};
    var jobs: u32 = 0;
    var show_stats = false;
    var include_tests = false;
    var resolve_cargo_lock = false;
    var deps: std.ArrayListUnmanaged(workspace.DepSpec) = .empty;
    defer deps.deinit(gpa);

    var i: usize = 0;
    while (i < args.len) : (i += 1) {
        const arg = args[i];
        if (try target.option(args, &i)) continue;
        if (try tryJobs(args, &i, &jobs)) continue;

        if (std.mem.eql(u8, arg, "--stats")) {
            show_stats = true;
        } else if (eq(arg, "--cargo-lock") or eq(arg, "--resolve-deps")) {
            resolve_cargo_lock = true;
        } else if (std.mem.eql(u8, arg, "--test")) {
            include_tests = true;
        } else if (std.mem.eql(u8, arg, "--dep") and i + 1 < args.len) {
            i += 1;
            const dep = parseDepSpec(args[i]) orelse {
                return diagnose("invalid --dep '{s}' (expected name=path)", .{args[i]});
            };
            try deps.append(gpa, dep);
        } else if (std.mem.startsWith(u8, arg, "--dep=")) {
            const dep = parseDepSpec(arg["--dep=".len..]) orelse {
                return diagnose("invalid '{s}' (expected --dep=name=path)", .{arg});
            };
            try deps.append(gpa, dep);
        } else if (target.positional != null or std.mem.startsWith(u8, arg, "-")) {
            return diagnose("unexpected argument '{s}'", .{arg});
        } else {
            target.positional = arg;
        }
    }
    const input = try Input.select(target, scratch.allocator(), io, init.minimal.environ, false);
    if (input.has_cargo_lock) resolve_cargo_lock = true;
    const path = input.path;

    const t_start = Io.Clock.Timestamp.now(io, .boot);
    var ws = try input.load(gpa, io, .{
        .deps = deps.items,
        .jobs = jobs,
        .include_tests = include_tests,
        .environ = init.minimal.environ,
        .resolve_cargo_lock = resolve_cargo_lock,
        .compute_content_hashes = false,
        .dep_interface_only = resolve_cargo_lock,
    });
    defer ws.deinit(gpa);
    const t_lex_parse = Io.Clock.Timestamp.now(io, .boot);
    const parse_ms = input.parseMs(t_start, t_lex_parse);

    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);

    var tctx = try typeck.checkWorkspace(gpa, &ws, &res);
    defer tctx.deinit(gpa);
    const unified = cfg.unified() and !target.json_errors;
    if (!unified and target.reporting()) try emitDiagnostics(io, tctx.diagnostics.items, target.json_errors);
    const t_sema = Io.Clock.Timestamp.now(io, .boot);

    const total_errors = ws.totalParseErrors() + ws.totalInvalidTokens() + res.error_count + tctx.error_count;

    const a = scratch.allocator();
    const hint = if (!input.quiet and input.id == null and (show_stats or unified)) try input.hint(a, ws.files.len, parse_ms) else null;
    if (unified) {
        const diagnostics = try checkDiagnostics(a, &ws, tctx.diagnostics.items, total_errors);
        try emitReport(.{
            .header = .{
                .command = "check",
                .subject = path,
                .status = if (total_errors == 0) .ok else .err,
                .summary = if (total_errors == 0) "Check passed" else "Check failed",
                .total_ms = elapsedMs(t_start, t_sema),
            },
            .phases = &.{
                .{ .name = "lex", .kind = .lex, .duration_ms = parse_ms },
                .{ .name = "sema", .kind = .sema, .duration_ms = elapsedMs(t_lex_parse, t_sema) },
            },
            .metrics = &.{
                .{ .label = "Crates", .value = try std.fmt.allocPrint(a, "{d}", .{ws.crates.len}) },
                .{ .label = "Files", .value = try std.fmt.allocPrint(a, "{d}", .{ws.files.len}) },
                .{ .label = "Items", .value = try std.fmt.allocPrint(a, "{d}", .{res.items.len}) },
                .{ .label = "Fns", .value = try std.fmt.allocPrint(a, "{d}", .{ws.totalFns()}) },
                .{ .label = "Errors", .value = try std.fmt.allocPrint(a, "{d}", .{total_errors}), .tone = if (total_errors == 0) .ok else .err },
            },
            .diagnostics = diagnostics,
            .hints = if (hint) |h| &.{h} else &.{},
        });
        return @intFromBool(total_errors != 0);
    }
    if (hint) |h| try legacyHint(h);
    if (show_stats) {
        try stdout.print(
            "blaze check: lex_parse_ms={d:.3} sema_ms={d:.3} total_ms={d:.3} crates={d} files={d} items={d} fns={d} sysroot_crates={d} errors={d}\n",
            .{
                parse_ms,
                elapsedMs(t_lex_parse, t_sema),
                elapsedMs(t_start, t_sema),
                ws.crates.len,
                ws.files.len,
                res.items.len,
                ws.totalFns(),
                ws.sysrootCrateCount(),
                total_errors,
            },
        );
        if (ws.dep_pack_hits != 0 or ws.dep_pack_misses != 0) {
            try stdout.print("dep_packs={d}/{d}\n", .{ ws.dep_pack_hits, ws.dep_pack_misses });
        }
    } else if (total_errors == 0) {
        try stdout.print(
            "ok ({d} files, {d} items, {d} fns, {d} errors)\n",
            .{ ws.files.len, res.items.len, ws.totalFns(), total_errors },
        );
    }

    if (total_errors != 0) {
        if (!target.json_errors) std.debug.print("blaze: error: check failed for '{s}' with {d} errors\n", .{ path, total_errors });
        return 1;
    }
    return 0;
}

fn isExternalRegistryFile(path: Bytes, crate_id: u32) bool {
    return crate_id != 0 and (std.mem.indexOf(u8, path, "/registry/src/") != null or std.mem.indexOf(u8, path, "\\registry\\src\\") != null);
}

fn isExternalRegistryPath(path: Bytes) bool {
    return std.mem.indexOf(u8, path, "/registry/src/") != null or std.mem.indexOf(u8, path, "\\registry\\src\\") != null;
}

fn frontendFailed(a: Allocator, io: Io, path: Bytes, ws: *const workspace.Workspace, res: *const resolve.ResolveResult, tctx: *const typeck.TypeContext, unified: bool, json_errors: bool, silent: bool) !bool {
    var parse_errors: u32 = 0;
    var lex_errors: u32 = 0;
    for (ws.files.items(.path), ws.files.items(.crate_id), ws.files.items(.ast), ws.files.items(.lexed)) |id, crate_id, ast, lexed| {
        if (isExternalRegistryFile(ws.interner.get(id), crate_id)) continue;
        parse_errors += ast.summary.error_count;
        lex_errors += lexed.invalid_count;
    }
    const resolve_errors = res.error_count;
    var typeck_diags: std.ArrayList(typeck.Diagnostic) = .empty;
    var typeck_errors: u32 = 0;
    if (tctx.diagnostics.items.len != 0) {
        for (tctx.diagnostics.items) |diag| {
            if (isExternalRegistryPath(diag.file)) continue;
            try typeck_diags.append(a, diag);
            typeck_errors += 1;
        }
    } else {
        typeck_errors = tctx.error_count;
    }
    const total_errors = @as(usize, parse_errors) + lex_errors + resolve_errors + typeck_errors;
    if (total_errors == 0) return false;
    if (silent) return true;

    const summary = try std.fmt.allocPrint(a, "parse errors: {d}, lex errors: {d}, resolve errors: {d}, type errors: {d}", .{ parse_errors, lex_errors, resolve_errors, typeck_errors });
    const errors = typeck_diags.items;
    if (unified and !json_errors) {
        const diagnostics = try checkDiagnostics(a, ws, errors, total_errors);
        try emitReport(report.errorReport(command, path, summary, diagnostics));
    } else {
        var first = firstSourceError(ws, path);
        if (errors.len != 0) {
            try emitDiagnostics(io, errors, json_errors);
            if (parse_errors == 0 and lex_errors == 0 and errors[0].file.len != 0) first.file = errors[0].file;
        } else if (json_errors) {
            if (parse_errors == 0 and lex_errors == 0 and resolve_errors == 0) first.kind = "type_error";
            first.message = summary;
            try emitDiagnostics(io, &.{first}, true);
        }
        if (!json_errors) std.debug.print("blaze: error: {s}: {s}\n", .{ first.file, summary });
    }
    return true;
}

fn firstSourceError(ws: *const workspace.Workspace, path: Bytes) typeck.Diagnostic {
    const paths = ws.files.items(.path);
    for (paths, ws.files.items(.crate_id), ws.files.items(.ast), ws.files.items(.lexed)) |id, crate_id, ast, lexed| {
        const file_path = ws.interner.get(id);
        if (isExternalRegistryFile(file_path, crate_id)) continue;
        if (lexed.invalid_count != 0 or ast.summary.error_count != 0)
            return .{ .file = file_path, .kind = if (lexed.invalid_count != 0) "lex_error" else "parse_error" };
    }
    // Resolution currently records an aggregate count without a source span.
    return .{ .file = if (paths.len != 0) ws.interner.get(paths[0]) else path, .kind = "resolve_error" };
}

fn checkDiagnostics(a: Allocator, ws: *const workspace.Workspace, errors: []const typeck.Diagnostic, count: usize) ![]const report.Diagnostic {
    if (errors.len == 0 and count == 0) return &.{};
    const fix: report.FixBox = .{
        .title = "Verify the correction",
        .summary = "Correct the first error, then check again for dependent errors.",
        .options = &.{.{ .title = "Recheck with source locations", .command = "blaze check --json-errors" }},
    };
    const diagnostics = try a.alloc(report.Diagnostic, @max(1, errors.len));
    if (errors.len == 0) {
        const first = firstSourceError(ws, "");
        diagnostics[0] = .{
            .severity = .err,
            .code = first.kind,
            .subject = first.file,
            .title = try std.fmt.allocPrint(a, "{d} errors including {d} parse errors and {d} invalid tokens", .{ count, ws.totalParseErrors(), ws.totalInvalidTokens() }),
            .fix = fix,
        };
        return diagnostics;
    }
    // Use the exact source snapshot seen by type checking, including imported inputs.
    var sources: std.StringHashMapUnmanaged(Bytes) = .empty;
    for (ws.files.items(.path), ws.files.items(.src)) |id, src| try sources.put(a, ws.interner.get(id), src);
    for (errors, diagnostics) |diag, *out| {
        out.* = .{
            .severity = .err,
            .code = diag.kind,
            .title = if (diag.message.len != 0) diag.message else diag.kind,
            .subject = diag.file,
            .fix = fix,
        };
        if (diag.line != 0) {
            if (sources.get(diag.file)) |src| {
                var lines = std.mem.splitScalar(u8, src, '\n');
                var n: u32 = 1;
                while (lines.next()) |line| : (n += 1) {
                    if (n == diag.line) {
                        out.snippets = try a.dupe(report.Snippet, &.{.{
                            .file = diag.file,
                            .line = n,
                            .col = @max(1, diag.col),
                            .source_line = std.mem.trimEnd(u8, line, "\r"),
                        }});
                        break;
                    }
                }
            }
        }
    }
    return diagnostics;
}

fn pruneRun(gpa: Allocator, lowered: *lower.LoweredModule, tests: bool) !void {
    var main_root: [1]ssa.FnId = undefined;
    const roots = if (tests) try gpa.alloc(ssa.FnId, lowered.test_fns.items.len) else main_root[0..];
    defer if (tests) gpa.free(roots);
    if (tests) {
        for (lowered.test_fns.items, roots) |entry, *id| id.* = entry.fn_id;
    } else {
        main_root[0] = lowered.main_fn orelse return;
    }
    if (roots.len == 0) return;
    const remap = try opt.pruneUnreachableFunctions(gpa, &lowered.module, roots);
    defer gpa.free(remap);
    if (tests) {
        for (lowered.test_fns.items) |*entry| entry.fn_id = remap[entry.fn_id];
    } else {
        lowered.main_fn = remap[main_root[0]];
    }
}

fn pruneBuild(gpa: Allocator, lowered: *lower.LoweredModule, packet: ?*ssa.FnId) !void {
    var roots: [3]ssa.FnId = undefined;
    var count: usize = 0;
    for ([_]?ssa.FnId{ lowered.entry_fn, lowered.main_fn, if (packet) |id| id.* else null }) |root| {
        if (root) |id| {
            roots[count] = id;
            count += 1;
        }
    }
    if (count == 0) return;
    const remap = try opt.pruneUnreachableFunctions(gpa, &lowered.module, roots[0..count]);
    defer gpa.free(remap);
    if (lowered.entry_fn) |id| lowered.entry_fn = remap[id];
    if (lowered.main_fn) |id| lowered.main_fn = remap[id];
    if (packet) |id| id.* = remap[id.*];
}

fn cmdRun(init: std.process.Init, args: []const []const u8, stdout: anytype, test_mode: bool) !u8 {
    const gpa = init.gpa;
    const io = init.io;
    var filters: std.ArrayList(Bytes) = .empty;
    defer filters.deinit(gpa);
    var exact = false;
    var list = false;
    var harness = false;
    var selection: enum { normal, ignored, all } = .normal;
    var scratch = std.heap.ArenaAllocator.init(gpa);
    defer scratch.deinit();
    var guest: []const []const u8 = &.{};
    var target: Target = .{};
    var jobs: u32 = 0;
    var show_stats = false;
    var release_mode = false;
    var incremental = false;
    var no_cache = false;
    var inc_path: ?Bytes = null;
    var sfi_fast = false;
    var timeout_ms: u32 = 5000;
    var include_tests = test_mode;
    var deps: std.ArrayListUnmanaged(workspace.DepSpec) = .empty;
    defer deps.deinit(gpa);

    var i: usize = 0;
    while (i < args.len) : (i += 1) {
        const arg = args[i];
        if (test_mode) {
            if (eq(arg, "--")) {
                harness = true;
                guest = args[i + 1 ..];
                continue;
            }
            // JIT tests write directly to the caller's descriptors.
            if (eq(arg, "--nocapture") or eq(arg, "--show-output")) continue;
            if (eq(arg, "--exact")) {
                exact = true;
                continue;
            }
            if (eq(arg, "--list")) {
                list = true;
                continue;
            }
            if (eq(arg, "--ignored") or eq(arg, "--include-ignored")) {
                const only = eq(arg, "--ignored");
                if (selection != .normal and only != (selection == .ignored))
                    return diagnose("--ignored and --include-ignored conflict", .{});
                selection = if (only) .ignored else .all;
                continue;
            }
            if (harness) {
                if (eq(arg, "--format") or std.mem.startsWith(u8, arg, "--format=")) {
                    const format = if (eq(arg, "--format")) try nextValue(args, &i) else arg[9..];
                    if (!eq(format, "terse") and !eq(format, "pretty")) return diagnose("expected terse or pretty", .{});
                    target.quiet = eq(format, "terse");
                } else if (eq(arg, "--quiet") or eq(arg, "-q")) {
                    target.quiet = true;
                } else if (std.mem.startsWith(u8, arg, "-")) {
                    return diagnose("unknown test option '{s}'", .{arg});
                } else try filters.append(gpa, arg);
                continue;
            }
            if (try positiveOption("--timeout-ms", args, &i)) |n| {
                timeout_ms = n;
                continue;
            }
        }
        if (test_mode and eq(arg, "--inc")) {
            incremental = true;
            continue;
        }
        if (test_mode and eq(arg, "--no-cache")) {
            no_cache = true;
            target.refresh = true;
            continue;
        }
        if (test_mode and (eq(arg, "--inc-cache") or std.mem.startsWith(u8, arg, "--inc-cache="))) {
            inc_path = if (eq(arg, "--inc-cache")) try nextValue(args, &i) else arg["--inc-cache=".len..];
            if (inc_path.?.len == 0) return diagnose("empty incremental cache path", .{});
            incremental = true;
            continue;
        }
        if (!test_mode and eq(arg, "--speculative")) {
            return diagnose("'--speculative' is a synthetic microbenchmark only; run 'blaze bench-ood' instead", .{});
        }
        if (!test_mode and eq(arg, "--sfi-fast")) {
            sfi_fast = true;
            continue;
        }
        if (!test_mode and std.mem.eql(u8, arg, "--")) {
            guest = args[i + 1 ..];
            break;
        }
        if (try target.option(args, &i)) continue;
        if (try tryJobs(args, &i, &jobs)) continue;

        if (std.mem.eql(u8, arg, "--stats")) {
            show_stats = true;
        } else if (eq(arg, "--release")) {
            release_mode = true;
        } else if (std.mem.eql(u8, arg, "--test")) {
            include_tests = true;
        } else if (std.mem.eql(u8, arg, "--dep") and i + 1 < args.len) {
            i += 1;
            const dep = parseDepSpec(args[i]) orelse {
                return diagnose("invalid --dep '{s}' (expected name=path)", .{args[i]});
            };
            try deps.append(gpa, dep);
        } else if (std.mem.startsWith(u8, arg, "--dep=")) {
            const dep = parseDepSpec(arg["--dep=".len..]) orelse {
                return diagnose("invalid '{s}' (expected --dep=name=path)", .{arg});
            };
            try deps.append(gpa, dep);
        } else if (test_mode and std.mem.eql(u8, arg, "--filter") and i + 1 < args.len) {
            i += 1;
            try filters.append(gpa, args[i]);
        } else if (test_mode and std.mem.startsWith(u8, arg, "--filter=")) {
            try filters.append(gpa, arg[9..]);
        } else if (std.mem.startsWith(u8, arg, "-")) {
            return diagnose("unexpected or incomplete option '{s}'", .{arg});
        } else if (target.positional != null and test_mode) {
            try filters.append(gpa, arg);
        } else if (target.positional != null) {
            return diagnose("unexpected argument '{s}'", .{arg});
        } else {
            target.positional = arg;
        }
    }
    const input = try Input.select(target, scratch.allocator(), io, init.minimal.environ, !test_mode);
    const path = input.path;
    var test_env: TestEnv = if (test_mode and input.id == null) try TestEnv.init(gpa, path, init.minimal.environ, list) else .{ .environ = init.minimal.environ };
    defer test_env.deinit(gpa);

    const t0 = Io.Clock.Timestamp.now(io, .boot);
    var ws = try input.load(gpa, io, .{
        .deps = deps.items,
        .jobs = jobs,
        .compute_content_hashes = false,
        .include_tests = include_tests,
        .environ = init.minimal.environ,
        .resolve_cargo_lock = true,
    });
    defer ws.deinit(gpa);
    const t1 = Io.Clock.Timestamp.now(io, .boot);
    const parse_ms = input.parseMs(t0, t1);
    const unified = cfg.unified() and (test_mode or show_stats or cfg.explicit_format != null or cfg.report_html != null);
    var view = ExecutionReport{ .a = scratch.allocator(), .subject = path, .files = ws.files.len, .parse_ms = parse_ms, .incremental = incremental and !no_cache, .quiet = input.quiet };
    defer view.cases.deinit(gpa);
    if (!list and !input.quiet and input.id == null and (show_stats or cfg.format == .tty or cfg.explicit_format != null or (test_mode and unified))) {
        const h = try input.hint(view.a, ws.files.len, parse_ms);
        if (unified) view.hint = h else try legacyHint(h);
    }

    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var tctx = try typeck.checkWorkspace(gpa, &ws, &res);
    defer tctx.deinit(gpa);
    if (try frontendFailed(scratch.allocator(), io, path, &ws, &res, &tctx, unified, target.json_errors, false)) return 1;
    const t2 = Io.Clock.Timestamp.now(io, .boot);

    // A file target owns crate zero. Its Cargo dependencies provide symbols,
    // but their private test suites are not part of this invocation.
    if (test_mode) {
        var kept: usize = 0;
        for (res.test_items.items) |entry| {
            const file = res.items.items(.file_id)[entry.item_id];
            const name = entry.qualified_name;
            const matched = for (filters.items) |pattern| {
                const hit = if (exact)
                    eq(name, pattern)
                else if (std.mem.endsWith(u8, pattern, "$"))
                    std.mem.endsWith(u8, name, pattern[0 .. pattern.len - 1])
                else
                    std.mem.indexOf(u8, name, pattern) != null;
                if (hit) break true;
            } else filters.items.len == 0;
            if ((workspace.isSource(path) and ws.files.items(.crate_id)[file] != 0) or !matched or (selection == .ignored and !entry.ignored)) {
                gpa.free(entry.qualified_name);
                continue;
            }
            res.test_items.items[kept] = entry;
            if (selection != .normal) res.test_items.items[kept].ignored = false;
            kept += 1;
        }
        res.test_items.items.len = kept;
        if (list) {
            for (res.test_items.items) |entry| try stdout.print("{s}: test\n", .{entry.qualified_name});
            if (!input.quiet) try stdout.print("{d} tests, 0 benchmarks\n", .{kept});
            return 0;
        }
        try test_env.discover(gpa, &ws, &res, deps.items, release_mode);
    }
    const trace_exit = if (@import("builtin").os.tag != .windows and !sfi_fast) if (std.c.getenv("BLAZE_BACKTRACE")) |v| std.mem.eql(u8, std.mem.span(v), "1") else false else false;
    var lowered = lower.lowerWorkspace(gpa, &ws, &res, &tctx, .{
        .mode = .native,
        .emit_macho_entry = false,
        .test_mode = test_mode,
        .test_filter = null,
        .test_panic_addr = if (test_mode) @intFromPtr(&jit.blazeTestPanicUnwind) else if (trace_exit) @intFromPtr(&jit.traceExit) else 0,
        .print_error = !target.reporting() and !unified,
        .collect_errors = target.collect_errors,
        .json_errors = target.json_errors,
    }) catch |err| {
        if (target.json_errors and err != error.OutOfMemory) return 1;
        return err;
    };
    defer lowered.deinit(gpa);
    if (lowered.diagnostics.items.len != 0) {
        if (unified and !target.json_errors) {
            const diagnostics = try checkDiagnostics(scratch.allocator(), &ws, lowered.diagnostics.items, lowered.diagnostics.items.len);
            try emitReport(report.errorReport(command, path, "Lowering failed", diagnostics));
        } else try emitDiagnostics(io, lowered.diagnostics.items, target.json_errors);
        return 1;
    }
    const t3 = Io.Clock.Timestamp.now(io, .boot);

    var ignored: usize = 0;
    if (test_mode) {
        try wire.useProcessTestArgs(gpa, &lowered, &tctx);
        for (res.test_items.items) |entry| {
            if (!entry.ignored) continue;
            if (unified) try view.cases.append(gpa, .{ .name = entry.qualified_name, .status = .ignored, .duration_ms = 0 }) else try stdout.print("test {s} ... ignored\n", .{entry.qualified_name});
            ignored += 1;
        }
        if (lowered.test_fns.items.len == 0) {
            const end = Io.Clock.Timestamp.now(io, .boot);
            return testReport(&view, stdout, show_stats, parse_ms, 0, 0, ignored, 0, .{ t0, t1, t2, t3, t3, t3, t3, end });
        }
    }
    // The ABI table is keyed by the original function IDs.
    const original_abi = if (!test_mode and lowered.main_fn != null) lowered.fn_abis.items[lowered.main_fn.?] else null;
    try pruneRun(gpa, &lowered, test_mode);
    if (builtin.mode == .debug) try opt.validateModule(gpa, &lowered.module);
    _ = try opt.optimizeModuleWithOptions(gpa, &lowered.module, .{
        .level = if (release_mode) .release else .dev,
        .hot_cold_layout = true,
        .jobs = jobs,
    });
    if (release_mode) try pruneRun(gpa, &lowered, test_mode);
    if (builtin.mode == .debug) try opt.validateModule(gpa, &lowered.module);
    const t4 = Io.Clock.Timestamp.now(io, .boot);

    // Mirror the Darwin entry point's argc/argv/envp globals for std::env::args and std::env::var_os.
    const tmp = scratch.allocator();
    const original_env: []const ?[*:0]const u8 = if (@hasField(@TypeOf(init.minimal.environ.block), "slice"))
        init.minimal.environ.block.slice
    else
        &.{};
    const env_slice = try test_env.merged(tmp, original_env);
    const argc = guest.len + 1;
    // Child exec and std::env::var_os read envp immediately after the argv terminator.
    const argv = try tmp.alloc(?[*:0]const u8, argc + 1 + env_slice.len + 1);
    argv[0] = (try tmp.dupeSentinel(u8, path, 0)).ptr;
    for (guest, 1..) |arg, index| argv[index] = (try tmp.dupeSentinel(u8, arg, 0)).ptr;
    argv[argc] = null;
    @memcpy(argv[argc + 1 ..][0..env_slice.len], env_slice);
    argv[argc + 1 + env_slice.len] = null;

    const previous_module = jit.current_module;
    jit.current_module = &lowered.module;
    defer jit.current_module = previous_module;
    if (incremental and !no_cache) {
        const alloc = scratch.allocator();
        const cache_path = inc_path orelse try std.fs.path.join(alloc, &.{ try valid_store.resolveCacheDir(alloc, init.minimal.environ), "inc_exec.bxec" });
        const stats = try wire.runIncrementalTestsWithCases(gpa, io, stdout, &lowered.module, lowered.test_fns.items, cache_path, timeout_ms, @intFromPtr(&jit.blazeTestPanicUnwind), &ignored, !unified, if (unified) &view.cases else null, argc, @intFromPtr(argv.ptr));
        view.hits = stats.cache_hits;
        view.executed = stats.executed_tests;
        const end = Io.Clock.Timestamp.now(io, .boot);
        if (!unified) try stdout.print("blaze test: cache_hits={d} ran={d}\n", .{ stats.cache_hits, stats.executed_tests });
        if (show_stats and !unified) try stdout.print("blaze test: lex_parse_ms={d:.3} sema_ms={d:.3} lower_ms={d:.3} opt_ms={d:.3} incremental_ms={d:.3} total_ms={d:.3} code_words={d} impure_forced={d} suite_ns={d}\n", .{ parse_ms, elapsedMs(t1, t2), elapsedMs(t2, t3), elapsedMs(t3, t4), elapsedMs(t4, end), elapsedMs(t0, end), stats.code_words, stats.impure_forced, stats.elapsed_ns });
        return testReport(&view, stdout, false, parse_ms, stats.passed, stats.failed, ignored, stats.code_words, .{ t0, t1, t2, t3, t4, t4, t4, end });
    }
    if (sfi_fast) {
        const id = lowered.main_fn orelse return diagnose("no `fn main` found in {s}", .{path});
        const result = try wire.runSfiFast(gpa, io, stdout, &lowered.module, id, show_stats and !unified);
        if (unified) try view.run(result, null, .{ t0, t1, t2, t3, t4, t4, t4, Io.Clock.Timestamp.now(io, .boot) });
        return result;
    }
    var compiled = try aarch64.compileModule(gpa, &lowered.module, .native);
    defer compiled.deinit(gpa);
    const t5 = Io.Clock.Timestamp.now(io, .boot);

    var arena = try jit.JitArena.load(gpa, &compiled);
    defer arena.deinit();
    const t6 = Io.Clock.Timestamp.now(io, .boot);

    std.mem.writeInt(u64, arena.globals[0..8], argc, .little);
    std.mem.writeInt(u64, arena.globals[8..16], @intFromPtr(argv.ptr), .little);

    if (test_mode) {
        var passed: usize = 0;
        var failed: usize = 0;
        for (lowered.test_fns.items) |entry| {
            if (entry.ignored) {
                ignored += 1;
                if (unified) try view.cases.append(gpa, .{ .name = entry.name, .status = .ignored, .duration_ms = 0 }) else try stdout.print("test {s} ... ignored\n", .{entry.name});
                continue;
            }
            const start = Io.Clock.Timestamp.now(io, .boot);
            const outcome = try arena.callTestWithTimeout(entry.fn_id, timeout_ms);
            const ok = if (entry.should_panic) outcome == .panicked else outcome == .passed;
            if (unified) try view.cases.append(gpa, .{ .name = entry.name, .status = if (outcome == .timed_out) .timeout else if (ok) .pass else .fail, .duration_ms = elapsedMs(start, Io.Clock.Timestamp.now(io, .boot)) });
            if (outcome == .timed_out) {
                failed += 1;
                if (!unified) try stdout.print("test {s} ... TIMEOUT ({d} ms)\n", .{ entry.name, timeout_ms });
                continue;
            }
            if (ok) passed += 1 else failed += 1;
            if (!unified) try stdout.print("test {s} ... {s}\n", .{ entry.name, if (ok) "ok" else "FAILED" });
        }
        return testReport(&view, stdout, show_stats, parse_ms, passed, failed, ignored, compiled.code_words, .{ t0, t1, t2, t3, t4, t5, t6, Io.Clock.Timestamp.now(io, .boot) });
    }

    const main_id = lowered.main_fn orelse {
        return diagnose("no `fn main` found in {s}", .{path});
    };

    var crash_guard = arena.installCrashBacktrace();
    defer crash_guard.deinit();
    const main_abi = original_abi.?;
    const expected_params: u8 = if (main_abi.has_sret) 1 else 0;
    if (main_abi.ssa_param_count != expected_params) {
        return diagnose("`fn main` must take 0 parameters", .{});
    }
    const result: u64 = if (main_abi.has_sret) blk: {
        const layout = tctx.layoutOf(main_abi.ret_ty);
        const sret_buf = try gpa.alloc(u8, @max(layout.size, 8));
        defer gpa.free(sret_buf);
        const f = try arena.getFn(*const fn (*anyopaque) callconv(.c) void, main_id);
        f(sret_buf.ptr);
        if (tctx.types.items(.tag)[main_abi.ret_ty] == .result_ty)
            break :blk @intFromBool(std.mem.readInt(u64, sret_buf[0..8], .little) != 0);
        break :blk 0;
    } else if (main_abi.ssa_ret_type == .void) blk: {
        const f = try arena.getFn(*const fn () callconv(.c) void, main_id);
        f();
        break :blk 0;
    } else try arena.call0(main_id);
    const t7 = Io.Clock.Timestamp.now(io, .boot);

    if (unified) {
        try view.run(result, compiled.code_words, .{ t0, t1, t2, t3, t4, t5, t6, t7 });
    } else if (show_stats) {
        try stdout.print(
            "blaze run: result={d} lex_parse_ms={d:.3} sema_ms={d:.3} lower_ms={d:.3} opt_ms={d:.3} codegen_ms={d:.3} jit_ms={d:.3} exec_ms={d:.3} total_ms={d:.3} sysroot_crates={d} code_words={d}\n",
            .{
                result,
                parse_ms,
                elapsedMs(t1, t2),
                elapsedMs(t2, t3),
                elapsedMs(t3, t4),
                elapsedMs(t4, t5),
                elapsedMs(t5, t6),
                elapsedMs(t6, t7),
                elapsedMs(t0, t7),
                ws.sysrootCrateCount(),
                compiled.code_words,
            },
        );
    }

    return @truncate(result);
}

fn testReport(view: *ExecutionReport, stdout: anytype, show_stats: bool, parse_ms: f64, passed: usize, failed: usize, ignored: usize, code_words: usize, t: [8]Io.Clock.Timestamp) !u8 {
    const total = elapsedMs(t[0], t[7]);
    if (!view.incremental and !view.quiet and total > 50.0) {
        view.extra_hint = .{
            .text = try std.fmt.allocPrint(view.a, "Save ~{d:.0} ms/run {s} run `blaze explain inc-test` or add `--inc`", .{ total, if (cfg.format == .plain) "--" else "—" }),
            .command = "blaze explain inc-test",
        };
    }
    if (cfg.unified()) {
        var timeouts: u32 = 0;
        for (view.cases.items) |case| {
            if (case.status == .timeout) timeouts += 1;
        }
        try view.emit(report.testReport(view.subject, .{ .passed = @intCast(passed), .failed = @intCast(failed - timeouts), .ignored = @intCast(ignored), .timed_out = timeouts, .total_ms = total, .cases = view.cases.items }), code_words, t);
        return if (failed == 0) 0 else 1;
    }
    if (show_stats) if (view.extra_hint) |h| try legacyHint(h);
    try stdout.print("test result: {s}. {d} passed; {d} failed", .{ if (failed == 0) "ok" else "FAILED", passed, failed });
    if (ignored != 0) try stdout.print("; {d} ignored", .{ignored});
    try stdout.print(" ({d:.2} ms)\n", .{total});
    if (show_stats) try stdout.print("blaze test: lex_parse_ms={d:.3} sema_ms={d:.3} lower_ms={d:.3} opt_ms={d:.3} codegen_ms={d:.3} jit_ms={d:.3} exec_ms={d:.3} total_ms={d:.3} code_words={d}\n", .{ parse_ms, elapsedMs(t[1], t[2]), elapsedMs(t[2], t[3]), elapsedMs(t[3], t[4]), elapsedMs(t[4], t[5]), elapsedMs(t[5], t[6]), elapsedMs(t[6], t[7]), total, code_words });
    return if (failed == 0) 0 else 1;
}

const ExecutionReport = struct {
    a: Allocator,
    subject: Bytes,
    files: usize,
    parse_ms: f64,
    incremental: bool,
    quiet: bool = false,
    hits: usize = 0,
    executed: usize = 0,
    cases: std.ArrayList(report.TestCase) = .empty,
    hint: ?report.Hint = null,
    extra_hint: ?report.Hint = null,

    fn run(self: *const ExecutionReport, result: u64, words: ?usize, t: [8]Io.Clock.Timestamp) !void {
        try self.emit(.{ .header = .{ .command = "run", .subject = self.subject, .summary = try std.fmt.allocPrint(self.a, "Program returned {d}", .{result}), .status = if (@as(u8, @truncate(result)) == 0) .ok else .err, .total_ms = elapsedMs(t[0], t[7]) } }, words, t);
    }

    fn emit(self: *const ExecutionReport, base: report.Report, words: ?usize, t: [8]Io.Clock.Timestamp) !void {
        var rep = base;
        const phases = [_]report.PhaseBar{
            .{ .name = "lex", .kind = .lex, .duration_ms = self.parse_ms },
            .{ .name = "sema", .kind = .sema, .duration_ms = elapsedMs(t[1], t[2]) },
            .{ .name = "lower", .kind = .lower, .duration_ms = elapsedMs(t[2], t[3]) },
            .{ .name = "opt", .kind = .opt, .duration_ms = elapsedMs(t[3], t[4]) },
            .{ .name = if (self.incremental) "inc" else "cg", .kind = if (self.incremental) .cache else .codegen, .duration_ms = elapsedMs(t[4], if (self.incremental) t[7] else t[5]) },
            .{ .name = "jit", .kind = .jit, .duration_ms = elapsedMs(t[5], t[6]) },
            .{ .name = "exec", .kind = .exec, .duration_ms = elapsedMs(t[6], t[7]) },
        };
        rep.phases = if (self.incremental) phases[0..5] else &phases;
        var metrics: [4]report.MetricChip = undefined;
        var count: usize = 0;
        metrics[count] = .{ .label = "Files", .value = try std.fmt.allocPrint(self.a, "{d}", .{self.files}) };
        count += 1;
        if (words) |n| {
            metrics[count] = .{ .label = "Code Words", .value = try std.fmt.allocPrint(self.a, "{d}", .{n}) };
            count += 1;
        }
        if (self.incremental) {
            metrics[count] = .{ .label = "Cache Hits", .value = try std.fmt.allocPrint(self.a, "{d}", .{self.hits}), .tone = .ok };
            count += 1;
            metrics[count] = .{ .label = "Executed", .value = try std.fmt.allocPrint(self.a, "{d}", .{self.executed}) };
            count += 1;
        }
        rep.metrics = metrics[0..count];
        var hints: [2]report.Hint = undefined;
        var hint_count: usize = 0;
        if (self.hint) |h| {
            hints[hint_count] = h;
            hint_count += 1;
        }
        if (self.extra_hint) |h| {
            hints[hint_count] = h;
            hint_count += 1;
        }
        rep.hints = hints[0..hint_count];
        try emitReport(rep);
    }
};

const BuildTarget = enum { aarch64_macos, x86_64_sfi, x86_64_linux, x86_64_windows };

fn cmdBuild(init: std.process.Init, args: []const []const u8, stdout: anytype) !u8 {
    const gpa = init.gpa;
    const io = init.io;
    var target: Target = .{};
    var superopt = false;
    var super_path: ?Bytes = null;
    var build_target: BuildTarget = .aarch64_macos;
    var function_map = false;
    var emit_ixtb_opt: ?Bytes = null;
    var emit_ixtv_opt: ?[]const u8 = null;
    var out_path_opt: ?[]const u8 = null;
    var sfi_mode = false;
    var sfi_bti = false;
    var jobs: u32 = 0;
    var show_stats = false;
    var release_mode = false;
    var include_tests = false;
    var deps: std.ArrayListUnmanaged(workspace.DepSpec) = .empty;
    defer deps.deinit(gpa);

    var i: usize = 0;
    while (i < args.len) : (i += 1) {
        const arg = args[i];
        if (try target.option(args, &i)) continue;
        if (try tryJobs(args, &i, &jobs)) continue;

        if (eq(arg, "--target") or std.mem.startsWith(u8, arg, "--target=")) {
            const value = if (eq(arg, "--target")) try nextValue(args, &i) else arg["--target=".len..];
            build_target = if (eq(value, "aarch64-macos"))
                .aarch64_macos
            else if (eq(value, "x86_64-sfi"))
                .x86_64_sfi
            else if (eq(value, "x86_64-linux"))
                .x86_64_linux
            else if (eq(value, "x86_64-windows"))
                .x86_64_windows
            else
                return diagnose("unknown target '{s}'", .{value});
        } else if (eq(arg, "--cargo-lock") or eq(arg, "--resolve-deps")) {
            continue; // Build already resolves Cargo.lock.
        } else if (eq(arg, "--speculative")) {
            return diagnose("'--speculative' is a synthetic microbenchmark only; run 'blaze bench-ood' instead", .{});
        } else if (eq(arg, "--superopt")) {
            superopt = true;
        } else if (eq(arg, "--superopt-cache") or std.mem.startsWith(u8, arg, "--superopt-cache=")) {
            super_path = if (eq(arg, "--superopt-cache")) try nextValue(args, &i) else arg["--superopt-cache=".len..];
            if (super_path.?.len == 0) return diagnose("empty superopt cache path", .{});
            superopt = true;
        } else if (std.mem.eql(u8, arg, "--sfi") or std.mem.eql(u8, arg, "--sfi=guard4g")) {
            sfi_mode = true;
            sfi_bti = false;
        } else if (std.mem.eql(u8, arg, "--sfi=bti")) {
            sfi_mode = true;
            sfi_bti = true;
        } else if (std.mem.eql(u8, arg, "--function-map")) {
            function_map = true;
        } else if (std.mem.eql(u8, arg, "--stats")) {
            show_stats = true;
        } else if (eq(arg, "--release")) {
            release_mode = true;
        } else if (std.mem.eql(u8, arg, "--test")) {
            include_tests = true;
        } else if (std.mem.eql(u8, arg, "--dep") and i + 1 < args.len) {
            i += 1;
            const dep = parseDepSpec(args[i]) orelse {
                return diagnose("invalid --dep '{s}' (expected name=path)", .{args[i]});
            };
            try deps.append(gpa, dep);
        } else if (std.mem.startsWith(u8, arg, "--dep=")) {
            const dep = parseDepSpec(arg["--dep=".len..]) orelse {
                return diagnose("invalid '{s}' (expected --dep=name=path)", .{arg});
            };
            try deps.append(gpa, dep);
        } else if (eq(arg, "--emit-ixtb")) {
            emit_ixtb_opt = try nextValue(args, &i);
        } else if (std.mem.startsWith(u8, arg, "--emit-ixtb=")) {
            emit_ixtb_opt = arg["--emit-ixtb=".len..];
        } else if (eq(arg, "--emit-ixtv")) {
            emit_ixtv_opt = try nextValue(args, &i);
        } else if (std.mem.startsWith(u8, arg, "--emit-ixtv=")) {
            emit_ixtv_opt = arg["--emit-ixtv=".len..];
        } else if (std.mem.eql(u8, arg, "-o") and i + 1 < args.len) {
            i += 1;
            out_path_opt = args[i];
        } else if (target.positional != null or std.mem.startsWith(u8, arg, "-")) {
            return diagnose("unexpected argument '{s}'", .{arg});
        } else {
            target.positional = arg;
        }
    }

    if (out_path_opt == null and emit_ixtv_opt == null and emit_ixtb_opt == null and !target.reporting()) return diagnose("missing -o <out>, --emit-ixtv <path>, or --emit-ixtb <path>", .{});
    if (superopt and super_path == null) {
        const alloc = init.arena.allocator();
        super_path = try std.fs.path.join(alloc, &.{ try valid_store.resolveCacheDir(alloc, init.minimal.environ), "superopt.cache" });
    }
    return emitBuild(gpa, io, stdout, .{
        .super_path = super_path,
        .target = target,
        .build_target = build_target,
        .out = out_path_opt,
        .packet = emit_ixtv_opt,
        .function_map = function_map,
        .bundle = emit_ixtb_opt,
        .sfi = sfi_mode,
        .bti = sfi_bti,
        .stats = show_stats,
        .release = release_mode,
        .load = .{
            .deps = deps.items,
            .jobs = jobs,
            .compute_content_hashes = false,
            .include_tests = include_tests,
            .resolve_cargo_lock = true,
            .environ = init.minimal.environ,
        },
    });
}

const BuildOptions = struct {
    super_path: ?Bytes = null,
    silent: bool = false,
    release: bool = false,
    build_target: BuildTarget = .aarch64_macos,
    target: Target,
    out: ?Bytes,
    packet: ?Bytes = null,
    bundle: ?Bytes = null,
    function_map: bool = false,
    sfi: bool = false,
    bti: bool = false,
    stats: bool,
    load: workspace.LoadOptions = .{},
    exporting: bool = false,
};

fn absolute(tmp: Allocator, io: Io, path: Bytes) !Bytes {
    if (path.len == 0) return diagnose("empty output path", .{});
    if (std.fs.path.isAbsolute(path)) return path;
    return std.fs.path.join(tmp, &.{ try std.process.currentPathAlloc(io, tmp), path });
}

fn writeBundle(gpa: Allocator, io: Io, dest: Bytes, bundle: Bytes, show_stats: bool) !void {
    const summary = try ixtb.verifyBundle(gpa, bundle);
    const file = try Io.Dir.createFileAbsolute(io, dest, .{});
    defer file.close(io);
    try file.writeStreamingAll(io, bundle);
    if (show_stats) std.debug.print("blaze ixtb1: out={s} bytes={d} functions={d} calls={d} code_len={d}\n", .{ dest, bundle.len, summary.fn_count, summary.call_edges, summary.total_code_len });
}

fn emitBuild(gpa: Allocator, io: Io, stdout: anytype, options: BuildOptions) !u8 {
    var scratch = std.heap.ArenaAllocator.init(gpa);
    defer scratch.deinit();
    const target = options.target;
    const sfi_mode = switch (options.build_target) {
        .aarch64_macos => options.sfi or (options.bundle != null and options.out == null),
        .x86_64_sfi => true,
        .x86_64_linux, .x86_64_windows => false,
    };
    if (options.build_target == .x86_64_windows and (options.bundle != null or options.packet != null or options.sfi))
        return diagnose("x86_64-windows does not support --emit-ixtb, --emit-ixtv or --sfi", .{});
    if (options.bundle != null and options.build_target == .x86_64_linux)
        return diagnose("--emit-ixtb requires --target x86_64-sfi or aarch64", .{});
    if (options.bundle != null and !sfi_mode)
        return diagnose("--emit-ixtb requires --sfi when combined with -o", .{});
    if (options.build_target == .x86_64_linux and options.packet != null)
        return diagnose("--emit-ixtv requires --target x86_64-sfi or aarch64", .{});
    const sfi_bti = options.bti;
    const unified = !options.silent and cfg.unified() and !target.json_errors;
    const show_stats = !options.silent and options.stats and !unified;
    const input = try Input.select(target, scratch.allocator(), io, options.load.environ, true);
    const path = input.path;
    const output = if (options.out) |out| try absolute(scratch.allocator(), io, out) else null;
    const packet_path = if (options.packet) |out| try absolute(scratch.allocator(), io, out) else null;
    const bundle_path = if (options.bundle) |out| try absolute(scratch.allocator(), io, out) else null;
    const paths = [_]?Bytes{ output, packet_path, bundle_path, if (cfg.report_html) |dest| try absolute(scratch.allocator(), io, dest) else null };
    for (paths, 0..) |candidate, idx| {
        const dest = candidate orelse continue;
        const resolved = try std.fs.path.resolveAlloc(scratch.allocator(), &.{dest});
        for (paths[0..idx]) |prior| {
            const other = prior orelse continue;
            if (eq(resolved, try std.fs.path.resolveAlloc(scratch.allocator(), &.{other}))) {
                cfg.report_html = null;
                return diagnose("outputs must have distinct paths", .{});
            }
        }
    }
    const t0 = Io.Clock.Timestamp.now(io, .boot);
    var ws = try input.load(gpa, io, options.load);
    defer ws.deinit(gpa);
    const t1 = Io.Clock.Timestamp.now(io, .boot);
    const parse_ms = input.parseMs(t0, t1);
    const hint = if (!input.quiet and input.id == null and (show_stats or unified)) try input.hint(scratch.allocator(), ws.files.len, parse_ms) else null;
    if (show_stats) if (hint) |h| try legacyHint(h);

    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var tctx = try typeck.checkWorkspace(gpa, &ws, &res);
    defer tctx.deinit(gpa);
    if (try frontendFailed(scratch.allocator(), io, path, &ws, &res, &tctx, unified, target.json_errors, options.silent)) return 1;
    const t2 = Io.Clock.Timestamp.now(io, .boot);

    var lowered = lower.lowerWorkspace(gpa, &ws, &res, &tctx, .{
        .mode = if (sfi_mode) .sfi else .native,
        .emit_macho_entry = options.build_target == .aarch64_macos and !sfi_mode,
        .print_error = !options.silent and !unified and !target.reporting(),
        .collect_errors = target.collect_errors,
        .json_errors = target.json_errors,
    }) catch |err| {
        if (target.json_errors and err != error.OutOfMemory) return 1;
        if (unified) return diagnose("cannot lower {s} ({s})", .{ path, @errorName(err) });
        return err;
    };
    defer lowered.deinit(gpa);
    if (lowered.diagnostics.items.len != 0) {
        if (options.silent) return 1;
        if (unified and !target.json_errors) {
            const diagnostics = try checkDiagnostics(scratch.allocator(), &ws, lowered.diagnostics.items, lowered.diagnostics.items.len);
            try emitReport(report.errorReport(command, path, "Lowering failed", diagnostics));
        } else try emitDiagnostics(io, lowered.diagnostics.items, target.json_errors);
        return 1;
    }
    if (output == null and packet_path == null and bundle_path == null) return 0;
    const t3 = Io.Clock.Timestamp.now(io, .boot);

    var fn_idx = lowered.main_fn orelse lowered.entry_fn orelse 0;
    if (packet_path != null and fn_idx >= lowered.module.functions.items.len) return diagnose("no function to emit", .{});
    const packet_id: ?*ssa.FnId = if (packet_path != null) &fn_idx else null;
    try pruneBuild(gpa, &lowered, packet_id);
    if (builtin.mode == .debug) try opt.validateModule(gpa, &lowered.module);
    const pre_fns = if (bundle_path != null) try ixtb.cloneModuleFunctions(gpa, &lowered.module) else null;
    defer if (pre_fns) |fns| ixtb.freeClonedFunctions(gpa, fns);
    var pre = if (packet_path != null) try ixtv1.cloneFunction(gpa, &lowered.module.functions.items[fn_idx]) else null;
    defer if (pre) |*f| f.deinit(gpa);
    const opt_stats = try opt.optimizeModuleWithOptions(gpa, &lowered.module, .{
        .level = if (options.release) .release else .dev,
        .hot_cold_layout = packet_path == null and bundle_path == null,
        .jobs = options.load.jobs,
    });
    if (options.release and packet_path == null and bundle_path == null) try pruneBuild(gpa, &lowered, null);
    if (builtin.mode == .debug) try opt.validateModule(gpa, &lowered.module);
    const t4 = Io.Clock.Timestamp.now(io, .boot);
    const build_view: BuildView = .{
        .arena = scratch.allocator(),
        .io = io,
        .path = output orelse packet_path orelse bundle_path.?,
        .triple = switch (options.build_target) {
            .aarch64_macos => "aarch64-apple-darwin",
            .x86_64_linux => "x86_64-unknown-linux-gnu",
            .x86_64_windows => "x86_64-pc-windows-msvc",
            .x86_64_sfi => "x86_64-sfi",
        },
        .mode = if (sfi_mode) "SFI" else switch (options.build_target) {
            .aarch64_macos => "native arm64 Mach-O",
            .x86_64_linux => "native x86_64 ELF",
            .x86_64_windows => "native x86_64 PE",
            .x86_64_sfi => unreachable,
        },
        .files = ws.files.len,
        .hits = opt_stats.l1_slab_hits,
        .total = opt_stats.l1_slab_hits + opt_stats.l1_overflow_allocs,
        .hint = hint,
        .times = .{ t0, t1, t2, t3, t4 },
    };

    if (options.super_path) |cache_path| {
        const s = try wire.runSuperoptPass(gpa, io, &lowered.module, cache_path);
        if (!unified) try stdout.print("superopt: eligible_fns={d} rewritten_fns={d} cache_hits={d} cache_misses={d} saved_cycles={d} superopt_ms={d:.3}\n", .{ s.eligible_fns, s.rewritten_fns, s.cache_hits, s.cache_misses, s.saved_cycles, s.superopt_ms });
    }
    if (options.build_target == .x86_64_windows) {
        const id = lowered.main_fn orelse lowered.entry_fn orelse return diagnose("no `fn main` found in {s}", .{path});
        if (output) |abs_out| {
            const bytes = try wire.emitWin64Pe(gpa, &lowered.module, id, lowered.module.functions.items[id].ret_type == .void);
            defer gpa.free(bytes);
            const generated = Io.Clock.Timestamp.now(io, .boot);
            const file = try Io.Dir.createFileAbsolute(io, abs_out, .{});
            defer file.close(io);
            try file.writeStreamingAll(io, bytes);
            if (unified) try build_view.emit(generated);
            if (show_stats) try stdout.print("blaze build: mode=x86_64-windows out={s} bytes={d} total_ms={d:.3}\n", .{ abs_out, bytes.len, elapsedMs(t0, Io.Clock.Timestamp.now(io, .boot)) });
        }
        return 0;
    }
    if (options.build_target != .aarch64_macos) {
        if (bundle_path) |dest| {
            const bundle = try ixtb.emitX86_64Bundle(gpa, pre_fns.?, &lowered.module);
            defer gpa.free(bundle);
            const generated_bundle = Io.Clock.Timestamp.now(io, .boot);
            try writeBundle(gpa, io, dest, bundle, show_stats);
            if (output == null and packet_path == null) {
                if (unified) try build_view.emit(generated_bundle);
                return 0;
            }
        }
        var x86 = try x86_64.compileModule(gpa, &lowered.module, if (sfi_mode) .sfi_x86_64_v1_strict else .native);
        defer x86.deinit(gpa);
        const generated = Io.Clock.Timestamp.now(io, .boot);
        if (packet_path) |dest| {
            const packet = try x86_64.emitIxtv1Packet(gpa, &pre.?, &lowered.module.functions.items[fn_idx], x86.functionBytes(fn_idx), x86.fn_frame_sizes.items[fn_idx]);
            defer gpa.free(packet);
            _ = try x86_64.verifyIxtv1Packet(packet);
            const file = try Io.Dir.createFileAbsolute(io, dest, .{});
            defer file.close(io);
            try file.writeStreamingAll(io, packet);
        }
        if (output) |abs_out| {
            if (sfi_mode) {
                const file = try Io.Dir.createFileAbsolute(io, abs_out, .{});
                defer file.close(io);
                try file.writeStreamingAll(io, x86.asBytes());
            } else {
                const entry_id = lowered.main_fn orelse lowered.entry_fn orelse
                    return diagnose("no `fn main` found in {s}", .{path});
                const elf_bytes = try elf64.emitExecutable(gpa, &x86, entry_id);
                defer gpa.free(elf_bytes);
                _ = try elf64.validateElf64(elf_bytes);
                const file = try Io.Dir.createFileAbsolute(io, abs_out, if (builtin.os.tag == .windows) .{} else .{ .permissions = .fromMode(0o755) });
                defer file.close(io);
                try file.writeStreamingAll(io, elf_bytes);
                if (builtin.os.tag != .windows) try file.setPermissions(io, .fromMode(0o755));
            }
        }
        if (unified) try build_view.emit(generated);
        if (show_stats) {
            const emitted = Io.Clock.Timestamp.now(io, .boot);
            try stdout.print(
                "blaze build: mode={s} out={s} lex_parse_ms={d:.3} sema_ms={d:.3} lower_ms={d:.3} opt_ms={d:.3} codegen_ms={d:.3} emit_ms={d:.3} total_ms={d:.3} sysroot_crates={d} code_bytes={d} l1_hits={d}/{d} hot_cold={d}\n",
                .{
                    @tagName(options.build_target),                        output orelse packet_path.?,   parse_ms,
                    elapsedMs(t1, t2),                                     elapsedMs(t2, t3),             elapsedMs(t3, t4),
                    elapsedMs(t4, generated),                              elapsedMs(generated, emitted), elapsedMs(t0, emitted),
                    ws.sysrootCrateCount(),                                x86.asBytes().len,             opt_stats.l1_slab_hits,
                    opt_stats.l1_slab_hits + opt_stats.l1_overflow_allocs, opt_stats.blocks_reordered,
                },
            );
        }
        return 0;
    }

    const cg_mode: aarch64.CodegenMode = if (!sfi_mode)
        .native
    else if (sfi_bti)
        .sfi_aarch64_v1
    else
        .sc_sfi_guard4g;
    var compiled = try aarch64.compileModule(gpa, &lowered.module, cg_mode);
    defer compiled.deinit(gpa);
    if (options.function_map) for (lowered.module.functions.items, compiled.fn_byte_offsets.items) |func, off| std.debug.print("fn {x} {s}\n", .{off, func.name});
    const t5 = Io.Clock.Timestamp.now(io, .boot);

    if (bundle_path) |dest| {
        const bundle = try ixtb.emitAarch64Bundle(gpa, pre_fns.?, &lowered.module, &compiled);
        defer gpa.free(bundle);
        try writeBundle(gpa, io, dest, bundle, show_stats);
    }
    if (packet_path) |dest| {
        const offsets = compiled.fn_byte_offsets.items;
        if (fn_idx >= offsets.len) return error.InvalidFunctionOffset;
        const start_word = offsets[fn_idx] / 4;
        const end_word = if (fn_idx + 1 < offsets.len) offsets[fn_idx + 1] / 4 else compiled.code_words;
        if (start_word > end_word or end_word > compiled.words.items.len) return error.InvalidFunctionOffset;
        const packet = try ixtv1.emitFromSsa(gpa, &pre.?, &lowered.module.functions.items[fn_idx], compiled.words.items[start_word..end_word], compiled.fn_frame_sizes.items[fn_idx]);
        defer gpa.free(packet);
        const summary = try ixtv1.verifyPacket(packet);
        const file = try Io.Dir.createFileAbsolute(io, dest, .{});
        defer file.close(io);
        try file.writeStreamingAll(io, packet);
        if (show_stats) std.debug.print("blaze ixtv1: out={s} bytes={d} pre_blocks={d} post_blocks={d} code_len={d}\n", .{ dest, packet.len, summary.pre_blocks, summary.post_blocks, summary.code_len });
    }
    if (output) |abs_out| {
        if (sfi_mode) {
            // Emit raw verified ARM64 SFI machine code bytes.
            const f = try Io.Dir.createFileAbsolute(io, abs_out, .{});
            defer f.close(io);
            try f.writeStreamingAll(io, compiled.asBytes());
        } else {
            const entry_id = lowered.entry_fn orelse return diagnose("no `fn main` found in {s}", .{path});
            const ident = std.fs.path.basename(abs_out);
            try macho.writeExecutableFile(gpa, io, abs_out, &compiled, entry_id, ident);
        }
    }
    if (options.exporting and !unified) try stdout.print("exported macho {s} ({d} code words)\n", .{ options.out.?, compiled.code_words });
    const t6 = Io.Clock.Timestamp.now(io, .boot);
    if (unified) try build_view.emit(t5);

    if (show_stats) {
        try stdout.print(
            "blaze build: mode={s} out={s} lex_parse_ms={d:.3} sema_ms={d:.3} lower_ms={d:.3} opt_ms={d:.3} codegen_ms={d:.3} emit_ms={d:.3} total_ms={d:.3} sysroot_crates={d} code_words={d} l1_hits={d}/{d} hot_cold={d}\n",
            .{
                if (!sfi_mode) "macho_arm64" else if (sfi_bti) "sfi_aarch64_v1" else "sc_sfi_guard4g",
                output orelse packet_path orelse bundle_path.?,
                parse_ms,
                elapsedMs(t1, t2),
                elapsedMs(t2, t3),
                elapsedMs(t3, t4),
                elapsedMs(t4, t5),
                elapsedMs(t5, t6),
                elapsedMs(t0, t6),
                ws.sysrootCrateCount(),
                compiled.code_words,
                opt_stats.l1_slab_hits,
                opt_stats.l1_slab_hits + opt_stats.l1_overflow_allocs,
                opt_stats.blocks_reordered,
            },
        );
    }

    return 0;
}

const BuildView = struct {
    arena: Allocator,
    io: Io,
    path: Bytes,
    triple: Bytes,
    mode: Bytes,
    files: usize,
    hits: u64,
    total: u64,
    hint: ?report.Hint,
    times: [5]Io.Clock.Timestamp,

    fn emit(self: BuildView, generated: Io.Clock.Timestamp) !void {
        const end = Io.Clock.Timestamp.now(self.io, .boot);
        const t = self.times;
        const name = std.fs.path.basename(self.path);
        const bytes = (try Io.Dir.cwd().statFile(self.io, self.path, .{})).size;
        const kb = @as(f64, @floatFromInt(bytes)) / 1024;
        const a = self.arena;
        const fmt = std.fmt.allocPrint;
        try emitReport(.{
            .header = .{
                .command = "build",
                .subject = name,
                .summary = try fmt(a, "Built `{s}` {s}", .{ name, self.mode }),
                .status = .ok,
                .total_ms = elapsedMs(t[0], end),
                .target_triple = self.triple,
            },
            .phases = &.{
                .{ .name = "lex", .kind = .lex, .duration_ms = elapsedMs(t[0], t[1]) },
                .{ .name = "sema", .kind = .sema, .duration_ms = elapsedMs(t[1], t[2]) },
                .{ .name = "lower", .kind = .lower, .duration_ms = elapsedMs(t[2], t[3]) },
                .{ .name = "opt", .kind = .opt, .duration_ms = elapsedMs(t[3], t[4]) },
                .{ .name = "cg", .kind = .codegen, .duration_ms = elapsedMs(t[4], generated) },
                .{ .name = "link", .kind = .link, .duration_ms = elapsedMs(generated, end) },
            },
            .metrics = &.{
                .{ .label = "Files", .value = try fmt(a, "{d}", .{self.files}) },
                .{ .label = "L1D Hit", .value = if (self.total == 0) "n/a" else try fmt(a, "{d:.1}%", .{100 * @as(f64, @floatFromInt(self.hits)) / @as(f64, @floatFromInt(self.total))}) },
                .{ .label = "Output", .value = if (kb < 1024) try fmt(a, "{d:.2} KB", .{kb}) else try fmt(a, "{d:.2} MB", .{kb / 1024}) },
                .{ .label = "Target", .value = self.triple, .tone = .ok },
                .{ .label = "Mode", .value = self.mode, .tone = .ok },
            },
            .hints = if (self.hint) |h| &.{h} else &.{},
        });
    }
};

const Bytes = []const u8;

fn eq(a: Bytes, b: Bytes) bool {
    return std.mem.eql(u8, a, b);
}
const Input = struct {
    has_cargo_lock: bool = false,
    json_errors: bool = false,
    path: Bytes,
    id: ?valid_store.ValId = null,
    quiet: bool = false,

    fn select(target: Target, tmp: Allocator, io: Io, environ: std.process.Environ, executable: bool) !Input {
        var local = target;
        var locked = false;
        if (target.positional) |arg| {
            if (valid_store.parseValId(arg)) |id| return .{ .path = arg, .id = id, .json_errors = target.json_errors };
            if (try remoteInput(tmp, io, environ, arg, target.refresh)) |remote| {
                local.positional = remote.path;
                locked = remote.has_cargo_lock;
            }
        }
        return .{ .has_cargo_lock = locked, .path = try local.selectPath(tmp, io, executable), .quiet = target.quiet, .json_errors = target.json_errors };
    }

    fn load(self: Input, gpa: Allocator, io: Io, options: workspace.LoadOptions) !workspace.Workspace {
        const result = if (self.id) |id|
            valid_store.loadWorkspace(gpa, io, id, options.include_tests)
        else
            workspace.Workspace.loadFromPathWithOptions(gpa, io, self.path, options);
        return result catch |err| {
            if (!self.json_errors) return err;
            try emitDiagnostics(io, &.{.{ .kind = @errorName(err), .file = self.path }}, true);
            return error.Diagnosed;
        };
    }

    fn parseMs(self: Input, start: Io.Clock.Timestamp, end: Io.Clock.Timestamp) f64 {
        return if (self.id != null) 0 else elapsedMs(start, end);
    }

    fn hint(_: Input, a: Allocator, files: usize, ms: f64) !report.Hint {
        return .{
            .text = try std.fmt.allocPrint(a, "Save ~{d:.1} ms/run ({d} files) {s} run `blaze explain fast-run` for details", .{ ms, files, if (cfg.format == .plain) "--" else "—" }),
            .command = "blaze explain fast-run",
        };
    }
};

fn nextValue(args: []const Bytes, i: *usize) !Bytes {
    const flag = args[i.*];
    i.* += 1;
    if (i.* >= args.len or args[i.*].len == 0 or std.mem.startsWith(u8, args[i.*], "-")) return diagnose("missing value for {s}", .{flag});
    return args[i.*];
}

fn cmdImport(init: std.process.Init, args: []const Bytes, stdout: anytype) !u8 {
    const gpa = init.gpa;
    const io = init.io;
    var refresh = false;
    var deps: std.ArrayListUnmanaged(workspace.DepSpec) = .empty;
    defer deps.deinit(gpa);
    var jobs: u32 = 0;
    var tests = false;
    var stats = false;
    var source: ?Bytes = null;
    var i: usize = 0;
    while (i < args.len) : (i += 1) {
        const arg = args[i];
        if (try tryJobs(args, &i, &jobs)) continue;
        if (refreshFlag(arg)) refresh = true else if (eq(arg, "--test")) tests = true else if (eq(arg, "--stats")) stats = true else if (eq(arg, "--dep") or std.mem.startsWith(u8, arg, "--dep=")) {
            const value = if (eq(arg, "--dep")) try nextValue(args, &i) else arg[6..];
            try deps.append(gpa, parseDepSpec(value) orelse return diagnose("expected name=path, got '{s}'", .{value}));
        } else if (source == null and !std.mem.startsWith(u8, arg, "-")) source = arg else return diagnose("unexpected argument '{s}'", .{arg});
    }
    const raw = source orelse return diagnose("import requires a source path", .{});
    const path = if (try remoteInput(init.arena.allocator(), io, init.minimal.environ, raw, refresh)) |remote| remote.path else raw;
    const res = try valid_store.importPath(gpa, io, path, .{ .jobs = jobs, .deps = deps.items, .include_tests = tests });
    defer gpa.free(res.cache_path);
    const id = valid_store.formatValId(res.val_id);
    try stdout.print("{s}\n", .{id});
    if (stats) std.debug.print("blaze import: val_id={s} files={d} items={d} ms={d:.3} path={s}\n", .{ id, res.file_count, res.item_count, res.elapsed_ms, res.cache_path });
    return 0;
}

fn requireId(arg: Bytes) !valid_store.ValId {
    return valid_store.parseValId(arg) orelse return diagnose("invalid ValId '{s}'", .{arg});
}

fn cmdPatch(gpa: Allocator, io: Io, args: []const Bytes, stdout: anytype) !u8 {
    if (args.len != 2 and !(args.len == 3 and eq(args[2], "--stats"))) return diagnose("expected patch <b3:val_id> <delta_file> [--stats]", .{});
    const res = try valid_store.patchValId(gpa, io, try requireId(args[0]), args[1]);
    const id = valid_store.formatValId(res.new_val_id);
    try stdout.print("{s}\n", .{id});
    if (args.len == 3) std.debug.print("blaze patch: val_id={s} patched_items={d} patched_files={d} untouched_files={d} ms={d:.3}\n", .{ id, res.patched_items, res.patched_files, res.untouched_files, res.elapsed_ms });
    return 0;
}

pub fn cmdExport(gpa: Allocator, io: Io, args: []const Bytes, stdout: anytype) !u8 {
    if (args.len == 0) return diagnose("export requires a ValId", .{});
    const id = try requireId(args[0]);
    var source_dir: ?Bytes = null;
    var binary: ?Bytes = null;
    var stats = false;
    var i: usize = 1;
    while (i < args.len) : (i += 1) {
        const arg = args[i];
        if (eq(arg, "--stats")) {
            stats = true;
        } else if (eq(arg, "--bl") or eq(arg, "--rs")) {
            if (source_dir != null) return diagnose("specify only one source output directory", .{});
            source_dir = try nextValue(args, &i);
        } else if (eq(arg, "--macho")) {
            binary = try nextValue(args, &i);
        } else return diagnose("unexpected argument '{s}'", .{arg});
    }
    if (source_dir == null and binary == null) return diagnose("export requires --bl, --rs or --macho", .{});
    if (source_dir) |dir| {
        const start = Io.Clock.Timestamp.now(io, .boot);
        const res = try valid_store.exportRs(gpa, io, id, dir);
        try stdout.print("exported {d} files ({d} bytes) to {s}\n", .{ res.file_count, res.total_bytes, dir });
        if (stats) std.debug.print("blaze export: files={d} bytes={d} ms={d:.3}\n", .{ res.file_count, res.total_bytes, elapsedMs(start, .now(io, .boot)) });
    }
    if (binary != null) return emitBuild(gpa, io, stdout, .{ .target = .{ .positional = args[0] }, .out = binary, .stats = stats, .exporting = true });
    return 0;
}

fn awaitDaemon(worker: std.Thread, done: *Io.Event, io: Io) void {
    worker.join();
    done.set(io);
}

fn pingDaemon(sock: Bytes) !?store_daemon.Response {
    const response = store_daemon.Client.ping(sock) catch |err| switch (err) {
        error.ConnectFailed => return null,
        else => return err,
    };
    if (response.status != .ok) return error.DaemonPingFailed;
    return response;
}

fn cmdDaemon(init: std.process.Init, args: []const Bytes, stdout: anytype) !u8 {
    if (builtin.os.tag == .windows) return error.UnsupportedPlatform;
    const gpa = init.gpa;
    const io = init.io;
    const tmp = init.arena.allocator();
    const cache = try valid_store.resolveCacheDir(tmp, init.minimal.environ);
    var socket: ?Bytes = null;
    var dir: Bytes = ".";
    var foreground = false;
    var action: ?Bytes = null;
    var i: usize = 0;
    while (i < args.len) : (i += 1) {
        const arg = args[i];
        if (eq(arg, "--dir")) dir = try nextValue(args, &i) else if (eq(arg, "--socket")) socket = try nextValue(args, &i) else if (eq(arg, "--foreground")) foreground = true else if (action == null and (eq(arg, "start") or eq(arg, "status") or eq(arg, "stop"))) action = arg else return diagnose("unexpected daemon argument '{s}'", .{arg});
    }
    const sock = socket orelse try std.fs.path.join(tmp, &.{ cache, "daemon.sock" });
    const op = action orelse "status";
    if (eq(op, "status")) {
        const start = Io.Clock.Timestamp.now(io, .boot);
        const r = store_daemon.Client.dirtyItems(sock) catch |err| {
            if (err != error.ConnectFailed) return err;
            std.debug.print("blaze daemon: not running ({s})\n", .{sock});
            return 1;
        };
        const us = @divTrunc(start.durationTo(.now(io, .boot)).raw.nanoseconds, std.time.ns_per_us);
        if (r.status != .ok) return error.DaemonStatusFailed;
        try stdout.print("blaze daemon: running socket={s} items={d} sig_changed={d} body_only_changed={d} rtt_us={d}\n", .{ sock, r.total_items, r.sig_changed_count, r.body_only_changed_count, us });
        return 0;
    }
    if (eq(op, "stop")) {
        if ((try store_daemon.Client.shutdown(sock)).status != .ok) return error.DaemonShutdownFailed;
        try stdout.print("blaze daemon: stopped ({s})\n", .{sock});
        return 0;
    }
    if (builtin.os.tag != .macos) return error.UnsupportedPlatform;
    if (try pingDaemon(sock) != null) {
        try stdout.print("blaze daemon: already running ({s})\n", .{sock});
        return 0;
    }
    if (foreground) {
        const store = try std.fs.path.join(tmp, &.{ cache, "items" });
        try Io.Dir.cwd().createDirPath(io, store);
        var done: Io.Event = .unset;
        const daemon = try store_daemon.Daemon.start(gpa, .{ .workspace_dir = dir, .store_dir = store, .socket_path = sock });
        defer daemon.stop();
        // stop wakes and joins its thread. Transfer the worker to a waiter so
        // a remote shutdown can finish first and stop still owns a joinable handle.
        daemon.thread = try std.Thread.spawn(.{}, awaitDaemon, .{ daemon.thread, &done, io });
        done.waitUncancelable(io);
        return 0;
    }
    const exe = try std.process.executablePathAlloc(io, tmp);
    _ = try std.process.spawn(io, .{ .argv = &.{ exe, "daemon", "start", "--foreground", "--dir", dir, "--socket", sock }, .stdin = .ignore, .stdout = .ignore, .stderr = .ignore });
    const start = Io.Clock.Timestamp.now(io, .boot);
    while (elapsedMs(start, .now(io, .boot)) < 2000) {
        try Io.sleep(io, .fromMilliseconds(10), .boot);
        if (try pingDaemon(sock)) |r| {
            try stdout.print("blaze daemon: started ({s}, items={d})\n", .{ sock, r.total_items });
            return 0;
        }
    }
    return diagnose("daemon did not become ready on {s} within 2000 ms", .{sock});
}
test {
    _ = ixtb;
}

// Cargo metadata must agree between compile-time env! and the guest's envp.
// Keep copies of the old values since setenv can invalidate getenv pointers.
const TestEnv = struct {
    const Variable = struct { key: [:0]const u8, value: [:0]const u8, old: ?[:0]const u8 };
    const EnvPtr = ?[*:0]const u8;
    const windows = builtin.os.tag == .windows;
    extern "c" fn setenv(name: [*:0]const u8, value: [*:0]const u8, overwrite: c_int) c_int;
    extern "c" fn unsetenv(name: [*:0]const u8) c_int;
    extern "c" fn _putenv_s(name: [*:0]const u8, value: [*:0]const u8) c_int;

    storage: std.heap.ArenaAllocator.State = .init,
    variables: std.ArrayList(Variable) = .empty,
    outputs: std.ArrayList(Bytes) = .empty,
    temp_dir: ?Bytes = null,
    pending: ?Target.Package = null,
    has_integration_tests: bool = false,
    environ: std.process.Environ = .empty,

    fn change(key: [:0]const u8, value: ?[:0]const u8) !void {
        const rc = if (windows)
            _putenv_s(key.ptr, if (value) |v| v.ptr else "")
        else if (value) |v| setenv(key.ptr, v.ptr, 1) else unsetenv(key.ptr);
        if (rc != 0) return error.CargoEnvironmentFailed;
    }

    fn put(self: *TestEnv, tmp: Allocator, name: Bytes, value: Bytes) !void {
        if (value.len == 0) return;
        if (std.mem.findAny(u8, name, "=\x00") != null or std.mem.findScalar(u8, value, 0) != null)
            return error.InvalidCargoEnvironment;
        const key = try tmp.dupeSentinel(u8, name, 0);
        const v = try tmp.dupeSentinel(u8, value, 0);
        const old = if (std.c.getenv(key.ptr)) |p| try tmp.dupeSentinel(u8, std.mem.span(p), 0) else null;
        try self.variables.ensureUnusedCapacity(tmp, 1);
        try change(key, v);
        self.variables.appendAssumeCapacity(.{ .key = key, .value = v, .old = old });
    }

    fn deinit(self: *TestEnv, gpa: Allocator) void {
        while (self.variables.pop()) |v| change(v.key, v.old) catch |err|
            std.log.err("cannot restore {s}: {s}", .{ v.key, @errorName(err) });
        for (self.outputs.items) |output| Io.Dir.deleteFileAbsolute(cli_io, output) catch |err| {
            if (err != error.FileNotFound) std.log.err("cannot remove {s}: {s}", .{ output, @errorName(err) });
        };
        if (self.temp_dir) |dir| Io.Dir.deleteDirAbsolute(cli_io, dir) catch |err|
            std.log.err("cannot remove {s}: {s}", .{ dir, @errorName(err) });
        self.storage.promote(gpa).deinit();
    }

    fn merged(self: TestEnv, tmp: Allocator, original: []const EnvPtr) ![]const EnvPtr {
        if (!windows and self.variables.items.len == 0) return original;
        var env = try self.environ.createMap(tmp);
        defer env.deinit();
        for (self.variables.items) |v| try env.put(v.key, v.value);
        return (try env.createPosixBlock(tmp, .{})).slice;
    }

    fn init(gpa: Allocator, path: Bytes, environ: std.process.Environ, list: bool) !TestEnv {
        var self: TestEnv = .{ .environ = environ };
        if (valid_store.parseValId(path) != null or !try workspace.pathExists(cli_io, path)) return self;
        errdefer self.deinit(gpa);
        {
            var arena = self.storage.promote(gpa);
            defer self.storage = arena.state;
            const tmp = arena.allocator();
            const full = try Io.Dir.cwd().realPathFileAlloc(cli_io, path, tmp);
            const directory = (try Io.Dir.cwd().statFile(cli_io, full, .{})).kind == .directory;
            var parent: ?Bytes = if (directory) full else std.fs.path.dirname(full);
            var under_tests = false;
            while (parent) |dir| : (parent = std.fs.path.dirname(dir)) {
                under_tests = under_tests or eq(std.fs.path.basename(dir), "tests");
                if (!try workspace.pathExists(cli_io, try std.fs.path.join(tmp, &.{ dir, "Cargo.toml" }))) continue;
                const data = try readManifest(tmp, cli_io, dir);
                try self.put(tmp, "CARGO_MANIFEST_DIR", dir);
                try self.put(tmp, "CARGO_PKG_NAME", data.package.name);
                try self.put(tmp, "CARGO_PKG_VERSION", data.package.version);
                if (list) break;
                const pkg: Target.Package = .{ .dir = dir, .data = data };
                const tests = try std.fs.path.join(tmp, &.{ dir, "tests" });
                self.pending = pkg;
                self.has_integration_tests = under_tests or data.tests.items.len != 0 or
                    (try workspace.pathExists(cli_io, tests) and (try Io.Dir.cwd().statFile(cli_io, tests, .{})).kind == .directory);
                break;
            }
        }
        return self;
    }

    fn discover(self: *TestEnv, gpa: Allocator, ws: *const workspace.Workspace, res: *const resolve.ResolveResult, extra_deps: []const workspace.DepSpec, release: bool) !void {
        const pkg = self.pending orelse return;
        const item_files = res.items.items(.file_id);
        const file_paths = ws.files.items(.path);
        const file_srcs = ws.files.items(.src);
        var need_bins = false;
        for (res.test_items.items) |entry| {
            if (entry.ignored) continue;
            const fi = item_files[entry.item_id];
            const fpath = ws.interner.get(file_paths[fi]);
            if (std.mem.find(u8, file_srcs[fi], "CARGO_BIN_EXE_") != null) {
                need_bins = true;
                break;
            }
            if (self.has_integration_tests and (std.mem.indexOf(u8, fpath, "/tests/") != null or std.mem.indexOf(u8, fpath, "\\tests\\") != null)) {
                need_bins = true;
                break;
            }
        }
        if (!need_bins) return;
        var arena = self.storage.promote(gpa);
        defer self.storage = arena.state;
        try self.binaries(gpa, arena.allocator(), pkg, extra_deps, release);
        self.pending = null;
    }

    fn binaries(self: *TestEnv, gpa: Allocator, tmp: Allocator, pkg: Target.Package, extra_deps: []const workspace.DepSpec, release: bool) !void {
        var bin_deps: std.ArrayList(workspace.DepSpec) = .empty;
        try bin_deps.appendSlice(tmp, extra_deps);
        const lib_src: ?Bytes = if (pkg.data.lib_path) |rel|
            try std.fs.path.join(tmp, &.{ pkg.dir, rel })
        else
            try workspace.implicitSource(tmp, cli_io, pkg.dir, "src/lib");
        if (lib_src) |lib_path| {
            if (try workspace.pathExists(cli_io, lib_path)) {
                const raw_name = pkg.data.lib_name orelse pkg.data.package.name;
                if (raw_name.len != 0) {
                    const lib_name = try tmp.dupe(u8, raw_name);
                    std.mem.replaceScalar(u8, lib_name, '-', '_');
                    const exists = for (bin_deps.items) |d| {
                        if (eq(d.name, lib_name)) break true;
                    } else false;
                    if (!exists) try bin_deps.append(tmp, .{ .name = lib_name, .path = lib_path });
                }
            }
        }
        for (pkg.data.bins.items) |entry| {
            const src = try pkg.binary(tmp, cli_io, entry);
            const name = if (entry.name.len != 0) entry.name else std.fs.path.stem(src);
            try self.buildBin(gpa, tmp, name, src, bin_deps.items, release);
        }
        if (pkg.data.bins.items.len == 0 and pkg.data.package.name.len != 0) {
            if (try workspace.implicitSource(tmp, cli_io, pkg.dir, "src/main")) |src|
                try self.buildBin(gpa, tmp, pkg.data.package.name, src, bin_deps.items, release);
        }
        const base = try std.fs.path.join(tmp, &.{ pkg.dir, "src", "bin" });
        var dir = Io.Dir.openDirAbsolute(cli_io, base, .{ .iterate = true }) catch |err| switch (err) {
            error.FileNotFound => return,
            else => return err,
        };
        defer dir.close(cli_io);
        var it = dir.iterate();
        while (try it.next(cli_io)) |entry| {
            if (entry.kind == .directory or !workspace.isSource(entry.name)) continue;
            const src = try std.fs.path.join(tmp, &.{ base, entry.name });
            try self.buildBin(gpa, tmp, std.fs.path.stem(src), src, bin_deps.items, release);
        }
    }

    fn buildBin(self: *TestEnv, gpa: Allocator, tmp: Allocator, name: Bytes, src: Bytes, bin_deps: []const workspace.DepSpec, release: bool) !void {
        const key = try std.fmt.allocPrint(tmp, "CARGO_BIN_EXE_{s}", .{name});
        for (self.variables.items) |v| if (eq(v.key, key)) return;
        if (self.temp_dir == null) {
            const root = if (windows) workspace.lookupEnv(self.environ, "TEMP") orelse return error.NoTempDirectory else workspace.lookupEnv(self.environ, "TMPDIR") orelse "/tmp";
            var nonce: u128 = undefined;
            cli_io.random(std.mem.asBytes(&nonce));
            const leaf = try std.fmt.allocPrint(tmp, "blaze-test-{x}", .{nonce});
            const dir = try std.fs.path.join(tmp, &.{ try absolute(tmp, cli_io, root), leaf });
            try Io.Dir.createDirAbsolute(cli_io, dir, if (windows) .default_dir else .fromMode(0o700));
            self.temp_dir = dir;
        }
        const leaf = try std.fmt.allocPrint(tmp, "{d}{s}", .{ self.outputs.items.len, if (windows) ".exe" else "" });
        const output = try std.fs.path.join(tmp, &.{ self.temp_dir.?, leaf });
        try self.outputs.append(tmp, output);
        var buf: [512]u8 = undefined;
        var sink = Io.Writer.Discarding.init(&buf);
        const status = try emitBuild(gpa, cli_io, &sink.writer, .{
            .silent = true,
            .target = .{ .positional = src, .quiet = true },
            .build_target = switch (builtin.os.tag) {
                .macos => .aarch64_macos,
                .windows => .x86_64_windows,
                .linux => .x86_64_linux,
                else => return error.UnsupportedHost,
            },
            .out = output,
            .release = release,
            .stats = false,
            .load = .{ .deps = bin_deps, .resolve_cargo_lock = true, .compute_content_hashes = false, .environ = self.environ },
        });
        if (status != 0) return diagnose("could not build test binary '{s}' from '{s}'", .{ name, src });
        try self.put(tmp, key, output);
    }
};
