//! `blaze` — Sub-20ms Cold Rust-to-Apple-Silicon Native Compiler CLI.
//!
//! Zero C bootstrap, zero LLVM, zero external linker:
//! - `blaze test [path|target] [-p <pkg> | --package <pkg>] [--bin <name>] [--filter <pat>] [--stats]`
//! - `blaze check [path|target] [-p <pkg> | --package <pkg>] [--bin <name>] [--stats]`
//! - `blaze run [path|target] [-p <pkg> | --package <pkg>] [--bin <name>] [--stats] [-- <args>...]`
//! - `blaze build [path|target] [-p <pkg> | --package <pkg>] [--bin <name>] -o <out> [--sfi] [--stats]`

const std = @import("std");
const Allocator = std.mem.Allocator;
const Io = std.Io;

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
pub const opt = @import("ir/opt.zig");
pub const aarch64 = @import("codegen/aarch64.zig");
pub const jit = @import("codegen/jit.zig");
pub const macho = @import("codegen/macho.zig");

pub fn main(init: std.process.Init) u8 {
    return dispatch(init) catch |err| {
        if (err != error.Diagnosed) {
            const message = switch (err) {
                error.FileNotFound => "source file or manifest not found",
                error.AccessDenied => "permission denied while accessing project files",
                error.OutOfMemory => "out of memory",
                else => @errorName(err),
            };
            std.debug.print("blaze: error: {s}\n", .{message});
        }
        return 1;
    };
}

fn dispatch(init: std.process.Init) !u8 {
    const gpa = init.gpa;
    const io = init.io;
    const args = try init.minimal.args.toSlice(init.arena.allocator());

    var stdout_buf: [4096]u8 = undefined;
    var stdout_fw: Io.File.Writer = .init(.stdout(), io, &stdout_buf);
    const stdout = &stdout_fw.interface;

    if (args.len < 2) {
        return diagnose("missing command, see blaze --help", .{});
    }

    const cmd = args[1];
    if (std.mem.eql(u8, cmd, "check")) {
        const rc = try cmdCheck(gpa, io, args[2..], stdout);
        try stdout.flush();
        return rc;
    } else if (std.mem.eql(u8, cmd, "run") or std.mem.eql(u8, cmd, "test")) {
        const rc = try cmdRun(gpa, io, args[2..], stdout, std.mem.eql(u8, cmd, "test"));
        try stdout.flush();
        return rc;
    } else if (std.mem.eql(u8, cmd, "build")) {
        const rc = try cmdBuild(gpa, io, args[2..], stdout);
        try stdout.flush();
        return rc;
    } else if (std.mem.eql(u8, cmd, "--help") or std.mem.eql(u8, cmd, "-h") or std.mem.eql(u8, cmd, "help")) {
        try printUsage(stdout);
        try stdout.flush();
        return 0;
    } else {
        return diagnose("unknown command '{s}', see blaze --help", .{cmd});
    }
}

fn printUsage(w: anytype) !void {
    try w.print(
        \\blaze — native Rust-to-Apple-Silicon compiler (zero C / zero LLVM / zero ld64)
        \\
        \\Usage:
        \\  blaze check [path|target] [-p <pkg> | --package <pkg>] [--bin <name>] [--dep name=path]... [--test] [--jobs <N> | -j <N>] [--stats]
        \\  blaze test [path|target] [-p <pkg> | --package <pkg>] [--bin <name>] [--dep name=path]... [--filter <pat>] [--jobs <N> | -j <N>] [--stats]
        \\  blaze run [path|target] [-p <pkg> | --package <pkg>] [--bin <name>] [--dep name=path]... [--test] [--jobs <N> | -j <N>] [--stats] [-- <args>...]
        \\  blaze build [path|target] [-p <pkg> | --package <pkg>] [--bin <name>] -o <out> [--dep name=path]... [--sfi | --sfi=bti] [--test] [--jobs <N> | -j <N>] [--stats]
        \\
    , .{});
}

fn diagnose(comptime fmt: []const u8, values: anytype) error{Diagnosed} {
    std.debug.print("blaze: error: " ++ fmt ++ "\n", values);
    return error.Diagnosed;
}

fn exists(io: Io, path: []const u8) !bool {
    Io.Dir.cwd().access(io, path, .{}) catch |err| switch (err) {
        error.FileNotFound => return false,
        else => return err,
    };
    return true;
}

fn readManifest(tmp: Allocator, io: Io, dir: []const u8) !manifest.Manifest {
    const path = try std.fs.path.join(tmp, &.{ dir, "Cargo.toml" });
    const src = Io.Dir.cwd().readFileAlloc(io, path, tmp, .limited(32 * 1024 * 1024)) catch |err|
        return diagnose("cannot read '{s}' ({s})", .{ path, @errorName(err) });
    return manifest.parse(tmp, src);
}

const Target = struct {
    positional: ?[]const u8 = null,
    pkg: ?[]const u8 = null,
    bin: ?[]const u8 = null,

    fn option(self: *Target, args: []const []const u8, i: *usize) !bool {
        const arg = args[i.*];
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
                0 => self.dir,
                1 => try self.binary(tmp, io, self.data.bins.items[0]),
                else => return diagnose("multiple binaries in '{s}', select one with --bin <name>", .{self.dir}),
            };
        }

        fn binary(self: Package, tmp: Allocator, io: Io, entry: manifest.TargetEntry) ![]const u8 {
            if (entry.path) |rel| return std.fs.path.join(tmp, &.{ self.dir, rel });
            if (std.mem.eql(u8, entry.name, self.data.package.name)) {
                const main_path = try std.fs.path.join(tmp, &.{ self.dir, "src/main.rs" });
                if (try exists(io, main_path)) return main_path;
            }
            const flat = try std.fmt.allocPrint(tmp, "{s}/src/bin/{s}.rs", .{ self.dir, entry.name });
            if (try exists(io, flat)) return flat;
            return std.fs.path.join(tmp, &.{ self.dir, "src/bin", entry.name, "main.rs" });
        }
    };

    fn selectPath(self: Target, tmp: Allocator, io: Io, executable: bool) ![]const u8 {
        var base: []const u8 = ".";
        var name: ?[]const u8 = null;
        if (self.positional) |arg| {
            if (try exists(io, arg)) {
                if (self.pkg == null and self.bin == null) return arg;
                base = arg;
            } else {
                name = arg;
            }
        }
        const cargo = try std.fs.path.join(tmp, &.{ base, "Cargo.toml" });
        if (!try exists(io, cargo)) {
            if (name) |arg| return diagnose("path '{s}' does not exist and no Cargo.toml was found", .{arg});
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
            std.debug.print("blaze: error: missing --jobs value\n", .{});
            return error.InvalidJobs;
        }
        break :blk args[i.*];
    } else return false;
    jobs.* = std.fmt.parseInt(u32, value, 10) catch {
        std.debug.print("blaze: error: invalid --jobs '{s}'\n", .{value});
        return error.InvalidJobs;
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

fn cmdCheck(gpa: Allocator, io: Io, args: []const []const u8, stdout: anytype) !u8 {
    var scratch = std.heap.ArenaAllocator.init(gpa);
    defer scratch.deinit();
    var target: Target = .{};
    var jobs: u32 = 0;
    var show_stats = false;
    var include_tests = false;
    var deps: std.ArrayListUnmanaged(workspace.DepSpec) = .empty;
    defer deps.deinit(gpa);

    var i: usize = 0;
    while (i < args.len) : (i += 1) {
        const arg = args[i];
        if (try target.option(args, &i)) continue;
        if (tryJobs(args, &i, &jobs) catch return 1) continue;

        if (std.mem.eql(u8, arg, "--stats")) {
            show_stats = true;
        } else if (std.mem.eql(u8, arg, "--test")) {
            include_tests = true;
        } else if (std.mem.eql(u8, arg, "--dep") and i + 1 < args.len) {
            i += 1;
            const dep = parseDepSpec(args[i]) orelse {
                std.debug.print("blaze: error: invalid --dep '{s}' (expected name=path)\n", .{args[i]});
                return 1;
            };
            try deps.append(gpa, dep);
        } else if (std.mem.startsWith(u8, arg, "--dep=")) {
            const dep = parseDepSpec(arg["--dep=".len..]) orelse {
                std.debug.print("blaze: error: invalid '{s}' (expected --dep=name=path)\n", .{arg});
                return 1;
            };
            try deps.append(gpa, dep);
        } else if (target.positional != null or std.mem.startsWith(u8, arg, "-")) {
            return diagnose("unexpected argument '{s}'", .{arg});
        } else {
            target.positional = arg;
        }
    }
    const path = try target.selectPath(scratch.allocator(), io, false);

    const t_start = Io.Clock.Timestamp.now(io, .boot);
    var ws = try workspace.Workspace.loadFromPathWithOptions(gpa, io, path, .{
        .deps = deps.items,
        .jobs = jobs,
        .include_tests = include_tests,
    });
    defer ws.deinit(gpa);
    const t_lex_parse = Io.Clock.Timestamp.now(io, .boot);

    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);

    var tctx = try typeck.checkWorkspace(gpa, &ws, &res);
    defer tctx.deinit(gpa);
    const t_sema = Io.Clock.Timestamp.now(io, .boot);

    const total_errors = ws.totalParseErrors() + ws.totalInvalidTokens() + res.error_count + tctx.error_count;

    if (show_stats) {
        try stdout.print(
            "blaze check: lex_parse_ms={d:.3} sema_ms={d:.3} total_ms={d:.3} crates={d} files={d} items={d} fns={d} sysroot_crates={d} errors={d}\n",
            .{
                elapsedMs(t_start, t_lex_parse),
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
    } else if (total_errors == 0) {
        try stdout.print(
            "ok ({d} files, {d} items, {d} fns, {d} errors)\n",
            .{ ws.files.len, res.items.len, ws.totalFns(), total_errors },
        );
    }

    if (total_errors != 0) {
        std.debug.print("blaze: error: check failed for '{s}' with {d} errors\n", .{ path, total_errors });
        return 1;
    }
    return 0;
}

fn cmdRun(gpa: Allocator, io: Io, args: []const []const u8, stdout: anytype, test_mode: bool) !u8 {
    var filter: ?[]const u8 = null;
    var scratch = std.heap.ArenaAllocator.init(gpa);
    defer scratch.deinit();
    var guest: []const []const u8 = &.{};
    var target: Target = .{};
    var jobs: u32 = 0;
    var show_stats = false;
    var include_tests = test_mode;
    var deps: std.ArrayListUnmanaged(workspace.DepSpec) = .empty;
    defer deps.deinit(gpa);

    var i: usize = 0;
    while (i < args.len) : (i += 1) {
        const arg = args[i];
        if (!test_mode and std.mem.eql(u8, arg, "--")) {
            guest = args[i + 1 ..];
            break;
        }
        if (try target.option(args, &i)) continue;
        if (tryJobs(args, &i, &jobs) catch return 1) continue;

        if (std.mem.eql(u8, arg, "--stats")) {
            show_stats = true;
        } else if (std.mem.eql(u8, arg, "--test")) {
            include_tests = true;
        } else if (std.mem.eql(u8, arg, "--dep") and i + 1 < args.len) {
            i += 1;
            const dep = parseDepSpec(args[i]) orelse {
                std.debug.print("blaze: error: invalid --dep '{s}' (expected name=path)\n", .{args[i]});
                return 1;
            };
            try deps.append(gpa, dep);
        } else if (std.mem.startsWith(u8, arg, "--dep=")) {
            const dep = parseDepSpec(arg["--dep=".len..]) orelse {
                std.debug.print("blaze: error: invalid '{s}' (expected --dep=name=path)\n", .{arg});
                return 1;
            };
            try deps.append(gpa, dep);
        } else if (test_mode and std.mem.eql(u8, arg, "--filter") and i + 1 < args.len) {
            i += 1;
            filter = args[i];
        } else if (test_mode and std.mem.startsWith(u8, arg, "--filter=")) {
            filter = arg[9..];
        } else if (std.mem.startsWith(u8, arg, "-")) {
            std.debug.print("blaze: error: unexpected or incomplete option '{s}'\n", .{arg});
            return 1;
        } else if (target.positional != null and test_mode and filter == null) {
            filter = arg;
        } else if (target.positional != null) {
            std.debug.print("blaze: error: unexpected argument '{s}'\n", .{arg});
            return 1;
        } else {
            target.positional = arg;
        }
    }
    const path = try target.selectPath(scratch.allocator(), io, !test_mode);

    const t0 = Io.Clock.Timestamp.now(io, .boot);
    var ws = try workspace.Workspace.loadFromPathWithOptions(gpa, io, path, .{
        .deps = deps.items,
        .jobs = jobs,
        .include_tests = include_tests,
    });
    defer ws.deinit(gpa);
    const t1 = Io.Clock.Timestamp.now(io, .boot);

    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var tctx = try typeck.checkWorkspace(gpa, &ws, &res);
    defer tctx.deinit(gpa);
    const t2 = Io.Clock.Timestamp.now(io, .boot);

    // A file target owns crate zero. Its Cargo dependencies provide symbols,
    // but their private test suites are not part of this invocation.
    if (test_mode and std.mem.endsWith(u8, path, ".rs")) {
        var kept: usize = 0;
        for (res.test_items.items) |entry| {
            const file = res.items.items(.file_id)[entry.item_id];
            if (ws.files.items(.crate_id)[file] != 0) {
                gpa.free(entry.qualified_name);
                continue;
            }
            res.test_items.items[kept] = entry;
            kept += 1;
        }
        res.test_items.items.len = kept;
    }
    var lowered = try lower.lowerWorkspace(gpa, &ws, &res, &tctx, .{
        .mode = .native,
        .emit_macho_entry = false,
        .test_mode = test_mode,
        .test_filter = filter,
        .test_panic_addr = if (test_mode) @intFromPtr(&jit.blazeTestPanicUnwind) else 0,
        .print_error = true,
    });
    defer lowered.deinit(gpa);
    const t3 = Io.Clock.Timestamp.now(io, .boot);

    var ignored: usize = 0;
    if (test_mode) {
        // Ignored tests have no lowered body.
        for (res.test_items.items) |entry| {
            if (!entry.ignored) continue;
            if (filter) |pat| if (std.mem.indexOf(u8, entry.qualified_name, pat) == null) continue;
            try stdout.print("test {s} ... ignored\n", .{entry.qualified_name});
            ignored += 1;
        }
        if (lowered.test_fns.items.len == 0) {
            const end = Io.Clock.Timestamp.now(io, .boot);
            return testReport(stdout, show_stats, 0, 0, ignored, 0, .{ t0, t1, t2, t3, t3, t3, t3, end });
        }
    }
    try opt.validateModule(gpa, &lowered.module);
    _ = try opt.optimizeModule(gpa, &lowered.module);
    try opt.validateModule(gpa, &lowered.module);
    const t4 = Io.Clock.Timestamp.now(io, .boot);

    var compiled = try aarch64.compileModule(gpa, &lowered.module, .native);
    defer compiled.deinit(gpa);
    const t5 = Io.Clock.Timestamp.now(io, .boot);

    var arena = try jit.JitArena.load(gpa, &compiled);
    defer arena.deinit();
    const t6 = Io.Clock.Timestamp.now(io, .boot);

    if (test_mode) {
        var passed: usize = 0;
        var failed: usize = 0;
        for (lowered.test_fns.items) |entry| {
            if (entry.ignored) {
                ignored += 1;
                try stdout.print("test {s} ... ignored\n", .{entry.name});
                continue;
            }
            const outcome = try arena.callTest(entry.fn_id);
            const ok = if (entry.should_panic) outcome == .panicked else outcome == .passed;
            if (ok) passed += 1 else failed += 1;
            try stdout.print("test {s} ... {s}\n", .{ entry.name, if (ok) "ok" else "FAILED" });
        }
        return testReport(stdout, show_stats, passed, failed, ignored, compiled.code_words, .{ t0, t1, t2, t3, t4, t5, t6, Io.Clock.Timestamp.now(io, .boot) });
    }
    // Mirror the Darwin entry point's argc/argv globals for std::env::args.
    const tmp = scratch.allocator();
    const argv = try tmp.alloc(?[*:0]const u8, guest.len + 2);
    argv[0] = (try tmp.dupeSentinel(u8, path, 0)).ptr;
    for (guest, 1..) |arg, index| argv[index] = (try tmp.dupeSentinel(u8, arg, 0)).ptr;
    argv[guest.len + 1] = null;
    std.mem.writeInt(u64, arena.globals[0..8], guest.len + 1, .little);
    std.mem.writeInt(u64, arena.globals[8..16], @intFromPtr(argv.ptr), .little);

    const main_id = lowered.main_fn orelse {
        std.debug.print("blaze: error: no `fn main` found in {s}\n", .{path});
        return 1;
    };

    const main_abi = lowered.fn_abis.items[main_id];
    const expected_params: u8 = if (main_abi.has_sret) 1 else 0;
    if (main_abi.ssa_param_count != expected_params) {
        std.debug.print("blaze: error: `fn main` must take 0 parameters\n", .{});
        return 1;
    }
    const result: u64 = if (main_abi.has_sret) blk: {
        const layout = tctx.layoutOf(main_abi.ret_ty);
        const sret_buf = try gpa.alloc(u8, @max(layout.size, 8));
        defer gpa.free(sret_buf);
        const f = try arena.getFn(*const fn (*anyopaque) callconv(.c) void, main_id);
        f(sret_buf.ptr);
        break :blk 0;
    } else if (main_abi.ssa_ret_type == .void) blk: {
        const f = try arena.getFn(*const fn () callconv(.c) void, main_id);
        f();
        break :blk 0;
    } else try arena.call0(main_id);
    const t7 = Io.Clock.Timestamp.now(io, .boot);

    if (show_stats) {
        try stdout.print(
            "blaze run: result={d} lex_parse_ms={d:.3} sema_ms={d:.3} lower_ms={d:.3} opt_ms={d:.3} codegen_ms={d:.3} jit_ms={d:.3} exec_ms={d:.3} total_ms={d:.3} sysroot_crates={d} code_words={d}\n",
            .{
                result,
                elapsedMs(t0, t1),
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

fn testReport(stdout: anytype, show_stats: bool, passed: usize, failed: usize, ignored: usize, code_words: usize, t: [8]Io.Clock.Timestamp) !u8 {
    const total = elapsedMs(t[0], t[7]);
    try stdout.print("test result: {s}. {d} passed; {d} failed", .{ if (failed == 0) "ok" else "FAILED", passed, failed });
    if (ignored != 0) try stdout.print("; {d} ignored", .{ignored});
    try stdout.print(" ({d:.2} ms)\n", .{total});
    if (show_stats) try stdout.print("blaze test: lex_parse_ms={d:.3} sema_ms={d:.3} lower_ms={d:.3} opt_ms={d:.3} codegen_ms={d:.3} jit_ms={d:.3} exec_ms={d:.3} total_ms={d:.3} code_words={d}\n", .{ elapsedMs(t[0], t[1]), elapsedMs(t[1], t[2]), elapsedMs(t[2], t[3]), elapsedMs(t[3], t[4]), elapsedMs(t[4], t[5]), elapsedMs(t[5], t[6]), elapsedMs(t[6], t[7]), total, code_words });
    return if (failed == 0) 0 else 1;
}

fn cmdBuild(gpa: Allocator, io: Io, args: []const []const u8, stdout: anytype) !u8 {
    var scratch = std.heap.ArenaAllocator.init(gpa);
    defer scratch.deinit();
    var target: Target = .{};
    var out_path_opt: ?[]const u8 = null;
    var sfi_mode = false;
    var sfi_bti = false;
    var jobs: u32 = 0;
    var show_stats = false;
    var include_tests = false;
    var deps: std.ArrayListUnmanaged(workspace.DepSpec) = .empty;
    defer deps.deinit(gpa);

    var i: usize = 0;
    while (i < args.len) : (i += 1) {
        const arg = args[i];
        if (try target.option(args, &i)) continue;
        if (tryJobs(args, &i, &jobs) catch return 1) continue;

        if (std.mem.eql(u8, arg, "--sfi") or std.mem.eql(u8, arg, "--sfi=guard4g")) {
            sfi_mode = true;
            sfi_bti = false;
        } else if (std.mem.eql(u8, arg, "--sfi=bti")) {
            sfi_mode = true;
            sfi_bti = true;
        } else if (std.mem.eql(u8, arg, "--stats")) {
            show_stats = true;
        } else if (std.mem.eql(u8, arg, "--test")) {
            include_tests = true;
        } else if (std.mem.eql(u8, arg, "--dep") and i + 1 < args.len) {
            i += 1;
            const dep = parseDepSpec(args[i]) orelse {
                std.debug.print("blaze: error: invalid --dep '{s}' (expected name=path)\n", .{args[i]});
                return 1;
            };
            try deps.append(gpa, dep);
        } else if (std.mem.startsWith(u8, arg, "--dep=")) {
            const dep = parseDepSpec(arg["--dep=".len..]) orelse {
                std.debug.print("blaze: error: invalid '{s}' (expected --dep=name=path)\n", .{arg});
                return 1;
            };
            try deps.append(gpa, dep);
        } else if (std.mem.eql(u8, arg, "-o") and i + 1 < args.len) {
            i += 1;
            out_path_opt = args[i];
        } else if (target.positional != null or std.mem.startsWith(u8, arg, "-")) {
            return diagnose("unexpected argument '{s}'", .{arg});
        } else {
            target.positional = arg;
        }
    }

    const path = try target.selectPath(scratch.allocator(), io, true);
    const out_raw = out_path_opt orelse {
        std.debug.print("blaze: error: missing -o <out>\n", .{});
        return 1;
    };

    const abs_out = if (std.fs.path.isAbsolute(out_raw))
        try gpa.dupe(u8, out_raw)
    else blk: {
        const cwd = try std.process.currentPathAlloc(io, gpa);
        defer gpa.free(cwd);
        break :blk try std.fs.path.join(gpa, &.{ cwd, out_raw });
    };
    defer gpa.free(abs_out);

    const t0 = Io.Clock.Timestamp.now(io, .boot);
    var ws = try workspace.Workspace.loadFromPathWithOptions(gpa, io, path, .{
        .deps = deps.items,
        .jobs = jobs,
        .include_tests = include_tests,
    });
    defer ws.deinit(gpa);
    const t1 = Io.Clock.Timestamp.now(io, .boot);

    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var tctx = try typeck.checkWorkspace(gpa, &ws, &res);
    defer tctx.deinit(gpa);
    const t2 = Io.Clock.Timestamp.now(io, .boot);

    var lowered = try lower.lowerWorkspace(gpa, &ws, &res, &tctx, .{
        .mode = if (sfi_mode) .sfi else .native,
        .emit_macho_entry = !sfi_mode,
        .print_error = true,
    });
    defer lowered.deinit(gpa);
    const t3 = Io.Clock.Timestamp.now(io, .boot);

    try opt.validateModule(gpa, &lowered.module);
    _ = try opt.optimizeModule(gpa, &lowered.module);
    try opt.validateModule(gpa, &lowered.module);
    const t4 = Io.Clock.Timestamp.now(io, .boot);

    const cg_mode: aarch64.CodegenMode = if (!sfi_mode)
        .native
    else if (sfi_bti)
        .sfi_aarch64_v1
    else
        .sc_sfi_guard4g;
    var compiled = try aarch64.compileModule(gpa, &lowered.module, cg_mode);
    defer compiled.deinit(gpa);
    const t5 = Io.Clock.Timestamp.now(io, .boot);

    if (sfi_mode) {
        // Emit raw verified ARM64 SFI machine code bytes.
        const f = try Io.Dir.createFileAbsolute(io, abs_out, .{});
        defer f.close(io);
        try f.writeStreamingAll(io, compiled.asBytes());
    } else {
        const entry_id = lowered.entry_fn orelse {
            std.debug.print("blaze: error: no `fn main` found in {s}\n", .{path});
            return 1;
        };
        const ident = std.fs.path.basename(abs_out);
        try macho.writeExecutableFile(gpa, io, abs_out, &compiled, entry_id, ident);
    }
    const t6 = Io.Clock.Timestamp.now(io, .boot);

    if (show_stats) {
        try stdout.print(
            "blaze build: mode={s} out={s} lex_parse_ms={d:.3} sema_ms={d:.3} lower_ms={d:.3} opt_ms={d:.3} codegen_ms={d:.3} emit_ms={d:.3} total_ms={d:.3} sysroot_crates={d} code_words={d}\n",
            .{
                if (!sfi_mode) "macho_arm64" else if (sfi_bti) "sfi_aarch64_v1" else "sc_sfi_guard4g",
                abs_out,
                elapsedMs(t0, t1),
                elapsedMs(t1, t2),
                elapsedMs(t2, t3),
                elapsedMs(t3, t4),
                elapsedMs(t4, t5),
                elapsedMs(t5, t6),
                elapsedMs(t0, t6),
                ws.sysrootCrateCount(),
                compiled.code_words,
            },
        );
    }

    return 0;
}
