//! `zblaze` — Sub-20ms Cold Rust-to-Apple-Silicon Native Compiler CLI.
//!
//! Zero C bootstrap, zero LLVM, zero external linker:
//! - `zblaze check <path> [--stats]`
//! - `zblaze run <file.rs> [--stats]`
//! - `zblaze build <file.rs> -o <out> [--sfi] [--stats]`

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

pub fn main(init: std.process.Init) !u8 {
    const gpa = init.gpa;
    const io = init.io;
    const args = try init.minimal.args.toSlice(init.arena.allocator());

    var stdout_buf: [4096]u8 = undefined;
    var stdout_fw: Io.File.Writer = .init(.stdout(), io, &stdout_buf);
    const stdout = &stdout_fw.interface;

    if (args.len < 2) {
        try printUsage(stdout);
        try stdout.flush();
        return 1;
    }

    const cmd = args[1];
    if (std.mem.eql(u8, cmd, "check")) {
        const rc = try cmdCheck(gpa, io, args[2..], stdout);
        try stdout.flush();
        return rc;
    } else if (std.mem.eql(u8, cmd, "run")) {
        const rc = try cmdRun(gpa, io, args[2..], stdout);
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
        std.debug.print("zblaze: unknown command '{s}'\n", .{cmd});
        try printUsage(stdout);
        try stdout.flush();
        return 2;
    }
}

fn printUsage(w: anytype) !void {
    try w.print(
        \\zblaze — native Rust-to-Apple-Silicon compiler (zero C / zero LLVM / zero ld64)
        \\
        \\Usage:
        \\  zblaze check <path> [--dep name=path]... [--test] [--stats]
        \\  zblaze run <file.rs> [--dep name=path]... [--test] [--stats]
        \\  zblaze build <file.rs> -o <out> [--dep name=path]... [--sfi | --sfi=bti] [--test] [--stats]
        \\
    , .{});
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
    var target_path: ?[]const u8 = null;
    var show_stats = false;
    var include_tests = false;
    var deps: std.ArrayListUnmanaged(workspace.DepSpec) = .empty;
    defer deps.deinit(gpa);

    var i: usize = 0;
    while (i < args.len) : (i += 1) {
        const arg = args[i];
        if (std.mem.eql(u8, arg, "--stats")) {
            show_stats = true;
        } else if (std.mem.eql(u8, arg, "--test")) {
            include_tests = true;
        } else if (std.mem.eql(u8, arg, "--dep") and i + 1 < args.len) {
            i += 1;
            const dep = parseDepSpec(args[i]) orelse {
                std.debug.print("zblaze check: invalid --dep '{s}' (expected name=path)\n", .{args[i]});
                return 2;
            };
            try deps.append(gpa, dep);
        } else if (std.mem.startsWith(u8, arg, "--dep=")) {
            const dep = parseDepSpec(arg["--dep=".len..]) orelse {
                std.debug.print("zblaze check: invalid '{s}' (expected --dep=name=path)\n", .{arg});
                return 2;
            };
            try deps.append(gpa, dep);
        } else if (target_path == null) {
            target_path = arg;
        }
    }
    const path = target_path orelse {
        std.debug.print("zblaze check: missing <path>\n", .{});
        return 2;
    };

    const t_start = Io.Clock.Timestamp.now(io, .boot);
    var ws = try workspace.Workspace.loadFromPathWithOptions(gpa, io, path, .{
        .deps = deps.items,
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
            "zblaze check: lex_parse_ms={d:.3} sema_ms={d:.3} total_ms={d:.3} crates={d} files={d} items={d} fns={d} sysroot_crates={d} errors={d}\n",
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
    } else {
        try stdout.print(
            "ok ({d} files, {d} items, {d} fns, {d} errors)\n",
            .{ ws.files.len, res.items.len, ws.totalFns(), total_errors },
        );
    }

    return if (total_errors == 0) 0 else 1;
}

fn cmdRun(gpa: Allocator, io: Io, args: []const []const u8, stdout: anytype) !u8 {
    var target_path: ?[]const u8 = null;
    var show_stats = false;
    var include_tests = false;
    var deps: std.ArrayListUnmanaged(workspace.DepSpec) = .empty;
    defer deps.deinit(gpa);

    var i: usize = 0;
    while (i < args.len) : (i += 1) {
        const arg = args[i];
        if (std.mem.eql(u8, arg, "--stats")) {
            show_stats = true;
        } else if (std.mem.eql(u8, arg, "--test")) {
            include_tests = true;
        } else if (std.mem.eql(u8, arg, "--dep") and i + 1 < args.len) {
            i += 1;
            const dep = parseDepSpec(args[i]) orelse {
                std.debug.print("zblaze run: invalid --dep '{s}' (expected name=path)\n", .{args[i]});
                return 2;
            };
            try deps.append(gpa, dep);
        } else if (std.mem.startsWith(u8, arg, "--dep=")) {
            const dep = parseDepSpec(arg["--dep=".len..]) orelse {
                std.debug.print("zblaze run: invalid '{s}' (expected --dep=name=path)\n", .{arg});
                return 2;
            };
            try deps.append(gpa, dep);
        } else if (target_path == null) {
            target_path = arg;
        }
    }
    const path = target_path orelse {
        std.debug.print("zblaze run: missing <file.rs>\n", .{});
        return 2;
    };

    const t0 = Io.Clock.Timestamp.now(io, .boot);
    var ws = try workspace.Workspace.loadFromPathWithOptions(gpa, io, path, .{
        .deps = deps.items,
        .include_tests = include_tests,
    });
    defer ws.deinit(gpa);
    const t1 = Io.Clock.Timestamp.now(io, .boot);

    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var tctx = try typeck.checkWorkspace(gpa, &ws, &res);
    defer tctx.deinit(gpa);
    const t2 = Io.Clock.Timestamp.now(io, .boot);

    var lowered = try lower.lowerWorkspace(gpa, &ws, &res, &tctx, .{ .mode = .native, .emit_macho_entry = false });
    defer lowered.deinit(gpa);
    const t3 = Io.Clock.Timestamp.now(io, .boot);

    try opt.validateModule(gpa, &lowered.module);
    _ = try opt.optimizeModule(gpa, &lowered.module);
    try opt.validateModule(gpa, &lowered.module);
    const t4 = Io.Clock.Timestamp.now(io, .boot);

    var compiled = try aarch64.compileModule(gpa, &lowered.module, .native);
    defer compiled.deinit(gpa);
    const t5 = Io.Clock.Timestamp.now(io, .boot);

    const main_id = lowered.main_fn orelse {
        std.debug.print("zblaze run: no `fn main` found in {s}\n", .{path});
        return 1;
    };

    var arena = try jit.JitArena.load(gpa, &compiled);
    defer arena.deinit();
    const t6 = Io.Clock.Timestamp.now(io, .boot);

    const main_abi = lowered.fn_abis.items[main_id];
    const expected_params: u8 = if (main_abi.has_sret) 1 else 0;
    if (main_abi.ssa_param_count != expected_params) {
        std.debug.print("zblaze run: `fn main` must take 0 parameters\n", .{});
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
            "zblaze run: result={d} lex_parse_ms={d:.3} sema_ms={d:.3} lower_ms={d:.3} opt_ms={d:.3} codegen_ms={d:.3} jit_ms={d:.3} exec_ms={d:.3} total_ms={d:.3} sysroot_crates={d} code_words={d}\n",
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

fn cmdBuild(gpa: Allocator, io: Io, args: []const []const u8, stdout: anytype) !u8 {
    var target_path: ?[]const u8 = null;
    var out_path_opt: ?[]const u8 = null;
    var sfi_mode = false;
    var sfi_bti = false;
    var show_stats = false;
    var include_tests = false;
    var deps: std.ArrayListUnmanaged(workspace.DepSpec) = .empty;
    defer deps.deinit(gpa);

    var i: usize = 0;
    while (i < args.len) : (i += 1) {
        const arg = args[i];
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
                std.debug.print("zblaze build: invalid --dep '{s}' (expected name=path)\n", .{args[i]});
                return 2;
            };
            try deps.append(gpa, dep);
        } else if (std.mem.startsWith(u8, arg, "--dep=")) {
            const dep = parseDepSpec(arg["--dep=".len..]) orelse {
                std.debug.print("zblaze build: invalid '{s}' (expected --dep=name=path)\n", .{arg});
                return 2;
            };
            try deps.append(gpa, dep);
        } else if (std.mem.eql(u8, arg, "-o") and i + 1 < args.len) {
            i += 1;
            out_path_opt = args[i];
        } else if (target_path == null) {
            target_path = arg;
        }
    }

    const path = target_path orelse {
        std.debug.print("zblaze build: missing <file.rs>\n", .{});
        return 2;
    };
    const out_raw = out_path_opt orelse {
        std.debug.print("zblaze build: missing -o <out>\n", .{});
        return 2;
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
            std.debug.print("zblaze build: no `fn main` found in {s}\n", .{path});
            return 1;
        };
        const ident = std.fs.path.basename(abs_out);
        try macho.writeExecutableFile(gpa, io, abs_out, &compiled, entry_id, ident);
    }
    const t6 = Io.Clock.Timestamp.now(io, .boot);

    if (show_stats) {
        try stdout.print(
            "zblaze build: mode={s} out={s} lex_parse_ms={d:.3} sema_ms={d:.3} lower_ms={d:.3} opt_ms={d:.3} codegen_ms={d:.3} emit_ms={d:.3} total_ms={d:.3} sysroot_crates={d} code_words={d}\n",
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
