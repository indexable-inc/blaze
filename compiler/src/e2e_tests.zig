//! Shared native execution, image verification and upstream test runner.
const std = @import("std");
const testing = std.testing;
const Io = std.Io;

const workspace = @import("sema/workspace/mod.zig");
const resolve = @import("sema/resolve/mod.zig");
const typeck = @import("sema/typeck.zig");
const lower = @import("sema/lower.zig");
const opt = @import("ir/opt.zig");
const aarch64 = @import("codegen/aarch64.zig");
const jit = @import("codegen/jit.zig");
const macho = @import("codegen/macho.zig");

pub const ripgrep_root = @import("fixtures").ripgrep_root;

/// The JIT executes AArch64 instructions directly on the test host.
pub fn requireArmJit() error{SkipZigTest}!void {
    if (!jit.arm_host) return error.SkipZigTest;
}

/// Linux arm64 can execute native arithmetic, but SVC #0x80 in an
/// emitted image uses Darwin's syscall numbers and register convention.
pub fn requireArmImage(image: *const aarch64.CompiledModule) error{SkipZigTest}!void {
    try requireArmJit();
    if (comptime @import("builtin").os.tag == .linux) {
        if (std.mem.indexOfScalar(u32, image.words.items[0..image.code_words], aarch64.enc.svc(0x80)) != null)
            return error.SkipZigTest;
    }
}

/// Signed ARM64 Mach-O execution and writable MAP_JIT slabs require Apple silicon.
pub fn requireAppleSilicon() error{SkipZigTest}!void {
    if (!@import("codegen/executable_memory.zig").live) return error.SkipZigTest;
}

pub inline fn elapsedMs(t0: Io.Clock.Timestamp, t1: Io.Clock.Timestamp) f64 {
    const ns: i96 = @max(@as(i96, 1), t0.durationTo(t1).raw.nanoseconds);
    return @as(f64, @floatFromInt(ns)) / @as(f64, std.time.ns_per_ms);
}

const CompiledRunResult = struct {
    sysroot_crates: u32,
    cold_ms: f64,
    code_words: u32,
};

pub fn compileRunAndVerifyMachO(
    gpa: std.mem.Allocator,
    io: Io,
    crate_name: []const u8,
    rust_src: []const u8,
    macho_path: []const u8,
    expected_exit: u8,
) !CompiledRunResult {
    try requireAppleSilicon();
    const t0 = Io.Clock.Timestamp.now(io, .boot);

    var ws = try workspace.Workspace.loadFromSource(gpa, crate_name, rust_src);
    defer ws.deinit(gpa);
    try testing.expectEqual(@as(u32, 0), ws.totalParseErrors());
    try testing.expectEqual(@as(u32, 0), ws.totalInvalidTokens());

    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    try testing.expectEqual(@as(u32, 0), res.error_count);

    var tctx = try typeck.checkWorkspace(gpa, &ws, &res);
    defer tctx.deinit(gpa);

    // 1. Live MAP_JIT execution of `main()`
    var lowered_jit = try lower.lowerWorkspace(gpa, &ws, &res, &tctx, .{
        .mode = .native,
        .emit_macho_entry = false,
    });
    defer lowered_jit.deinit(gpa);

    var compiled_jit = try compileNative(gpa, &lowered_jit.module);
    defer compiled_jit.deinit(gpa);

    try requireArmImage(&compiled_jit);
    var arena = try jit.JitArena.loadNamed(gpa, &compiled_jit, &lowered_jit.module);
    defer arena.deinit();
    const jit_ret = try arena.call0(lowered_jit.main_fn.?);
    const t1 = Io.Clock.Timestamp.now(io, .boot);

    // 2. Standalone signed Mach-O executable + `codesign --verify --strict` + live execution!
    var lowered_bin = try lower.lowerWorkspace(gpa, &ws, &res, &tctx, .{
        .mode = .native,
        .emit_macho_entry = true,
    });
    defer lowered_bin.deinit(gpa);

    var compiled_bin = try compileNative(gpa, &lowered_bin.module);
    defer compiled_bin.deinit(gpa);

    try macho.writeExecutableFile(gpa, io, macho_path, &compiled_bin, lowered_bin.entry_fn.?, crate_name);
    defer Io.Dir.deleteFileAbsolute(io, macho_path) catch {};

    try checkSignature(macho_path);
    try checkExit(&.{macho_path}, expected_exit);
    try testing.expectEqual(@as(u64, expected_exit), jit_ret);

    return .{
        .sysroot_crates = ws.sysrootCrateCount(),
        .cold_ms = elapsedMs(t0, t1),
        .code_words = compiled_jit.code_words,
    };
}

pub fn checkExit(argv: []const []const u8, expected: u8) !void {
    const gpa = testing.allocator;
    const result = try std.process.run(gpa, testing.io, .{ .argv = argv });
    defer gpa.free(result.stdout);
    defer gpa.free(result.stderr);
    errdefer std.debug.print("{s} failed: stdout={s} stderr={s}\n", .{ argv[0], result.stdout, result.stderr });
    try testing.expectEqual(std.process.Child.Term{ .exited = expected }, result.term);
}

pub fn checkSignature(path: []const u8) !void {
    try checkExit(&.{ "codesign", "--verify", "--strict", path }, 0);
}

pub fn verifyImage(path: []const u8, expected: u8) !void {
    try checkExit(&.{ "/usr/bin/codesign", "--verify", "--strict", path }, 0);
    try checkExit(&.{path}, expected);
}

pub fn compileNative(gpa: std.mem.Allocator, module: *@import("ir/ssa/mod.zig").Module) !aarch64.CompiledModule {
    try opt.validateModule(gpa, module);
    _ = try opt.optimizeModule(gpa, module);
    try opt.validateModule(gpa, module);
    return aarch64.compileModule(gpa, module, .native);
}

pub fn runUpstreamTests(ws: *workspace.Workspace, filter: ?[]const u8) !struct { passed: usize, lines: usize, caught: bool } {
    const gpa = testing.allocator;
    var res = try resolve.resolveWorkspace(gpa, ws);
    defer res.deinit(gpa);
    var tc = try typeck.checkWorkspace(gpa, ws, &res);
    defer tc.deinit(gpa);
    var lowered = try lower.lowerWorkspace(gpa, ws, &res, &tc, .{
        .mode = .native,
        .emit_macho_entry = false,
        .test_mode = true,
        .test_filter = filter,
        .test_panic_addr = @intFromPtr(&jit.blazeTestPanicUnwind),
    });
    defer lowered.deinit(gpa);
    var compiled = try compileNative(gpa, &lowered.module);
    defer compiled.deinit(gpa);
    try requireArmImage(&compiled);
    var arena = try jit.JitArena.loadNamed(gpa, &compiled, &lowered.module);
    defer arena.deinit();
    var passed: usize = 0;
    var failed: usize = 0;
    var upstream: usize = 0;
    var caught = false;
    for (lowered.test_fns.items) |entry| {
        const outcome = try arena.callTest(entry.fn_id);
        if (std.mem.startsWith(u8, entry.name, "lines::tests::")) upstream += 1;
        if (std.mem.eql(u8, entry.name, "lines::tests::line_step_advance_to_past_end"))
            caught = entry.should_panic and outcome == .panicked;
        if (if (entry.should_panic) outcome == .panicked else outcome == .passed) {
            passed += 1;
        } else {
            failed += 1;
            std.debug.print("test {s} ... FAILED\n", .{entry.name});
        }
    }
    try testing.expectEqual(0, failed);
    return .{ .passed = passed, .lines = upstream, .caught = caught };
}

pub fn checkAndRunWorkspaceWith(ws: *workspace.Workspace, comptime run: anytype) !u64 {
    const gpa = testing.allocator;
    try testing.expectEqual(@as(u32, 0), ws.totalParseErrors());
    try testing.expectEqual(@as(u32, 0), ws.totalInvalidTokens());

    var res = try resolve.resolveWorkspace(gpa, ws);
    defer res.deinit(gpa);
    try testing.expectEqual(@as(u32, 0), res.error_count);

    var tctx = try typeck.checkWorkspace(gpa, ws, &res);
    defer tctx.deinit(gpa);

    try testing.expectEqual(0, tctx.error_count);
    var lowered_jit = try lower.lowerWorkspace(gpa, ws, &res, &tctx, .{
        .mode = .native,
        .emit_macho_entry = false,
    });
    defer lowered_jit.deinit(gpa);

    var compiled_jit = try compileNative(gpa, &lowered_jit.module);
    defer compiled_jit.deinit(gpa);

    try requireArmImage(&compiled_jit);
    var arena = try jit.JitArena.loadNamed(gpa, &compiled_jit, &lowered_jit.module);
    defer arena.deinit();
    return run(&arena, lowered_jit.main_fn orelse return error.MissingMain);
}
