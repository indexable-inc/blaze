const builtin = @import("builtin");
const std = @import("std");
const Allocator = std.mem.Allocator;
const Io = std.Io;
const workspace = @import("../sema/workspace/mod.zig");
const resolve = @import("../sema/resolve/mod.zig");
const typeck = @import("../sema/typeck.zig");
const lower = @import("../sema/lower.zig");
const ssa = @import("../ir/ssa/mod.zig");
const opt = @import("../ir/opt.zig");
const aarch64 = @import("../codegen/aarch64.zig");
const demand_jit = @import("../tier0/demand.zig");
const jit = @import("../codegen/jit.zig");
const report = @import("../report/mod.zig");
const common = @import("common.zig");
const emitReport = @import("common.zig").emitReport;
const legacyHint = @import("common.zig").legacyHint;
const elapsedMs = @import("common.zig").elapsedMs;
const Bytes = @import("common.zig").Bytes;

const images = @import("../store/jit_image.zig");
// The shared driver parallelizes fail-fast waves only. On a body error,
// replay the selected roots for diagnostics, stopping as soon as the
// requested budget is full. Never codegen a partially recovered module.
pub fn lowerTests(gpa: Allocator, ws: *workspace.Workspace, res: *const resolve.ResolveResult, tc: *typeck.TypeContext, opts: lower.LowerOptions) !lower.LoweredModule {
    if (opts.collect_errors <= 1) return lower.lowerWorkspace(gpa, ws, res, tc, opts);
    var fast = opts;
    fast.collect_errors = 1;
    fast.json_errors = false;
    fast.print_error = false;
    const failure = if (lower.lowerWorkspace(gpa, ws, res, tc, fast)) |module| return module else |err| err;
    if (failure == error.OutOfMemory) return failure;

    // Replay through the same driver so local impls and test roots agree.
    var recovered = try lower.lowerWorkspace(gpa, ws, res, tc, opts);
    if (recovered.diagnostics.items.len != 0) return recovered;
    recovered.deinit(gpa);
    return failure;
}

pub fn pruneRun(gpa: Allocator, lowered: *lower.LoweredModule, tests: bool) !void {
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

pub fn testReport(io: Io, view: *ExecutionReport, stdout: anytype, show_stats: bool, parse_ms: f64, passed: usize, failed: usize, ignored: usize, code_words: usize, t: [8]Io.Clock.Timestamp) !u8 {
    const total = elapsedMs(t[0], t[7]);
    if (!view.incremental and !view.quiet and total > 50.0) {
        view.extra_hint = .{
            .text = try std.fmt.allocPrint(view.a, "Save ~{d:.0} ms/run {s} run `blaze explain inc-test` or add `--inc`", .{ total, if (common.cfg.format == .plain) "--" else "—" }),
            .command = "blaze explain inc-test",
        };
    }
    if (common.cfg.unified()) {
        var timeouts: u32 = 0;
        for (view.cases.items) |case| {
            if (case.status == .timeout) timeouts += 1;
        }
        try view.emit(io, report.testReport(view.subject, .{ .passed = @intCast(passed), .failed = @intCast(failed - timeouts), .ignored = @intCast(ignored), .timed_out = timeouts, .total_ms = total, .cases = view.cases.items }), code_words, t);
        return if (failed == 0) 0 else 1;
    }
    if (show_stats) if (view.extra_hint) |h| try legacyHint(io, h);
    try stdout.print("test result: {s}. {d} passed; {d} failed", .{ if (failed == 0) "ok" else "FAILED", passed, failed });
    if (ignored != 0) try stdout.print("; {d} ignored", .{ignored});
    try stdout.print(" ({d:.2} ms)\n", .{total});
    if (show_stats) try stdout.print("blaze test: lex_parse_ms={d:.3} sema_ms={d:.3} lower_ms={d:.3} opt_ms={d:.3} codegen_ms={d:.3} jit_ms={d:.3} exec_ms={d:.3} total_ms={d:.3} code_words={d}\n", .{ parse_ms, elapsedMs(t[1], t[2]), elapsedMs(t[2], t[3]), elapsedMs(t[3], t[4]), elapsedMs(t[4], t[5]), elapsedMs(t[5], t[6]), elapsedMs(t[6], t[7]), total, code_words });
    return if (failed == 0) 0 else 1;
}

pub const ExecutionReport = struct {
    a: Allocator,
    subject: Bytes,
    files: usize,
    parse_ms: f64,
    incremental: bool,
    quiet: bool = false,
    hits: usize = 0,
    executed: usize = 0,
    lazy_stats: ?Bytes = null,
    cases: std.ArrayList(report.TestCase) = .empty,
    hint: ?report.Hint = null,
    extra_hint: ?report.Hint = null,

    pub fn run(self: *const ExecutionReport, io: Io, result: u64, words: ?usize, t: [8]Io.Clock.Timestamp) !void {
        try self.emit(io, .{ .header = .{ .command = "run", .subject = self.subject, .summary = if (self.lazy_stats) |stats| try std.fmt.allocPrint(self.a, "Program returned {d} {s}", .{ result, stats }) else try std.fmt.allocPrint(self.a, "Program returned {d}", .{result}), .status = if (@as(u8, @truncate(result)) == 0) .ok else .err, .total_ms = elapsedMs(t[0], t[7]) } }, words, t);
    }

    fn emit(self: *const ExecutionReport, io: Io, base: report.Report, words: ?usize, t: [8]Io.Clock.Timestamp) !void {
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
        try emitReport(io, rep);
    }
};

const summary = @import("../store/fn_summary.zig");

/// The source inventory points to function keys and immutable data only.
/// Never persist process-local stubs, a patched BL, or an arena address.
pub const LazyIndex = struct {
    main: u32,
    kind: @FieldType(images.Image, "kind"),
    size: usize,
    keys: []const ?[32]u8,
    vtables: []const ssa.VtableEntry,
    symbols: []const Bytes,

    pub fn save(a: Allocator, engine: *demand_jit.LazyJitEngine, image: images.Image) !Bytes {
        const keys = try a.alloc(?[32]u8, engine.table.spans.len);
        for (engine.table.spans, keys, 0..) |span, *key, id| key.* = if (span.version == 3) try engine.compiledKey(a, @intCast(id)) else null;
        const m = &engine.module;
        const index = LazyIndex{ .main = image.main, .kind = image.kind, .size = image.size, .keys = keys, .vtables = m.vtable_entries.items, .symbols = m.extern_syms.items };
        const metadata = try std.json.Stringify.valueAlloc(a, index, .{ .emit_strings_as_arrays = true });
        return std.mem.concat(a, u8, &.{ metadata, "\n", m.rodata.items });
    }

    pub fn load(a: Allocator, store: images.Store, bytes: Bytes, engine: *demand_jit.LazyJitEngine) !?images.Image {
        const split = std.mem.indexOfScalar(u8, bytes, '\n') orelse return error.Corrupt;
        const index = try std.json.parseFromSliceLeaky(LazyIndex, a, bytes[0..split], .{});
        if (index.main >= index.keys.len or index.keys.len > 65536) return error.Corrupt;
        if (index.keys[index.main] == null) return null;
        // An unseen branch can run with new arguments. Require the whole
        // possible call graph before skipping the frontend.
        const entries = try a.alloc(?images.FnEntry, index.keys.len);
        var words: u32 = 0;
        for (index.keys, entries) |key, *entry| {
            entry.* = null;
            const id = key orelse continue;
            const fn_entry = try store.loadFn(a, id) orelse return null;
            for (fn_entry.calls) |c| if (c.callee >= index.keys.len or index.keys[c.callee] == null) return null;
            for (fn_entry.pointers) |p| if (p.target_fn >= index.keys.len or index.keys[p.target_fn] == null) return null;
            for (fn_entry.constants) |p| if (p.rodata_offset > bytes.len - split - 1) return error.Corrupt;
            words = try std.math.add(u32, words, @intCast(fn_entry.words.len));
            entry.* = fn_entry;
        }
        var module: ssa.Module = .{};
        try module.functions.resize(a, entries.len);
        @memset(module.functions.items, .{ .name = "cached" });
        try module.rodata.appendSlice(a, bytes[split + 1 ..]);
        for (index.vtables) |v| {
            if (v.callee >= entries.len or entries[v.callee] == null) return null;
            if (@as(usize, v.rodata_offset) + 4 > module.rodata.items.len) return error.Corrupt;
            try module.vtable_entries.append(a, v);
        }
        for (index.symbols) |sym| _ = try module.internExternSym(a, sym);
        try engine.initWarm(a, &module, index.main, store, entries);
        return .{ .main = index.main, .size = index.size, .kind = index.kind, .compiled = .{ .code_words = words }, .opt_tier = 1 };
    }
};

pub fn summarizeImage(a: Allocator, module: *const ssa.Module, compiled: *const aarch64.CompiledModule) ![]const summary.FnSummary {
    const offsets = compiled.fn_byte_offsets.items;
    const summaries = try a.alloc(summary.FnSummary, offsets.len);
    for (module.functions.items, offsets, summaries, 0..) |*f, offset, *record, i| {
        const end = if (i + 1 < offsets.len) offsets[i + 1] / 4 else compiled.code_words;
        record.* = summary.summarize(module, f, compiled.words.items[offset / 4 .. end]);
    }
    return summaries;
}

pub fn invoke(a: Allocator, arena: *jit.JitArena, image: images.Image, engine: ?*const demand_jit.LazyJitEngine) !u64 {
    var guard = arena.installCrashBacktrace();
    defer guard.deinit();
    switch (image.kind) {
        .scalar => return if (engine) |e| e.call(0) else arena.call0(image.main),
        .void_ret => {
            const f = try arena.getFn(*const fn () callconv(.c) void, image.main);
            f();
            return 0;
        },
        .result, .sret => {
            const buf = try a.alloc(u8, @max(image.size, 8));
            const f = try arena.getFn(*const fn (*anyopaque) callconv(.c) void, image.main);
            f(buf.ptr);
            return @intFromBool(image.kind == .result and std.mem.readInt(u64, buf[0..8], .little) != 0);
        },
    }
}

const TestExit = enum(u8) { invocation_failed = 101, timeout, pass, fail };

// A native fault must not take down the harness or count as an expected
// panic. The child inherits the compiled image, argv and descriptors. Its
// timer can only interrupt the JIT thread, never a parked compiler worker.
pub fn runTest(arena: *const jit.JitArena, entry: lower.LoweredTest, timeout_ms: u32) !report.TestStatus {
    if (comptime builtin.cpu.arch != .aarch64 or (!builtin.os.tag.isDarwin() and builtin.os.tag != .linux))
        return error.UnsupportedPlatform;
    const pid = @import("../codegen/executable_memory.zig").fork();
    if (pid < 0) return error.ForkFailed;
    if (pid == 0) {
        const outcome = arena.callTestWithTimeout(entry.fn_id, timeout_ms) catch std.c._exit(@backingInt(TestExit.invocation_failed));
        if (outcome == .timed_out) std.c._exit(@backingInt(TestExit.timeout));
        const ok = if (entry.should_panic) outcome == .panicked else outcome == .passed;
        std.c._exit(@backingInt(if (ok) TestExit.pass else TestExit.fail));
    }
    var status: c_int = 0;
    while (std.c.waitpid(pid, &status, 0) < 0) {
        if (std.c.errno(-1) != .INTR) return error.WaitFailed;
    }
    if (status & 0x7f != 0) return .fail;
    return switch (status >> 8) {
        @backingInt(TestExit.invocation_failed) => error.TestInvocationFailed,
        @backingInt(TestExit.timeout) => .timeout,
        @backingInt(TestExit.pass) => .pass,
        else => .fail,
    };
}
