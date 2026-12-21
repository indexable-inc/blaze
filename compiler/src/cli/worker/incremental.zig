const std = @import("std");
const Allocator = std.mem.Allocator;
const Io = std.Io;
const reports = @import("../../report/mod.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const lower = @import("../../sema/lower.zig");
const inc = @import("../../accel/incremental_exec.zig");
const execution = @import("../execution.zig");
const is_darwin_arm64 = @import("builtin").os.tag == .macos and @import("builtin").cpu.arch == .aarch64;

pub fn ensureParentDir(io: Io, path: []const u8) !void {
    const parent = std.fs.path.dirname(path) orelse return;
    if (parent.len == 0) return;
    if (Io.Dir.cwd().openDir(io, parent, .{})) |dir| {
        dir.close(io);
        return;
    } else |err| if (err != error.FileNotFound) return err;
    try Io.Dir.cwd().createDirPath(io, parent);
}

pub const IncTestStats = struct { timed_out: usize = 0, passed: usize = 0, failed: usize = 0, executed_tests: usize = 0, cache_hits: usize = 0, impure_forced: usize = 0, code_words: u32 = 0, elapsed_ns: u64 = 0 };
const TestState = struct { duration_ms: f64 = 0, expect_panic: ?bool = null, status: enum { cached, ok, failed, timeout } = .cached };

pub fn runIncrementalTests(stdout: anytype, options: struct {
    gpa: Allocator,
    io: Io,
    module: *const ssa.Module,
    tests: []const lower.LoweredTest,
    cache_path: []const u8,
    timeout_ms: u32,
    panic_addr: u64,
    ignored: *usize,
    emit_lines: bool = true,
    cases_out: ?*std.ArrayList(reports.TestCase) = null,
    jobs: u32 = 0,
    argc: u64 = 0,
    argv_ptr: u64 = 0,
    feature_key: @import("../../cas.zig").ContentId,
}) !IncTestStats {
    const gpa = options.gpa;
    const io = options.io;
    const module = options.module;
    const tests = options.tests;
    const cache_path = options.cache_path;
    const timeout_ms = options.timeout_ms;
    const panic_addr = options.panic_addr;
    const ignored = options.ignored;
    const emit_lines = options.emit_lines;
    const cases_out = options.cases_out;
    const argc = options.argc;
    const argv_ptr = options.argv_ptr;
    const feature_key = options.feature_key;

    if (comptime !is_darwin_arm64) return error.UnsupportedPlatform;
    var scratch = std.heap.ArenaAllocator.init(gpa);
    defer scratch.deinit();
    const a = scratch.allocator();
    const states = try a.alloc(TestState, module.functions.items.len);
    @memset(states, .{});
    for (tests) |t| {
        states[t.fn_id].expect_panic = t.should_panic;
    }
    const nodes = try a.alloc(inc.FnNode, states.len);
    for (module.functions.items, nodes, states, 0..) |*f, *node, state, id| {
        var h = std.crypto.hash.Blake3.init(.{});
        h.update(&feature_key);
        h.update(&.{ f.param_count, @backingInt(f.ret_type), if (state.expect_panic) |p| @intFromBool(p) else 2 });
        // Hash per-instruction with ASLR-normalized panic_addr and content-addressed str_ptr.
        inline for (.{ f.param_types[0..f.param_count], f.call_args.items, f.phi_incomings.items, f.blocks.items, f.block_preds.items }) |col| {
            h.update(std.mem.asBytes(&@as(u64, col.len)));
            h.update(std.mem.sliceAsBytes(col));
        }
        var cap: inc.Cap = .{};
        for ([_][]const u8{ "__blaze_env_", "__blaze_fs_", "__blaze_file_", "__blaze_fd_", "__blaze_spawn_", "__blaze_wait_", "__blaze_args_", "__blaze_thread_" }) |prefix| {
            if (std.mem.startsWith(u8, f.name, prefix)) {
                cap.unknown_io = true;
                break;
            }
        }
        var calls: std.ArrayList(u32) = .empty;
        const f_ops = f.insts.items(.op);
        const f_tys = f.insts.items(.ty);
        const f_lhs = f.insts.items(.lhs);
        const f_rhs = f.insts.items(.rhs);
        const f_aux = f.insts.items(.aux);
        h.update(std.mem.asBytes(&@as(u64, f_ops.len)));
        for (f_ops, f_tys, f_lhs, f_rhs, f_aux, 0..) |op, ty, lv, rv, aux, i| {
            h.update(&.{ @backingInt(op), @backingInt(ty) });
            h.update(std.mem.asBytes(&aux));
            if (op == .const_u64 and panic_addr != 0 and f.constValueAt(i) == panic_addr) {
                h.update("BLAZE_PANIC_ADDR");
            } else if (op == .str_ptr) {
                h.update(std.mem.asBytes(&rv));
                h.update(module.rodata.items[lv..][0..rv]);
            } else {
                h.update(std.mem.asBytes(&lv));
                h.update(std.mem.asBytes(&rv));
            }
            switch (op) {
                .call, .fn_ptr => try calls.append(a, aux),
                .global_addr => cap.env_read = true,
                .extern_addr => cap.unknown_io = true,
                .call_indirect => if (panic_addr == 0 or f_ops[aux] != .const_u64 or f.constValueAt(aux) != panic_addr) {
                    cap.unknown_io = true;
                },
                .syscall => switch (aux) {
                    197, 73, 1 => {},
                    3, 5, 6, 338, 339, 340, 344 => cap.fs_read = true,
                    116, 93 => cap.clock = true,
                    500 => cap.random = true,
                    29, 32, 97, 133, 134 => cap.net = true,
                    else => cap.unknown_io = true,
                },
                else => {},
            }
        }
        if (cap.env_read or cap.fs_read or cap.clock or cap.random or cap.net) cap.unknown_io = true;
        std.mem.sort(u32, calls.items, {}, std.sort.asc(u32));
        var n: usize = 0;
        for (calls.items) |to| if (n == 0 or calls.items[n - 1] != to) {
            calls.items[n] = to;
            n += 1;
        };
        node.* = .{ .fn_id = @intCast(id), .callees = calls.items[0..n], .capability_mask = cap, .body_val_id = undefined };
        h.final(&node.body_val_id);
    }
    const path = try a.dupeSentinel(u8, cache_path, 0);
    var store = inc.CacheStore.init(gpa);
    defer store.deinit();
    store.reloadMapped(path.ptr) catch |err| if (err != error.OpenFailed) return err;
    var inputs = inc.CapInputs.init(gpa);
    defer inputs.deinit();
    const start = inc.now();
    const digests = try inc.computeAllDigests(a, .{ .nodes = nodes, .target_isa = .aarch64 }, &inputs);
    var stats: IncTestStats = .{};
    var misses: std.ArrayList(lower.LoweredTest) = .empty;
    for (tests) |t| {
        if (t.ignored) continue;
        const info = digests[t.fn_id];
        if (info.cacheable) {
            if (store.lookupVerdict(info.digest)) |v| {
                if (v.exit_code == 0) {
                    stats.cache_hits += 1;
                    continue;
                }
            }
        } else stats.impure_forced += 1;
        try misses.append(a, t);
    }
    stats.executed_tests = misses.items.len;
    if (misses.items.len != 0) {
        var code = try execution.compileTests(gpa, module);
        defer code.deinit(gpa);
        stats.code_words = code.code_words;
        const pool = try execution.startTests(a, &code, misses.items, .{ .io = io, .jobs = options.jobs, .timeout_ms = timeout_ms, .argc = argc, .argv_ptr = argv_ptr });
        defer pool.stop();
        for (misses.items, 0..) |t, i| {
            const result = try pool.get(i);
            const state = &states[t.fn_id];
            state.duration_ms = result.duration_ms;
            state.status = switch (result.status) {
                .pass => .ok,
                .fail => .failed,
                .timeout => .timeout,
                .ignored => return error.InvalidWorkerReply,
            };
            const info = digests[t.fn_id];
            if (info.cacheable and state.status == .ok) try store.putVerdict(info.digest, .{ .exit_code = 0 });
        }
    }
    stats.elapsed_ns = inc.now() - start;
    for (tests) |t| {
        const status = states[t.fn_id].status;
        if (t.ignored) ignored.* += 1 else if (status == .failed or status == .timeout) stats.failed += 1 else stats.passed += 1;
        const label: []const u8 = if (t.ignored) "ignored" else switch (status) {
            .cached => "ok (cached)",
            .ok => "ok",
            .failed => "FAILED",
            .timeout => "TIMEOUT",
        };
        if (!t.ignored and status == .timeout) stats.timed_out += 1;
        if (cases_out) |cases| try cases.append(gpa, .{
            .name = t.name,
            .status = if (t.ignored) .ignored else switch (status) {
                .cached, .ok => .pass,
                .failed => .fail,
                .timeout => .timeout,
            },
            .duration_ms = states[t.fn_id].duration_ms,
            .detail = if (!t.ignored and status == .cached) "cached" else null,
        });
        if (emit_lines) try stdout.print("test {s} ... {s}\n", .{ t.name, label });
    }
    if (stats.executed_tests > 0) {
        try ensureParentDir(io, cache_path);
        try store.saveAtomic(path.ptr);
    }
    return stats;
}
