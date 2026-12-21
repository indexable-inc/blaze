const builtin = @import("builtin");
const std = @import("std");
const Allocator = std.mem.Allocator;
const Io = std.Io;
const reports = @import("../report/mod.zig");
const main = @import("../main.zig");
const ssa = main.ssa;
const lower = main.lower;
const aarch64 = main.aarch64;
const jit = main.jit;
const pe = @import("../codegen/pe_coff.zig");
const inc = @import("../accel/incremental_exec.zig");
const eg = @import("../accel/egraph_superopt.zig");
const vc = @import("../accel/val_superopt_cache.zig");
const lazy = @import("../accel/lazy_speculative.zig");
const sfi = @import("../accel/in_daemon_sfi.zig");
const is_darwin_arm64 = builtin.os.tag == .macos and builtin.cpu.arch == .aarch64;
const is_posix = builtin.os.tag == .macos or builtin.os.tag == .linux;

const x86 = @import("../codegen/x86_64.zig");
pub fn linkX86(a: Allocator, x: *const x86.CompiledModule, entry: ssa.FnId, void_ret: bool, win: bool) ![]u8 {
    const elf = @import("../codegen/elf64.zig");
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const tmp = arena.allocator();
    if (entry >= x.fn_byte_offsets.items.len or x.fn_byte_lens.items[entry] == 0) return error.InvalidEntryFn;
    // Pad before the module so PE .rdata immediately follows the code in memory.
    // This preserves RIP-relative literals and slot-relative vtables.
    const len = std.mem.alignForward(usize, @as(usize, x.code_len) + 32, if (win) pe.SECTION_ALIGNMENT else 1);
    if (len > std.math.maxInt(i32)) return error.ImageTooLarge;
    const base: u32 = @intCast(len - x.code_len);
    const code = try tmp.alloc(u8, len);
    @memset(code, 0x90);
    @memcpy(code[base..], x.asBytes()[0..x.code_len]);
    // Win64 shadow space or Linux argc/argv, call main, exit with its result.
    const start: []const u8 = if (win) "\x48\x83\xec\x28\xe8" else "\x48\x8b\x3c\x24\x48\x8d\x74\x24\x08\xe8";
    @memcpy(code[0..start.len], start);
    const ret: u32 = @intCast(start.len + 4);
    std.mem.writeInt(u32, code[start.len..][0..4], base + x.fn_byte_offsets.items[entry] - ret, .little);
    code[ret] = if (void_ret) 0x31 else 0x89;
    code[ret + 1] = if (win) (if (void_ret) 0xc9 else 0xc1) else (if (void_ret) 0xff else 0xc7);
    const exit: []const u8 = if (win) "\xff\x15\x00\x00\x00\x00" else "\xb8\x3c\x00\x00\x00\x0f\x05";
    @memcpy(code[ret + 2 ..][0..exit.len], exit);
    const gp = try tmp.alloc(elf.Patch, x.global_patches.items.len);
    var size = x.globals.len;
    for (gp, x.global_patches.items) |*p, g| {
        p.* = .{ .offset = base + g.word_idx, .target = g.offset };
        size = @max(size, @as(usize, g.offset) + 64);
    }
    if (size > std.math.maxInt(i32)) return error.ImageTooLarge;
    const globals = try tmp.alloc(u8, size);
    @memcpy(globals[0..x.globals.len], x.globals);
    @memset(globals[x.globals.len..], 0);
    const extra: usize = @intFromBool(win);
    const ep = try tmp.alloc(elf.Patch, x.extern_patches.items.len + extra);
    const names = try tmp.alloc([]const u8, x.extern_syms.items.len + extra);
    for (x.extern_syms.items, 0..) |name, i| names[i] = name;
    for (x.extern_patches.items, 0..) |e, i| {
        const at = base + e.word_idx;
        // Load the pointer in the GOT/IAT slot instead of taking its address.
        if (at + 4 > code.len or code[at - 2] != 0x8d) return error.InvalidPatch;
        code[at - 2] = 0x8b;
        ep[i] = .{ .offset = at, .target = e.sym_id };
    }
    if (win) {
        names[names.len - 1] = "ExitProcess";
        ep[ep.len - 1] = .{ .offset = ret + 4, .target = @intCast(names.len - 1) };
    }
    const input: elf.LinkInput = .{ .code = code, .rodata = x.asBytes()[x.code_len..], .globals = globals, .global_patches = gp, .extern_patches = ep, .extern_syms = names };
    const bytes = if (win) try pe.emitLinkedPe(a, input) else try elf.emitLinkedExecutable(a, input);
    errdefer a.free(bytes);
    if (win) {
        _ = try pe.verifyPe32Plus(bytes);
    } else {
        _ = try elf.validateElf64(bytes);
    }
    return bytes;
}
fn emitWin64Pe(a: Allocator, m: *const ssa.Module, entry: ssa.FnId, void_ret: bool) ![]u8 {
    var x = try x86.compileModule(a, m, .native_win64);
    defer x.deinit(a);
    return linkX86(a, &x, entry, void_ret, true);
}
fn ensureParentDir(io: Io, path: []const u8) !void {
    const parent = std.fs.path.dirname(path) orelse return;
    if (parent.len == 0) return;
    if (Io.Dir.cwd().openDir(io, parent, .{})) |dir| {
        dir.close(io);
        return;
    } else |err| if (err != error.FileNotFound) return err;
    try Io.Dir.cwd().createDirPath(io, parent);
}

// SSA uses the same .u64 bit pattern for i64 and u64. Signedness
// belongs to the operation (cmp_lt vs cmp_ult, asr vs lsr).
fn rebuildSuperopt(gpa: Allocator, f: *const ssa.Function, dag: *const eg.ExprDag) !ssa.Function {
    var b = try ssa.SsaBuilder.init(gpa, f.name, f.param_types[0..f.param_count], f.ret_type);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const values = try gpa.alloc(ssa.ValueId, dag.nodes.items.len);
    defer gpa.free(values);
    for (dag.nodes.items, values) |node, *value| {
        const arity = eg.arity(node.op);
        const x = if (arity >= 1) values[node.x] else ssa.NONE;
        const y = if (arity >= 2) values[node.y] else ssa.NONE;
        const z = if (arity >= 3) values[node.z] else ssa.NONE;
        value.* = switch (node.op) {
            .param => try b.param(@intCast(node.v)),
            .konst => try b.constU64(node.v),
            .neg => try b.sub(try b.constU64(0), x),
            .not => try b.bitXor(x, try b.constU64(std.math.maxInt(u64))),
            .abs => blk: {
                const zero = try b.constU64(0);
                break :blk try b.select(.u64, try b.cmp(.cmp_lt, x, zero), try b.sub(zero, x), x);
            },
            .add => try b.add(x, y),
            .sub => try b.sub(x, y),
            .mul => try b.mul(x, y),
            .and_ => try b.bitAnd(x, y),
            .or_ => try b.bitOr(x, y),
            .xor => try b.bitXor(x, y),
            .shl => try b.shl(x, y),
            .lsr => try b.lsr(x, y),
            .asr => try b.asr(x, y),
            .rotl, .ror => blk: {
                const reverse = try b.sub(try b.constU64(0), y);
                const left = if (node.op == .rotl) y else reverse;
                const right = if (node.op == .rotl) reverse else y;
                break :blk try b.bitOr(try b.shl(x, left), try b.lsr(x, right));
            },
            .min_s => try b.select(.u64, try b.cmp(.cmp_lt, x, y), x, y),
            .max_s => try b.select(.u64, try b.cmp(.cmp_lt, x, y), y, x),
            .lt_s => try b.cmp(.cmp_lt, x, y),
            .gt_s => try b.cmp(.cmp_lt, y, x),
            .eq => try b.cmp(.cmp_eq, x, y),
            .bic, .orn, .eon => blk: {
                const inverted = try b.bitXor(y, try b.constU64(std.math.maxInt(u64)));
                const op: ssa.Op = if (node.op == .bic) .bit_and else if (node.op == .orn) .bit_or else .bit_xor;
                break :blk try b.binop(op, .u64, x, inverted);
            },
            .select => try b.select(.u64, x, y, z),
            .madd => try b.add(z, try b.mul(x, y)),
            .msub => try b.sub(z, try b.mul(x, y)),
            .add_lsl => try b.add(x, try b.shl(y, z)),
            .sub_lsl => try b.sub(x, try b.shl(y, z)),
        };
    }
    try b.ret(values[dag.root]);
    return b.finish();
}

pub const SuperStats = struct { rewritten_fns: u64 = 0, eligible_fns: u64 = 0, cache_hits: u64 = 0, cache_misses: u64 = 0, saved_cycles: u64 = 0, superopt_ms: f64 = 0 };
pub fn runSuperoptPass(gpa: Allocator, io: Io, module: *ssa.Module, cache_path: []const u8) !SuperStats {
    if (comptime !is_darwin_arm64) return error.UnsupportedPlatform;
    const start = Io.Clock.Timestamp.now(io, .boot);
    try ensureParentDir(io, cache_path);
    const path = try gpa.dupeSentinel(u8, cache_path, 0);
    defer gpa.free(path);
    var cache = try vc.Cache.open(gpa, path);
    defer cache.deinit();
    var stats: SuperStats = .{};
    functions: for (module.functions.items) |*f| {
        if (f.param_count > 4 or f.ret_type != .u64) continue;
        for (f.param_types[0..f.param_count]) |ty| if (ty != .u64) continue :functions;
        var dag = eg.ExprDag.init(gpa);
        defer dag.deinit();
        const ids = try gpa.alloc(u32, f.insts.len);
        defer gpa.free(ids);
        @memset(ids, ssa.NONE);
        for (ids, 0..) |*id, i| {
            const ins = f.insts.get(i);
            if (ins.op == .ret) {
                if (i + 1 != ids.len or ins.lhs >= i or ids[ins.lhs] == ssa.NONE) continue :functions;
                dag.root = ids[ins.lhs];
                break;
            }
            if (fallthroughJump(f, i) or ins.op == .block or ins.op == .nop) continue;
            if (ins.ty != .u64) continue :functions;
            const ok = struct {
                fn get(arr: []const u32, lim: usize, v: u32) ?u32 {
                    return if (v < lim and arr[v] != ssa.NONE) arr[v] else null;
                }
            }.get;
            id.* = switch (ins.op) {
                .param => try dag.param(ins.aux),
                .const_u64 => try dag.konst(f.constValueAt(i)),
                .copy => ok(ids, i, ins.lhs) orelse continue :functions,
                .select => try dag.add(.select, ok(ids, i, ins.lhs) orelse continue :functions, ok(ids, i, ins.rhs) orelse continue :functions, ok(ids, i, ins.aux) orelse continue :functions),
                else => blk: {
                    const op: eg.Op = switch (ins.op) {
                        .add => .add,
                        .sub => .sub,
                        .mul => .mul,
                        .bit_and => .and_,
                        .bit_or => .or_,
                        .bit_xor => .xor,
                        .shl => .shl,
                        .lsr => .lsr,
                        .asr => .asr,
                        .cmp_eq => .eq,
                        .cmp_lt => .lt_s,
                        else => continue :functions,
                    };
                    break :blk try dag.add(op, ok(ids, i, ins.lhs) orelse continue :functions, ok(ids, i, ins.rhs) orelse continue :functions, 0);
                },
            };
        } else continue;
        var result = try vc.superoptCached(&cache, gpa, &dag, .{});
        defer result.deinit();
        stats.eligible_fns += 1;
        if (result.cache_hit) stats.cache_hits += 1 else stats.cache_misses += 1;
        if (result.entry.cycle_savings == 0) continue;
        // Cache records contain a witness and code, not an owned expression DAG.
        if (result.owned == null) result.owned = try eg.superoptimize(gpa, &dag, .{});
        const replacement = try rebuildSuperopt(gpa, f, &result.owned.?.best);
        var old = f.*;
        f.* = replacement;
        old.deinit(gpa);
        stats.rewritten_fns += 1;
        stats.saved_cycles += result.entry.cycle_savings;
    }
    const ns: i96 = @max(@as(i96, 1), start.durationTo(Io.Clock.Timestamp.now(io, .boot)).raw.nanoseconds);
    stats.superopt_ms = @as(f64, @floatFromInt(ns)) / @as(f64, std.time.ns_per_ms);
    return stats;
}
const sme = @import("../accel/sme2_512bit.zig");
pub fn cmdAccelInfo(stdout: anytype) !void {
    if (comptime !is_darwin_arm64) return stdout.print("blaze ood-info: cpus={d} os={s} arch={s} feat_sme=false feat_sme2=false sme_svl_bytes=0 sfi_supported=false metal=unavailable\n", .{ try std.Thread.getCpuCount(), @tagName(builtin.os.tag), @tagName(builtin.cpu.arch) });
    const hw = @import("../accel/ldnp_branchless_sme2.zig").probeHwFeatures();
    try stdout.print("blaze ood-info: cpus={d} l1d_bytes={d} l1i_bytes={d} cacheline_bytes={d} feat_sme={} feat_sme2={} feat_dotprod={} feat_i8mm={} sme_svl_bytes={d} sfi_supported={}\n", .{ try std.Thread.getCpuCount(), hw.l1d_bytes, hw.l1i_bytes, hw.cacheline_bytes, hw.feat_sme, hw.feat_sme2 and sme.hasSme2(), hw.feat_dotprod, hw.feat_i8mm, @max(hw.sme_svl_bytes, sme.probeSvlBytes()), sfi.supported });
    const gpu = @import("../accel/metal_zerocopy.zig").MetalContext.init() catch |err| return if (err == error.MetalUnavailable) stdout.print("blaze ood-info: metal=unavailable\n", .{}) else err;
    defer gpu.deinit();
    try stdout.print("blaze ood-info: metal_device=\"{s}\" unified_memory=true metal_compile_ms={d:.3}\n", .{ gpu.device_name, gpu.compile_ms });
}
/// Report strings and chip storage live in the caller's report arena.
pub fn buildAccelInfoReport(a: Allocator) !reports.Report {
    const hw = if (is_darwin_arm64) @import("../accel/ldnp_branchless_sme2.zig").probeHwFeatures() else {};
    const sme2 = is_darwin_arm64 and hw.feat_sme2 and sme.hasSme2();
    const svl = if (is_darwin_arm64) @max(hw.sme_svl_bytes, sme.probeSvlBytes()) else 0;
    const supported = is_darwin_arm64 and sfi.supported;
    const device: ?[]const u8 = if (is_darwin_arm64) gpu: {
        const ctx = @import("../accel/metal_zerocopy.zig").MetalContext.init() catch |err| {
            if (err == error.MetalUnavailable) break :gpu null;
            return err;
        };
        defer ctx.deinit();
        break :gpu try a.dupe(u8, ctx.device_name);
    } else null;
    return .{
        .header = .{ .command = "ood-info", .subject = @tagName(builtin.cpu.arch) ++ "-" ++ @tagName(builtin.os.tag), .status = .ok, .summary = "Hardware capabilities" },
        .metrics = try a.dupe(reports.MetricChip, &.{
            .{ .label = "CPUs", .value = try std.fmt.allocPrint(a, "{d}", .{try std.Thread.getCpuCount()}) },
            .{ .label = "L1D", .value = if (is_darwin_arm64) try std.fmt.allocPrint(a, "{d} B", .{hw.l1d_bytes}) else "unknown" },
            .{ .label = "L1I", .value = if (is_darwin_arm64) try std.fmt.allocPrint(a, "{d} B", .{hw.l1i_bytes}) else "unknown" },
            .{ .label = "Cacheline", .value = if (is_darwin_arm64) try std.fmt.allocPrint(a, "{d} B", .{hw.cacheline_bytes}) else "unknown" },
            .{ .label = "SME2", .value = if (sme2) "available" else "unavailable", .tone = if (sme2) .ok else .warn },
            .{ .label = "SVL", .value = try std.fmt.allocPrint(a, "{d} B", .{svl}) },
            .{ .label = "SFI", .value = if (supported) "supported" else "unsupported", .tone = if (supported) .ok else .warn },
            .{ .label = "Metal GPU", .value = device orelse "unavailable", .tone = if (device != null) .ok else .warn },
        }),
    };
}

pub fn cmdBenchAccel(a: Allocator, io: Io, stdout: anytype) !void {
    if (comptime !is_darwin_arm64) return error.UnsupportedPlatform;
    try stdout.print("Synthetic acceleration microbenchmarks\n", .{});
    const specs = [_]lazy.FnSpec{ .{ .callees = &.{1} }, .{} };
    const j = try lazy.LazySpeculativeJit.init(a, &specs, .{ .max_workers = 1 });
    defer j.deinit();
    const r = try j.runEntry(0, 40, 0);
    if (r.result != lazy.evalReference(&specs, 0, 40, 0)) return error.SpecMismatch;
    try stdout.print("speculation speculative_ns={d}\n", .{r.total_ns});
    var nonce: u128 = undefined;
    io.random(std.mem.asBytes(&nonce));
    const path = try std.fmt.allocPrintSentinel(a, "/tmp/blaze-accel-{x}", .{nonce}, 0);
    defer a.free(path);
    var cache = try vc.Cache.open(a, path.ptr);
    defer _ = std.c.unlink(path.ptr);
    defer cache.deinit();
    var dag = eg.ExprDag.init(a);
    defer dag.deinit();
    dag.root = try dag.add(.add, try dag.param(0), try dag.konst(0), 0);
    var cold = try vc.superoptCached(&cache, a, &dag, .{});
    defer cold.deinit();
    var warm = try vc.superoptCached(&cache, a, &dag, .{});
    defer warm.deinit();
    if (cold.cache_hit or !warm.cache_hit) return error.CacheMismatch;
    try stdout.print("superoptimizer cold_ns={d} warm_ns={d}\n", .{ cold.elapsed_ns, warm.elapsed_ns });
    try cmdAccelInfo(stdout);
    var data: [1536]u8 = undefined;
    for (0..128) |i| @memcpy(data[i * 12 ..][0..12], "let x = 42;\n");
    const src = &data;
    if (sme.hasSme2() and sme.probeSvlBytes() == 64) {
        var out: [src.len]u8 = undefined;
        var ref: [src.len]u8 = undefined;
        const scan = try sme.emitSme2ByteClassScan();
        defer scan.deinit();
        const t = inc.now();
        const pos = try sme.memchr(src, ';');
        scan.run(src.ptr, src.len, &out);
        const dt = inc.now() - t;
        sme.scalarByteClassScan(src.ptr, src.len, &ref);
        if (pos != 10 or !std.mem.eql(u8, &out, &ref)) return error.ScanMismatch;
        try stdout.print("SME2 scan_ns={d}\n", .{dt});
    } else try stdout.print("SME2 requires 64-byte SVL\n", .{});
    const lex = @import("../accel/pmull_lexer.zig");
    const start = inc.now();
    const tokens = try lex.lexSimd(a, src);
    defer a.free(tokens);
    const elapsed = inc.now() - start;
    const expected = try lex.lexScalar(a, src);
    defer a.free(expected);
    if (!std.mem.eql(u8, std.mem.sliceAsBytes(tokens), std.mem.sliceAsBytes(expected))) return error.LexMismatch;
    const code = [_]u32{ 0xd2800540, 0xd61f0300 };
    var h = try sfi.loadGuest(&code);
    defer h.deinit();
    const t = inc.now();
    if ((try sfi.invoke(&h, 0, 0)).value != 42) return error.SfiMismatch;
    try stdout.print("sandbox invoke_ns={d} lexer_ns={d}\n", .{ inc.now() - t, elapsed });
    var engine = inc.IncrementalExecEngine.init(a);
    defer engine.deinit();
    var inputs = inc.CapInputs.init(a);
    defer inputs.deinit();
    const graph = inc.CallGraph{ .nodes = &.{.{ .fn_id = 0, .body_val_id = inc.hash(std.mem.asBytes(&code)) }}, .target_isa = .aarch64 };
    const Exec = struct {
        fn run(g: *sfi.GuestHandle, _: u32) !inc.Verdict {
            return .{ .exit_code = (try sfi.invoke(g, 0, 0)).exit_code };
        }
    };
    for (0..2) |i| {
        const report = try engine.runSuite(graph, &inputs, &.{0}, &h, Exec.run);
        defer report.deinit(a);
        if (report.cache_hits != i) return error.CacheMismatch;
        try stdout.print("incremental hits={d} suite_ns={d}\n", .{ i, report.elapsed_ns });
    }
}

pub const IncTestStats = struct { timed_out: usize = 0, passed: usize = 0, failed: usize = 0, executed_tests: usize = 0, cache_hits: usize = 0, impure_forced: usize = 0, code_words: u32 = 0, elapsed_ns: u64 = 0 };
const TestState = struct { duration_ms: f64 = 0, expect_panic: ?bool = null, status: enum { cached, ok, failed, timeout } = .cached };
const LazySuite = struct {
    argc: u64,
    argv_ptr: u64,
    gpa: Allocator,
    module: *const ssa.Module,
    states: []TestState,
    timeout_ms: u32,
    arena: ?jit.JitArena = null,
    words: u32 = 0,
    fn execute(self: *@This(), id: u32) !inc.Verdict {
        if (self.arena == null) {
            var code = try aarch64.compileModule(self.gpa, self.module, .native);
            defer code.deinit(self.gpa);
            self.arena = try jit.JitArena.load(self.gpa, &code);
            std.mem.writeInt(u64, self.arena.?.globals[0..8], self.argc, .little);
            std.mem.writeInt(u64, self.arena.?.globals[8..16], self.argv_ptr, .little);
            self.words = code.code_words;
        }
        const state = &self.states[id];
        const start = inc.now();
        const outcome = try self.arena.?.callTestWithTimeout(id, self.timeout_ms);
        state.duration_ms = @as(f64, @floatFromInt(inc.now() - start)) / 1e6;
        state.status = if (outcome == .timed_out) .timeout else if (if (state.expect_panic.?) outcome == .panicked else outcome == .passed) .ok else .failed;
        return .{ .exit_code = @intFromBool(state.status != .ok) };
    }
};

const default_selection = @import("../sema/workspace/mod.zig").LoadOptions{};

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
    argc: u64 = 0,
    argv_ptr: u64 = 0,
    feature_key: @import("../cas.zig").ContentId,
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
    var ids: std.ArrayList(u32) = .empty;
    for (tests) |t| {
        states[t.fn_id].expect_panic = t.should_panic;
        if (!t.ignored) try ids.append(a, t.fn_id);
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
    var engine = inc.IncrementalExecEngine.init(gpa);
    defer engine.deinit();
    engine.store.reloadMapped(path.ptr) catch |err| if (err != error.OpenFailed) return err;
    var inputs = inc.CapInputs.init(gpa);
    defer inputs.deinit();
    var ctx: LazySuite = .{ .gpa = gpa, .module = module, .states = states, .argc = argc, .argv_ptr = argv_ptr, .timeout_ms = timeout_ms };
    defer if (ctx.arena) |*arena| arena.deinit();
    const report = try engine.runSuite(.{ .nodes = nodes, .target_isa = .aarch64 }, &inputs, ids.items, &ctx, LazySuite.execute);
    defer report.deinit(gpa);
    var stats: IncTestStats = .{ .executed_tests = report.executed_tests, .cache_hits = report.cache_hits, .impure_forced = report.impure_forced, .elapsed_ns = report.elapsed_ns, .code_words = ctx.words };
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
    if (report.executed_tests > 0) {
        // runSuite treats every stored verdict as success. Persist only passes.
        var rejected: std.ArrayList(inc.Digest) = .empty;
        var it = engine.store.vs.iterator();
        while (it.next()) |v| if (v.value_ptr.exit_code != 0) {
            try rejected.append(a, v.key_ptr.*);
        };
        for (rejected.items) |key| _ = engine.store.vs.remove(key);
        try ensureParentDir(io, cache_path);
        try engine.store.saveAtomic(path.ptr);
    }
    return stats;
}

const Fixture = struct {
    const io = std.testing.io;
    tmp: std.testing.TmpDir,
    arena: std.heap.ArenaAllocator = .init(std.testing.allocator),
    fn init() Fixture {
        return .{ .tmp = std.testing.tmpDir(.{}) };
    }
    fn deinit(f: *Fixture) void {
        f.tmp.cleanup();
        f.arena.deinit();
    }
    fn path(f: *Fixture, name: []const u8) ![]const u8 {
        const a = f.arena.allocator();
        return std.fs.path.join(a, &.{ try f.tmp.dir.realPathFileAlloc(io, ".", a), name });
    }
    fn compile(f: *Fixture, src: []const u8, tests: bool) !lower.LoweredModule {
        const a = f.arena.allocator();
        try f.tmp.dir.writeFile(io, .{ .sub_path = "main.bl", .data = src });
        var ws = try main.workspace.Workspace.loadFromPathWithOptions(a, io, try f.path("main.bl"), .{ .include_tests = tests });
        var res = try main.resolve.resolveWorkspace(a, &ws);
        var tc = try main.typeck.checkWorkspace(a, &ws, &res);
        var result = try lower.lowerWorkspace(a, &ws, &res, &tc, .{ .mode = .native, .emit_macho_entry = false, .test_mode = tests, .test_panic_addr = @intFromPtr(&main.jit.blazeTestPanicUnwind) });
        if (tests) try useProcessTestArgs(a, &result, &tc);
        return result;
    }
};
test "Win64 emits a native loop with optional rodata" {
    const a = std.testing.allocator;
    for ([_]bool{ false, true }) |print| {
        var m: ssa.Module = .{};
        defer m.deinit(a);
        var b = try ssa.SsaBuilder.init(a, "main", &.{}, .u64);
        defer b.deinit();
        const start = try b.createBlock();
        const body = try b.createBlock();
        const done = try b.createBlock();
        b.switchToBlock(start);
        const counter = try b.stackAlloc(8, 8);
        try b.store64(counter, try b.constU64(0), 0);
        try b.jump(body);
        b.switchToBlock(body);
        const one = try b.constU64(1);
        const next = try b.add(try b.load64(counter, 0), one);
        try b.store64(counter, next, 0);
        if (print) {
            const str = try b.strPtr(try m.addRodata(a, "x"), 1);
            _ = try b.syscall(4, &.{ one, str, one });
        }
        try b.branch(try b.cmp(.cmp_lt, next, try b.constU64(42)), body, done);
        b.switchToBlock(done);
        try b.ret(next);
        const entry = try m.addFunction(a, try b.finish());
        const image = try emitWin64Pe(a, &m, entry, false);
        defer a.free(image);
        _ = try pe.verifyPe32Plus(image);
    }
}

test "Win64 arithmetic and loop images call main and import ExitProcess" {
    var f = Fixture.init();
    defer f.deinit();
    const a = std.testing.allocator;
    for ([_][]const u8{ "fn main() -> i32 { let mut x = 0; while x < 42 { x += 1; } x }", "fn main() -> i32 { 42 }" }) |src| {
        const l = try f.compile(src, false);
        var x = try x86.compileModule(a, &l.module, .native_win64);
        defer x.deinit(a);
        const entry = l.main_fn.?;
        const bytes = try linkX86(a, &x, entry, false, true);
        defer a.free(bytes);
        const layout = try pe.verifyPe32Plus(bytes);
        // Decode the entry stub directly. Host objdump may only support ELF.
        const text = bytes[pe.FILE_ALIGNMENT..][0..layout.text_vsize];
        try std.testing.expectEqual(layout.text_rva, layout.entry_rva);
        try std.testing.expectEqualSlices(u8, "\x48\x83\xec\x28\xe8", text[0..5]);
        const destination = 9 + @as(usize, std.mem.readInt(u32, text[5..9], .little));
        try std.testing.expectEqual(text.len - x.code_len + x.fn_byte_offsets.items[entry], destination);
        try std.testing.expectEqualSlices(u8, "\x89\xc1\xff\x15", text[9..13]);
        const slot = layout.text_rva + 17 + std.mem.readInt(u32, text[13..17], .little);
        try std.testing.expect(slot >= layout.iat_rva and slot < layout.iat_rva + layout.iat_size);
        try std.testing.expect(std.mem.find(u8, bytes, "ExitProcess\x00") != null);
    }
}
test "incremental .bl cold warm and selective edit" {
    if (comptime !is_darwin_arm64) return error.SkipZigTest;
    var f = Fixture.init();
    defer f.deinit();
    var out: Io.Writer.Allocating = .init(f.arena.allocator());
    const path = try f.path("inc.bxec");
    for ([_]usize{ 0, 2, 1 }) |hits| {
        const l = try f.compile(if (hits == 1) "#[test] fn a() -> i32 { 2 } #[test] fn b() {}" else "#[test] fn a() -> i32 { 1 } #[test] fn b() {}", true);
        var ignored: usize = 0;
        const r = try runIncrementalTests(&out.writer, .{
            .feature_key = default_selection.featureKey(),
            .gpa = std.testing.allocator,
            .io = std.testing.io,
            .module = &l.module,
            .tests = l.test_fns.items,
            .cache_path = path,
            .timeout_ms = 5000,
            .panic_addr = @intFromPtr(&main.jit.blazeTestPanicUnwind),
            .ignored = &ignored,
        });
        try std.testing.expect(r.passed == 2 and r.cache_hits == hits and r.executed_tests == 2 - hits);
        const before = out.written().len;
        var cases: std.ArrayList(reports.TestCase) = .empty;
        defer cases.deinit(std.testing.allocator);
        _ = try runIncrementalTests(&out.writer, .{
            .feature_key = default_selection.featureKey(),
            .gpa = std.testing.allocator,
            .io = std.testing.io,
            .module = &l.module,
            .tests = l.test_fns.items,
            .cache_path = path,
            .timeout_ms = 5000,
            .panic_addr = @intFromPtr(&main.jit.blazeTestPanicUnwind),
            .ignored = &ignored,
            .emit_lines = false,
            .cases_out = &cases,
        });
        try std.testing.expectEqual(before, out.written().len);
        try std.testing.expectEqual(2, cases.items.len);
        for (cases.items) |case| {
            try std.testing.expectEqual(.pass, case.status);
            try std.testing.expectEqualStrings("cached", case.detail orelse return error.ExpectedCacheHit);
        }
    }
}
test "superopt carry identity saves cycles and persists" {
    if (comptime !is_darwin_arm64) return error.SkipZigTest;
    var f = Fixture.init();
    defer f.deinit();
    const path = try f.path("super.cache");
    for (0..2) |i| {
        var l = try f.compile("fn sum(x:u64,y:u64)->u64 { (x ^ y) + ((x & y) << 1) } fn main()->u64 { sum(19,23) }", false);
        const sum = for (l.module.functions.items) |*func| {
            if (func.param_count == 2 and std.mem.indexOfScalar(ssa.Op, func.insts.items(.op), .bit_xor) != null) break func;
        } else return error.MissingCarryFunction;
        const before = sum.insts.len;
        const r = try runSuperoptPass(f.arena.allocator(), std.testing.io, &l.module, path);
        try std.testing.expect(r.rewritten_fns > 0 and sum.insts.len < before);
        try std.testing.expect(std.mem.indexOfScalar(ssa.Op, sum.insts.items(.op), .add) != null);
        try std.testing.expect(std.mem.indexOfScalar(ssa.Op, sum.insts.items(.op), .bit_xor) == null);
        var code = try aarch64.compileModule(std.testing.allocator, &l.module, .native);
        defer code.deinit(std.testing.allocator);
        var executable = try jit.JitArena.load(std.testing.allocator, &code);
        defer executable.deinit();
        try std.testing.expectEqual(42, try executable.call0(l.main_fn.?));
        try std.testing.expect(if (i == 0) r.saved_cycles > 0 else r.cache_hits > 0);
    }
}
test "SFI executes .bl returning 42" {
    if (comptime !is_darwin_arm64) return error.SkipZigTest;
    var f = Fixture.init();
    defer f.deinit();
    const l = try f.compile("fn main()->i32 { 42 }", false);
    var out: Io.Writer.Allocating = .init(f.arena.allocator());
    try std.testing.expect(try runSfiFast(std.testing.allocator, std.testing.io, &out.writer, &l.module, l.main_fn.?, false) == 42);
}
test "acceleration discovery and hardware report" {
    var f = Fixture.init();
    defer f.deinit();
    var out: Io.Writer.Allocating = .init(f.arena.allocator());
    try cmdAccelInfo(&out.writer);
    const hardware = try buildAccelInfoReport(f.arena.allocator());
    try std.testing.expectEqual(8, hardware.metrics.len);
    try std.testing.expectEqualStrings("ood-info", hardware.header.command);
    try std.testing.expect(std.mem.startsWith(u8, out.written(), "blaze ood-info: cpus="));
}

pub fn runSfiFast(a: Allocator, _: Io, stdout: anytype, m: *const ssa.Module, id: ssa.FnId, stats: bool) !u8 {
    if (comptime !is_darwin_arm64) return error.UnsupportedPlatform;
    const f = &m.functions.items[id];
    if (f.param_count != 0) return error.UnsupportedSfiFunction;
    var words: std.ArrayList(u32) = .empty;
    defer words.deinit(a);
    const regs = try a.alloc(u32, f.insts.len);
    defer a.free(regs);
    const last = try a.alloc(usize, regs.len);
    defer a.free(last);
    @memset(last, 0);
    const ops = f.insts.items(.op);
    const lhs = f.insts.items(.lhs);
    const rhs = f.insts.items(.rhs);
    for (ops, lhs, rhs, 0..) |op, x, y, i| {
        if (fallthroughJump(f, i) or op == .block or op == .nop or (op == .ret and x == ssa.NONE)) continue;
        if (op != .ret and !f.insts.items(.ty)[i].isInt()) return error.UnsupportedSfiOp;
        if (op == .const_u64) continue;
        if (op != .copy and op != .ret and op != .add and op != .sub and op != .bit_or) return error.UnsupportedSfiOp;
        if (x >= i) return error.UnsupportedSfiOp;
        last[x] = i;
        if (op != .copy and op != .ret) {
            if (y >= i) return error.UnsupportedSfiOp;
            last[y] = i;
        }
    }
    var live: [18]usize = @splat(0);
    for (ops, lhs, rhs, 0..) |op, x, y, i| {
        if (fallthroughJump(f, i) or op == .block or op == .nop) {
            if (last[i] != 0) return error.UnsupportedSfiOp;
            continue;
        }
        if (op == .ret) {
            if (i + 1 != ops.len) return error.UnsupportedSfiOp;
            try words.append(a, if (x == ssa.NONE) 0xd2800000 else 0xaa0003e0 | (regs[x] << 16));
            // Separate the program value from the SFI exit status. Store x0
            // at [x26, wzr, uxtw] in the guest heap, then leave with status 0.
            try words.appendSlice(a, &.{ 0xf83f4b40, 0xd2800000, 0xd61f0300 });
            break;
        }
        const rd: u32 = for (live, 0..) |end, r| {
            if (end <= i) break @intCast(r);
        } else return error.SfiRegisterPressure;
        regs[i] = rd;
        live[rd] = last[i];
        if (op == .const_u64) {
            const val = f.constValueAt(i);
            inline for (0..4) |j| {
                const imm: u32 = @as(u16, @truncate(val >> (16 * j)));
                if (j == 0 or imm != 0) try words.append(a, (if (j == 0) @as(u32, 0xd2800000) else 0xf2800000) | (@as(u32, @intCast(j)) << 21) | (imm << 5) | rd);
            }
        } else if (op == .copy) try words.append(a, 0xaa0003e0 | (regs[x] << 16) | rd) else {
            const base: u32 = if (op == .add) 0x8b000000 else if (op == .sub) 0xcb000000 else 0xaa000000;
            try words.append(a, base | (regs[y] << 16) | (regs[x] << 5) | rd);
        }
    } else return error.MissingReturn;
    var guest = try sfi.loadGuest(words.items);
    defer guest.deinit();
    const result = try sfi.invoke(&guest, 0, 8);
    if (result.exit_code != 0) return error.SfiGuestTrapped;
    const value = std.mem.readInt(u64, guest.heap()[0..8], .little);
    if (stats) try stdout.print("sfi-fast words={d} value={d}\n", .{ words.items.len, value });
    return @truncate(value);
}
// Lowering splits the parameter prologue from the body even for linear expressions.
fn fallthroughJump(f: *const ssa.Function, i: usize) bool {
    const ops = f.insts.items(.op);
    const aux = f.insts.items(.aux);
    return ops[i] == .jump and i + 1 < ops.len and ops[i + 1] == .block and aux[i] == aux[i + 1];
}

fn globalAddressImage(a: Allocator, offset: u32) !aarch64.CompiledModule {
    var code: aarch64.CompiledModule = .{};
    errdefer code.deinit(a);
    // Four relocation slots followed by RET. Return the patched address in x0.
    try code.words.appendSlice(a, &.{ 0, 0, 0, 0, 0xd65f03c0 });
    code.code_words = @intCast(code.words.items.len);
    try code.fn_byte_offsets.append(a, 0);
    try code.global_patches.append(a, .{ .word_idx = 0, .offset = offset, .rd = 0 });
    return code;
}

test "JitArena patches globals beyond the initial 256 bytes" {
    if (comptime !is_darwin_arm64) return error.SkipZigTest;
    const a = std.testing.allocator;
    var code = try globalAddressImage(a, 4096);
    defer code.deinit(a);
    var arena = try jit.JitArena.load(a, &code);
    defer arena.deinit();
    try std.testing.expect(arena.globals.len >= 4104);
    try std.testing.expectEqual(@intFromPtr(&arena.globals[4096]), try arena.call0(0));
}

test "Mach-O grows __bss by pages and rejects out-of-range ADRP" {
    const a = std.testing.allocator;
    var code = try globalAddressImage(a, 24576);
    defer code.deinit(a);
    const image = try main.macho.emitExecutable(a, &code, 0, "globals");
    defer a.free(image);
    const section = std.mem.indexOf(u8, image, "__bss") orelse return error.MissingBss;
    try std.testing.expectEqual(32768, std.mem.readInt(u64, image[section + 40 ..][0..8], .little));
    code.global_patches.items[0].offset = 0xffff_fff0;
    try std.testing.expectError(error.AdrpOutOfRange, main.macho.emitExecutable(a, &code, 0, "globals"));
}

/// The standalone test wrapper synthesizes argv and an empty envp. The CLI
/// supplies both in JIT globals, so retain only the ABI and Result handling.
pub fn useProcessTestArgs(gpa: Allocator, out: *lower.LoweredModule, tc: *main.typeck.TypeContext) !void {
    if (out.args_iter_ty == null and out.args_os_iter_ty == null) return;
    for (out.test_fns.items) |t| {
        const wrapper = &out.module.functions.items[t.fn_id];
        if (!std.mem.eql(u8, wrapper.name, "_blaze_test_entry")) return error.InvalidTestEntry;
        const i = std.mem.indexOfScalar(ssa.Op, wrapper.insts.items(.op), .call) orelse return error.InvalidTestEntry;
        const abi = out.fn_abis.items[wrapper.insts.items(.aux)[i]];
        const replacement = try lower.emitTestEntry(gpa, tc, abi, .{
            .test_mode = true,
            .test_panic_addr = @intFromPtr(&jit.blazeTestPanicUnwind),
        }, null);
        wrapper.deinit(gpa);
        wrapper.* = replacement;
    }
}

test "incremental globals and filesystem always execute with real argv and envp" {
    if (comptime !is_darwin_arm64) return error.SkipZigTest;
    var f = Fixture.init();
    defer f.deinit();
    const l = try f.compile(
        \\#[test] fn args() { assert_eq!(std::env::args().count(), 2usize); }
        \\#[test] fn env() { assert_eq!(std::env::var("CARGO_PKG_NAME").unwrap().as_str(), "sample"); }
        \\#[test] fn fs() { assert!(std::fs::metadata(".").unwrap().is_dir()); }
    , true);
    const argv = [_]?[*:0]const u8{ "sample", "second", null, "CARGO_PKG_NAME=sample", null };
    const path = try f.path("impure.bxec");
    var out: Io.Writer.Allocating = .init(f.arena.allocator());
    var ignored: usize = 0;
    for (0..2) |_| {
        const r = try runIncrementalTests(&out.writer, .{
            .feature_key = default_selection.featureKey(),
            .gpa = std.testing.allocator,
            .io = std.testing.io,
            .module = &l.module,
            .tests = l.test_fns.items,
            .cache_path = path,
            .timeout_ms = 5000,
            .panic_addr = @intFromPtr(&jit.blazeTestPanicUnwind),
            .ignored = &ignored,
            .emit_lines = false,
            .argc = 2,
            .argv_ptr = @intFromPtr(&argv),
        });
        try std.testing.expectEqual(3, r.passed);
        try std.testing.expectEqual(3, r.impure_forced);
        try std.testing.expectEqual(0, r.cache_hits);
    }
}

test "Result test entries propagate Err in ordinary and incremental JIT" {
    if (comptime !is_darwin_arm64) return error.SkipZigTest;
    var f = Fixture.init();
    defer f.deinit();
    const l = try f.compile(
        \\#[test] fn ok() -> Result<(), i32> { Ok(()) }
        \\#[test] fn err() -> Result<(), i32> { Err(7) }
    , true);
    const a = std.testing.allocator;
    var code = try aarch64.compileModule(a, &l.module, .native);
    defer code.deinit(a);
    var arena = try jit.JitArena.load(a, &code);
    defer arena.deinit();
    try std.testing.expectEqual(2, l.test_fns.items.len);
    for (l.test_fns.items) |t| {
        const outcome = try arena.callTestWithTimeout(t.fn_id, 5000);
        if (std.mem.endsWith(u8, t.name, "ok")) {
            try std.testing.expect(outcome == .passed);
        } else {
            try std.testing.expect(outcome == .panicked);
        }
    }
    const path = try f.path("result.bxec");
    var out: Io.Writer.Allocating = .init(f.arena.allocator());
    var ignored: usize = 0;
    for (0..2) |_| {
        const r = try runIncrementalTests(&out.writer, .{
            .feature_key = default_selection.featureKey(),
            .gpa = a,
            .io = std.testing.io,
            .module = &l.module,
            .tests = l.test_fns.items,
            .cache_path = path,
            .timeout_ms = 5000,
            .panic_addr = @intFromPtr(&jit.blazeTestPanicUnwind),
            .ignored = &ignored,
        });
        try std.testing.expectEqual(1, r.passed);
        try std.testing.expectEqual(1, r.failed);
    }
}

test "incremental direct global_addr and fs syscall require execution without helper names" {
    if (comptime !is_darwin_arm64) return error.SkipZigTest;
    var f = Fixture.init();
    defer f.deinit();
    const a = f.arena.allocator();
    var m: ssa.Module = .{};
    var tests: [2]lower.LoweredTest = undefined;
    for (&tests, [_][]const u8{ "globals", "close_invalid_fd" }, 0..) |*t, name, i| {
        var b = try ssa.SsaBuilder.init(a, name, &.{}, .void);
        defer b.deinit();
        const entry = try b.createBlock();
        b.switchToBlock(entry);
        try b.sealBlock(entry);
        if (i == 0) {
            _ = try b.load64(try b.globalAddr(0), 0);
        } else {
            _ = try b.syscall(6, &.{try b.constU64(std.math.maxInt(u64))});
        }
        try b.ret(null);
        t.* = .{ .fn_id = try m.addFunction(a, try b.finish()), .name = name, .should_panic = false, .ignored = false };
    }
    const path = try f.path("direct.bxec");
    var out: Io.Writer.Allocating = .init(a);
    var ignored: usize = 0;
    for (0..2) |_| {
        const r = try runIncrementalTests(&out.writer, .{
            .feature_key = default_selection.featureKey(),
            .gpa = std.testing.allocator,
            .io = std.testing.io,
            .module = &m,
            .tests = &tests,
            .cache_path = path,
            .timeout_ms = 5000,
            .panic_addr = 0,
            .ignored = &ignored,
        });
        try std.testing.expectEqual(2, r.passed);
        try std.testing.expectEqual(2, r.impure_forced);
        try std.testing.expectEqual(0, r.cache_hits);
    }
}
