const builtin = @import("builtin");
const std = @import("std");
const Allocator = std.mem.Allocator;
const Io = std.Io;
const reports = @import("report/mod.zig");
const main = @import("main.zig");
const ssa = main.ssa;
const lower = main.lower;
const aarch64 = main.aarch64;
const jit = main.jit;
const pe = @import("codegen/pe_coff.zig");
const inc = @import("ood2/incremental_exec.zig");
const eg = @import("ood/egraph_superopt.zig");
const vc = @import("ood/val_superopt_cache.zig");
const lazy = @import("ood/lazy_speculative.zig");
const sfi = @import("ood2/in_daemon_sfi.zig");
const is_darwin_arm64 = builtin.os.tag == .macos and builtin.cpu.arch == .aarch64;
const is_posix = builtin.os.tag == .macos or builtin.os.tag == .linux;
fn winStrings(a: Allocator, m: *const ssa.Module, id: ssa.FnId, out: *std.ArrayList(u8), depth: usize) !void {
    if (depth >= @min(512, m.functions.items.len)) return error.UnsupportedWin64Feature;
    const f = &m.functions.items[id];
    for (f.insts.items(.op), f.insts.items(.aux), f.insts.items(.lhs), f.insts.items(.rhs)) |op, target, off, len| {
        if (op == .call and !std.mem.startsWith(u8, m.functions.items[target].name, "__blaze_"))
            try winStrings(a, m, target, out, depth + 1);
        if (op == .str_ptr and len != 0) {
            if (@as(usize, off) + len > m.rodata.items.len) return error.UnsupportedWin64Feature;
            try out.appendSlice(a, m.rodata.items[off..][0..len]);
        }
    }
}
pub fn emitWin64Pe(a: Allocator, m: *const ssa.Module, entry: ssa.FnId, void_ret: bool) ![]u8 {
    const abi = @import("codegen/win64_abi.zig");
    const x86 = @import("codegen/x86_64.zig");
    var reachable: std.AutoArrayHashMapUnmanaged(ssa.FnId, void) = .empty;
    defer reachable.deinit(a);
    try reachable.put(a, entry, {});
    var prints = false;
    var idx: usize = 0;
    while (idx < reachable.count()) : (idx += 1) {
        const f = &m.functions.items[reachable.keys()[idx]];
        if (std.mem.eql(u8, f.name, "__blaze_fd_write_all")) prints = true;
        for (f.insts.items(.op), f.insts.items(.aux)) |op, target| {
            if (op == .call) try reachable.put(a, target, {});
            if (op == .syscall and target == 4) prints = true;
        }
    }
    var msg: std.ArrayList(u8) = .empty; defer msg.deinit(a);
    var code: x86.CompiledModule = .{}; defer code.deinit(a);
    var exit: ?u32 = if (void_ret) 0 else null;
    if (prints) {
        try winStrings(a, m, entry, &msg, 0);
        if (msg.items.len == 0) return error.UnsupportedWin64Feature;
        const f = &m.functions.items[entry];
        for (f.insts.items(.op), f.insts.items(.lhs)) |op, v|
            if (op == .ret and !void_ret and v != ssa.NONE and f.insts.items(.op)[v] == .const_u64) { exit = @truncate(f.constValueAt(v)); };
        if (exit == null) return error.UnsupportedWin64Feature;
    } else {
        for (m.functions.items) |*f| for (f.insts.items(.op)) |op|
            if (op == .global_addr or op == .extern_addr or op == .syscall) return error.UnsupportedWin64Feature;
        code = try x86.compileModule(a, m, .native);
    }
    var b: std.ArrayList(u8) = .empty; defer b.deinit(a);
    const frame = if (prints) abi.computeFrameSize(8, 1, 0) else abi.computeFrameSize(0, 0, 0);
    for (0..2) |_| {
        const size = b.items.len;
        const l = try pe.Layout.init(@max(1, size + code.asBytes().len), msg.items.len);
        b.clearRetainingCapacity();
        try abi.emitPrologue(&b, a, &.{}, frame);
        if (prints) {
            try abi.emitMovImm32(&b, a, .rcx, @bitCast(abi.STD_OUTPUT_HANDLE)); try abi.emitCallIat(&b, a, l.text_rva, l.iatRva(.GetStdHandle));
            try abi.emitMovRegReg64(&b, a, .rcx, .rax); try abi.emitLeaRip(&b, a, .rdx, l.text_rva, l.rdataRva(0));
            try abi.emitMovImm32(&b, a, .r8, @intCast(msg.items.len)); try abi.emitLeaRspDisp(&b, a, .r9, 40); try abi.emitStoreStackZero64(&b, a, 32);
            try abi.emitCallIat(&b, a, l.text_rva, l.iatRva(.WriteFile)); try abi.emitMovImm32(&b, a, .rcx, exit.?);
        } else {
            try b.append(a, 0xe8);
            const delta = if (size == 0) 0 else size + code.fn_byte_offsets.items[entry] - (b.items.len + 4);
            try b.appendSlice(a, &std.mem.toBytes(std.mem.nativeToLittle(i32, std.math.cast(i32, delta) orelse return error.ImageTooLarge)));
            if (void_ret) try abi.emitXorReg32(&b, a, .rcx) else try abi.emitMovRegReg64(&b, a, .rcx, .rax);
        }
        try abi.emitCallIat(&b, a, l.text_rva, l.iatRva(.ExitProcess)); try abi.emitEpilogue(&b, a, &.{}, frame);
    }
    try b.appendSlice(a, code.asBytes());
    const bytes = try pe.emitPe32Plus(a, b.items, msg.items, 0); errdefer a.free(bytes);
    _ = try pe.verifyPe32Plus(bytes); return bytes;
}

fn ensureParentDir(io: Io, path: []const u8) !void {
    const parent = std.fs.path.dirname(path) orelse return;
    if (parent.len == 0) return;
    if (Io.Dir.cwd().openDir(io, parent, .{})) |dir| { dir.close(io); return; } else |err| if (err != error.FileNotFound) return err;
    try Io.Dir.cwd().createDirPath(io, parent);
}

pub const SuperStats = struct { eligible_fns: u64 = 0, cache_hits: u64 = 0, cache_misses: u64 = 0, saved_cycles: u64 = 0, superopt_ms: f64 = 0 };
pub fn runSuperoptPass(gpa: Allocator, io: Io, module: *const ssa.Module, cache_path: []const u8) !SuperStats {
    if (comptime !is_darwin_arm64) return error.UnsupportedPlatform;
    const start = Io.Clock.Timestamp.now(io, .boot);
    try ensureParentDir(io, cache_path);
    const path = try gpa.dupeSentinel(u8, cache_path, 0); defer gpa.free(path);
    var cache = try vc.Cache.open(gpa, path); defer cache.deinit();
    var stats: SuperStats = .{};
    functions: for (module.functions.items) |*f| {
        if (f.param_count > 4 or !f.ret_type.isInt()) continue;
        for (f.param_types[0..f.param_count]) |ty| if (!ty.isInt()) continue :functions;
        var dag = eg.ExprDag.init(gpa); defer dag.deinit();
        const ids = try gpa.alloc(u32, f.insts.len); defer gpa.free(ids); @memset(ids, ssa.NONE);
        for (ids, 0..) |*id, i| {
            const ins = f.insts.get(i);
            if (ins.op == .ret) {
                if (i + 1 != ids.len or ins.lhs >= i or ids[ins.lhs] == ssa.NONE) continue :functions;
                dag.root = ids[ins.lhs];
                break;
            }
            if (fallthroughJump(f, i) or ins.op == .block or ins.op == .nop) continue;
            if (!ins.ty.isInt()) continue :functions;
            const ok = struct { fn get(arr: []const u32, lim: usize, v: u32) ?u32 { return if (v < lim and arr[v] != ssa.NONE) arr[v] else null; } }.get;
            id.* = switch (ins.op) {
                .param => try dag.param(ins.aux),
                .const_u64 => try dag.konst(f.constValueAt(i)),
                .copy => ok(ids, i, ins.lhs) orelse continue :functions,
                .select => try dag.add(.select, ok(ids, i, ins.lhs) orelse continue :functions, ok(ids, i, ins.rhs) orelse continue :functions, ok(ids, i, ins.aux) orelse continue :functions),
                else => blk: {
                    const op: eg.Op = switch (ins.op) {
                        .add => .add, .sub => .sub, .mul => .mul,
                        .bit_and => .and_, .bit_or => .or_, .bit_xor => .xor,
                        .shl => .shl, .lsr => .lsr, .asr => .asr,
                        .cmp_eq => .eq, .cmp_lt => .lt_s,
                        else => continue :functions,
                    };
                    break :blk try dag.add(op, ok(ids, i, ins.lhs) orelse continue :functions, ok(ids, i, ins.rhs) orelse continue :functions, 0);
                },
            };
        } else continue;
        var result = try vc.superoptCached(&cache, gpa, &dag, .{}); defer result.deinit();
        stats.eligible_fns += 1;
        if (result.cache_hit) stats.cache_hits += 1 else stats.cache_misses += 1;
        stats.saved_cycles += result.entry.cycle_savings;
    }
    const ns: i96 = @max(@as(i96, 1), start.durationTo(Io.Clock.Timestamp.now(io, .boot)).raw.nanoseconds);
    stats.superopt_ms = @as(f64, @floatFromInt(ns)) / @as(f64, std.time.ns_per_ms);
    return stats;
}
const sme = @import("ood2/sme2_512bit.zig");
pub fn cmdOodInfo(stdout: anytype) !void {
    if (comptime !is_darwin_arm64) return stdout.print("blaze ood-info: cpus={d} os={s} arch={s} feat_sme=false feat_sme2=false sme_svl_bytes=0 sfi_supported=false metal=unavailable\n", .{ try std.Thread.getCpuCount(), @tagName(builtin.os.tag), @tagName(builtin.cpu.arch) });
    const hw = @import("ood/ldnp_branchless_sme2.zig").probeHwFeatures();
    try stdout.print("blaze ood-info: cpus={d} l1d_bytes={d} l1i_bytes={d} cacheline_bytes={d} feat_sme={} feat_sme2={} feat_dotprod={} feat_i8mm={} sme_svl_bytes={d} sfi_supported={}\n", .{ try std.Thread.getCpuCount(), hw.l1d_bytes, hw.l1i_bytes, hw.cacheline_bytes, hw.feat_sme, hw.feat_sme2 and sme.hasSme2(), hw.feat_dotprod, hw.feat_i8mm, @max(hw.sme_svl_bytes, sme.probeSvlBytes()), sfi.supported });
    const gpu = @import("ood2/metal_zerocopy.zig").MetalContext.init() catch |err| return if (err == error.MetalUnavailable) stdout.print("blaze ood-info: metal=unavailable\n", .{}) else err;
    defer gpu.deinit();
    try stdout.print("blaze ood-info: metal_device=\"{s}\" unified_memory=true metal_compile_ms={d:.3}\n", .{ gpu.device_name, gpu.compile_ms });
}
/// Report strings and chip storage live in the caller's report arena.
pub fn buildOodInfoReport(a: Allocator) !reports.Report {
    const hw = if (is_darwin_arm64) @import("ood/ldnp_branchless_sme2.zig").probeHwFeatures() else {};
    const sme2 = is_darwin_arm64 and hw.feat_sme2 and sme.hasSme2();
    const svl = if (is_darwin_arm64) @max(hw.sme_svl_bytes, sme.probeSvlBytes()) else 0;
    const supported = is_darwin_arm64 and sfi.supported;
    const device: ?[]const u8 = if (is_darwin_arm64) gpu: {
        const ctx = @import("ood2/metal_zerocopy.zig").MetalContext.init() catch |err| {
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

pub fn cmdBenchOod(a: Allocator, io: Io, stdout: anytype) !void {
    if (comptime !is_darwin_arm64) return error.UnsupportedPlatform;
    const specs = [_]lazy.FnSpec{.{.callees=&.{1}}, .{}};
    const j = try lazy.LazySpeculativeJit.init(a, &specs, .{.max_workers=1}); defer j.deinit();
    const r = try j.runEntry(0, 40, 0);
    if (r.result != lazy.evalReference(&specs, 0, 40, 0)) return error.SpecMismatch;
    try stdout.print("OOD-1 speculative_ns={d}\n", .{r.total_ns});
    var nonce: u128 = undefined; io.random(std.mem.asBytes(&nonce));
    const path = try std.fmt.allocPrintSentinel(a, "/tmp/blaze-ood-{x}", .{nonce}, 0); defer a.free(path);
    var cache = try vc.Cache.open(a, path.ptr); defer _ = std.c.unlink(path.ptr); defer cache.deinit();
    var dag = eg.ExprDag.init(a); defer dag.deinit();
    dag.root = try dag.add(.add, try dag.param(0), try dag.konst(0), 0);
    var cold = try vc.superoptCached(&cache, a, &dag, .{}); defer cold.deinit();
    var warm = try vc.superoptCached(&cache, a, &dag, .{}); defer warm.deinit();
    if (cold.cache_hit or !warm.cache_hit) return error.CacheMismatch;
    try stdout.print("OOD-4 cold_ns={d} warm_ns={d}\n", .{cold.elapsed_ns, warm.elapsed_ns});
    try cmdOodInfo(stdout);
    var data: [1536]u8 = undefined; for (0..128) |i| @memcpy(data[i*12..][0..12], "let x = 42;\n"); const src = &data;
    if (sme.hasSme2() and sme.probeSvlBytes() == 64) {
        var out: [src.len]u8 = undefined; var ref: [src.len]u8 = undefined;
        const scan = try sme.emitSme2ByteClassScan(); defer scan.deinit();
        const t = inc.now(); const pos = try sme.memchr(src, ';'); scan.run(src.ptr, src.len, &out);
        const dt = inc.now()-t; sme.scalarByteClassScan(src.ptr, src.len, &ref);
        if (pos != 10 or !std.mem.eql(u8, &out, &ref)) return error.ScanMismatch;
        try stdout.print("OOD-5 scan_ns={d}\n", .{dt});
    } else try stdout.print("OOD-5 requires 64-byte SVL\n", .{});
    const lex = @import("ood2/pmull_lexer.zig"); const start = inc.now();
    const tokens = try lex.lexSimd(a, src); defer a.free(tokens); const elapsed = inc.now()-start;
    const expected = try lex.lexScalar(a, src); defer a.free(expected);
    if (!std.mem.eql(u8, std.mem.sliceAsBytes(tokens), std.mem.sliceAsBytes(expected))) return error.LexMismatch;
    const code = [_]u32{0xd2800540,0xd61f0300}; var h = try sfi.loadGuest(&code); defer h.deinit();
    const t = inc.now(); if ((try sfi.invoke(&h,0,0)).value != 42) return error.SfiMismatch;
    try stdout.print("OOD-7 invoke_ns={d} lexer_ns={d}\n", .{inc.now()-t, elapsed});
    var engine = inc.IncrementalExecEngine.init(a); defer engine.deinit();
    var inputs = inc.CapInputs.init(a); defer inputs.deinit();
    const graph = inc.CallGraph{.nodes=&.{.{.fn_id=0,.body_val_id=inc.hash(std.mem.asBytes(&code))}},.target_isa=.aarch64};
    const Exec = struct { fn run(g: *sfi.GuestHandle, _: u32) !inc.Verdict { return .{.exit_code=(try sfi.invoke(g,0,0)).exit_code}; } };
    for (0..2) |i| {
        const report = try engine.runSuite(graph,&inputs,&.{0},&h,Exec.run); defer report.deinit(a);
        if (report.cache_hits != i) return error.CacheMismatch;
        try stdout.print("OOD-8 hits={d} suite_ns={d}\n", .{i, report.elapsed_ns});
    }
}

pub const IncTestStats = struct { timed_out: usize = 0, passed: usize = 0, failed: usize = 0, executed_tests: usize = 0, cache_hits: usize = 0, impure_forced: usize = 0, code_words: u32 = 0, elapsed_ns: u64 = 0 };
const TestState = struct { duration_ms: f64 = 0, expect_panic: ?bool = null, status: enum { cached, ok, failed, timeout } = .cached };
const LazySuite = struct {
    gpa: Allocator, module: *const ssa.Module, states: []TestState, timeout_ms: u32,
    arena: ?jit.JitArena = null, words: u32 = 0,
    fn execute(self: *@This(), id: u32) !inc.Verdict {
        if (self.arena == null) {
            var code = try aarch64.compileModule(self.gpa, self.module, .native);
            defer code.deinit(self.gpa);
            self.arena = try jit.JitArena.load(self.gpa, &code);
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

pub fn runIncrementalTests(gpa: Allocator, io: Io, stdout: anytype, module: *const ssa.Module, tests: []const lower.LoweredTest, cache_path: []const u8, timeout_ms: u32, panic_addr: u64, ignored: *usize) !IncTestStats {
    return runIncrementalTestsWithCases(gpa, io, stdout, module, tests, cache_path, timeout_ms, panic_addr, ignored, true, null);
}

pub fn runIncrementalTestsWithCases(gpa: Allocator, io: Io, stdout: anytype, module: *const ssa.Module, tests: []const lower.LoweredTest, cache_path: []const u8, timeout_ms: u32, panic_addr: u64, ignored: *usize, emit_lines: bool, cases_out: ?*std.ArrayList(reports.TestCase)) !IncTestStats {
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
        h.update(&.{ f.param_count, @backingInt(f.ret_type), if (state.expect_panic) |p| @intFromBool(p) else 2 });
        // Hash per-instruction with ASLR-normalized panic_addr and content-addressed str_ptr.
        inline for (.{ f.param_types[0..f.param_count], f.call_args.items, f.phi_incomings.items, f.blocks.items, f.block_preds.items }) |col| {
            h.update(std.mem.asBytes(&@as(u64, col.len)));
            h.update(std.mem.sliceAsBytes(col));
        }
        var cap: inc.Cap = .{};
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
                .extern_addr => cap.unknown_io = true,
                .call_indirect => if (panic_addr == 0 or f_ops[aux] != .const_u64 or f.constValueAt(aux) != panic_addr) { cap.unknown_io = true; },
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
        std.mem.sort(u32, calls.items, {}, std.sort.asc(u32));
        var n: usize = 0;
        for (calls.items) |to| if (n == 0 or calls.items[n - 1] != to) { calls.items[n] = to; n += 1; };
        node.* = .{ .fn_id = @intCast(id), .callees = calls.items[0..n], .capability_mask = cap, .body_val_id = undefined };
        h.final(&node.body_val_id);
    }
    const path = try a.dupeSentinel(u8, cache_path, 0);
    var engine = inc.IncrementalExecEngine.init(gpa);
    defer engine.deinit();
    engine.store.reloadMapped(path.ptr) catch |err| if (err != error.OpenFailed) return err;
    var inputs = inc.CapInputs.init(gpa);
    defer inputs.deinit();
    var ctx: LazySuite = .{ .gpa = gpa, .module = module, .states = states, .timeout_ms = timeout_ms };
    defer if (ctx.arena) |*arena| arena.deinit();
    const report = try engine.runSuite(.{ .nodes = nodes, .target_isa = .aarch64 }, &inputs, ids.items, &ctx, LazySuite.execute);
    defer report.deinit(gpa);
    var stats: IncTestStats = .{ .executed_tests = report.executed_tests, .cache_hits = report.cache_hits, .impure_forced = report.impure_forced, .elapsed_ns = report.elapsed_ns, .code_words = ctx.words };
    for (tests) |t| {
        const status = states[t.fn_id].status;
        if (t.ignored) ignored.* += 1 else if (status == .failed or status == .timeout) stats.failed += 1 else stats.passed += 1;
        const label: []const u8 = if (t.ignored) "ignored" else switch (status) { .cached => "ok (cached)", .ok => "ok", .failed => "FAILED", .timeout => "TIMEOUT" };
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
        while (it.next()) |v| if (v.value_ptr.exit_code != 0) { try rejected.append(a, v.key_ptr.*); };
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
    fn init() Fixture { return .{ .tmp = std.testing.tmpDir(.{}) }; }
    fn deinit(f: *Fixture) void { f.tmp.cleanup(); f.arena.deinit(); }
    fn path(f: *Fixture, name: []const u8) ![]const u8 {
        const a = f.arena.allocator();
        return std.fs.path.join(a, &.{try f.tmp.dir.realPathFileAlloc(io, ".", a), name});
    }
    fn compile(f: *Fixture, src: []const u8, tests: bool) !lower.LoweredModule {
        const a = f.arena.allocator();
        try f.tmp.dir.writeFile(io, .{ .sub_path = "main.bl", .data = src });
        var ws = try main.workspace.Workspace.loadFromPathWithOptions(a, io, try f.path("main.bl"), .{ .include_tests = tests });
        var res = try main.resolve.resolveWorkspace(a, &ws);
        var tc = try main.typeck.checkWorkspace(a, &ws, &res);
        return lower.lowerWorkspace(a, &ws, &res, &tc, .{ .mode = .native, .emit_macho_entry = false, .test_mode = tests, .test_panic_addr = @intFromPtr(&main.jit.blazeTestPanicUnwind) });
    }
};
test "Win64 optimized .bl images disassemble" {
    var f = Fixture.init(); defer f.deinit();
    const a = f.arena.allocator();
    for ([_][]const u8{ "fn main() { println!(\"hello\"); }", "fn main() -> i32 { 42 }" }, 0..) |src, i| {
        var l = try f.compile(src, false);
        _ = try main.opt.optimizeModule(a, &l.module);
        const bytes = try emitWin64Pe(std.testing.allocator, &l.module, l.main_fn.?, i == 0);
        defer std.testing.allocator.free(bytes);
        _ = try pe.verifyPe32Plus(bytes);
        if (i == 0) try std.testing.expect(std.mem.indexOf(u8, bytes, "hello\n") != null);
        try f.tmp.dir.writeFile(std.testing.io, .{ .sub_path = "out.exe", .data = bytes });
        const r = try std.process.run(a, std.testing.io, .{ .argv = &.{ "/usr/bin/objdump", "-h", "-d", try f.path("out.exe") } });
        try std.testing.expect(r.term == .exited and r.term.exited == 0);
        for ([_][]const u8{ ".text", ".rdata", ".idata" }) |s| try std.testing.expect(std.mem.indexOf(u8, r.stdout, s) != null);
    }
}
test "incremental .bl cold warm and selective edit" {
    var f = Fixture.init(); defer f.deinit();
    var out: Io.Writer.Allocating = .init(f.arena.allocator());
    const path = try f.path("inc.bxec");
    for ([_]usize{ 0, 2, 1 }) |hits| {
        const l = try f.compile(if (hits == 1) "#[test] fn a() -> i32 { 2 } #[test] fn b() {}" else "#[test] fn a() -> i32 { 1 } #[test] fn b() {}", true);
        var ignored: usize = 0;
        const r = try runIncrementalTests(std.testing.allocator, std.testing.io, &out.writer, &l.module, l.test_fns.items, path, 5000, @intFromPtr(&main.jit.blazeTestPanicUnwind), &ignored);
        try std.testing.expect(r.passed == 2 and r.cache_hits == hits and r.executed_tests == 2 - hits);
        const before = out.written().len;
        var cases: std.ArrayList(reports.TestCase) = .empty;
        defer cases.deinit(std.testing.allocator);
        _ = try runIncrementalTestsWithCases(std.testing.allocator, std.testing.io, &out.writer, &l.module, l.test_fns.items, path, 5000, @intFromPtr(&main.jit.blazeTestPanicUnwind), &ignored, false, &cases);
        try std.testing.expectEqual(before, out.written().len);
        try std.testing.expectEqual(2, cases.items.len);
        for (cases.items) |case| {
            try std.testing.expectEqual(.pass, case.status);
            try std.testing.expectEqualStrings("cached", case.detail orelse return error.ExpectedCacheHit);
        }
    }
}
test "superopt carry identity saves cycles and persists" {
    var f = Fixture.init(); defer f.deinit();
    const path = try f.path("super.cache");
    for (0..2) |i| {
        var l = try f.compile("fn sum(x:u64,y:u64)->u64 { (x ^ y) + ((x & y) << 1) } fn main()->u64 { sum(1,2) }", false);
        const r = try runSuperoptPass(std.testing.allocator, std.testing.io, &l.module, path);
        try std.testing.expect(if (i == 0) r.saved_cycles > 0 else r.cache_hits > 0);
    }
}
test "SFI executes .bl returning 42" {
    var f = Fixture.init(); defer f.deinit();
    const l = try f.compile("fn main()->i32 { 42 }", false);
    var out: Io.Writer.Allocating = .init(f.arena.allocator());
    try std.testing.expect(try runSfiFast(std.testing.allocator, std.testing.io, &out.writer, &l.module, l.main_fn.?, false) == 42);
}
test "OOD discovery and speculation" {
    var f = Fixture.init(); defer f.deinit();
    const l = try f.compile("fn main()->i32 { 42 }", false);
    var out: Io.Writer.Allocating = .init(f.arena.allocator());
    try cmdOodInfo(&out.writer);
    const hardware = try buildOodInfoReport(f.arena.allocator());
    try std.testing.expectEqual(8, hardware.metrics.len);
    const r = try runSpeculativePass(std.testing.allocator, &l.module, l.main_fn.?);
    try std.testing.expect(out.written().len > 0 and r.compiled_total > 0);
}

pub fn runSfiFast(a: Allocator, _: Io, stdout: anytype, m: *const ssa.Module, id: ssa.FnId, stats: bool) !u8 {
    if (comptime !is_darwin_arm64) return error.UnsupportedPlatform;
    const f = &m.functions.items[id];
    if (f.param_count != 0) return error.UnsupportedSfiFunction;
    var words: std.ArrayList(u32) = .empty; defer words.deinit(a);
    const regs = try a.alloc(u32, f.insts.len); defer a.free(regs);
    const last = try a.alloc(usize, regs.len); defer a.free(last); @memset(last, 0);
    const ops = f.insts.items(.op); const lhs = f.insts.items(.lhs); const rhs = f.insts.items(.rhs);
    for (ops, lhs, rhs, 0..) |op, x, y, i| {
        if (fallthroughJump(f, i) or op == .block or op == .nop or op == .const_u64 or (op == .ret and x == ssa.NONE)) continue;
        if (op != .ret and !f.insts.items(.ty)[i].isInt()) return error.UnsupportedSfiOp;
        if (op != .copy and op != .ret and op != .add and op != .sub and op != .bit_or) return error.UnsupportedSfiOp;
        if (x >= i) return error.UnsupportedSfiOp;
        last[x] = i;
        if (op != .copy and op != .ret) { if (y >= i) return error.UnsupportedSfiOp; last[y] = i; }
    }
    var live: [18]usize = @splat(0);
    for (ops, lhs, rhs, 0..) |op, x, y, i| {
        if (fallthroughJump(f, i) or op == .block or op == .nop) { if (last[i] != 0) return error.UnsupportedSfiOp; continue; }
        if (op == .ret) {
            if (i + 1 != ops.len) return error.UnsupportedSfiOp;
            try words.append(a, if (x == ssa.NONE) 0xd2800000 else 0xaa0003e0 | (regs[x] << 16));
            try words.append(a, 0xd61f0300); break;
        }
        const rd: u32 = for (live, 0..) |end, r| { if (end <= i) break @intCast(r); } else return error.SfiRegisterPressure;
        regs[i] = rd; live[rd] = last[i];
        if (op == .const_u64) {
            const val = f.constValueAt(i);
            inline for (0..4) |j| {
                const imm: u32 = @as(u16, @truncate(val >> (16 * j)));
                if (j == 0 or imm != 0) try words.append(a, (if (j == 0) @as(u32, 0xd2800000) else 0xf2800000) | (@as(u32,@intCast(j)) << 21) | (imm << 5) | rd);
            }
        } else if (op == .copy) try words.append(a, 0xaa0003e0 | (regs[x] << 16) | rd) else {
            const base: u32 = if (op == .add) 0x8b000000 else if (op == .sub) 0xcb000000 else 0xaa000000;
            try words.append(a, base | (regs[y] << 16) | (regs[x] << 5) | rd);
        }
    } else return error.MissingReturn;
    try sfi.checkSfiGuestCode(words.items);
    var guest = try sfi.loadGuest(words.items); defer guest.deinit();
    const result = try sfi.invoke(&guest, 0, 0);
    if (stats) try stdout.print("sfi-fast words={d} value={d}\n", .{ words.items.len, result.value });
    return @truncate(result.value);
}
// Traverse each reachable body once without replaying recursion.
pub fn runSpeculativePass(gpa: Allocator, module: *const ssa.Module, entry: ssa.FnId) !lazy.Stats {
    if (comptime !is_darwin_arm64) return error.UnsupportedPlatform;
    var arena = std.heap.ArenaAllocator.init(gpa); defer arena.deinit();
    const a = arena.allocator(); const n = module.functions.items.len;
    const specs = try a.alloc(lazy.FnSpec, n); @memset(specs, .{});
    const seen = try a.alloc(bool, n); @memset(seen, false); seen[entry] = true;
    const queue = try a.alloc(u32, n); queue[0] = entry;
    var end: usize = 1; var pos: usize = 0;
    while (pos < end) : (pos += 1) {
        const id = queue[pos]; const f = &module.functions.items[id]; const start = end;
        for (f.insts.items(.op), f.insts.items(.aux)) |op, target| {
            if ((op == .call or op == .fn_ptr) and !seen[target]) {
                seen[target] = true; queue[end] = target; end += 1;
            }
        }
        specs[id] = .{ .callees = queue[start..end], .compile_ir_ops = @intCast(@min(f.insts.len, 65535)) };
    }
    const j = try lazy.LazySpeculativeJit.init(gpa, specs, .{}); defer j.deinit();
    return (try j.runEntry(entry, 0, 0)).stats;
}

// Lowering splits the parameter prologue from the body even for linear expressions.
fn fallthroughJump(f: *const ssa.Function, i: usize) bool {
    const ops = f.insts.items(.op);
    const aux = f.insts.items(.aux);
    return ops[i] == .jump and i + 1 < ops.len and ops[i+1] == .block and aux[i] == aux[i+1];
}
