//! Scalar map ABI. Each invocation evaluates fn kernel(tid: u32) -> u32.
//! Only the generated wrapper can address device memory.
const std = @import("std");
const gpu = @import("../codegen/gpu/mod.zig");
const lower = @import("../sema/lower.zig");
const ssa = lower.ssa;
const common = @import("common.zig");
const eq = common.eq;
const Bytes = common.Bytes;
const Allocator = std.mem.Allocator;
const Io = std.Io;

pub fn command(a: Allocator, io: Io, args: []const Bytes, out: *Io.Writer) !u8 {
    if (args.len == 2 and eq(args[0], "run")) return execute(a, io, args[1], null, out);
    if (args.len == 3 and eq(args[0], "emit") and std.mem.startsWith(u8, args[1], "--target=")) {
        const target = std.StaticStringMap(gpu.GpuTarget).initComptime(.{
            .{ "metal", .metal_msl }, .{ "ptx", .nvidia_ptx }, .{ "wgsl", .wgsl }, .{ "spirv", .spirv },
        }).get(args[1][9..]) orelse return common.diagnose("expected metal, ptx, wgsl or spirv", .{});
        return execute(a, io, args[2], target, out);
    }
    return common.diagnose("usage: blaze gpu run FILE | blaze gpu emit --target=metal|ptx|spirv|wgsl FILE", .{});
}

pub fn execute(a: Allocator, io: Io, path: Bytes, target: ?gpu.GpuTarget, out: *Io.Writer) !u8 {
    var scratch = std.heap.ArenaAllocator.init(a);
    defer scratch.deinit();
    const source = try lower.workspace.readSource(Io.Dir.cwd(), io, scratch.allocator(), path);
    var kernel = compile(a, source) catch |err| return common.diagnose("{s}: {s} (expected straight-line fn kernel(tid: u32) -> u32)", .{ path, @errorName(err) });
    defer kernel.deinit(a);
    const bytes = try gpu.archive_cache.cachedEmit(a, io, &kernel, target orelse .metal_msl);
    defer a.free(bytes);
    if (target != null) {
        try out.writeAll(bytes);
    } else {
        var result = try runMetal(a, io, bytes, kernel.name);
        defer result.pool.deinit();
        const words = result.pool.words(0)[0..count];
        var sum: u64 = 0;
        for (words) |word| sum += word;
        try out.print("{s}: {d} threads, {d:.2} us, first={d} last={d} sum={d}\n", .{ kernel.name, count, result.us, words[0], words[count - 1], sum });
    }
    return 0;
}

fn compile(a: Allocator, source: Bytes) !ssa.Function {
    var ws = try lower.workspace.Workspace.loadFromSource(a, "gpu", source);
    defer ws.deinit(a);
    if (ws.totalParseErrors() != 0 or ws.files.items(.lexed)[0].invalid_count != 0) return error.ParseFailed;
    var res = try lower.resolve.resolveWorkspace(a, &ws);
    defer res.deinit(a);
    if (res.error_count != 0) return error.ResolveFailed;
    var tc = try lower.typeck.checkWorkspace(a, &ws, &res);
    defer tc.deinit(a);
    if (tc.error_count != 0) return error.TypeCheckFailed;
    var mod = try lower.lowerWorkspace(a, &ws, &res, &tc, .{ .mode = .native });
    defer mod.deinit(a);
    const id = mod.findFn(&ws, "kernel") orelse return error.MissingKernel;
    const sig = tc.fn_sigs.get(mod.fn_abis.items[id].item_id) orelse return error.InvalidGpuSignature;
    if (sig.param_len != 1 or tc.fnSigParams(sig)[0].ty != lower.typeck.TY_U32 or sig.ret_ty != lower.typeck.TY_U32) return error.InvalidGpuSignature;
    const f = &mod.module.functions.items[id];
    if (f.param_count != 1) return error.UnsupportedGpuControlFlow;

    // Native lowering widens integers to machine words. Restrict the map
    // to operations commuting with projection to the low 32 bits.
    var b = try ssa.SsaBuilder.init(a, "blaze_map", &.{ .ptr, .u32 }, .void);
    defer b.deinit();
    const entry = try b.createBlock();
    b.switchToBlock(entry);
    try b.sealBlock(entry);
    const tid = try b.param(1);
    const dest = try b.gep(try b.param(0), tid, 4);
    const ids = try a.alloc(ssa.ValueId, f.insts.len);
    defer a.free(ids);
    @memset(ids, ssa.NONE);
    for (0..f.insts.len) |i| {
        const inst = f.insts.get(i);
        ids[i] = switch (inst.op) {
            .block, .nop => continue,
            .jump => {
                if (inst.aux >= f.blocks.items.len or f.blocks.items[inst.aux].inst_start != i + 1) return error.UnsupportedGpuControlFlow;
                continue;
            },
            .param => tid,
            .const_u64 => try b.constTyped(.u32, @as(u32, @truncate(inst.constVal()))),
            .copy => try value(ids[0..i], inst.lhs),
            .add, .sub, .mul, .bit_and, .bit_or, .bit_xor => try b.binop(inst.op, .u32, try value(ids[0..i], inst.lhs), try value(ids[0..i], inst.rhs)),
            .ret => {
                try b.store32(dest, try value(ids[0..i], inst.lhs), 0);
                try b.ret(null);
                return b.finish();
            },
            else => return error.UnsupportedGpuOp,
        };
    }
    return error.MissingKernelReturn;
}

fn value(ids: []const ssa.ValueId, id: ssa.ValueId) !ssa.ValueId {
    if (id >= ids.len or ids[id] == ssa.NONE) return error.InvalidGpuValue;
    return ids[id];
}

const count = 1 << 20;
const Result = struct { us: f64, pool: gpu.ring_pool.Pool };
fn runMetal(a: Allocator, io: Io, source: Bytes, name: Bytes) !Result {
    if (!gpu.msl.supported) return error.UnsupportedPlatform;
    var pool = try gpu.ring_pool.Pool.init(a, io, &.{count * 4});
    errdefer pool.deinit();
    const pipe = try pool.pipeline(source, name);
    try pool.begin();
    try pool.dispatch(pipe, &.{0}, count, 256);
    const us = try pool.finish();
    return .{ .us = us, .pool = pool };
}

pub fn liveTest() !void {
    const a = std.testing.allocator;
    var kernel = try compile(a, "pub fn kernel(tid: u32) -> u32 { tid * 3 + 7 }");
    defer kernel.deinit(a);
    for (std.meta.tags(gpu.GpuTarget)) |target| {
        const bytes = try gpu.emitKernel(a, &kernel, target);
        defer a.free(bytes);
        try std.testing.expect(bytes.len > 0);
        if (target == .spirv) try gpu.validateSpirv(bytes);
        if (target == .metal_msl and gpu.msl.supported) {
            var result = try runMetal(a, std.testing.io, bytes, kernel.name);
            defer result.pool.deinit();
            for (result.pool.words(0)[0..count], 0..) |word, i| try std.testing.expectEqual(@as(u32, @intCast(i)) * 3 + 7, word);
            std.debug.print("Rust -> SSA -> Metal: {d} lanes verified, {d:.2} us\n", .{ count, result.us });
        }
    }
}
