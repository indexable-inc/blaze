//! Integer GPU maps use fn kernel(tid: u32) -> u32. WGSL also maps
//! fn kernel(x: f32, ...) -> f32 over equal-length buffers in argument order.
//! The last binding receives the result at the same index. Core ML lifts f32
//! parameters to matrices in declaration order. Example after FILE:
//! --shapes=2x3,3x2 --bind=matmul:dot --fp16 OUT.mlpackage
//! A binding explicitly substitutes a tensor intrinsic for a direct call.
//! Run takes one comma-separated row-major argument per input.
const std = @import("std");
const gpu = @import("../codegen/gpu/mod.zig");
const ane = @import("../codegen/ane/mod.zig");
const opt = @import("../ir/opt.zig");
const mono = @import("../rust/mono/mod.zig");
const ssa = @import("../ir/ssa/mod.zig");
const readSource = @import("../fast/os_fast.zig").readSource;
const common = @import("../fast/command.zig");
const eq = common.eq;
const Bytes = common.Bytes;
const Allocator = std.mem.Allocator;
const Io = std.Io;
const mem = std.mem;
const testing = std.testing;

pub fn command(a: Allocator, io: Io, args: []const Bytes, out: *Io.Writer) !u8 {
    if (args.len >= 3 and eq(args[1], "--target=ane") and (eq(args[0], "emit") or eq(args[0], "run"))) {
        var arena = std.heap.ArenaAllocator.init(a);
        defer arena.deinit();
        return neural(arena.allocator(), io, args, out) catch |err|
            return common.diagnose("{s}: {s}", .{ args[2], @errorName(err) });
    }
    if (args.len == 2 and eq(args[0], "run")) return execute(a, io, args[1], null, out);
    if (args.len == 3 and eq(args[0], "emit") and mem.startsWith(u8, args[1], "--target=")) {
        const target = std.StaticStringMap(gpu.GpuTarget).initComptime(.{
            .{ "metal", .metal_msl }, .{ "ptx", .nvidia_ptx }, .{ "wgsl", .wgsl }, .{ "spirv", .spirv },
        }).get(args[1][9..]) orelse return common.diagnose("expected metal, ptx, wgsl, ane or spirv", .{});
        return execute(a, io, args[2], target, out);
    }
    return common.diagnose(
        "usage: blaze gpu run FILE | blaze gpu emit --target=metal|ptx|spirv|wgsl|ane FILE [OUT.mlpackage] | blaze gpu run --target=ane FILE [--shapes=RxC,...] [--fp16] [--bind=OP:FN] OUT.mlpackage CSV...",
        .{},
    );
}

pub fn execute(a: Allocator, io: Io, path: Bytes, target: ?gpu.GpuTarget, out: *Io.Writer) !u8 {
    var scratch = std.heap.ArenaAllocator.init(a);
    defer scratch.deinit();
    const source = try readSource(Io.Dir.cwd(), io, scratch.allocator(), path);
    const web = target == .wgsl;
    const compiled = if (web) compileKernel(a, source, .web, &.{}) else compileKernel(a, source, .integer, &.{});
    var kernel = compiled catch |err|
        return common.diagnose("{s}: {s} (expected straight-line fn kernel(tid: u32) -> u32{s})", .{
            path,
            @errorName(err),
            if (web) " or fn kernel(x: f32, ...) -> f32" else "",
        });
    defer kernel.deinit(a);
    if (target) |kind| {
        const bytes = try gpu.archive_cache.cachedEmit(a, io, &kernel, kind);
        defer a.free(bytes);
        try out.writeAll(bytes);
    } else {
        if (!gpu.msl.supported) return error.UnsupportedPlatform;
        var pool = try gpu.ring_pool.Pool.init(a, io, &.{count * 4});
        defer pool.deinit();
        const result = try gpu.msl.mapSum(&pool, &kernel);
        const words = pool.words(0);
        try out.print("{s}: {d} threads, {d:.2} us, first={d} last={d} sum={d}\n", .{
            kernel.name,
            count,
            result.us,
            words[0],
            words[count - 1],
            result.sum,
        });
    }
    return 0;
}

const Kernel = enum { integer, web, tensor };

fn compileKernel(
    a: Allocator,
    source: Bytes,
    comptime kind: Kernel,
    flags: []const Bytes,
) !(if (kind == .tensor) []ane.mil.Node else ssa.Function) {
    const tensor = kind == .tensor;
    const web = kind == .web;
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const scratch = arena.allocator();
    var requests: std.ArrayList(mono.Root) = .empty;
    const Prim = @import("../rust/types/ty.zig").Prim;
    var signature: []const Prim = &.{};
    try requests.append(scratch, .{ .name = "kernel", .signature = if (web)
        .{ .fixed = &signature }
    else
        .{ .uniform = .{ .scalar = if (tensor) .f32 else .u32, .arity = if (tensor) null else 1 } } });
    var bindings: std.ArrayList(ane.mil.Binding) = .empty;
    var roots: std.ArrayList(ssa.FnId) = .empty;
    for (flags) |flag| {
        if (mem.startsWith(u8, flag, "--bind=")) {
            const split = mem.indexOfScalar(u8, flag, ':') orelse return error.InvalidBinding;
            const op = std.meta.stringToEnum(@FieldType(ane.mil.Binding, "op"), flag[7..split]) orelse
                return error.InvalidBinding;
            const target = std.math.cast(ssa.FnId, requests.items.len) orelse return error.TooManyBindings;
            try requests.append(scratch, .{
                .name = flag[split + 1 ..],
                .signature = .{ .uniform = .{
                    .scalar = .f32,
                    .arity = if (op == .matmul or op == .maximum) 2 else 1,
                } },
            });
            try roots.append(scratch, target);
            try bindings.append(scratch, .{ .callee = target, .op = op });
        }
    }
    var mod: mono.Product = .{ .roots = requests.items };
    try @import("../rust/compile.zig").single(scratch, source, null, &mod);
    const f = &mod.module.functions.items[0];
    if (tensor) {
        if (f.param_count == 0) return error.ExpectedFloatKernel;
        const inputs = try scratch.alloc(ane.mil.Tensor, f.param_count);
        @memset(inputs, .{ .shape = .{ 1, 1 } });
        for (flags) |flag| {
            if (eq(flag, "--fp16")) {
                for (inputs) |*t| t.dtype = .fp16;
            } else if (mem.startsWith(u8, flag, "--shapes=")) {
                var list = mem.splitScalar(u8, flag[9..], ',');
                for (inputs) |*t| {
                    const shape = list.next() orelse return error.InvalidShape;
                    const x = mem.indexOfScalar(u8, shape, 'x') orelse return error.InvalidShape;
                    t.shape = .{
                        try std.fmt.parseInt(u32, shape[0..x], 10),
                        try std.fmt.parseInt(u32, shape[x + 1 ..], 10),
                    };
                }
                if (list.next() != null) return error.InvalidShape;
            } else if (!mem.startsWith(u8, flag, "--bind=")) return error.UnknownTensorFlag;
        }
        const folded = try opt.deduplicateModule(scratch, &mod.module, .{ .roots = roots.items });
        for (bindings.items) |*b| b.callee = folded.aliases[b.callee];
        return ane.mil.lowerRust(a, &mod.module.functions.items[folded.aliases[0]], inputs, bindings.items);
    }
    // The checked types include the result, before the native ABI replaces
    // single-precision arguments with words. Mixed widths cannot be projected.
    const floats = web and signature.len > 0 and signature[0] == .f32;
    if (web) {
        if (signature.len < 2 or signature.len != @as(usize, f.param_count) + 1) return error.InvalidRootArity;
        const scalar: Prim = if (floats) .f32 else .u32;
        for (signature) |ty| if (ty != scalar) return error.InvalidRootType;
    }
    return lowerMap(a, f, floats);
}

fn lowerMap(a: Allocator, f: *const ssa.Function, floats: bool) !ssa.Function {
    if (!floats and f.param_count != 1) return error.InvalidRootArity;
    const inputs: u8 = if (floats) f.param_count else 0;
    if (inputs > ssa.MAX_PARAMS - 2) return error.InvalidRootArity;
    var params: [ssa.MAX_PARAMS]ssa.IrType = @splat(.ptr);
    params[inputs + 1] = .u32;

    // Native lowering widens integers to machine words. Restrict the map
    // to operations commuting with projection to the low 32 bits.
    var b = try ssa.SsaBuilder.init(a, "blaze_map", params[0 .. inputs + 2], .void);
    defer b.deinit();
    const entry = try b.createBlock();
    b.switchToBlock(entry);
    try b.sealBlock(entry);
    const tid = try b.param(inputs + 1);
    const dest = try b.gep(try b.param(inputs), tid, 4);
    const ids = try a.alloc(ssa.ValueId, f.insts.len);
    defer a.free(ids);
    @memset(ids, ssa.NONE);
    for (0..f.insts.len) |i| {
        const inst = f.insts.get(i);
        ids[i] = switch (inst.op) {
            .block, .nop => continue,
            .jump => {
                if (inst.aux >= f.blocks.items.len or f.blocks.items[inst.aux].inst_start != i + 1) {
                    return error.UnsupportedGpuControlFlow;
                }
                continue;
            },
            .param => blk: {
                if (!floats) break :blk tid;
                if (inst.aux >= inputs) return error.InvalidRootArity;
                const ptr = try b.gep(try b.param(@intCast(inst.aux)), tid, 4);
                break :blk try b.reinterpret(try b.load32(ptr, 0), .f32);
            },
            .const_u64 => try b.constTyped(if (floats) .f32 else .u32, @as(u32, @truncate(inst.constVal()))),
            .copy => try value(ids[0..i], inst.lhs),
            .reinterpret => blk: {
                const v = try value(ids[0..i], inst.lhs);
                const from = f.insts.items(.ty)[inst.lhs];
                if (!floats or !((from == .u64 and inst.ty == .f32) or (from == .f32 and inst.ty == .u64))) {
                    return error.UnsupportedGpuOp;
                }
                break :blk v;
            },
            .add, .sub, .mul, .bit_and, .bit_or, .bit_xor, .fadd, .fsub, .fmul, .fdiv => blk: {
                if (floats != (inst.ty == .f32) or inst.ty == .f64) return error.UnsupportedGpuOp;
                break :blk try b.binop(
                    inst.op,
                    if (floats) .f32 else .u32,
                    try value(ids[0..i], inst.lhs),
                    try value(ids[0..i], inst.rhs),
                );
            },
            .fneg => if (floats and inst.ty == .f32)
                try b.fneg(try value(ids[0..i], inst.lhs))
            else
                return error.UnsupportedGpuOp,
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

pub fn liveTest() !void {
    const a = testing.allocator;
    var kernel = try compileKernel(
        a,
        "pub fn kernel(tid: u32) -> u32 { (tid * 3 + 7) ^ 2147483648u32 }",
        .integer,
        &.{},
    );
    defer kernel.deinit(a);
    for (std.meta.tags(gpu.GpuTarget)) |target| {
        const bytes = try gpu.emitKernel(a, &kernel, target);
        defer a.free(bytes);
        try testing.expect(bytes.len > 0);
        if (target == .spirv) try gpu.validateSpirv(bytes);
    }
    if (!gpu.msl.supported) return;
    for ([_]usize{ 31, count, count + 7 }) |n| {
        var pool = try gpu.ring_pool.Pool.init(a, testing.io, &.{n * 4});
        defer pool.deinit();
        const result = try gpu.msl.mapSum(&pool, &kernel);
        var sum: u64 = 0;
        for (pool.words(0), 0..) |word, i| {
            const expected = (@as(u32, @intCast(i)) * 3 + 7) ^ 0x80000000;
            try testing.expectEqual(expected, word);
            sum += expected;
        }
        try testing.expectEqual(sum, result.sum);
        if (n == 31) {
            try testing.expect(!result.reduced_on_device);
        } else if (pool.supportsSimdReduction()) {
            try testing.expect(result.reduced_on_device);
            const repeated = try gpu.msl.mapSum(&pool, &kernel);
            try testing.expectEqual(sum, repeated.sum);
        }
        std.debug.print("Rust -> SSA -> Metal: {d} lanes verified, {d:.2} us, fused sum={}\n", .{
            n,
            result.us,
            result.reduced_on_device,
        });
    }
}

fn neural(a: Allocator, io: Io, args: []const Bytes, out: *Io.Writer) !u8 {
    const run = eq(args[0], "run");
    var pos: usize = 3;
    while (pos < args.len and mem.startsWith(u8, args[pos], "--")) pos += 1;
    const rest = args[pos..];
    if ((run and rest.len < 2) or (!run and rest.len > 1)) return error.InvalidArguments;
    const source = try readSource(Io.Dir.cwd(), io, a, args[2]);
    const nodes = try compileKernel(a, source, .tensor, args[3..pos]);
    const text = try ane.mil.emit(a, nodes);
    if (rest.len != 0) {
        if (!mem.endsWith(u8, rest[0], ".mlpackage")) return error.ExpectedMLPackage;
        const inputs = try a.alloc([]const f32, rest.len - 1);
        if (run and (nodes.len <= inputs.len or nodes[inputs.len].op == .input or nodes[inputs.len - 1].op != .input)) {
            return error.InputCountMismatch;
        }
        for (inputs, rest[1..], 0..) |*slice, arg, i| {
            const count_values = mem.countScalar(u8, arg, ',') + 1;
            if (count_values != @as(u64, nodes[i].shape[0]) * nodes[i].shape[1]) return error.InputShapeMismatch;
            const v = try a.alloc(f32, count_values);
            var fields = mem.splitScalar(u8, arg, ',');
            for (v) |*x| x.* = try std.fmt.parseFloat(f32, fields.next().?);
            slice.* = v;
        }
        try ane.package(a, io, rest[0], nodes, text);
        if (run) {
            const values = try ane.predict(a, io, rest[0], nodes, inputs);
            for (values, 0..) |v, i| {
                try out.print("{d}{c}", .{ v, if (i + 1 == values.len) @as(u8, '\n') else @as(u8, ',') });
            }
            return 0;
        }
    }
    try out.writeAll(text);
    return 0;
}
