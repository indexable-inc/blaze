//! Integer GPU maps use fn kernel(tid: u32) -> u32. Core ML lifts f32
//! parameters to matrices in declaration order. Example after FILE:
//! --shapes=2x3,3x2 --bind=matmul:dot --fp16 OUT.mlpackage
//! A binding explicitly substitutes a tensor intrinsic for a direct call.
//! Run takes one comma-separated row-major argument per input.
const std = @import("std");
const gpu = @import("../codegen/gpu/mod.zig");
const ane = @import("../codegen/ane/mod.zig");
const poly = @import("../ir/opt/poly_dedup.zig");
const lower = @import("../sema/lower.zig");
const ssa = lower.ssa;
const common = @import("common.zig");
const eq = common.eq;
const Bytes = common.Bytes;
const Allocator = std.mem.Allocator;
const Io = std.Io;

pub fn command(a: Allocator, io: Io, args: []const Bytes, out: *Io.Writer) !u8 {
    if (args.len >= 3 and eq(args[1], "--target=ane") and (eq(args[0], "emit") or eq(args[0], "run"))) {
        var arena = std.heap.ArenaAllocator.init(a);
        defer arena.deinit();
        return neural(arena.allocator(), io, args, out) catch |err| return common.diagnose("{s}: {s}", .{ args[2], @errorName(err) });
    }
    if (args.len == 2 and eq(args[0], "run")) return execute(a, io, args[1], null, out);
    if (args.len == 3 and eq(args[0], "emit") and std.mem.startsWith(u8, args[1], "--target=")) {
        const target = std.StaticStringMap(gpu.GpuTarget).initComptime(.{
            .{ "metal", .metal_msl }, .{ "ptx", .nvidia_ptx }, .{ "wgsl", .wgsl }, .{ "spirv", .spirv },
        }).get(args[1][9..]) orelse return common.diagnose("expected metal, ptx, wgsl, ane or spirv", .{});
        return execute(a, io, args[2], target, out);
    }
    return common.diagnose("usage: blaze gpu run FILE | blaze gpu emit --target=metal|ptx|spirv|wgsl|ane FILE [OUT.mlpackage] | blaze gpu run --target=ane FILE [--shapes=RxC,...] [--fp16] [--bind=OP:FN] OUT.mlpackage CSV...", .{});
}

pub fn execute(a: Allocator, io: Io, path: Bytes, target: ?gpu.GpuTarget, out: *Io.Writer) !u8 {
    var scratch = std.heap.ArenaAllocator.init(a);
    defer scratch.deinit();
    const source = try lower.workspace.readSource(Io.Dir.cwd(), io, scratch.allocator(), path);
    var kernel = compileKernel(a, source, false, &.{}) catch |err| return common.diagnose("{s}: {s} (expected straight-line fn kernel(tid: u32) -> u32)", .{ path, @errorName(err) });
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

fn compileKernel(a: Allocator, source: Bytes, comptime tensor: bool, flags: []const Bytes) !(if (tensor) []ane.mil.Node else ssa.Function) {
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
    if (tensor) {
        if (sig.param_len == 0 or sig.ret_ty != lower.typeck.TY_F32) return error.ExpectedFloatKernel;
        const inputs = try a.alloc(ane.mil.Tensor, sig.param_len);
        defer a.free(inputs);
        for (tc.fnSigParams(sig), inputs) |param, *t| {
            if (param.ty != lower.typeck.TY_F32) return error.ExpectedFloatKernel;
            t.* = .{ .shape = .{ 1, 1 } };
        }
        var bindings: std.ArrayList(ane.mil.Binding) = .empty;
        defer bindings.deinit(a);
        var roots: std.ArrayList(ssa.FnId) = .empty;
        defer roots.deinit(a);
        for (flags) |flag| {
            if (eq(flag, "--fp16")) {
                for (inputs) |*t| t.dtype = .fp16;
            } else if (std.mem.startsWith(u8, flag, "--shapes=")) {
                var list = std.mem.splitScalar(u8, flag[9..], ',');
                for (inputs) |*t| {
                    const shape = list.next() orelse return error.InvalidShape;
                    const x = std.mem.indexOfScalar(u8, shape, 'x') orelse return error.InvalidShape;
                    t.shape = .{ try std.fmt.parseInt(u32, shape[0..x], 10), try std.fmt.parseInt(u32, shape[x + 1 ..], 10) };
                }
                if (list.next() != null) return error.InvalidShape;
            } else if (std.mem.startsWith(u8, flag, "--bind=")) {
                const split = std.mem.indexOfScalar(u8, flag, ':') orelse return error.InvalidBinding;
                const op = std.meta.stringToEnum(@FieldType(ane.mil.Binding, "op"), flag[7..split]) orelse return error.InvalidBinding;
                const target = mod.findFn(&ws, flag[split + 1 ..]) orelse return error.UnknownIntrinsic;
                if (target == id or std.mem.indexOfScalar(ssa.FnId, roots.items, target) != null) return error.InvalidBinding;
                const abi = tc.fn_sigs.get(mod.fn_abis.items[target].item_id) orelse return error.InvalidBinding;
                const arity: usize = if (op == .matmul or op == .maximum) 2 else 1;
                if (abi.param_len != arity or abi.ret_ty != lower.typeck.TY_F32) return error.InvalidBinding;
                for (tc.fnSigParams(abi)) |p| if (p.ty != lower.typeck.TY_F32) return error.InvalidBinding;
                try roots.append(a, target);
                try bindings.append(a, .{ .callee = target, .op = op });
            } else return error.UnknownTensorFlag;
        }
        const folded = try poly.deduplicateModule(a, &mod.module, .{ .roots = roots.items });
        defer folded.deinit(a);
        for (bindings.items) |*b| b.callee = folded.aliases[b.callee];
        return ane.mil.lower(a, &mod.module.functions.items[folded.aliases[id]], inputs, bindings.items);
    }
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
    var kernel = try compileKernel(a, "pub fn kernel(tid: u32) -> u32 { tid * 3 + 7 }", false, &.{});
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

fn neural(a: Allocator, io: Io, args: []const Bytes, out: *Io.Writer) !u8 {
    const run = eq(args[0], "run");
    var pos: usize = 3;
    while (pos < args.len and std.mem.startsWith(u8, args[pos], "--")) pos += 1;
    const rest = args[pos..];
    if ((run and rest.len < 2) or (!run and rest.len > 1)) return error.InvalidArguments;
    const source = try lower.workspace.readSource(Io.Dir.cwd(), io, a, args[2]);
    const nodes = try compileKernel(a, source, true, args[3..pos]);
    const text = try ane.mil.emit(a, nodes);
    if (rest.len != 0) {
        if (!std.mem.endsWith(u8, rest[0], ".mlpackage")) return error.ExpectedMLPackage;
        const inputs = try a.alloc([]const f32, rest.len - 1);
        if (run and (nodes.len <= inputs.len or nodes[inputs.len].op == .input or nodes[inputs.len - 1].op != .input)) return error.InputCountMismatch;
        for (inputs, rest[1..], 0..) |*slice, arg, i| {
            const count_values = std.mem.countScalar(u8, arg, ',') + 1;
            if (count_values != @as(u64, nodes[i].shape[0]) * nodes[i].shape[1]) return error.InputShapeMismatch;
            const v = try a.alloc(f32, count_values);
            var fields = std.mem.splitScalar(u8, arg, ',');
            for (v) |*x| x.* = try std.fmt.parseFloat(f32, fields.next().?);
            slice.* = v;
        }
        try ane.package(a, io, rest[0], nodes, text);
        if (run) {
            const values = try ane.predict(a, io, rest[0], nodes, inputs);
            for (values, 0..) |v, i| try out.print("{d}{c}", .{ v, if (i + 1 == values.len) @as(u8, '\n') else @as(u8, ',') });
            return 0;
        }
    }
    try out.writeAll(text);
    return 0;
}
