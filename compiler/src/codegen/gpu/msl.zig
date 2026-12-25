const ssa = @import("../../ir/ssa/mod.zig");
const Allocator = std.mem.Allocator;

fn spelling(t: ssa.IrType) ![]const u8 {
    return switch (t) {
        .ptr => "device uchar *",
        .u64 => "ulong",
        .u32 => "uint",
        .u8 => "uchar",
        .i1 => "bool",
        .void => "void",
        .u16,
        .f32,
        .f64,
        .u8x8,
        .u8x16,
        .u16x4,
        .u16x8,
        .u32x2,
        .u32x4,
        .u64x1,
        .u64x2,
        .f32x2,
        .f32x4,
        .f64x1,
        .f64x2,
        .pair64,
        .pair_ff,
        .pair_if,
        .pair_fi,
        .pair_quad,
        .floats3,
        .floats4,
        .quad_lo,
        .quad_hi,
        .arm_result,
        .variadic_ptr,
        .sysv_ptr,
        .win64_ptr,
        => return error.UnsupportedGpuOp,
    };
}

fn binary(op: ssa.Op) ?[]const u8 {
    return switch (op) {
        .add => "+",
        .sub => "-",
        .mul => "*",
        .udiv, .sdiv => "/",
        .urem => "%",
        .bit_and => "&",
        .bit_or => "|",
        .bit_xor => "^",
        .lsr, .asr => ">>",
        .shl => "<<",
        .cmp_eq => "==",
        .cmp_ne => "!=",
        .cmp_lt, .cmp_ult => "<",
        .cmp_le, .cmp_ule => "<=",
        else => null,
    };
}

pub fn emit(a: Allocator, f: *const ssa.Function) ![]u8 {
    return emitImpl(a, f, false);
}

fn emitImpl(a: Allocator, f: *const ssa.Function, comptime sum: bool) ![]u8 {
    if (f.param_count == 0) return error.UnsupportedGpuOp;
    var out: std.ArrayList(u8) = .empty;
    errdefer out.deinit(a);
    try out.print(a, "#include <metal_stdlib>\nusing namespace metal;\nkernel void {s}(", .{f.name});
    for (0..f.param_count - 1) |p| try out.print(a, "device uchar *b{d} [[buffer({d})]], ", .{ p, p });
    if (sum) {
        try out.appendSlice(
            a,
            "device uint2 *partials [[buffer(1)]], uint group [[threadgroup_position_in_grid]], uint lane [[thread_index_in_threadgroup]], ",
        );
    }
    try out.appendSlice(a, "uint tid [[thread_position_in_grid]]) {\n");
    const ops = f.insts.items(.op);
    const types = f.insts.items(.ty);
    for (ops, 0..) |op, i| {
        if (types[i] == .void or op == .nop) continue;
        try out.print(a, "{s} v{d};\n", .{ try spelling(types[i]), i });
    }
    try out.appendSlice(a, "uint pc = 0, prev = 0;\nwhile (true) switch(pc) {\n");
    for (f.blocks.items, 0..) |b, k| {
        try out.print(a, "case {d}: {{\n", .{k});
        // Stage the incoming edge before mutating any loop-carried values.
        for (b.inst_start..b.inst_end) |i| {
            if (ops[i] != .phi) continue;
            try out.print(a, "{s} t{d};\n", .{ try spelling(types[i]), i });
            for (f.phiArgsOf(i)) |inc| {
                try out.print(a, "if (prev == {d}) t{d} = v{d};\n", .{ inc.block, i, inc.value });
            }
        }
        for (b.inst_start..b.inst_end) |i| {
            if (ops[i] == .phi) {
                try out.print(a, "v{d} = t{d};\n", .{ i, i });
            }
        }
        for (b.inst_start..b.inst_end) |i| {
            const inst = f.insts.get(i);
            const l = inst.lhs;
            const r = inst.rhs;
            const x = inst.aux;
            const op = inst.op;
            if (binary(op)) |sym| {
                const signed = op == .sdiv or op == .asr or op == .cmp_lt or op == .cmp_le;
                const cast: []const u8 = if (!signed) "" else switch (types[l]) {
                    .u64 => "(long)",
                    .u32 => "(int)",
                    .u8 => "(char)",
                    else => return error.UnsupportedGpuOp,
                };
                try out.print(a, "v{d} = {s}v{d} {s} {s}v{d};\n", .{ i, cast, l, sym, cast, r });
                continue;
            }
            switch (op) {
                .block, .phi, .nop => {},
                .param => if (inst.ty == .ptr) {
                    try out.print(a, "v{d} = b{d};\n", .{ i, x });
                } else try out.print(a, "v{d} = tid;\n", .{i}),
                .const_u64 => try out.print(a, "v{d} = {d}ul;\n", .{ i, inst.constVal() }),
                .copy => try out.print(a, "v{d} = v{d};\n", .{ i, l }),
                .select => try out.print(a, "v{d} = v{d} ? v{d} : v{d};\n", .{ i, l, r, x }),
                .gep => try out.print(a, "v{d} = v{d} + (ulong)v{d} * {d}ul;\n", .{ i, l, r, x }),
                .load8, .load32, .load64 => try out.print(a, "v{d} = *(device {s} *)(v{d} + {d}ul);\n", .{
                    i,
                    width(op),
                    l,
                    r,
                }),
                .store8, .store32, .store64 => {
                    try out.print(a, "*(device {s} *)(v{d} + {d}ul) = v{d};\n", .{ width(op), l, x, r });
                    if (sum) {
                        // One SIMD group per threadgroup. Each half sums to at most 32 * 65535.
                        try out.print(a, "uint lo = simd_sum(v{d} & 65535u), hi = simd_sum(v{d} >> 16);\n", .{ r, r });
                        try out.appendSlice(a, "if (lane == 0) partials[group] = uint2(lo, hi);\n");
                    }
                },
                .ret => try out.appendSlice(a, "return;\n"),
                .jump => try out.print(a, "prev = {d}; pc = {d}; break;\n", .{ k, x }),
                .branch => try out.print(a, "prev = {d}; pc = v{d} ? {d} : {d}; break;\n", .{ k, l, r, x }),
                .atomic_load,
                .atomic_store,
                .atomic_rmw_add,
                .atomic_rmw_sub,
                .atomic_rmw_xchg,
                .atomic_rmw_and,
                .atomic_rmw_or,
                .atomic_rmw_xor,
                .atomic_cas,
                => {
                    if (inst.ty != .u32) return error.UnsupportedGpuOp;
                    try out.print(a, "device atomic_uint *p{d} = (device atomic_uint *)v{d};\n", .{ i, l });
                    switch (op) {
                        .atomic_load => try out.print(
                            a,
                            "v{d} = atomic_load_explicit(p{d}, memory_order_relaxed);\n",
                            .{ i, i },
                        ),
                        .atomic_store => try out.print(
                            a,
                            "atomic_store_explicit(p{d}, uint(v{d}), memory_order_relaxed);\n",
                            .{ i, r },
                        ),
                        .atomic_cas => try out.print(
                            a,
                            "v{d} = v{d}; while (!atomic_compare_exchange_weak_explicit(p{d}, &v{d}, uint(v{d}), memory_order_relaxed, memory_order_relaxed) && v{d} == v{d}) {{}}\n",
                            .{ i, r, i, i, x, i, r },
                        ),
                        else => {
                            const method: []const u8 = switch (op) {
                                .atomic_rmw_add => "fetch_add",
                                .atomic_rmw_sub => "fetch_sub",
                                .atomic_rmw_xchg => "exchange",
                                .atomic_rmw_and => "fetch_and",
                                .atomic_rmw_or => "fetch_or",
                                .atomic_rmw_xor => "fetch_xor",
                                else => unreachable,
                            };
                            try out.print(a, "v{d} = atomic_{s}_explicit(p{d}, uint(v{d}), memory_order_relaxed);\n", .{
                                i,
                                method,
                                i,
                                r,
                            });
                        },
                    }
                },
                // Metal has no binary64 arithmetic. SSA float ops are always binary64.
                else => return error.UnsupportedGpuOp,
            }
        }
        try out.appendSlice(a, "}\n");
    }
    try out.appendSlice(a, "default: return;\n}\n}\n");
    return out.toOwnedSlice(a);
}

fn width(op: ssa.Op) []const u8 {
    return switch (op) {
        .load8, .store8 => "uchar",
        .load32, .store32 => "uint",
        .load64, .store64 => "ulong",
        else => unreachable,
    };
}

pub const supported = @import("builtin").os.tag == .macos and @import("builtin").cpu.arch == .aarch64;
const std = @import("std");
const Pool = @import("ring_pool.zig").Pool;
const testing = std.testing;
const map_width = 32;
// Keep small readbacks on the host. One MiB gives 8192 independent SIMD groups.
const min_sum_words = 1 << 18;

pub const MapResult = struct { us: f64, sum: u64, reduced_on_device: bool };

fn mapPipeline(p: *Pool, f: *const ssa.Function, comptime sum: bool) !Obj {
    const source = try emitImpl(p.a, f, sum);
    defer p.a.free(source);
    return p.pipeline(source, f.name);
}

fn hostSum(words: []const u32) u64 {
    var total: u64 = 0;
    for (words) |word| total += word;
    return total;
}

fn partialSum(words: []const u32) u64 {
    var total: u64 = 0;
    var i: usize = 0;
    while (i < words.len) : (i += 2) total += @as(u64, words[i]) + (@as(u64, words[i + 1]) << 16);
    return total;
}

fn validateMap(a: Allocator, f: *const ssa.Function) !void {
    const gpu = @import("mod.zig");
    try gpu.validateKernel(a, f);
    if (f.param_count != 2 or f.blocks.items.len != 1) return error.NotElementwise;
    var stored = false;
    for (0..f.insts.len) |i| {
        const inst = f.insts.get(i);
        switch (inst.op) {
            .block, .nop, .param, .const_u64, .copy, .gep, .add, .sub, .mul, .bit_xor, .bit_and, .bit_or, .ret => {},
            .store32 => {
                if (stored or
                    inst.aux != 0 or
                    f.insts.items(.ty)[inst.rhs] != .u32 or
                    try gpu.fuse.element(f, inst.lhs) != 0)
                {
                    return error.NotElementwise;
                }
                stored = true;
            },
            else => return error.NotElementwise,
        }
    }
    if (!stored) return error.MissingOutput;
}

fn canReduce(count: usize, apple7: bool) bool {
    return count >= min_sum_words and apple7;
}

fn reductionPipeline(p: *Pool, f: *const ssa.Function, count: usize) !?Obj {
    // Apple7 supports integer SIMD reductions. Check the compiled pipeline too.
    if (!canReduce(count, p.supportsSimdReduction())) return null;
    const pipe = try mapPipeline(p, f, true);
    if (p.r.send(usize, pipe, "threadExecutionWidth", .{}) != map_width or
        p.r.send(usize, pipe, "maxTotalThreadsPerThreadgroup", .{}) < map_width) return null;
    const groups = try std.math.divCeil(usize, count, map_width);
    if (p.len == 1) try p.addSlot(groups * 8);
    if (p.words(1).len != groups * 2) return error.InvalidBuffer;
    return pipe;
}

/// Map each lane to one u32 in slot zero and sum the results exactly. Slot one
/// is reserved for reusable scratch. The pool grants the device, queue and cache.
pub fn mapSum(p: *Pool, f: *const ssa.Function) !MapResult {
    if (!supported) return error.UnsupportedPlatform;
    if (p.batch != null) return error.BatchActive;
    if (p.len == 0 or p.len > 2) return error.InvalidBuffer;
    const count = p.words(0).len;
    if (count == 0 or count > std.math.maxInt(u32)) return error.InvalidLength;
    try validateMap(p.a, f);
    const fused = try reductionPipeline(p, f, count);
    const pipe = fused orelse try mapPipeline(p, f, false);
    try p.begin();
    if (fused != null) {
        try p.dispatch(pipe, &.{ 0, 1 }, count, map_width);
    } else {
        try p.dispatch(pipe, &.{0}, count, @min(256, p.r.send(usize, pipe, "maxTotalThreadsPerThreadgroup", .{})));
    }
    const us = try p.finish();
    const sum = if (fused != null) partialSum(p.words(1)) else hostSum(p.words(0));
    return .{ .us = us, .sum = sum, .reduced_on_device = fused != null };
}

test "Metal map sum selects large capable devices and widens every partial" {
    try testing.expect(!canReduce(min_sum_words - 1, true));
    try testing.expect(!canReduce(min_sum_words, false));
    try testing.expect(canReduce(min_sum_words, true));
    const all: [map_width + 1]u32 = @splat(std.math.maxInt(u32));
    const full = map_width * 65535;
    try testing.expectEqual(hostSum(&all), partialSum(&.{ full, full, 65535, 65535 }));
}

pub const Obj = *anyopaque;
pub const Str = [*:0]const u8;
pub const Size = extern struct { x: usize, y: usize = 1, z: usize = 1 };

fn open(path: Str) !Obj {
    return std.c.dlopen(path, .{ .NOW = true }) orelse error.FrameworkLoadFailed;
}

fn close(h: Obj) void {
    if (std.c.dlclose(h) != 0) std.log.err("dlclose failed", .{});
}

fn symbol(h: Obj, name: Str) !Obj {
    return std.c.dlsym(h, name) orelse error.MissingSymbol;
}

pub const Runtime = struct {
    objc: Obj,
    foundation: Obj,
    metal: Obj,
    msg: Obj,
    class: *const fn (Str) callconv(.c) ?Obj,
    sel: *const fn (Str) callconv(.c) Obj,
    push: *const fn () callconv(.c) Obj,
    pop: *const fn (Obj) callconv(.c) void,
    create: *const fn () callconv(.c) ?Obj,

    pub fn init() !Runtime {
        const objc = try open("/usr/lib/libobjc.A.dylib");
        errdefer close(objc);
        const foundation = try open("/System/Library/Frameworks/Foundation.framework/Foundation");
        errdefer close(foundation);
        const metal = try open("/System/Library/Frameworks/Metal.framework/Metal");
        errdefer close(metal);
        return .{
            .objc = objc,
            .foundation = foundation,
            .metal = metal,
            .msg = try symbol(objc, "objc_msgSend"),
            .class = @ptrCast(@alignCast(try symbol(objc, "objc_getClass"))),
            .sel = @ptrCast(@alignCast(try symbol(objc, "sel_registerName"))),
            .push = @ptrCast(@alignCast(try symbol(objc, "objc_autoreleasePoolPush"))),
            .pop = @ptrCast(@alignCast(try symbol(objc, "objc_autoreleasePoolPop"))),
            .create = @ptrCast(@alignCast(try symbol(metal, "MTLCreateSystemDefaultDevice"))),
        };
    }

    pub fn deinit(r: Runtime) void {
        close(r.metal);
        close(r.foundation);
        close(r.objc);
    }

    // Darwin passes variadic arguments on the stack. Match each method ABI exactly.
    pub fn send(r: Runtime, comptime R: type, obj: Obj, selector: Str, args: anytype) R {
        const Fn = switch (args.len) {
            0 => fn (Obj, Obj) callconv(.c) R,
            1 => fn (Obj, Obj, @TypeOf(args[0])) callconv(.c) R,
            2 => fn (Obj, Obj, @TypeOf(args[0]), @TypeOf(args[1])) callconv(.c) R,
            3 => fn (Obj, Obj, @TypeOf(args[0]), @TypeOf(args[1]), @TypeOf(args[2])) callconv(.c) R,
            4 => fn (Obj, Obj, @TypeOf(args[0]), @TypeOf(args[1]), @TypeOf(args[2]), @TypeOf(args[3])) callconv(.c) R,
            else => @compileError("unsupported method"),
        };
        const f: *const Fn = @ptrCast(@alignCast(r.msg));
        return @call(.auto, f, .{ obj, r.sel(selector) } ++ args);
    }

    pub fn release(r: Runtime, obj: Obj) void {
        r.send(void, obj, "release", .{});
    }

    pub fn string(r: Runtime, str: Str) !Obj {
        const cls = r.class("NSString") orelse return error.NoNSString;
        return r.send(?Obj, cls, "stringWithUTF8String:", .{str}) orelse error.StringCreationFailed;
    }

    pub fn utf8(r: Runtime, obj: Obj) []const u8 {
        return std.mem.span(r.send(Str, obj, "UTF8String", .{}));
    }

    pub fn failure(r: Runtime, err: ?Obj) error{MetalFailure} {
        if (err) |e| std.log.err("Metal: {s}", .{r.utf8(r.send(Obj, e, "localizedDescription", .{}))});
        return error.MetalFailure;
    }
};

/// Synchronous dispatch. Caller supplies exclusive page-aligned VM regions
/// covering all shader accesses. Returns the GPU command duration in us.
pub fn run(a: Allocator, io: std.Io, source: []const u8, name: []const u8, buffers: []const []u8, count: usize) !f64 {
    var p = try @import("ring_pool.zig").Pool.wrap(a, io, buffers);
    defer p.deinit();
    const pipe = try p.pipeline(source, name);
    var indices: [ssa.MAX_PARAMS]usize = undefined;
    for (indices[0..buffers.len], 0..) |*index, i| index.* = i;
    try p.begin();
    try p.dispatch(pipe, indices[0..buffers.len], count, @min(count, 256));
    return p.finish();
}
