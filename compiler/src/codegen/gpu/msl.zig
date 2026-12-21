const ssa = @import("../../ir/ssa.zig");
const Allocator = std.mem.Allocator;

fn spelling(t: ssa.IrType) []const u8 {
    return switch (t) {
        .ptr => "device uchar *",
        .u64 => "ulong",
        .u32 => "uint",
        .u8 => "uchar",
        .i1 => "bool",
        .void => "void",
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
    if (f.param_count == 0) return error.UnsupportedGpuOp;
    var out: std.ArrayList(u8) = .empty;
    errdefer out.deinit(a);
    try out.print(a, "#include <metal_stdlib>\nusing namespace metal;\nkernel void {s}(", .{f.name});
    for (0..f.param_count - 1) |p| try out.print(a, "device uchar *b{d} [[buffer({d})]], ", .{ p, p });
    try out.appendSlice(a, "uint tid [[thread_position_in_grid]]) {\n");
    const ops = f.insts.items(.op);
    const types = f.insts.items(.ty);
    for (ops, 0..) |op, i| {
        if (types[i] == .void or op == .nop) continue;
        try out.print(a, "{s} v{d};\n", .{ spelling(types[i]), i });
    }
    try out.appendSlice(a, "uint pc = 0, prev = 0;\nwhile (true) switch(pc) {\n");
    for (f.blocks.items, 0..) |b, k| {
        try out.print(a, "case {d}: {{\n", .{k});
        // Stage the incoming edge before mutating any loop-carried values.
        for (b.inst_start..b.inst_end) |i| {
            if (ops[i] != .phi) continue;
            try out.print(a, "{s} t{d};\n", .{ spelling(types[i]), i });
            for (f.phiArgsOf(i)) |inc| try out.print(a, "if (prev == {d}) t{d} = v{d};\n", .{ inc.block, i, inc.value });
        }
        for (b.inst_start..b.inst_end) |i| if (ops[i] == .phi) {
            try out.print(a, "v{d} = t{d};\n", .{ i, i });
        };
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
                .load8, .load32, .load64 => try out.print(a, "v{d} = *(device {s} *)(v{d} + {d}ul);\n", .{ i, width(op), l, r }),
                .store8, .store32, .store64 => try out.print(a, "*(device {s} *)(v{d} + {d}ul) = v{d};\n", .{ width(op), l, x, r }),
                .ret => try out.appendSlice(a, "return;\n"),
                .jump => try out.print(a, "prev = {d}; pc = {d}; break;\n", .{ k, x }),
                .branch => try out.print(a, "prev = {d}; pc = v{d} ? {d} : {d}; break;\n", .{ k, l, r, x }),
                .atomic_load, .atomic_store, .atomic_rmw_add, .atomic_rmw_sub, .atomic_rmw_xchg, .atomic_rmw_and, .atomic_rmw_or, .atomic_rmw_xor, .atomic_cas => {
                    if (inst.ty != .u32) return error.UnsupportedGpuOp;
                    try out.print(a, "device atomic_uint *p{d} = (device atomic_uint *)v{d};\n", .{ i, l });
                    switch (op) {
                        .atomic_load => try out.print(a, "v{d} = atomic_load_explicit(p{d}, memory_order_relaxed);\n", .{ i, i }),
                        .atomic_store => try out.print(a, "atomic_store_explicit(p{d}, uint(v{d}), memory_order_relaxed);\n", .{ i, r }),
                        .atomic_cas => try out.print(a, "v{d} = v{d}; while (!atomic_compare_exchange_weak_explicit(p{d}, &v{d}, uint(v{d}), memory_order_relaxed, memory_order_relaxed) && v{d} == v{d}) {{}}\n", .{ i, r, i, i, x, i, r }),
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
                            try out.print(a, "v{d} = atomic_{s}_explicit(p{d}, uint(v{d}), memory_order_relaxed);\n", .{ i, method, i, r });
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

const supported = @import("builtin").os.tag == .macos and @import("builtin").cpu.arch == .aarch64;
const std = @import("std");
const Obj = *anyopaque;
const Str = [*:0]const u8;
const Size = extern struct { x: usize, y: usize = 1, z: usize = 1 };
fn open(path: Str) !Obj {
    return std.c.dlopen(path, .{ .NOW = true }) orelse error.FrameworkLoadFailed;
}
fn close(h: Obj) void {
    if (std.c.dlclose(h) != 0) std.log.err("dlclose failed", .{});
}
fn symbol(h: Obj, name: Str) !Obj {
    return std.c.dlsym(h, name) orelse error.MissingSymbol;
}
const Runtime = struct {
    objc: Obj,
    foundation: Obj,
    metal: Obj,
    msg: Obj,
    class: *const fn (Str) callconv(.c) ?Obj,
    sel: *const fn (Str) callconv(.c) Obj,
    push: *const fn () callconv(.c) Obj,
    pop: *const fn (Obj) callconv(.c) void,
    create: *const fn () callconv(.c) ?Obj,
    fn init() !Runtime {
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
    fn deinit(r: Runtime) void {
        close(r.metal);
        close(r.foundation);
        close(r.objc);
    }
    // Darwin passes variadic arguments on the stack. Match each method ABI exactly.
    fn send(r: Runtime, comptime R: type, obj: Obj, selector: Str, args: anytype) R {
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
    fn release(r: Runtime, obj: Obj) void {
        r.send(void, obj, "release", .{});
    }
    fn string(r: Runtime, str: Str) !Obj {
        const cls = r.class("NSString") orelse return error.NoNSString;
        return r.send(?Obj, cls, "stringWithUTF8String:", .{str}) orelse error.StringCreationFailed;
    }
    fn utf8(r: Runtime, obj: Obj) []const u8 {
        return std.mem.span(r.send(Str, obj, "UTF8String", .{}));
    }
    fn failure(r: Runtime, err: ?Obj) error{MetalFailure} {
        if (err) |e| std.log.err("Metal: {s}", .{r.utf8(r.send(Obj, e, "localizedDescription", .{}))});
        return error.MetalFailure;
    }
    fn pipeline(r: Runtime, dev: Obj, lib: Obj, name: Str) !Obj {
        const func = r.send(?Obj, lib, "newFunctionWithName:", .{try r.string(name)}) orelse return error.MissingFunction;
        defer r.release(func);
        var err: ?Obj = null;
        return r.send(?Obj, dev, "newComputePipelineStateWithFunction:error:", .{ func, &err }) orelse r.failure(err);
    }
};

/// Synchronous dispatch. Caller supplies exclusive page-aligned VM regions
/// covering all shader accesses. Returns the GPU command duration in us.
pub fn run(a: Allocator, source: []const u8, name: []const u8, buffers: []const []u8, count: usize) !f64 {
    if (!supported) return error.UnsupportedPlatform;
    if (count == 0 or count > std.math.maxInt(u32) or buffers.len >= ssa.MAX_PARAMS) return error.InvalidLength;
    const src = try a.dupeSentinel(u8, source, 0);
    defer a.free(src);
    const entry = try a.dupeSentinel(u8, name, 0);
    defer a.free(entry);
    const r = try Runtime.init();
    defer r.deinit();
    const pool = r.push();
    defer r.pop(pool);
    const dev = r.create() orelse return error.MetalUnavailable;
    defer r.release(dev);
    if (!r.send(bool, dev, "hasUnifiedMemory", .{})) return error.RequiresUnifiedMemory;
    var err: ?Obj = null;
    const lib = r.send(?Obj, dev, "newLibraryWithSource:options:error:", .{ try r.string(src.ptr), @as(?Obj, null), &err }) orelse return r.failure(err);
    defer r.release(lib);
    const pipe = try r.pipeline(dev, lib, entry.ptr);
    defer r.release(pipe);
    const queue = r.send(?Obj, dev, "newCommandQueue", .{}) orelse return error.NoQueue;
    defer r.release(queue);
    var objects: [ssa.MAX_PARAMS]Obj = undefined;
    var n: usize = 0;
    defer for (objects[0..n]) |obj| r.release(obj);
    const page = std.heap.pageSize();
    for (buffers, 0..) |buf, i| {
        if (buf.len == 0 or buf.len % page != 0 or @intFromPtr(buf.ptr) % page != 0) return error.InvalidBuffer;
        objects[i] = r.send(?Obj, dev, "newBufferWithBytesNoCopy:length:options:deallocator:", .{ buf.ptr, buf.len, @as(usize, 0), @as(?Obj, null) }) orelse return error.BufferAllocationFailed;
        n += 1;
    }
    const cmd = r.send(?Obj, queue, "commandBuffer", .{}) orelse return error.NoCommandBuffer;
    const enc = r.send(?Obj, cmd, "computeCommandEncoder", .{}) orelse return error.NoEncoder;
    r.send(void, enc, "setComputePipelineState:", .{pipe});
    for (objects[0..n], 0..) |obj, i| r.send(void, enc, "setBuffer:offset:atIndex:", .{ obj, @as(usize, 0), i });
    const threads = @min(count, 256, r.send(usize, pipe, "maxTotalThreadsPerThreadgroup", .{}));
    r.send(void, enc, "dispatchThreads:threadsPerThreadgroup:", .{ Size{ .x = count }, Size{ .x = threads } });
    r.send(void, enc, "endEncoding", .{});
    r.send(void, cmd, "commit", .{});
    r.send(void, cmd, "waitUntilCompleted", .{});
    if (r.send(usize, cmd, "status", .{}) != 4) return r.failure(r.send(?Obj, cmd, "error", .{}));
    const duration = r.send(f64, cmd, "GPUEndTime", .{}) - r.send(f64, cmd, "GPUStartTime", .{});
    if (!(duration > 0)) return error.InvalidGpuTime;
    return duration * 1e6;
}
