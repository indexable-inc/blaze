const supported = @import("builtin").os.tag == .macos and @import("builtin").cpu.arch == .aarch64;
const std = @import("std");
const Obj = *anyopaque;
const Str = [*:0]const u8;
const Size = extern struct { x: usize, y: usize = 1, z: usize = 1 };
extern "c" fn clock_gettime_nsec_np(clock: std.c.clockid_t) u64;
fn now() u64 {
    return clock_gettime_nsec_np(.UPTIME_RAW);
}
fn elapsed(t: u64) f64 {
    return @as(f64, @floatFromInt(now() - t)) / 1e6;
}
const source =
    \\#include <metal_stdlib>
    \\using namespace metal;
    \\kernel void byte_scan_64(device const uint *src [[buffer(0)]],
    \\ device uint *dst [[buffer(1)]], constant uint &n [[buffer(2)]],
    \\ uint g [[threadgroup_position_in_grid]], uint t [[thread_index_in_threadgroup]],
    \\ uint lane [[thread_index_in_simdgroup]], uint s [[simdgroup_index_in_threadgroup]],
    \\ uint count [[simdgroups_per_threadgroup]]) {
    \\    threadgroup uint partial[32];
    \\    uint sum = 0;
    \\    #pragma unroll
    \\    for (uint k = 0; k < 4; k++) {
    \\        uint i = g * 4096 + 4 * (k * 256 + t);
    \\        uint4 x = 0;
    \\        if (i + 3 < n) x = ((device const uint4*)src)[i/4];
    \\        else for (uint j = 0; j < 4 && i+j < n; j++) x[j] = src[i+j];
    \\        x ^= 0x0a0a0a0au;
    \\        uint4 z = ~(((x & 0x7f7f7f7fu) + 0x7f7f7f7fu) | x) & 0x80808080u;
    \\        uint4 c = popcount(z);
    \\        sum += c.x + c.y + c.z + c.w;
    \\    }
    \\    sum = simd_sum(sum);
    \\    if (!lane) partial[s] = sum;
    \\    threadgroup_barrier(mem_flags::mem_threadgroup);
    \\    if (!s) {
    \\        uint total = simd_sum(lane < count ? partial[lane] : 0u);
    \\        if (!lane) dst[g] = total;
    \\    }
    \\}
    \\kernel void hash_mix_u32(device const uint *src [[buffer(0)]],
    \\ device uint *dst [[buffer(1)]], constant uint &n [[buffer(2)]],
    \\ uint i [[thread_position_in_grid]]) {
    \\    if (i >= n) return;
    \\    uint x = src[i], h = 2166136261u;
    \\    for (uint j = 0; j < 4; j++, x >>= 8) h = (h ^ (x & 255)) * 16777619u;
    \\    h = (h ^ (h >> 16)) * 0x85ebca6bu;
    \\    h = (h ^ (h >> 13)) * 0xc2b2ae35u;
    \\    dst[i] = h ^ (h >> 16);
    \\}
;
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
pub const Buffer = struct {
    rt: Runtime,
    obj: Obj,
    len: usize,
    pub fn contents(b: Buffer) []u32 {
        return b.rt.send([*]u32, b.obj, "contents", .{})[0..b.len];
    }
    pub fn deinit(b: Buffer) void {
        b.rt.release(b.obj);
    }
};
pub const Metrics = struct { dispatch_ms: f64, total_ms: f64, gpu_ms: f64, throughput_gbps: f64, traffic_gbps: f64, single_ms: f64, multi_ms: f64, threads: usize };
pub const Results = struct { scan: Metrics, hash: Metrics };
const Kernel = enum { scan, hash };
pub const MetalContext = struct {
    rt: Runtime,
    device: Obj,
    queue: Obj,
    scan: Obj,
    hash: Obj,
    device_name: []const u8,
    compile_ms: f64,
    pub fn init() !MetalContext {
        if (!supported) return error.UnsupportedPlatform;
        return initWithRuntime(try Runtime.init());
    }
    fn initWithRuntime(r: Runtime) !MetalContext {
        errdefer r.deinit();
        const pool = r.push();
        defer r.pop(pool);
        const dev = r.create() orelse return error.MetalUnavailable;
        errdefer r.release(dev);
        if (!r.send(bool, dev, "hasUnifiedMemory", .{})) return error.RequiresUnifiedMemory;
        const name = try std.heap.page_allocator.dupe(u8, r.utf8(r.send(Obj, dev, "name", .{})));
        errdefer std.heap.page_allocator.free(name);
        const queue = r.send(?Obj, dev, "newCommandQueue", .{}) orelse return error.NoQueue;
        errdefer r.release(queue);
        const start = now();
        var err: ?Obj = null;
        const lib = r.send(?Obj, dev, "newLibraryWithSource:options:error:", .{ try r.string(source), @as(?Obj, null), &err }) orelse return r.failure(err);
        defer r.release(lib);
        const scan = try r.pipeline(dev, lib, "byte_scan_64");
        errdefer r.release(scan);
        const hash = try r.pipeline(dev, lib, "hash_mix_u32");
        return .{
            .rt = r,
            .device = dev,
            .queue = queue,
            .scan = scan,
            .hash = hash,
            .device_name = name,
            .compile_ms = elapsed(start),
        };
    }
    pub fn deinit(c: MetalContext) void {
        if (!supported) return;
        const r = c.rt;
        defer r.deinit();
        const pool = r.push();
        defer r.pop(pool);
        r.release(c.hash);
        r.release(c.scan);
        r.release(c.queue);
        r.release(c.device);
        std.heap.page_allocator.free(c.device_name);
    }
    pub fn buffer(c: MetalContext, words: usize) !Buffer {
        if (!supported) return error.UnsupportedPlatform;
        if (words == 0 or words > std.math.maxInt(u32)) return error.InvalidLength;
        const pool = c.rt.push();
        defer c.rt.pop(pool);
        const obj = c.rt.send(?Obj, c.device, "newBufferWithLength:options:", .{ words * 4, @as(usize, 0) }) orelse return error.BufferAllocationFailed;
        return .{
            .rt = c.rt,
            .obj = obj,
            .len = words,
        };
    }
    pub fn benchmark(c: MetalContext, alloc: std.mem.Allocator, bytes: usize) !Results {
        if (!supported) return error.UnsupportedPlatform;
        if (bytes % 4 != 0) return error.InvalidLength;
        const input = try c.buffer(bytes / 4);
        defer input.deinit();
        var rng = std.Random.DefaultPrng.init(42);
        rng.random().bytes(std.mem.sliceAsBytes(input.contents()));
        input.contents()[0] = 0x0b0a0a00;
        return .{
            .scan = try c.run(alloc, .scan, input),
            .hash = try c.run(alloc, .hash, input),
        };
    }
    const Timing = struct { dispatch: f64, total: f64, gpu: f64 };
    fn dispatch(c: MetalContext, comptime kind: Kernel, input: Buffer, output: Buffer) !Timing {
        const r = c.rt;
        const n: u32 = @intCast(input.len);
        const start = now();
        const cmd = r.send(?Obj, c.queue, "commandBuffer", .{}) orelse return error.NoCommandBuffer;
        const encoder = r.send(?Obj, cmd, "computeCommandEncoder", .{}) orelse return error.NoEncoder;
        r.send(void, encoder, "setComputePipelineState:", .{if (kind == .scan) c.scan else c.hash});
        r.send(void, encoder, "setBuffer:offset:atIndex:", .{ input.obj, @as(usize, 0), @as(usize, 0) });
        r.send(void, encoder, "setBuffer:offset:atIndex:", .{ output.obj, @as(usize, 0), @as(usize, 1) });
        r.send(void, encoder, "setBytes:length:atIndex:", .{ &n, @as(usize, 4), @as(usize, 2) });
        const grid = Size{ .x = if (kind == .scan) output.len else (input.len + 255) / 256 };
        r.send(void, encoder, "dispatchThreadgroups:threadsPerThreadgroup:", .{ grid, Size{ .x = 256 } });
        r.send(void, encoder, "endEncoding", .{});
        r.send(void, cmd, "commit", .{});
        const submitted = elapsed(start);
        r.send(void, cmd, "waitUntilCompleted", .{});
        const total = elapsed(start);
        if (r.send(usize, cmd, "status", .{}) != 4) return r.failure(r.send(?Obj, cmd, "error", .{}));
        const gpu = (r.send(f64, cmd, "GPUEndTime", .{}) - r.send(f64, cmd, "GPUStartTime", .{})) * 1000;
        if (!(gpu > 0)) return error.InvalidGpuTime;

        return .{ .dispatch = submitted, .total = total, .gpu = gpu };
    }
    fn run(c: MetalContext, alloc: std.mem.Allocator, comptime kind: Kernel, input: Buffer) !Metrics {
        const r = c.rt;
        const pool = r.push();
        defer r.pop(pool);
        const groups = (input.len + 4095) / 4096;
        const len = if (kind == .scan) groups else input.len;
        const output = try c.buffer(len);
        defer output.deinit();
        // Prime the queue and GPU mappings with the same allocations as the measured dispatch.
        _ = try c.dispatch(kind, input, output);
        var samples: [3]Timing = undefined;
        for (&samples) |*sample| sample.* = try c.dispatch(kind, input, output);
        // Keep GPU timestamps and submission time from the median wall-time run.
        std.mem.sort(Timing, &samples, {}, struct {
            fn earlier(_: void, a: Timing, b: Timing) bool {
                return a.total < b.total;
            }
        }.earlier);
        const timing = samples[1];
        const ref = try alloc.alloc(u32, len);
        defer alloc.free(ref);
        const src = input.contents();
        const dst = output.contents();
        @memset(ref, 0);
        const one = now();
        reference(kind, src, ref, 0);
        const single_ms = elapsed(one);
        if (!std.mem.eql(u32, ref, dst)) return error.GpuMismatch;
        @memset(ref, 0);
        const threads = @min(len, try std.Thread.getCpuCount());
        const handles = try alloc.alloc(std.Thread, threads - 1);
        defer alloc.free(handles);
        const multi = now();
        {
            var spawned: usize = 0;
            defer for (handles[0..spawned]) |thread| thread.join();
            for (handles, 0..) |*handle, i| {
                const lo = len * i / threads;
                handle.* = try std.Thread.spawn(.{}, reference, .{ kind, src, ref[lo .. len * (i + 1) / threads], lo });
                spawned += 1;
            }
            const lo = len * (threads - 1) / threads;
            reference(kind, src, ref[lo..], lo);
        }
        const multi_ms = elapsed(multi);
        if (!std.mem.eql(u32, ref, dst)) return error.ParallelMismatch;
        return .{
            .dispatch_ms = timing.dispatch,
            .total_ms = timing.total,
            .gpu_ms = timing.gpu,
            .throughput_gbps = @as(f64, @floatFromInt(input.len * 4)) / timing.gpu / 1e6,
            .traffic_gbps = @as(f64, @floatFromInt((input.len + output.len) * 4)) / timing.gpu / 1e6,
            .single_ms = single_ms,
            .multi_ms = multi_ms,
            .threads = threads,
        };
    }
};
fn reference(kind: Kernel, src: []const u32, output: []u32, base: usize) void {
    switch (kind) {
        .scan => for (output, base..) |*out, i| {
            const bytes = std.mem.sliceAsBytes(src[i * 4096 .. @min(src.len, (i + 1) * 4096)]);
            var count: u32 = 0;
            for (bytes) |b| count += @intFromBool(b == '\n');
            out.* = count;
        },
        .hash => for (output, src[base..][0..output.len]) |*out, x| {
            var h: u32 = 2166136261;
            inline for (0..4) |j| h = (h ^ ((x >> (j * 8)) & 255)) *% 16777619;
            h = (h ^ (h >> 16)) *% 0x85ebca6b;
            h = (h ^ (h >> 13)) *% 0xc2b2ae35;
            out.* = h ^ (h >> 16);
        },
    }
}

test "Metal initialization reports a missing default device" {
    if (!supported) return error.SkipZigTest;
    const Headless = struct {
        fn create() callconv(.c) ?Obj {
            return null;
        }
    };
    var r = try Runtime.init();
    r.create = Headless.create;
    try std.testing.expectError(error.MetalUnavailable, MetalContext.initWithRuntime(r));
}
