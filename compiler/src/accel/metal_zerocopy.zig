const supported = @import("builtin").os.tag == .macos and @import("builtin").cpu.arch == .aarch64;
const std = @import("std");
const Obj = *anyopaque;
const Str = [*:0]const u8;
const Size = extern struct { x: usize, y: usize = 1, z: usize = 1 };
const clock_gettime_nsec_np = @import("../store/os_fast.zig").clock_gettime_nsec_np;
fn now() u64 {
    return clock_gettime_nsec_np(.UPTIME_RAW);
}
fn elapsed(t: u64) f64 {
    return @as(f64, @floatFromInt(now() - t)) / 1e6;
}
const source =
    \\#include <metal_stdlib>
    \\using namespace metal;
    \\// uint2 holds 64 cubes, one bit per assignment. For unknown variables
    \\// neither polarity contributes a true bit, even if its value bit is set.
    \\struct CubeColumn { uint2 value, known; };
    \\struct Classification { uint2 satisfied, conflict; };
    \\kernel void sat_filter_batch(device const uint *clauses [[buffer(0)]],
    \\ device Classification *out [[buffer(1)]], device const CubeColumn *vars [[buffer(2)]],
    \\ uint i [[thread_position_in_grid]]) {
    \\    uint2 sat = 0, known = ~0u;
    \\    #pragma unroll
    \\    for (uint j = 0; j < 3; j++) {
    \\        uint lit = clauses[3*i+j];
    \\        CubeColumn v = vars[lit & 1023u];
    \\        sat |= (v.value ^ uint2(0u - ((lit >> 10) & 1u))) & v.known;
    \\        known &= v.known;
    \\    }
    \\    out[i].satisfied = sat;
    \\    out[i].conflict = known & ~sat;
    \\}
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
    \\inline uint matches(uint x, uint byte) {
    \\    x ^= byte * 0x01010101u;
    \\    uint bits = ~(((x & 0x7f7f7f7fu) + 0x7f7f7f7fu) | x) & 0x80808080u;
    \\    return (bits * 0x00204081u) >> 28;
    \\}
    \\kernel void structural(device const uint *src [[buffer(0)]],
    \\ device uint *dst [[buffer(1)]], uint i [[thread_position_in_grid]]) {
    \\    uint4 masks = 0;
    \\    #pragma unroll
    \\    for (uint j = 0; j < 8; ++j) {
    \\        uint x = src[i*8+j];
    \\        masks |= uint4(matches(x,10),matches(x,34),matches(x,123)|matches(x,125),
    \\                       matches(x,47)|matches(x,42)) << (4*j);
    \\    }
    \\    uint base = (i/2)*8 + (i&1);
    \\    for (uint j = 0; j < 4; ++j) dst[base+j*2] = masks[j];
    \\}
    \\inline void g(thread uint4 &a, thread uint4 &b, thread uint4 &c, thread uint4 &d,
    \\              uint4 x, uint4 y) {
    \\    a += b + x; d = rotate(d ^ a, uint4(16));
    \\    c += d; b = rotate(b ^ c, uint4(20));
    \\    a += b + y; d = rotate(d ^ a, uint4(24));
    \\    c += d; b = rotate(b ^ c, uint4(25));
    \\}
    \\// Full chunks only. The CPU owns parent nodes and ROOT domain separation.
    \\kernel void chunk_cv(device const uint4 *src [[buffer(0)]],
    \\ device uint4 *dst [[buffer(1)]], uint i [[thread_position_in_grid]]) {
    \\    const uint4 iv = uint4(0x6A09E667u,0xBB67AE85u,0x3C6EF372u,0xA54FF53Au);
    \\    uint4 lo = iv, hi = uint4(0x510E527Fu,0x9B05688Cu,0x1F83D9ABu,0x5BE0CD19u);
    \\    #pragma clang loop unroll(disable)
    \\    for (uint j = 0; j < 16; ++j) {
    \\        uint4 a=lo, b=hi, c=iv, d=uint4(i,0,64,(j==0 ? 1 : j==15 ? 2 : 0));
    \\        uint k = i*64+j*4;
    \\        uint4 m=src[k], n=src[k+1], o=src[k+2], p=src[k+3];
    \\        #pragma unroll
    \\        for (uint r=0; r<7; ++r) {
    \\            g(a,b,c,d,uint4(m.xz,n.xz),uint4(m.yw,n.yw));
    \\            b=b.yzwx; c=c.zwxy; d=d.wxyz;
    \\            g(a,b,c,d,uint4(o.xz,p.xz),uint4(o.yw,p.yw));
    \\            b=b.wxyz; c=c.zwxy; d=d.yzwx;
    \\            uint4 t=uint4(m.z,n.z,m.w,o.z), u=uint4(n.w,m.x,n.x,p.y);
    \\            uint4 v=uint4(m.y,o.w,p.x,n.y), w=uint4(o.y,p.z,p.w,o.x);
    \\            m=t; n=u; o=v; p=w;
    \\        }
    \\        lo=a^c; hi=b^d;
    \\    }
    \\    dst[i*2]=lo; dst[i*2+1]=hi;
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
    newline: Obj,
    structural: Obj,
    cv: Obj,
    sat: Obj,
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
        const newline = try r.pipeline(dev, lib, "byte_scan_64");
        errdefer r.release(newline);
        const hash = try r.pipeline(dev, lib, "hash_mix_u32");
        errdefer r.release(hash);
        const structural = try r.pipeline(dev, lib, "structural");
        errdefer r.release(structural);
        const cv = try r.pipeline(dev, lib, "chunk_cv");
        errdefer r.release(cv);
        const sat = try r.pipeline(dev, lib, "sat_filter_batch");
        return .{
            .rt = r,
            .device = dev,
            .queue = queue,
            .newline = newline,
            .structural = structural,
            .cv = cv,
            .sat = sat,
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
        r.release(c.newline);
        r.release(c.structural);
        r.release(c.cv);
        r.release(c.sat);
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
    /// Borrow page-aligned, disjoint whole pages until synchronous completion.
    pub fn scan(c: MetalContext, src: []const u8, out: []@import("sme2_512bit.zig").Masks) !void {
        if (!supported) return error.UnsupportedPlatform;
        if (src.len % 64 != 0 or out.len != src.len / 64) return error.InvalidLength;
        try c.bulk(c.structural, src, std.mem.sliceAsBytes(out), src.len / 32);
    }

    /// One dispatch over disjoint whole pages. The CPU relinquishes access
    /// to all three ranges until waitUntilCompleted returns.
    pub fn satFilterBatch(c: MetalContext, clauses: []const Clause, columns: *const Columns, output: []Classification) !SatMetrics {
        if (!supported) return error.UnsupportedPlatform;
        if (clauses.len == 0 or clauses.len > std.math.maxInt(u32) / 3 or output.len != clauses.len) return error.InvalidLength;
        const src = std.mem.sliceAsBytes(clauses);
        const vars = std.mem.asBytes(columns);
        const dst = std.mem.sliceAsBytes(output);
        if (overlap(src, dst) or overlap(vars, dst) or overlap(vars, src)) return error.OverlappingBuffers;
        const pool = c.rt.push();
        defer c.rt.pop(pool);
        const input = try c.borrow(src);
        defer input.deinit();
        const table = try c.borrow(vars);
        defer table.deinit();
        const result = try c.borrow(dst);
        defer result.deinit();
        const timing = try c.submit(c.sat, input, result, clauses.len, .sat, table);
        return .{
            .submit_us = timing.dispatch * 1000,
            .gpu_us = timing.gpu * 1000,
            .total_us = timing.total * 1000,
            .billion_evals_per_second = @as(f64, @floatFromInt(clauses.len)) * 64 / timing.gpu / 1e6,
        };
    }

    pub fn chunks(c: MetalContext, src: []const u8, out: [][8]u32) !void {
        if (!supported) return error.UnsupportedPlatform;
        if (src.len % 1024 != 0 or out.len != src.len / 1024) return error.InvalidLength;
        try c.bulk(c.cv, src, std.mem.sliceAsBytes(out), out.len);
    }

    /// Complete GPU chunks produce one 32-byte CV each. Both buffers must
    /// occupy whole pages, so the source quantum is 32 pages.
    pub fn blake3(c: MetalContext, src: []const u8) ![32]u8 {
        if (!supported) return error.UnsupportedPlatform;
        if (src.len == 0 or src.len % (32 * std.heap.pageSize()) != 0 or src.len / 4 > std.math.maxInt(u32)) return error.InvalidLength;
        const allocator = std.heap.page_allocator;
        const cvs = try allocator.alloc([8]u32, src.len / 1024);
        defer allocator.free(cvs);
        try c.chunks(src, cvs);
        var count = cvs.len;
        while (count > 1) {
            const pairs = count / 2;
            for (0..pairs) |i| cvs[i] = parent(cvs[2 * i], cvs[2 * i + 1], count == 2);
            // An unpaired right subtree advances unchanged.
            if (count % 2 != 0) cvs[pairs] = cvs[count - 1];
            count = pairs + count % 2;
        }
        return @bitCast(cvs[0]);
    }

    // MTLResourceStorageModeShared is encoded as zero. Metal aliases these CPU pages.
    fn borrow(c: MetalContext, bytes: []const u8) !Buffer {
        const page = std.heap.pageSize();
        if (@intFromPtr(bytes.ptr) % page != 0 or bytes.len % page != 0) return error.UnalignedBuffer;
        const obj = c.rt.send(?Obj, c.device, "newBufferWithBytesNoCopy:length:options:deallocator:", .{ bytes.ptr, bytes.len, @as(usize, 0), @as(?Obj, null) }) orelse return error.BufferAllocationFailed;
        return .{ .rt = c.rt, .obj = obj, .len = bytes.len / 4 };
    }

    fn bulk(c: MetalContext, pipeline: Obj, src: []const u8, dst: []u8, threads: usize) !void {
        if (src.len == 0 or src.len / 4 > std.math.maxInt(u32)) return error.InvalidLength;
        if (overlap(src, dst)) return error.OverlappingBuffers;
        const pool = c.rt.push();
        defer c.rt.pop(pool);
        const input = try c.borrow(src);
        defer input.deinit();
        const output = try c.borrow(dst);
        defer output.deinit();
        try c.submit(pipeline, input, output, threads, .bulk, {});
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
        return c.submit(if (kind == .scan) c.newline else c.hash, input, output, if (kind == .scan) output.len else (input.len + 255) / 256, .groups, {});
    }
    const Grid = enum { bulk, groups, sat };
    fn submit(c: MetalContext, pipeline: Obj, input: Buffer, output: Buffer, count: usize, comptime grid_kind: Grid, columns: if (grid_kind == .sat) Buffer else void) !(if (grid_kind == .bulk) void else Timing) {
        const exact = grid_kind != .groups;
        const r = c.rt;
        const n: u32 = @intCast(input.len);
        const start = now();
        const cmd = r.send(?Obj, c.queue, "commandBuffer", .{}) orelse return error.NoCommandBuffer;
        const encoder = r.send(?Obj, cmd, "computeCommandEncoder", .{}) orelse return error.NoEncoder;
        r.send(void, encoder, "setComputePipelineState:", .{pipeline});
        r.send(void, encoder, "setBuffer:offset:atIndex:", .{ input.obj, @as(usize, 0), @as(usize, 0) });
        r.send(void, encoder, "setBuffer:offset:atIndex:", .{ output.obj, @as(usize, 0), @as(usize, 1) });
        if (grid_kind == .sat) r.send(void, encoder, "setBuffer:offset:atIndex:", .{ columns.obj, @as(usize, 0), @as(usize, 2) });
        if (!exact) r.send(void, encoder, "setBytes:length:atIndex:", .{ &n, @as(usize, 4), @as(usize, 2) });
        const grid = Size{ .x = count };
        r.send(void, encoder, if (exact) "dispatchThreads:threadsPerThreadgroup:" else "dispatchThreadgroups:threadsPerThreadgroup:", .{ grid, Size{ .x = 256 } });
        r.send(void, encoder, "endEncoding", .{});
        r.send(void, cmd, "commit", .{});
        const submitted = elapsed(start);
        r.send(void, cmd, "waitUntilCompleted", .{});
        const total = elapsed(start);
        if (r.send(usize, cmd, "status", .{}) != 4) return r.failure(r.send(?Obj, cmd, "error", .{}));
        if (grid_kind == .bulk) return;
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
const Row = @Vector(4, u32);

inline fn quarter(a: *Row, b: *Row, c: *Row, d: *Row, x: Row, y: Row) void {
    a.* +%= b.* +% x;
    d.* = rotate(d.* ^ a.*, 16);
    c.* +%= d.*;
    b.* = rotate(b.* ^ c.*, 12);
    a.* +%= b.* +% y;
    d.* = rotate(d.* ^ a.*, 8);
    c.* +%= d.*;
    b.* = rotate(b.* ^ c.*, 7);
}
inline fn rotate(x: Row, comptime n: u5) Row {
    return (x >> @splat(n)) | (x << @splat(32 - @as(u6, n)));
}

// Four parallel BLAKE3 columns, then diagonals. Parent nodes always
// compress one block with counter zero and the unkeyed IV.
fn parent(left: [8]u32, right: [8]u32, root: bool) [8]u32 {
    var a = Row{ 0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A };
    var b = Row{ 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19 };
    var c = a;
    var d = Row{ 0, 0, 64, if (root) 12 else 4 };
    const words = left ++ right;
    comptime var p = [_]usize{ 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15 };
    inline for (0..7) |_| {
        quarter(&a, &b, &c, &d, .{ words[p[0]], words[p[2]], words[p[4]], words[p[6]] }, .{ words[p[1]], words[p[3]], words[p[5]], words[p[7]] });
        b = @shuffle(u32, b, undefined, [4]i32{ 1, 2, 3, 0 });
        c = @shuffle(u32, c, undefined, [4]i32{ 2, 3, 0, 1 });
        d = @shuffle(u32, d, undefined, [4]i32{ 3, 0, 1, 2 });
        quarter(&a, &b, &c, &d, .{ words[p[8]], words[p[10]], words[p[12]], words[p[14]] }, .{ words[p[9]], words[p[11]], words[p[13]], words[p[15]] });
        b = @shuffle(u32, b, undefined, [4]i32{ 3, 0, 1, 2 });
        c = @shuffle(u32, c, undefined, [4]i32{ 2, 3, 0, 1 });
        d = @shuffle(u32, d, undefined, [4]i32{ 1, 2, 3, 0 });
        comptime {
            const old = p;
            for ([_]usize{ 2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8 }, 0..) |idx, i| p[i] = old[idx];
        }
    }
    return @as([4]u32, a ^ c) ++ @as([4]u32, b ^ d);
}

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

test "Metal BLAKE3 carries an odd subtree into the root" {
    if (!supported) return error.SkipZigTest;
    const c = try MetalContext.init();
    defer c.deinit();
    const a = std.heap.page_allocator;
    const src = try a.alloc(u8, 3 * 32 * std.heap.pageSize());
    defer a.free(src);
    var rng = std.Random.DefaultPrng.init(432);
    rng.random().bytes(src);
    var expected: [32]u8 = undefined;
    std.crypto.hash.Blake3.hash(src, &expected, .{});
    try std.testing.expectEqual(expected, try c.blake3(src));
}

fn overlap(a: []const u8, b: []const u8) bool {
    return @intFromPtr(a.ptr) < @intFromPtr(b.ptr) + b.len and @intFromPtr(b.ptr) < @intFromPtr(a.ptr) + a.len;
}

pub const Literal = packed struct(u32) { variable: u10, negated: bool, reserved: u21 = 0 };
pub const Clause = [3]Literal;
pub const Columns = [1024]extern struct { value: u64, known: u64 };
/// Bits in neither mask remain undecided. AND the complements of conflict
/// across clauses to keep every cube that can still satisfy the formula.
pub const Classification = extern struct { satisfied: u64, conflict: u64 };
pub const SatMetrics = struct { submit_us: f64, gpu_us: f64, total_us: f64, billion_evals_per_second: f64 };

fn scalarClause(clause: Clause, columns: *const Columns) Classification {
    var result = Classification{ .satisfied = 0, .conflict = 0 };
    for (0..64) |i| {
        const bit = @as(u64, 1) << @intCast(i);
        var unknown = false;
        for (clause) |lit| {
            const col = columns[lit.variable];
            if (col.known & bit == 0) {
                unknown = true;
            } else if ((col.value & bit != 0) != lit.negated) {
                result.satisfied |= bit;
                break;
            }
        } else {
            if (!unknown) result.conflict |= bit;
        }
    }
    return result;
}

test "tier0. Metal sat_filter_batch classifies 65536 clauses across 64 cubes" {
    if (!supported) return error.SkipZigTest;
    const c = try MetalContext.init();
    defer c.deinit();
    const a = std.heap.page_allocator;
    const columns = try a.create(Columns);
    defer a.destroy(columns);
    const clauses = try a.alloc(Clause, 65536);
    defer a.free(clauses);
    const output = try a.alloc(Classification, clauses.len);
    defer a.free(output);
    var rng = std.Random.DefaultPrng.init(774);
    const random = rng.random();
    for (columns) |*col| col.* = .{ .value = random.int(u64), .known = ~@as(u64, 0) };
    for (clauses) |*clause| {
        for (clause) |*lit| lit.* = .{ .variable = random.int(u10), .negated = random.boolean() };
    }
    for ([_]bool{ false, true }) |partial| {
        if (partial) {
            for (columns) |*col| col.known = random.int(u64);
        }
        const metrics = try c.satFilterBatch(clauses, columns, output);
        for (clauses, output) |clause, actual| try std.testing.expectEqual(scalarClause(clause, columns), actual);
        std.debug.print("{s} sat_filter_batch 65536 x 64 partial={} submit={d:.3} us GPU={d:.3} us total={d:.3} us {d:.3} billion clause-evals/s\n", .{ c.device_name, partial, metrics.submit_us, metrics.gpu_us, metrics.total_us, metrics.billion_evals_per_second });
    }
}
