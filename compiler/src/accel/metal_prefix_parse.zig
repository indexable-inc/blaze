const std = @import("std");
const builtin = @import("builtin");
const lex = @import("../fast/simd_lex.zig");
const metal = @import("metal_zerocopy.zig");
const A = std.mem.Allocator;
const Obj = *anyopaque;
const Size = extern struct { x: usize, y: usize = 1, z: usize = 1 };
pub const supported = builtin.os.tag == .macos and builtin.cpu.arch == .aarch64;
pub const Backend = enum { cpu, metal };
/// File-local half-open ranges from keyword and opening brace respectively.
/// Semicolon declarations have an empty body at end_byte.
pub const ItemSpan = struct { file_idx: u32, start_byte: u32, end_byte: u32, body_start: u32, body_end: u32 };
pub const Index = struct {
    allocator: A,
    items: []ItemSpan,
    /// Inclusive after each 64-byte block, padding and restarting at file boundaries.
    depths: []i32,
    shared: ?metal.Buffer,
    pub fn deinit(self: Index) void {
        self.allocator.free(self.items);
        if (supported and self.shared != null) self.shared.?.deinit() else self.allocator.free(self.depths);
    }
};
const wp = @import("../fast/work_pool.zig");
fn blocks(n: usize) usize {
    return (n + 63) / 64;
}

pub fn index(a: A, files: []const []const u8, backend: Backend) !Index {
    var n: usize = 0;
    if (files.len > std.math.maxInt(u32)) return error.TooLarge;
    for (files) |src| {
        if (src.len > std.math.maxInt(i32)) return error.TooLarge;
        n += blocks(src.len);
        if (n > std.math.maxInt(i32) / 64) return error.TooLarge;
    }
    const gpu: ?*Pipeline = if (supported and backend == .metal and n != 0) try Pipeline.get() else null;
    const shared: ?metal.Buffer = if (supported and gpu != null) try gpu.?.ctx.buffer(n) else null;
    errdefer if (supported and shared != null) shared.?.deinit();
    const depths: []i32 = if (supported and shared != null) @ptrCast(shared.?.contents()) else try a.alloc(i32, n);
    errdefer if (shared == null) a.free(depths);
    if (supported and gpu != null) {
        const lease = try wp.acquireSharedPool();
        defer lease.release();
        const jobs = try a.alloc(Job, files.len);
        defer a.free(jobs);
        var offset: usize = 0;
        for (files, jobs) |src, *job| {
            const end = offset + blocks(src.len);
            job.* = .{ .src = src, .deltas = depths[offset..end] };
            offset = end;
        }
        defer for (jobs) |*job| job.items.deinit(std.heap.smp_allocator);
        const scratch = try a.alloc(Scratch, lease.pool.threadCount());
        defer a.free(scratch);
        @memset(scratch, .{});
        defer for (scratch) |*slot| slot.buf.deinit(std.heap.smp_allocator);
        lease.pool.parallelForLpt(files.len, Batch{ .jobs = jobs, .scratch = scratch }, Batch.run);
        var count: usize = 0;
        var carry: i32 = 0;
        for (jobs) |job| {
            const net = try job.net;
            count += job.items.items.len;
            // Cancel the preceding file's final depth in the global scan.
            if (job.deltas.len != 0) {
                job.deltas[0] -= carry;
                carry = net;
            }
        }
        try gpu.?.scan(shared.?);
        const items = try a.alloc(ItemSpan, count);
        var dest = items;
        for (jobs) |job| {
            const spans = job.items.items;
            @memcpy(dest[0..spans.len], spans);
            dest = dest[spans.len..];
        }
        return .{ .allocator = a, .items = items, .depths = depths, .shared = shared };
    }
    var items: std.ArrayList(ItemSpan) = .empty;
    defer items.deinit(a);
    var base: usize = 0;
    for (files, 0..) |src, f| {
        var ts = try lex.lexScalar(a, src);
        defer ts.deinit(a);
        const end = base + blocks(src.len);
        _ = try extract(false, a, &items, @intCast(f), ts, depths[base..end]);
        base = end;
    }
    return .{ .allocator = a, .items = try items.toOwnedSlice(a), .depths = depths, .shared = shared };
}

// Keep token storage local to each worker and reuse it across files.
const Scratch = struct { buf: std.ArrayList(u32) align(128) = .empty };
const Batch = struct {
    jobs: []Job,
    scratch: []Scratch,

    fn run(batch: Batch, i: usize, worker: *wp.WorkerCtx) void {
        const job = &batch.jobs[i];
        job.net = job.process(@intCast(i), &batch.scratch[worker.worker_id].buf);
    }
};

const Job = struct {
    src: []const u8,
    deltas: []i32,
    items: std.ArrayList(ItemSpan) = .empty,
    net: A.Error!i32 = undefined,

    fn process(job: *Job, file: u32, scratch: *std.ArrayList(u32)) A.Error!i32 {
        const temp = std.heap.smp_allocator;
        const size = job.src.len + 1;
        try scratch.resize(temp, size + (size + 3) / 4);
        const buf = scratch.items;
        const ts = lex.lexIntoBuffers(job.src, std.mem.sliceAsBytes(buf[size..])[0..size], buf[0..size]);
        return extract(true, temp, &job.items, file, ts, job.deltas);
    }
};

// Ignore braces in attributes, macro arguments and const generic arguments.
fn extract(comptime deltas: bool, a: A, out: *std.ArrayList(ItemSpan), file: u32, ts: lex.TokenStream, depths: []i32) !i32 {
    var cursor: usize = 0;
    if (deltas) @memset(depths, 0);
    var start: ?u32 = null;
    var body: ?u32 = null;
    var group: usize = 0;
    var angles: usize = 0;
    var excluded = false;
    var inside = false;
    var scalar: i32 = 0;
    for (0..ts.len) |i| {
        const tag = ts.tagAt(i);
        if (tag == .eof) break;
        const p = ts.startAt(i);
        if (tag == .l_brace or tag == .r_brace) {
            const d = scalar;
            const change: i32 = if (tag == .l_brace) 1 else -1;
            const k = p / 64;
            if (deltas) depths[k] += change else {
                @memset(depths[cursor..k], d);
                cursor = k;
            }
            scalar += change;
            inside = if (tag == .l_brace) true else d != 1;
            if (!inside and body != null) {
                try out.append(a, .{ .file_idx = file, .start_byte = start.?, .end_byte = p + 1, .body_start = body.?, .body_end = p + 1 });
                start = null;
                body = null;
            }
            if (tag == .l_brace and d == 0 and group == 0 and angles == 0 and !(i > 1 and ts.tagAt(i - 1) == .bang and ts.tagAt(i - 2) == .ident)) {
                if (start != null) body = p;
                excluded = false;
            }
            continue;
        }
        if (inside) continue;
        if (tag == .l_paren or tag == .l_bracket) group += 1;
        if (tag == .r_paren or tag == .r_bracket) {
            group -|= 1;
            continue;
        }
        if (group != 0) continue;
        switch (tag) {
            .kw_type, .kw_static, .kw_use, .kw_trait, .kw_enum, .eq => if (start == null) {
                excluded = true;
            },
            .kw_fn, .kw_struct, .kw_impl => if (start == null and !excluded and (tag == .kw_impl or (i + 1 < ts.len and (ts.tagAt(i + 1) == .ident or ts.tagAt(i + 1) == .raw_ident)))) {
                start = p;
            },
            .lt, .shl => if (start != null) {
                angles += if (tag == .lt) @as(usize, 1) else 2;
            },
            .gt, .shr => angles -|= if (tag == .gt) @as(usize, 1) else 2,
            .semi => {
                if (start) |s| try out.append(a, .{ .file_idx = file, .start_byte = s, .end_byte = p + 1, .body_start = p + 1, .body_end = p + 1 });
                start = null;
                excluded = false;
                angles = 0;
            },
            else => {},
        }
    }
    if (!deltas) @memset(depths[cursor..], scalar);
    return scalar;
}

// Each of 256 groups scans its contiguous range in tiles. In pass two
// every group scans the same 256 totals, avoiding a third dispatch.
const Pipeline = struct {
    ctx: metal.MetalContext,
    local: Obj,
    carry: Obj,

    const shader =
        \\#include <metal_stdlib>
        \\using namespace metal;
        \\inline int prefix256(int x, uint t, threadgroup int *s) {
        \\    int a = simd_prefix_inclusive_sum(x);
        \\    if ((t & 31) == 31) s[t >> 5] = a;
        \\    threadgroup_barrier(mem_flags::mem_threadgroup);
        \\    if (t < 32) {
        \\        int b = simd_prefix_inclusive_sum(t < 8 ? s[t] : 0);
        \\        if (t < 8) s[t] = b;
        \\    }
        \\    threadgroup_barrier(mem_flags::mem_threadgroup);
        \\    return a + (t < 32 ? 0 : s[(t >> 5)-1]);
        \\}
        \\kernel void blocks(device int *d [[buffer(1)]],
        \\                   device int *tot [[buffer(2)]], constant uint &n [[buffer(3)]],
        \\                   uint g [[threadgroup_position_in_grid]], uint t [[thread_index_in_threadgroup]]) {
        \\    threadgroup int s[8];
        \\    uint width = ((n+65535)/65536)*256;
        \\    int carry = 0;
        \\    for (uint base=g*width; base<(g+1)*width; base+=256) {
        \\        uint i=base+t;
        \\        int delta=i<n ? d[i] : 0;
        \\        int p=prefix256(delta,t,s);
        \\        if (i<n) d[i]=carry+p;
        \\        carry+=s[7];
        \\        threadgroup_barrier(mem_flags::mem_threadgroup);
        \\    }
        \\    if (!t) tot[g]=carry;
        \\}
        \\kernel void offsets(device int *d [[buffer(1)]], device const int *tot [[buffer(2)]],
        \\                    constant uint &n [[buffer(3)]], uint g [[threadgroup_position_in_grid]],
        \\                    uint t [[thread_index_in_threadgroup]]) {
        \\    threadgroup int s[256];
        \\    int p=prefix256(tot[t],t,s);
        \\    threadgroup_barrier(mem_flags::mem_threadgroup);
        \\    s[t]=p;
        \\    threadgroup_barrier(mem_flags::mem_threadgroup);
        \\    uint width=((n+65535)/65536)*256;
        \\    if (g) for (uint i=g*width+t; i<min(n,(g+1)*width); i+=256) d[i]+=s[g-1];
        \\}
    ;
    const Str = [*:0]const u8;
    var lock: std.atomic.Mutex = .unlocked;
    var instance: ?Pipeline = null;

    fn get() !*Pipeline {
        if (!supported) return error.UnsupportedPlatform;
        while (!lock.tryLock()) std.atomic.spinLoopHint();
        defer lock.unlock();
        if (instance == null) instance = try init();
        return &instance.?;
    }

    fn init() !Pipeline {
        var p = Pipeline{ .ctx = try metal.MetalContext.init(), .local = undefined, .carry = undefined };
        errdefer p.ctx.deinit();
        const pool = p.ctx.rt.push();
        defer p.ctx.rt.pop(pool);
        var err: ?Obj = null;
        const lib = p.send(?Obj, p.ctx.device, "newLibraryWithSource:options:error:", .{ try p.string(shader), @as(?Obj, null), &err }) orelse return p.failure(err);
        defer p.send(void, lib, "release", .{});
        p.local = try p.compile(lib, "blocks");
        errdefer p.send(void, p.local, "release", .{});
        p.carry = try p.compile(lib, "offsets");
        return p;
    }

    fn compile(p: *Pipeline, lib: Obj, name: Str) !Obj {
        const f = p.send(?Obj, lib, "newFunctionWithName:", .{try p.string(name)}) orelse return error.MissingFunction;
        defer p.send(void, f, "release", .{});
        var err: ?Obj = null;
        const obj = p.send(?Obj, p.ctx.device, "newComputePipelineStateWithFunction:error:", .{ f, &err }) orelse return p.failure(err);
        errdefer p.send(void, obj, "release", .{});
        if (p.send(usize, obj, "threadExecutionWidth", .{}) != 32) return error.UnsupportedSimdWidth;
        return obj;
    }

    fn scan(p: *Pipeline, output: metal.Buffer) !void {
        const pool = p.ctx.rt.push();
        defer p.ctx.rt.pop(pool);
        const totals = try p.ctx.buffer(256);
        defer totals.deinit();
        const count: u32 = @intCast(output.len);
        const cmd = p.send(?Obj, p.ctx.queue, "commandBuffer", .{}) orelse return error.NoCommandBuffer;
        for ([_]Obj{ p.local, p.carry }) |state| {
            const enc = p.send(?Obj, cmd, "computeCommandEncoder", .{}) orelse return error.NoEncoder;
            p.send(void, enc, "setComputePipelineState:", .{state});
            for ([_]Obj{ output.obj, totals.obj }, 1..) |buf, i| {
                p.send(void, enc, "setBuffer:offset:atIndex:", .{ buf, @as(usize, 0), i });
            }
            p.send(void, enc, "setBytes:length:atIndex:", .{ &count, @as(usize, 4), @as(usize, 3) });
            p.send(void, enc, "dispatchThreadgroups:threadsPerThreadgroup:", .{ Size{ .x = 256 }, Size{ .x = 256 } });
            p.send(void, enc, "endEncoding", .{});
        }
        p.send(void, cmd, "commit", .{});
        p.send(void, cmd, "waitUntilCompleted", .{});
        if (p.send(usize, cmd, "status", .{}) != 4) return p.failure(p.send(?Obj, cmd, "error", .{}));
    }

    fn failure(p: *Pipeline, err: ?Obj) error{MetalFailure} {
        if (err) |e| std.log.err("Metal prefix scan: {s}", .{std.mem.span(p.send(Str, p.send(Obj, e, "localizedDescription", .{}), "UTF8String", .{}))});
        return error.MetalFailure;
    }

    fn string(p: *Pipeline, value: Str) !Obj {
        const cls = p.ctx.rt.class("NSString") orelse return error.NoNSString;
        return p.send(?Obj, cls, "stringWithUTF8String:", .{value}) orelse error.StringCreationFailed;
    }

    fn send(p: *Pipeline, comptime R: type, obj: Obj, selector: Str, args: anytype) R {
        const Fn = switch (args.len) {
            0 => fn (Obj, Obj) callconv(.c) R,
            1 => fn (Obj, Obj, @TypeOf(args[0])) callconv(.c) R,
            2 => fn (Obj, Obj, @TypeOf(args[0]), @TypeOf(args[1])) callconv(.c) R,
            3 => fn (Obj, Obj, @TypeOf(args[0]), @TypeOf(args[1]), @TypeOf(args[2])) callconv(.c) R,
            else => @compileError("unsupported method"),
        };
        const f: *const Fn = @ptrCast(@alignCast(p.ctx.rt.msg));
        return @call(.auto, f, .{ obj, p.ctx.rt.sel(selector) } ++ args);
    }
};
