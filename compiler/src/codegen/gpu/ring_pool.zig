//! Single-threaded reusable slots. CPU borrows end at begin and resume after finish.
const std = @import("std");
const msl = @import("msl.zig");
const archive = @import("archive_cache.zig");
const Obj = msl.Obj;
const max = @import("../../ir/ssa/mod.zig").MAX_PARAMS - 1;
const Batch = struct { scope: Obj, cmd: Obj, enc: Obj };
const Slot = struct { data: []align(4) u8, buffer: Obj };

pub const Pool = struct {
    a: std.mem.Allocator,
    io: std.Io,
    r: msl.Runtime = undefined,
    device: Obj = undefined,
    queue: Obj = undefined,
    slots: [max]Slot = undefined,
    len: usize = 0,
    batch: ?Batch = null,
    pipes: std.AutoHashMapUnmanaged([32]u8, Obj) = .empty,

    fn open(p: *Pool) !void {
        const r = try msl.Runtime.init();
        errdefer r.deinit();
        const scope = r.push();
        defer r.pop(scope);
        const device = r.create() orelse return error.MetalUnavailable;
        errdefer r.release(device);
        if (!r.send(bool, device, "hasUnifiedMemory", .{})) return error.RequiresUnifiedMemory;
        p.queue = r.send(?Obj, device, "newCommandQueue", .{}) orelse return error.NoQueue;
        p.r = r;
        p.device = device;
    }

    pub fn init(a: std.mem.Allocator, io: std.Io, sizes: []const usize) !Pool {
        if (sizes.len > max) return error.InvalidLength;
        var p = Pool{ .a = a, .io = io };
        if (msl.supported) try p.open();
        errdefer p.deinit();
        for (sizes) |size| try p.addSlot(size);
        return p;
    }

    pub fn addSlot(p: *Pool, size: usize) !void {
        if (p.batch != null) return error.BatchActive;
        if (p.len == max or size == 0 or size % 4 != 0) return error.InvalidLength;
        if (msl.supported) {
            // MTLResourceStorageModeShared = 0
            const buf = p.r.send(?Obj, p.device, "newBufferWithLength:options:", .{ size, @as(usize, 0) }) orelse
                return error.BufferAllocationFailed;
            const ptr = p.r.send([*]align(4) u8, buf, "contents", .{});
            p.slots[p.len] = .{ .data = ptr[0..size], .buffer = buf };
        } else {
            p.slots[p.len] = .{ .data = try p.a.alignedAlloc(u8, .@"4", size), .buffer = undefined };
        }
        p.len += 1;
    }

    /// Borrow exclusive, disjoint VM regions until deinit.
    pub fn wrap(a: std.mem.Allocator, io: std.Io, buffers: []const []u8) !Pool {
        if (!msl.supported) return error.UnsupportedPlatform;
        if (buffers.len > max) return error.InvalidLength;
        var p = try init(a, io, &.{});
        errdefer p.deinit();
        const page = std.heap.pageSize();
        for (buffers) |buf| {
            if (buf.len == 0 or buf.len % page != 0 or @intFromPtr(buf.ptr) % page != 0) return error.InvalidBuffer;
            const obj = p.r.send(?Obj, p.device, "newBufferWithBytesNoCopy:length:options:deallocator:", .{
                buf.ptr,
                buf.len,
                @as(usize, 0),
                @as(?Obj, null),
            }) orelse return error.BufferAllocationFailed;
            p.slots[p.len] = .{ .data = @alignCast(buf), .buffer = obj };
            p.len += 1;
        }
        return p;
    }

    pub fn deinit(p: *Pool) void {
        if (msl.supported) {
            const r = p.r;
            if (p.batch) |b| {
                r.send(void, b.enc, "endEncoding", .{});
                r.pop(b.scope);
            }
            var it = p.pipes.valueIterator();
            while (it.next()) |pipe| r.release(pipe.*);
            p.pipes.deinit(p.a);
            for (p.slots[0..p.len]) |s| r.release(s.buffer);
            r.release(p.queue);
            r.release(p.device);
            r.deinit();
        } else for (p.slots[0..p.len]) |s| p.a.free(s.data);
        p.* = undefined;
    }

    pub fn words(p: *Pool, index: usize) []u32 {
        std.debug.assert(p.batch == null and index < p.len);
        return std.mem.bytesAsSlice(u32, p.slots[index].data);
    }

    pub fn supportsSimdReduction(p: *Pool) bool {
        const apple7: usize = 1007; // MTLGPUFamilyApple7
        return msl.supported and p.r.send(bool, p.device, "supportsFamily:", .{apple7});
    }

    /// Borrowed until deinit. The device is fixed per pool.
    pub fn pipeline(p: *Pool, source: []const u8, name: []const u8) !Obj {
        if (!msl.supported) return error.UnsupportedPlatform;
        if (std.mem.findScalar(u8, source, 0) != null or std.mem.findScalar(u8, name, 0) != null) {
            return error.InvalidGpuName;
        }
        const key = archive.blobKey(source, name, "metal", "").valId();
        if (p.pipes.get(key)) |pipe| return pipe;
        const scope = p.r.push();
        defer p.r.pop(scope);
        try p.pipes.ensureUnusedCapacity(p.a, 1);
        const pipe = try archive.pipeline(p.a, p.io, p.r, p.device, source, name);
        p.pipes.putAssumeCapacity(key, pipe);
        return pipe;
    }

    pub fn begin(p: *Pool) !void {
        if (!msl.supported) return error.UnsupportedPlatform;
        if (p.batch != null) return error.BatchActive;
        const r = p.r;
        const scope = r.push();
        errdefer r.pop(scope);
        const cmd = r.send(?Obj, p.queue, "commandBuffer", .{}) orelse return error.NoCommandBuffer;
        const enc = r.send(?Obj, cmd, "computeCommandEncoder", .{}) orelse return error.NoEncoder;
        p.batch = .{ .scope = scope, .cmd = cmd, .enc = enc };
    }

    /// The caller must prove kernel accesses stay within its bindings.
    pub fn dispatch(p: *Pool, pipe: Obj, indices: []const usize, count: usize, threads: usize) !void {
        if (!msl.supported) return error.UnsupportedPlatform;
        const b = p.batch orelse return error.NoBatch;
        const r = p.r;
        if (count == 0 or
            count > std.math.maxInt(u32) or
            threads == 0 or
            threads > r.send(usize, pipe, "maxTotalThreadsPerThreadgroup", .{}))
        {
            return error.InvalidLength;
        }
        if (indices.len > max) return error.InvalidBuffer;
        for (indices) |i| if (i >= p.len) return error.InvalidBuffer;
        r.send(void, b.enc, "setComputePipelineState:", .{pipe});
        for (indices, 0..) |slot, i| {
            r.send(void, b.enc, "setBuffer:offset:atIndex:", .{ p.slots[slot].buffer, @as(usize, 0), i });
        }
        r.send(void, b.enc, "dispatchThreads:threadsPerThreadgroup:", .{
            msl.Size{ .x = count },
            msl.Size{ .x = threads },
        });
    }

    pub fn finish(p: *Pool) !f64 {
        if (!msl.supported) return error.UnsupportedPlatform;
        const b = p.batch orelse return error.NoBatch;
        const r = p.r;
        defer p.batch = null;
        defer r.pop(b.scope);
        r.send(void, b.enc, "endEncoding", .{});
        r.send(void, b.cmd, "commit", .{});
        r.send(void, b.cmd, "waitUntilCompleted", .{});
        if (r.send(usize, b.cmd, "status", .{}) != 4) return r.failure(r.send(?Obj, b.cmd, "error", .{}));
        const duration = r.send(f64, b.cmd, "GPUEndTime", .{}) - r.send(f64, b.cmd, "GPUStartTime", .{});
        if (!(duration > 0)) return error.InvalidGpuTime;
        return duration * 1e6;
    }
};
