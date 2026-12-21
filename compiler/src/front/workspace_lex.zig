//! Structural candidates over the concatenation in loader order.
//! Offsets preserve file boundaries. This digest is not a manifest key.
const std = @import("std");
const simd = @import("../fast/simd_lex.zig");
const wp = @import("../fast/work_pool.zig");
const pages = std.heap.page_allocator;

pub const WorkspaceLexBatch = struct {
    // Bulk.device lazily creates the process-lifetime pipelines. Serialize
    // initialization and dispatch across batches, including distinct pools.
    var metal_lock: std.atomic.Mutex = .unlocked;
    var metal: simd.Bulk = .{};

    allocator: std.mem.Allocator,
    offsets: []usize,
    slab: []u8,
    storage: []simd.Masks,
    masks: []simd.Masks,

    pub const Mode = enum { auto, cpu, gpu };
    pub const Telemetry = struct {
        backend: enum { metal_gpu, neon_parallel, scalar },
        total_bytes: usize,
        file_count: usize,
        elapsed_us: f64,
        throughput_gb_s: f64,
        structural_tokens: usize,
        workspace_blake3: [32]u8,
    };

    pub fn init(a: std.mem.Allocator, files: []const []const u8) !WorkspaceLexBatch {
        const offsets = try a.alloc(usize, files.len + 1);
        errdefer a.free(offsets);
        offsets[0] = 0;
        for (files, 0..) |file, i| offsets[i + 1] = try std.math.add(usize, offsets[i], file.len);
        const len = offsets[files.len];
        const quantum = 32 * std.heap.pageSize();
        const size = std.mem.alignBackward(usize, try std.math.add(usize, len, quantum - 1), quantum);
        const slab = try pages.alloc(u8, size);
        errdefer pages.free(slab);
        for (files, 0..) |file, i| @memcpy(slab[offsets[i]..offsets[i + 1]], file);
        const storage = try pages.alloc(simd.Masks, size / 64);
        return .{
            .allocator = a,
            .offsets = offsets,
            .slab = slab,
            .storage = storage,
            .masks = storage[0..simd.maskCount(len)],
        };
    }

    pub fn deinit(self: *WorkspaceLexBatch) void {
        pages.free(self.storage);
        pages.free(self.slab);
        self.allocator.free(self.offsets);
    }

    const Jobs = struct {
        src: []const u8,
        masks: []simd.Masks,
        count: usize,
        digest: [32]u8 = undefined,

        fn work(j: *Jobs, i: usize, _: *wp.WorkerCtx) void {
            if (i == 0) return std.crypto.hash.Blake3.hash(j.src, &j.digest, .{});
            const lo = j.masks.len * (i - 1) / j.count;
            const hi = j.masks.len * i / j.count;
            simd.scanBlocks(j.src[lo * 64 .. @min(hi * 64, j.src.len)], j.masks[lo..hi]);
        }
    };

    pub fn run(self: *WorkspaceLexBatch, io: std.Io, mode: Mode) !Telemetry {
        const lease = try wp.acquireSharedPool();
        defer lease.release();
        return self.runWithPool(io, mode, lease.pool);
    }

    pub fn runWithPool(self: *WorkspaceLexBatch, io: std.Io, mode: Mode, pool: *wp.WorkPool) !Telemetry {
        const len = self.offsets[self.offsets.len - 1];
        const start = std.Io.Clock.awake.now(io);
        const gpu = simd.metal_supported and len != 0 and (mode == .gpu or (mode == .auto and len >= 4 * 1024 * 1024));
        var jobs = Jobs{ .src = self.slab[0..len], .masks = self.masks, .count = @min(18, self.masks.len) };
        if (gpu) {
            @memset(self.slab[len..], 0);
            while (!metal_lock.tryLock()) std.atomic.spinLoopHint();
            defer metal_lock.unlock();
            jobs.digest = try simd.scanAndHashMetal(&metal, self.slab, len, self.storage);
        } else {
            pool.parallelFor(jobs.count + 1, &jobs, Jobs.work);
        }
        var total: usize = 0;
        for (self.masks) |m| total += @popCount(m.newline | m.quote | m.brace | m.comment);
        const us = @as(f64, @floatFromInt(@max(1, start.durationTo(std.Io.Clock.awake.now(io)).nanoseconds))) / 1000;
        return .{
            .backend = if (gpu) .metal_gpu else if (@import("builtin").cpu.arch.endian() == .little and len >= 64) .neon_parallel else .scalar,
            .total_bytes = len,
            .file_count = self.offsets.len - 1,
            .elapsed_us = us,
            .throughput_gb_s = @as(f64, @floatFromInt(len)) / us / 1000,
            .structural_tokens = total,
            .workspace_blake3 = jobs.digest,
        };
    }
};
