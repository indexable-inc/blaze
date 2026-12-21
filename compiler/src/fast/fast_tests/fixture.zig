const std = @import("std");
const t = std.testing;
const a = t.allocator;
const smp = std.heap.smp_allocator;
const lex = @import("../simd_lex.zig");
const wp = @import("../work_pool.zig");
pub const n = 105;

pub fn now() std.Io.Timestamp {
    return std.Io.Clock.awake.now(t.io);
}
pub fn us(start: std.Io.Timestamp) f64 {
    return @as(f64, @floatFromInt(start.durationTo(now()).nanoseconds)) / 1000;
}

pub const Corpus = struct {
    paths: [][]u8,
    sizes: [n]usize = undefined,
    bytes: usize = 0,

    pub fn load() !Corpus {
        var c = Corpus{ .paths = try wp.collectRsFiles(a, t.io, "/Volumes/Projects/tmp/big-repos/ripgrep") };
        errdefer c.deinit();
        try t.expectEqual(n, c.paths.len);
        for (c.paths, &c.sizes) |path, *size| {
            var file = try wp.readFileMmap(path);
            defer file.deinit(smp);
            size.* = file.data.len;
            c.bytes += size.*;
        }
        try t.expectEqual(1_988_094, c.bytes);
        std.sort.insertionContext(0, n, &c);
        return c;
    }

    pub fn lessThan(c: *Corpus, i: usize, j: usize) bool {
        return c.sizes[i] > c.sizes[j];
    }
    pub fn swap(c: *Corpus, i: usize, j: usize) void {
        std.mem.swap(usize, &c.sizes[i], &c.sizes[j]);
        std.mem.swap([]u8, &c.paths[i], &c.paths[j]);
    }
    pub fn deinit(c: *Corpus) void {
        for (c.paths) |path| a.free(path);
        a.free(c.paths);
    }
};

pub fn release(files: []wp.MappedFile) void {
    for (files) |*file| file.deinit(smp);
    smp.free(files);
}

pub fn scan(src: []const u8, arena: *wp.BumpArena) !usize {
    // Preserve any pread inputs below the scratch allocations.
    const mark = arena.used();
    defer arena.offset = mark;
    const stream = lex.lexIntoBuffers(src, try arena.alloc(u8, src.len + 1), try arena.alloc(u32, src.len + 1));
    if (stream.invalid_count != 0) return error.InvalidToken;
    return stream.len;
}

pub const Batch = struct {
    files: []const wp.MappedFile,
    results: [n]anyerror!usize = undefined,
    fn job(self: *Batch, i: usize, w: *wp.WorkerCtx) void {
        self.results[i] = scan(self.files[i].data, w.arena);
    }
    pub fn run(self: *Batch, pool: *wp.WorkPool) !usize {
        pool.parallelForLpt(n, self, job);
        var total: usize = 0;
        for (&self.results) |*result| total += try result.*;
        return total;
    }
};
