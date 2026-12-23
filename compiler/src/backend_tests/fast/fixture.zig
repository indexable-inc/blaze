const std = @import("std");
const t = std.testing;
const a = t.allocator;
const smp = std.heap.smp_allocator;
const lex = @import("../../rust/syntax/lexer.zig");
const wp = @import("../../fast/work_pool.zig");
pub const n = 105;

pub fn now() std.Io.Timestamp {
    return std.Io.Clock.awake.now(t.io);
}
pub fn us(start: std.Io.Timestamp) f64 {
    return @as(f64, @floatFromInt(start.durationTo(now()).nanoseconds)) / 1000;
}

pub const Corpus = struct {
    tmp: t.TmpDir,
    paths: [][]u8,
    sizes: [n]usize = undefined,
    bytes: usize = 0,

    pub fn load() !Corpus {
        var tmp = t.tmpDir(.{});
        const line = "pub const _: usize = 123456789;\n";
        const rows: [4096][line.len]u8 = @splat(line.*);
        const source = std.mem.asBytes(&rows);
        var expected: usize = 0;
        const paths = blk: {
            errdefer tmp.cleanup();
            for (0..n) |i| {
                var buf: [32]u8 = undefined;
                const name = try std.fmt.bufPrint(&buf, "{d}.rs", .{i});
                // Exercise both sides of the automatic mmap threshold.
                const len = @as(usize, line.len) << @intCast(i % 13);
                try tmp.dir.writeFile(t.io, .{ .sub_path = name, .data = source[0..len] });
                expected += len;
            }
            const dir = try tmp.dir.realPathFileAlloc(t.io, ".", a);
            defer a.free(dir);
            break :blk try wp.collectSources(a, t.io, dir, &@import("../../rust/paths.zig").extensions);
        };
        var c = Corpus{ .tmp = tmp, .paths = paths };
        errdefer c.deinit();
        try t.expectEqual(n, c.paths.len);
        for (c.paths, &c.sizes) |path, *size| {
            var file = try wp.readFileMmap(path);
            defer file.deinit(smp);
            size.* = file.data.len;
            c.bytes += size.*;
        }
        try t.expectEqual(expected, c.bytes);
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
        c.tmp.cleanup();
    }
};

pub fn release(files: []wp.MappedFile) void {
    for (files) |*file| file.deinit(smp);
    smp.free(files);
}

pub fn scan(src: []const u8, arena: *wp.BumpArena) !usize {
    // Preserve any pread inputs below the scratch allocations.
    var scratch = std.heap.FixedBufferAllocator.init(arena.buf[arena.used()..]);
    const stream = try lex.lex(scratch.allocator(), src);
    if (stream.invalid_count != 0) return error.InvalidToken;
    return stream.tokens.len;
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
