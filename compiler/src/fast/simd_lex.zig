//! Rust token boundaries in original UTF-8 byte offsets.
const std = @import("std");
const A = std.mem.Allocator;
const Tag = @import("../front/lexer.zig").TokenTag;
const rules = @import("../front/lex_scan.zig");
const IndexScanner = rules.Scanner(.index);
const runs = @import("../front/lex_runs.zig");
const at = runs.at;
pub const bytes_per_token: usize = @sizeOf(u8) + @sizeOf(u32);
comptime {
    std.debug.assert(bytes_per_token == 5);
}
pub const TokenStream = struct {
    tags: []u8,
    starts: []u32,
    len: usize,
    invalid_count: u32 = 0,
    owned: bool = true,
    cap: usize = 0,
    pub inline fn tagAt(self: *const TokenStream, i: usize) Tag {
        return @fromBackingInt(@intCast(self.tags[i]));
    }
    pub inline fn startAt(self: *const TokenStream, i: usize) u32 {
        return self.starts[i];
    }

    pub fn deinit(self: *TokenStream, allocator: A) void {
        if (self.owned) {
            allocator.free(self.tags.ptr[0..self.cap]);
            allocator.free(self.starts.ptr[0..self.cap]);
        }
        self.* = undefined;
    }
};

pub fn lex(allocator: A, src: []const u8) A.Error!TokenStream {
    return allocate(true, allocator, src);
}

pub fn lexScalar(allocator: A, src: []const u8) A.Error!TokenStream {
    return allocate(false, allocator, src);
}

fn allocate(comptime simd: bool, a: A, s: []const u8) A.Error!TokenStream {
    if (s.len > std.math.maxInt(u32) or s.len == std.math.maxInt(usize)) return error.OutOfMemory;
    const tags = try a.alloc(u8, s.len + 1);
    errdefer a.free(tags);
    const starts = try a.alloc(u32, s.len + 1);
    var out = run(simd, s, tags, starts, null);
    out.owned = true;
    out.cap = tags.len;
    return out;
}
/// Buffers and source must be disjoint. Source length must fit u32.
pub fn lexIntoBuffers(src: []const u8, tags_buf: []u8, starts_buf: []u32) TokenStream {
    return run(true, src, tags_buf, starts_buf, null);
}

test "simd_lex: odd and even escape runs straddling quote blocks" {
    for (0..68) |slashes| {
        for (79..83) |position| {
            var src: [155]u8 = @splat('a');
            src[0] = '"';
            @memset(src[position - slashes .. position], '\\');
            src[position] = '"';
            src[150] = '"';
            const expected = IndexScanner.nextToken(false, &src);
            const actual = IndexScanner.nextToken(true, &src);
            try std.testing.expectEqual(expected.tag, actual.tag);
            try std.testing.expectEqual(expected.end, actual.end);
        }
    }
}

// Stop at the opening slash of an unterminated comment.

fn trivia(comptime f: bool, s: []const u8, start: usize, comptime purpose: enum { shebang, tokens }, masks: ?[]const Masks) usize {
    var i = start;
    while (i < s.len) {
        const c = s[i];
        if (runs.accepts(.space, c)) {
            i = runs.scan(f, .space, s, i + 1);
            continue;
        }
        if (c >= 128) {
            const r = runs.rune(s[i..]);
            if (r.kind != .space) break;
            i += r.len;
            continue;
        }
        if (c != '/') break;
        const next = at(s, i + 1);
        if (next != '/' and next != '*') break;
        if (purpose == .shebang and (at(s, i + 2) == '!' or (at(s, i + 2) == next and at(s, i + 3) != next and !(next == '*' and at(s, i + 3) == '/')))) break;
        const opening = i;
        i += 2;
        if (next == '/') {
            i = if (masks) |ms| rules.nextMarked(ms, .newline, i, s.len) else runs.scan(f, .line, s, i);
            continue;
        }
        i = rules.blockEnd(f, s, i, masks) orelse return opening;
    }
    return i;
}

fn initial(comptime f: bool, s: []const u8) usize {
    const i: usize = if (std.mem.startsWith(u8, s, "\xef\xbb\xbf")) 3 else 0;
    if (std.mem.startsWith(u8, s[i..], "#!")) {
        const j = trivia(f, s, i + 2, .shebang, null);
        if (at(s, j) != '[') return runs.scan(f, .line, s, i + 2);
    }
    return i;
}

fn run(comptime f: bool, s: []const u8, tags: []u8, starts: []u32, masks: ?[]const Masks) TokenStream {
    std.debug.assert(s.len <= std.math.maxInt(u32));
    std.debug.assert(tags.len >= s.len + 1 and starts.len >= s.len + 1);
    const tags_ptr = tags.ptr;
    const starts_ptr = starts.ptr;
    var count: usize = 0;
    var invalid: u32 = 0;
    var i = initial(f, s);
    // Every non-EOF token consumes at least one byte, so count <= i.

    while (i < s.len) {
        const start = trivia(f, s, i, .tokens, masks);
        if (start == s.len) break;
        const t = if (s[start] == '/' and at(s, start + 1) == '*')
            rules.Token{ .tag = .invalid, .end = s.len - start }
        else
            IndexScanner.nextToken(f, s[start..]);
        tags_ptr[count] = @backingInt(t.tag);
        starts_ptr[count] = @intCast(start);
        count += 1;
        invalid += @intFromBool(t.tag == .invalid);
        i = start + t.end;
    }
    tags_ptr[count] = @backingInt(Tag.eof);
    starts_ptr[count] = @intCast(s.len);
    count += 1;
    return .{ .tags = tags[0..count], .starts = starts[0..count], .len = count, .invalid_count = invalid, .owned = false };
}

const sme = @import("../accel/sme2_512bit.zig");
const Metal = @import("../accel/metal_zerocopy.zig").MetalContext;
const apple = @import("builtin").os.tag == .macos and @import("builtin").cpu.arch == .aarch64;
pub const Masks = sme.Masks;
pub fn maskCount(n: usize) usize {
    return n / 64 + @as(usize, @intFromBool(n % 64 != 0));
}

fn pageAligned(ptr: anytype) bool {
    return @intFromPtr(ptr) % std.heap.pageSize() == 0;
}

/// Reuse compiled kernels across a workspace. Only lend complete pages
/// to Metal, never round past the source. One context per worker.
pub const Bulk = struct {
    gpu: ?Metal = null,
    stream: ?sme.Structural = null,
    // M5 Max predicate stores trail NEON. Opt in on machines where streaming wins.
    prefer_streaming: bool = false,
    const threshold = 16 * 1024 * 1024;

    pub fn deinit(self: *Bulk) void {
        if (self.gpu) |gpu| gpu.deinit();
        if (self.stream) |stream| stream.deinit();
        self.* = .{};
    }

    fn device(self: *Bulk) !*Metal {
        if (self.gpu == null) self.gpu = try Metal.init();
        return &self.gpu.?;
    }

    /// Candidate bytes include those inside literals and comments.
    pub fn scanSource(self: *Bulk, src: []const u8, out: []Masks) !void {
        if (out.len != maskCount(src.len)) return error.InvalidMaskCount;
        if (!apple) return sme.scalarScan(src, out);
        if (src.len >= threshold and pageAligned(src.ptr) and pageAligned(out.ptr)) {
            const n = src.len - src.len % (2 * std.heap.pageSize());
            try (try self.device()).scan(src[0..n], out[0 .. n / 64]);
            return sme.neonScan(src[n..], out[n / 64 ..]);
        }
        if (self.prefer_streaming and src.len >= 4096) {
            if (self.stream == null) {
                self.stream = sme.Structural.init() catch |err| switch (err) {
                    error.UnsupportedSvl => null,
                    else => return err,
                };
                self.prefer_streaming = self.stream != null;
            }
            if (self.stream) |stream| return stream.scan(src, out);
        }
        sme.neonScan(src, out);
    }

    pub fn hash(self: *Bulk, src: []const u8) ![32]u8 {
        if (apple and src.len >= threshold and pageAligned(src.ptr) and src.len % (32 * std.heap.pageSize()) == 0)
            return (try self.device()).blake3(src);
        var digest: [32]u8 = undefined;
        std.crypto.hash.Blake3.hash(src, &digest, .{});
        return digest;
    }

    /// Retain masks for line indexing alongside tokens. Buffers must be disjoint.
    pub fn tokenize(self: *Bulk, src: []const u8, masks: []Masks, tags: []u8, starts: []u32) !TokenStream {
        if (src.len > std.math.maxInt(u32) or tags.len <= src.len or starts.len <= src.len) return error.InvalidTokenCapacity;
        try self.scanSource(src, masks);
        return run(true, src, tags, starts, masks);
    }
};

pub const metal_supported = apple;
pub const scanBlocks = sme.neonScan;

/// The caller owns whole, zero-padded pages. Only complete logical
/// chunks can contribute GPU chaining values to the BLAKE3 tree.
pub fn scanAndHashMetal(bulk: *Bulk, slab: []const u8, len: usize, masks: []Masks) ![32]u8 {
    if (!apple) return error.UnsupportedPlatform;
    const gpu = try bulk.device();
    try gpu.scan(slab, masks);
    if (len == slab.len) return gpu.blake3(slab);
    const pages = std.heap.page_allocator;
    const cvs = try pages.alloc([8]u32, slab.len / 1024);
    defer pages.free(cvs);
    try gpu.chunks(slab, cvs);
    const Blake3 = std.crypto.hash.Blake3;
    var state = Blake3.init(.{});
    const empty = state.chunk;
    // Leave the final chunk (including an exact 1024-byte tail) to
    // std so it can apply ROOT correctly even for a single chunk.
    const prefix = (len -| 1) / 1024;
    for (cvs[0..prefix], 0..) |cv, i| {
        state.cv_stack[state.cv_stack_len] = cv;
        state.cv_stack_len += 1;
        state.chunk.chunk_counter = i + 1;
        // Zig 0.17 merges pending sibling CVs on the first byte of
        // the next chunk. Discard that partial chunk when the GPU
        // has already computed its complete CV.
        if (i + 1 < prefix and i % 2 == 1) {
            state.update(slab[(i + 1) * 1024 ..][0..1]);
            state.chunk = empty;
        }
    }
    state.update(slab[prefix * 1024 .. len]);
    var digest: [32]u8 = undefined;
    state.final(&digest);
    return digest;
}
