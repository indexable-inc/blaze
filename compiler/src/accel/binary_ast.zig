//! ZBA1. All fn_decl nodes are roots in storage order. Optional module_root
//! records group adjacent functions. Keep mapped files immutable while borrowed.
const std = @import("std");
const builtin = @import("builtin");
const Allocator = std.mem.Allocator;
const List = std.ArrayListUnmanaged;
pub const ValId = [32]u8;

pub const Header = extern struct {
    magic: [4]u8 = "ZBA1".*,
    version: u32 = 1,
    node_count: u32,
    root_count: u32,
    sym_bytes: u32,
    flags: u32 = 0,
    total_bytes: u64,
    val_id: ValId,
};
comptime {
    std.debug.assert(@sizeOf(Header) == 64 and @offsetOf(Header, "val_id") == 32);
    std.debug.assert(@bitSizeOf(usize) == 64 and builtin.cpu.arch.endian() == .little);
}

pub const NodeTag = enum(u8) {
    module_root,
    fn_decl,
    param,
    block,
    let_stmt,
    return_stmt,
    int_lit,
    ident,
    binary_add,
    binary_sub,
    binary_mul,
    call_expr,
};
const limit = 1 << 20;

pub const SymSpan = packed struct(u32) {
    off: u20,
    len: u12,
    fn get(bits: u32, pool: []const u8) ![]const u8 {
        const span: SymSpan = @bitCast(bits);
        const end = @as(usize, span.off) + span.len;
        if (span.len == 0 or end > pool.len or pool[span.off] & 0xc0 == 0x80 or (end < pool.len and pool[end] & 0xc0 == 0x80)) return error.InvalidSpan;
        return pool[span.off..end];
    }
};
/// fn_decl.extra stores first in the low 20 bits. Last param.rhs is zero.
pub const Params = packed struct(u32) { first: u20, count: u12 };
fn padded(n: u32) usize {
    return std.mem.alignForward(usize, n, 4);
}
// Widen before arithmetic. Even maximal u32 counts fit in 37 bits.
fn size(n: u32, s: u32) usize {
    return 64 + padded(n) + @as(usize, n) * 12 + s;
}
fn digest(bytes: []const u8, pool: ?*VerifyPool) ValId {
    var h = std.crypto.hash.Blake3.init(.{});
    h.update("blaze.zbast.v1");
    h.update(bytes[0..32]);
    var key: ValId = undefined;
    h.final(&key);
    return blake3KeyedFast(key, bytes[64..], pool);
}

const CV = [8]u32;
const keyed = 16;
const chunk_start = 1;
const chunk_end = 2;
const parent = 4;
const root = 8;

// Each lane hashes an independent chunk or parent, in native little endian.
fn Batch(comptime width: usize) type {
    return struct {
        const V = @Vector(width, u32);
        const State = [16]V;
        inline fn rotate(x: V, comptime n: comptime_int) V {
            return (x >> @splat(n)) | (x << @splat(32 - n));
        }
        inline fn mix(s: *State, comptime a: usize, comptime b: usize, comptime c: usize, comptime d: usize, x: V, y: V) void {
            s[a] +%= s[b] +% x;
            s[d] = rotate(s[d] ^ s[a], 16);
            s[c] +%= s[d];
            s[b] = rotate(s[b] ^ s[c], 12);
            s[a] +%= s[b] +% y;
            s[d] = rotate(s[d] ^ s[a], 8);
            s[c] +%= s[d];
            s[b] = rotate(s[b] ^ s[c], 7);
        }

        inline fn compress(cv: *[8]V, m: State, cnt_lo: V, cnt_hi: V, len: u32, flags: u32) void {
            @setEvalBranchQuota(100_000);
            var s: State = undefined;
            s[0..8].* = cv.*;
            inline for (.{ 0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A }, 8..) |iv, i| s[i] = @splat(iv);
            s[12] = cnt_lo;
            s[13] = cnt_hi;
            s[14] = @splat(len);
            s[15] = @splat(flags);
            comptime var p = [16]usize{ 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15 };
            inline for (0..7) |_| {
                inline for (0..4) |i| mix(&s, i, i + 4, i + 8, i + 12, m[p[i * 2]], m[p[i * 2 + 1]]);
                inline for (0..4) |i| mix(&s, i, 4 + (i + 1) % 4, 8 + (i + 2) % 4, 12 + (i + 3) % 4, m[p[8 + i * 2]], m[p[9 + i * 2]]);
                const old = comptime p;
                inline for (.{ 2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8 }, 0..) |j, i| p[i] = old[j];
            }
            inline for (0..8) |i| cv[i] = s[i] ^ s[i + 8];
        }

        fn run(key: CV, input: []const u8, counter: usize, out: []CV, comptime parents: bool, final: bool) void {
            @setEvalBranchQuota(100_000);
            var cv: [8]V = undefined;
            inline for (0..8) |i| cv[i] = @splat(key[i]);
            var cnt_lo: V = undefined;
            var cnt_hi: V = undefined;
            inline for (0..width) |lane| {
                const index = if (parents) 0 else counter + lane;
                cnt_lo[lane] = @truncate(index);
                cnt_hi[lane] = @truncate(index >> 32);
            }
            const stride = if (parents) 64 else 1024;
            const length = if (width == 1) input.len else stride;
            var offset: usize = 0;
            while (true) : (offset += 64) {
                const len = @min(64, length - offset);
                var m: State = undefined;
                if (width > 1 or len == 64) {
                    inline for (0..16) |w| {
                        var arr: [width]u32 = undefined;
                        inline for (0..width) |lane| {
                            const pos = lane * stride + offset + w * 4;
                            arr[lane] = std.mem.readInt(u32, input[pos..][0..4], .little);
                        }
                        m[w] = arr;
                    }
                } else {
                    var block: [64]u8 = @splat(0);
                    @memcpy(block[0..len], input[offset..][0..len]);
                    const words: [16]u32 = @bitCast(block);
                    inline for (0..16) |i| m[i][0] = words[i];
                }
                const last = offset + len == length;
                var flags: u32 = keyed;
                if (parents) flags |= parent else {
                    if (offset == 0) flags |= chunk_start;
                    if (last) flags |= chunk_end;
                }
                if (last and final) flags |= root;
                compress(&cv, m, cnt_lo, cnt_hi, @intCast(len), flags);
                if (last) break;
            }
            inline for (0..width) |lane| {
                inline for (0..8) |i| out[lane][i] = cv[i][lane];
            }
        }
    };
}

fn chunks(key: CV, data: []const u8, first: usize, out: []CV) void {
    var i: usize = 0;
    inline for (.{ 12, 4, 1 }) |width| {
        while (i + width <= out.len and (width == 1 or (first + i + width) * 1024 <= data.len)) : (i += width) {
            const pos = (first + i) * 1024;
            Batch(width).run(key, data[pos..@min(pos + width * 1024, data.len)], first + i, out[i..], false, data.len <= 1024);
        }
    }
}

// Carry the odd right subtree up unchanged. Only the last pair gets ROOT.
fn merge(key: CV, values: []CV) ValId {
    var n = values.len;
    while (n > 1) {
        var i: usize = 0;
        inline for (.{ 12, 4, 1 }) |width| {
            while (i + width <= n / 2) : (i += width) {
                Batch(width).run(key, std.mem.sliceAsBytes(values[2 * i .. 2 * (i + width)]), 0, values[i..], true, n == 2);
            }
        }
        if (n % 2 != 0) values[i] = values[n - 1];
        n = (n + 1) / 2;
    }
    return @bitCast(values[0]);
}

const Job = struct {
    key: CV,
    data: []const u8,
    cvs: []CV,

    fn part(j: Job, index: usize) void {
        // Keep full SIMD groups together and leave the partial chunk to the caller.
        const step = if (j.cvs.len < 16) j.cvs.len / 4 else ((j.cvs.len + 8) / 16) * 4;
        const first = @min(index * step, j.cvs.len);
        const end = if (index == 3) j.cvs.len else @min(first + step, j.cvs.len);
        chunks(j.key, j.data, first, j.cvs[first..end]);
    }
};

/// Single submitting thread. The heap state keeps worker addresses stable across init.
pub const VerifyPool = struct {
    state: *Shared,
    const Atomic = std.atomic.Value(u32);
    const Shared = struct {
        generation: Atomic = .init(0),
        parked: Atomic align(128) = .init(0),
        remaining: Atomic align(128) = .init(0),
        stop: bool = false,
        job: Job = undefined,
        threads: [3]std.Thread = undefined,

        fn publish(s: *Shared) void {
            _ = s.generation.fetchAdd(1, .seq_cst);
            if (s.parked.load(.seq_cst) != 0) {
                std.Io.Threaded.global_single_threaded.io().futexWake(u32, &s.generation.raw, 3);
            }
        }

        fn worker(s: *Shared, index: usize) void {
            var seen: u32 = 0;
            while (true) {
                var woke = false;
                for (0..200_000) |_| {
                    if (s.generation.load(.acquire) != seen) {
                        woke = true;
                        break;
                    }
                    std.atomic.spinLoopHint();
                }
                if (!woke) {
                    _ = s.parked.fetchAdd(1, .seq_cst);
                    while (s.generation.load(.seq_cst) == seen)
                        std.Io.Threaded.global_single_threaded.io().futexWaitUncancelable(u32, &s.generation.raw, seen);
                    _ = s.parked.fetchSub(1, .seq_cst);
                }
                seen = s.generation.load(.acquire);
                if (s.stop) return;
                s.job.part(index);
                _ = s.remaining.fetchSub(1, .acq_rel);
            }
        }
        fn shutdown(s: *Shared, count: usize) void {
            s.stop = true;
            s.publish();
            for (s.threads[0..count]) |thread| thread.join();
            std.heap.page_allocator.destroy(s);
        }
    };

    pub fn init() !VerifyPool {
        const s = try std.heap.page_allocator.create(Shared);
        s.* = .{};
        var count: usize = 0;
        errdefer s.shutdown(count);
        for (&s.threads, 0..) |*thread, i| {
            thread.* = try std.Thread.spawn(.{}, Shared.worker, .{ s, i });
            count += 1;
        }
        return .{ .state = s };
    }
    pub fn deinit(pool: *VerifyPool) void {
        pool.state.shutdown(3);
        pool.* = undefined;
    }
};

pub fn blake3KeyedFast(key: ValId, data: []const u8, pool: ?*VerifyPool) ValId {
    // Bound stack use for large slabs. The streaming implementation has the same keyed digest.
    var storage: [256]CV align(128) = undefined;
    if (data.len > storage.len * 1024) {
        var id: ValId = undefined;
        std.crypto.hash.Blake3.hash(data, &id, .{ .key = key });
        return id;
    }
    const cvs = storage[0..@max(1, (data.len + 1023) / 1024)];
    const words: CV = @bitCast(key);
    if (if (cvs.len >= 4) pool else null) |active| {
        const s = active.state;
        const job: Job = .{ .key = words, .data = data, .cvs = cvs };
        s.job = job;
        s.remaining.store(3, .monotonic);
        s.publish();
        job.part(3);
        while (s.remaining.load(.acquire) != 0) std.atomic.spinLoopHint();
    } else chunks(words, data, 0, cvs);
    return merge(words, cvs);
}

pub const AstBuilder = struct {
    allocator: Allocator,
    tags: List(u8) = .empty,
    lhs: List(u32) = .empty,
    rhs: List(u32) = .empty,
    extra: List(u32) = .empty,
    strings: List(u8) = .empty,
    pub fn init(a: Allocator) AstBuilder {
        return .{ .allocator = a };
    }
    pub fn deinit(self: *AstBuilder) void {
        inline for (.{ "tags", "lhs", "rhs", "extra", "strings" }) |f| @field(self, f).deinit(self.allocator);
        self.* = undefined;
    }
    pub fn internString(self: *AstBuilder, s: []const u8) !u32 {
        if (s.len == 0 or s.len > 4095) return error.InvalidLength;
        if (!std.unicode.utf8ValidateSlice(s)) return error.InvalidUtf8;
        const off = std.mem.find(u8, self.strings.items, s) orelse blk: {
            const start = self.strings.items.len;
            if (start + s.len > limit) return error.PoolFull;
            try self.strings.appendSlice(self.allocator, s);
            break :blk start;
        };
        return @bitCast(SymSpan{ .off = @intCast(off), .len = @intCast(s.len) });
    }
    pub fn addNode(self: *AstBuilder, tag: NodeTag, lhs: u32, rhs: u32, extra: u32) !u32 {
        const i = self.tags.items.len;
        if (i == std.math.maxInt(u32)) return error.TooManyNodes;
        inline for (.{ "tags", "lhs", "rhs", "extra" }) |f| try @field(self, f).ensureUnusedCapacity(self.allocator, 1);
        self.tags.appendAssumeCapacity(@backingInt(tag));
        self.lhs.appendAssumeCapacity(lhs);
        self.rhs.appendAssumeCapacity(rhs);
        self.extra.appendAssumeCapacity(extra);
        return @intCast(i);
    }
    pub fn serialize(self: *const AstBuilder, allocator: Allocator, root_count: u32) ![]u8 {
        const n: u32 = @intCast(self.tags.items.len);
        const s: u32 = @intCast(self.strings.items.len);
        const bytes = try allocator.alloc(u8, size(n, s));
        errdefer allocator.free(bytes);
        const header: Header = .{ .node_count = n, .root_count = root_count, .sym_bytes = s, .total_bytes = bytes.len, .val_id = @splat(0) };
        @memcpy(bytes[0..64], std.mem.asBytes(&header));
        var pos = 64 + padded(n);
        @memcpy(bytes[64..][0..n], self.tags.items);
        @memset(bytes[64..][n..padded(n)], 0);
        inline for (.{ self.lhs.items, self.rhs.items, self.extra.items }) |col| {
            const src = std.mem.sliceAsBytes(col);
            @memcpy(bytes[pos..][0..src.len], src);
            pos += src.len;
        }
        @memcpy(bytes[pos..], self.strings.items);
        bytes[32..64].* = digest(bytes, null);
        return bytes;
    }
    pub fn writeToFile(self: *const AstBuilder, allocator: Allocator, path: [*:0]const u8, root_count: u32) !ValId {
        const bytes = try self.serialize(allocator, root_count);
        defer allocator.free(bytes);
        try writeBytes(path, bytes);
        return bytes[32..64].*;
    }
    fn writeBytes(path: [*:0]const u8, bytes: []const u8) !void {
        if (builtin.os.tag == .windows) return error.Unsupported;
        const fd = std.c.open(path, .{ .ACCMODE = .WRONLY, .CREAT = true, .TRUNC = true, .NOFOLLOW = true }, @as(c_uint, 0o600));
        if (fd < 0) return error.OpenFailed;
        {
            errdefer _ = std.c.close(fd);
            var rest: []const u8 = bytes;
            while (rest.len != 0) {
                const written = std.c.write(fd, rest.ptr, @min(rest.len, 1 << 30));
                if (written < 0 and std.c.errno(written) == .INTR) continue;
                if (written <= 0) return error.WriteFailed;
                rest = rest[@intCast(written)..];
            }
        }
        if (std.c.close(fd) != 0) return error.CloseFailed;
    }
};

pub const LoadError = error{ Unsupported, OpenFailed, SeekFailed, MapFailed, IntegrityMismatch, Unaligned };
pub const WalkStats = struct { node_count: usize = 0, root_count: usize = 0, valid: bool = true };

pub const AstView = struct {
    header: Header,
    tags: []const u8,
    lhs: []const u32,
    rhs: []const u32,
    extra: []const u32,
    strings: []const u8,
    fn is(v: AstView, i: usize, t: NodeTag) bool {
        return i < v.tags.len and v.tags[i] == @backingInt(t);
    }
    fn expr(v: AstView, i: usize) bool {
        return i < v.tags.len and v.tags[i] >= @backingInt(NodeTag.int_lit) and v.tags[i] <= @backingInt(NodeTag.call_expr);
    }
    fn validNode(v: AstView, t: NodeTag, a: u32, b: u32, x: u32) bool {
        if (t != .fn_decl and x != 0) return false;
        switch (t) {
            .module_root, .block => {
                const end = @as(usize, a) + b;
                if (end > v.tags.len) return false;
                for (a..end) |j| {
                    if (t == .module_root) {
                        if (!v.is(j, .fn_decl)) return false;
                    } else if (!v.is(j, .let_stmt) and !v.is(j, .return_stmt)) return false;
                }
            },
            .fn_decl, .param, .let_stmt, .ident, .call_expr => {
                _ = SymSpan.get(a, v.strings) catch return false;
                if (t == .fn_decl) {
                    if (!v.is(b, .block)) return false;
                    const p: Params = @bitCast(x);
                    var j: u32 = p.first;
                    for (0..p.count) |_| {
                        if (!v.is(j, .param)) return false;
                        j = v.rhs[j];
                    }
                    return j == 0;
                }
                if (t == .param) return b == 0 or v.is(b, .param);
                if (t == .ident) return b == 0;
                return v.expr(b);
            },
            .return_stmt => return b == 0 and v.expr(a),
            .binary_add, .binary_sub, .binary_mul => return v.expr(a) and v.expr(b),
            .int_lit => {},
        }
        return true;
    }
    pub fn validateStructure(v: AstView) bool {
        if (!std.unicode.utf8ValidateSlice(v.strings) or v.tags.len != v.lhs.len or v.tags.len != v.rhs.len or v.tags.len != v.extra.len) return false;
        var stats: WalkStats = .{};
        for (v.tags, v.lhs, v.rhs, v.extra) |raw, a, b, x| {
            if (raw > @backingInt(NodeTag.call_expr)) return false;
            const t: NodeTag = @fromBackingInt(@intCast(raw));
            if (!v.validNode(t, a, b, x)) return false;
            stats.node_count += 1;
            stats.root_count += @intFromBool(t == .fn_decl);
        }
        stats.valid = stats.root_count == v.header.root_count and stats.node_count == v.header.node_count;
        return stats.valid;
    }
};

pub const MappedAstSlab = struct {
    mapping: []align(std.heap.page_size_min) const u8,
    view: AstView,
    pub fn openAndVerify(path: [*:0]const u8) LoadError!MappedAstSlab {
        return openAndVerifyParallel(path, null);
    }
    pub fn openAndVerifyParallel(path: [*:0]const u8, pool: ?*VerifyPool) LoadError!MappedAstSlab {
        if (builtin.os.tag == .windows) return error.Unsupported;
        const mapping = blk: {
            const fd = std.c.open(path, .{ .ACCMODE = .RDONLY });
            if (fd < 0) return error.OpenFailed;
            defer _ = std.c.close(fd);
            const len = try @import("platform.zig").mappingSize(fd);
            if (len < 64) return error.IntegrityMismatch;
            break :blk @import("../store/os_fast.zig").mmap(null, @intCast(len), .{ .READ = true }, .{ .TYPE = .PRIVATE }, fd, 0) catch return error.MapFailed;
        };
        errdefer @import("../store/os_fast.zig").munmap(mapping);
        return .{ .mapping = mapping, .view = try verify(mapping, pool) };
    }
    pub fn fromSliceVerified(bytes: []const u8) LoadError!AstView {
        const view = try verify(bytes, null);
        if (!view.validateStructure()) return error.IntegrityMismatch;
        return view;
    }
    // The public header key detects corruption, not malicious recomputation.
    fn verify(bytes: []const u8, pool: ?*VerifyPool) LoadError!AstView {
        if (bytes.len < 64) return error.IntegrityMismatch;
        const h: Header = std.mem.bytesToValue(Header, bytes[0..64]);
        const n: usize = h.node_count;
        if (!std.mem.eql(u8, &h.magic, "ZBA1") or h.version != 1 or h.flags != 0 or h.sym_bytes > limit or h.root_count > n or h.total_bytes != bytes.len or size(h.node_count, h.sym_bytes) != bytes.len or !std.mem.eql(u8, &h.val_id, &digest(bytes, pool))) return error.IntegrityMismatch;
        const start = 64 + padded(h.node_count);
        for (bytes[64 + n .. start]) |byte| if (byte != 0) return error.IntegrityMismatch;
        if (@intFromPtr(bytes.ptr) % 4 != 0) return error.Unaligned;
        const words: []const u32 = std.mem.bytesAsSlice(u32, @as([]align(4) const u8, @alignCast(bytes[start..][0 .. 12 * n])));
        const strings = bytes[start + 12 * n ..];
        const v: AstView = .{ .header = h, .tags = bytes[64..][0..n], .lhs = words[0..n], .rhs = words[n .. 2 * n], .extra = words[2 * n ..], .strings = strings };
        return v;
    }
    pub fn deinit(self: *MappedAstSlab) void {
        if (builtin.os.tag == .windows) unreachable; // No POSIX mapping can be opened here.
        @import("../store/os_fast.zig").munmap(self.mapping);
        self.* = undefined;
    }
    pub fn walkRootItems(self: *const MappedAstSlab) WalkStats {
        const tags = self.view.tags;
        const V = @Vector(16, u8);
        const target: V = @splat(@backingInt(NodeTag.fn_decl));
        var roots: usize = 0;
        var i: usize = 0;
        while (i + 16 <= tags.len) : (i += 16) {
            const block: V = tags[i..][0..16].*;
            roots += @reduce(.Add, @select(u8, block == target, @as(V, @splat(1)), @as(V, @splat(0))));
        }
        for (tags[i..]) |tag| roots += @intFromBool(tag == target[0]);
        return .{ .node_count = tags.len, .root_count = roots, .valid = roots == self.view.header.root_count };
    }
};

const Rust = struct {
    a: Allocator,
    v: AstView,
    out: List(u8) = .empty,
    fn put(r: *Rust, s: []const u8) !void {
        try r.out.appendSlice(r.a, s);
    }
    fn name(r: *Rust, i: u32) !void {
        try r.put(try SymSpan.get(r.v.lhs[i], r.v.strings));
    }
    fn expression(r: *Rust, i: u32, depth: usize) error{ OutOfMemory, InvalidSpan, InvalidAst, DepthLimit }!void {
        if (depth >= 256) return error.DepthLimit;
        const a = r.v.lhs[i];
        const b = r.v.rhs[i];
        const tag: NodeTag = @fromBackingInt(@intCast(r.v.tags[i]));
        switch (tag) {
            .int_lit => try r.out.print(r.a, "{d}", .{@as(i64, @bitCast((@as(u64, b) << 32) | a))}),
            .ident => try r.name(i),
            .call_expr => {
                try r.name(i);
                try r.put("(");
                try r.expression(b, depth + 1);
                try r.put(")");
            },
            .binary_add, .binary_sub, .binary_mul => {
                try r.put("(");
                try r.expression(a, depth + 1);
                try r.put(if (tag == .binary_add) " + " else if (tag == .binary_sub) " - " else " * ");
                try r.expression(b, depth + 1);
                try r.put(")");
            },
            .module_root, .fn_decl, .param, .block, .let_stmt, .return_stmt => return error.InvalidAst,
        }
    }
};

pub fn emitRustAlloc(allocator: Allocator, view: AstView) ![]u8 {
    if (!view.validateStructure()) return error.InvalidAst;
    var r: Rust = .{ .a = allocator, .v = view };
    errdefer r.out.deinit(allocator);
    for (0..view.tags.len) |i| {
        if (!view.is(i, .fn_decl)) continue;
        if (r.out.items.len != 0) try r.put("\n");
        try r.put("fn ");
        try r.name(@intCast(i));
        try r.put("(");
        const p: Params = @bitCast(view.extra[i]);
        var j: u32 = p.first;
        for (0..p.count) |k| {
            if (k != 0) try r.put(", ");
            try r.name(j);
            try r.put(": i64");
            j = view.rhs[j];
        }
        try r.put(") -> i64 {\n");
        const block = view.rhs[i];
        const first: usize = view.lhs[block];
        for (first..first + view.rhs[block]) |s| {
            if (view.is(s, .let_stmt)) {
                try r.put("    let ");
                try r.name(@intCast(s));
                try r.put(" = ");
                try r.expression(view.rhs[s], 0);
            } else {
                try r.put("    return ");
                try r.expression(view.lhs[s], 0);
            }
            try r.put(";\n");
        }
        try r.put("}\n");
    }
    return r.out.toOwnedSlice(allocator);
}

// Ten nodes, including two adjacent statements and one linked parameter.

fn compute(b: *AstBuilder, sym: u32) !void {
    const x = try b.internString("x");
    const v = try b.internString("v");
    const p = try b.addNode(.param, x, 0, 0);
    const arg = try b.addNode(.ident, x, 0, 0);
    const one = try b.addNode(.int_lit, 1, 0, 0);
    const sum = try b.addNode(.binary_add, arg, one, 0);
    const local = try b.addNode(.ident, v, 0, 0);
    const product = try b.addNode(.binary_mul, local, arg, 0);
    const first = try b.addNode(.let_stmt, v, sum, 0);
    _ = try b.addNode(.return_stmt, product, 0, 0);
    const body = try b.addNode(.block, first, 2, 0);
    _ = try b.addNode(.fn_decl, sym, body, @bitCast(Params{ .first = @intCast(p), .count = 1 }));
}

test "blake3KeyedFast matches std Blake3 bit-for-bit" {
    var pool = try VerifyPool.init();
    defer pool.deinit();
    var key: ValId = undefined;
    for (&key, 0..) |*b, i| b.* = @intCast(i);
    const data = try std.testing.allocator.alloc(u8, 262145);
    defer std.testing.allocator.free(data);
    for (data, 0..) |*b, i| b.* = @intCast(i % 251);
    for ([_]usize{ 0, 1, 63, 64, 65, 1023, 1024, 1025, 4096, 12288, 12289, 134064, 262144, 262145 }) |len| {
        var expected: ValId = undefined;
        std.crypto.hash.Blake3.hash(data[0..len], &expected, .{ .key = key });
        try std.testing.expectEqualSlices(u8, &expected, &blake3KeyedFast(key, data[0..len], null));
        try std.testing.expectEqualSlices(u8, &expected, &blake3KeyedFast(key, data[0..len], &pool));
    }
}

test "mapped ZBA1 projects to Rust" {
    if (builtin.os.tag == .windows) return error.SkipZigTest;
    const a = std.testing.allocator;
    var b = AstBuilder.init(a);
    defer b.deinit();
    try compute(&b, try b.internString("compute"));
    var pbuf: [96]u8 = undefined;
    const path = try std.fmt.bufPrintSentinel(&pbuf, "/tmp/blaze_accel_compute_{d}.zbast", .{std.c.getpid()}, 0);
    defer _ = std.c.unlink(path);
    const id = try b.writeToFile(a, path, 1);
    var slab = try MappedAstSlab.openAndVerify(path);
    defer slab.deinit();
    try std.testing.expectEqualSlices(u8, &id, &slab.view.header.val_id);
    const rust = try emitRustAlloc(a, slab.view);
    defer a.free(rust);
    try std.testing.expectEqualStrings("fn compute(x: i64) -> i64 {\n    let v = (x + 1);\n    return (v * x);\n}\n", rust);
}

test "single bit corruption fails closed" {
    if (builtin.os.tag == .windows) return error.SkipZigTest;
    const a = std.testing.allocator;
    var b = AstBuilder.init(a);
    defer b.deinit();
    try compute(&b, try b.internString("compute"));
    var pool = try VerifyPool.init();
    defer pool.deinit();
    var pbuf: [96]u8 = undefined;
    const path = try std.fmt.bufPrintSentinel(&pbuf, "/tmp/blaze_accel_corrupt_{d}.zbast", .{std.c.getpid()}, 0);
    defer _ = std.c.unlink(path);
    const bytes = try b.serialize(a, 1);
    defer a.free(bytes);
    _ = try MappedAstSlab.fromSliceVerified(bytes);
    for ([_]usize{ @offsetOf(Header, "node_count"), 64, 64 + padded(10), bytes.len - 1, 32 }) |i| {
        bytes[i] ^= 1;
        defer bytes[i] ^= 1;
        try AstBuilder.writeBytes(path, bytes);
        try std.testing.expectError(error.IntegrityMismatch, MappedAstSlab.openAndVerify(path));
        try std.testing.expectError(error.IntegrityMismatch, MappedAstSlab.openAndVerifyParallel(path, &pool));
    }
}

test "10k cold mapping verification and root walk" {
    if (builtin.os.tag == .windows) return error.SkipZigTest;
    const a = std.testing.allocator;
    var b = AstBuilder.init(a);
    defer b.deinit();
    for (0..1000) |i| {
        var buf: [8]u8 = undefined;
        try compute(&b, try b.internString(try std.fmt.bufPrint(&buf, "f{d}", .{i})));
    }
    var pbuf: [96]u8 = undefined;
    const path = try std.fmt.bufPrintSentinel(&pbuf, "/tmp/blaze_accel_10k_{d}.zbast", .{std.c.getpid()}, 0);
    defer _ = std.c.unlink(path);
    _ = try b.writeToFile(a, path, 1000);
    var pool = try VerifyPool.init();
    defer pool.deinit();
    const warm = try b.serialize(a, 1000);
    defer a.free(warm);
    try std.testing.expectEqualSlices(u8, warm[32..64], &digest(warm, &pool));

    const Timestamp = std.Io.Clock.Timestamp;
    var parallel_ns: i128 = std.math.maxInt(i128);
    inline for (.{ true, false }) |parallel| {
        var best_ns: i128 = std.math.maxInt(i128);
        for (0..3) |_| {
            const start = Timestamp.now(std.testing.io, .boot);
            var slab = if (parallel) try MappedAstSlab.openAndVerifyParallel(path, &pool) else try MappedAstSlab.openAndVerify(path);
            defer slab.deinit();
            const stats = slab.walkRootItems();
            std.mem.doNotOptimizeAway(stats);
            const ns = start.durationTo(Timestamp.now(std.testing.io, .boot)).raw.nanoseconds;
            best_ns = @min(best_ns, ns);
            try std.testing.expectEqual(10_000, slab.view.header.node_count);
            try std.testing.expectEqual(1_000, slab.view.header.root_count);
            try std.testing.expectEqual(WalkStats{ .node_count = 10_000, .root_count = 1000, .valid = true }, stats);
        }
        if (parallel) parallel_ns = best_ns;
        std.debug.print("ZBA1 {s} cold mmap + verify + walk: {d:.3} µs\n", .{ if (parallel) "parallel" else "single", @as(f64, @floatFromInt(best_ns)) / 1000 });
    }
    if (builtin.mode == .fast) try std.testing.expect(parallel_ns < 250_000);
}
