//! ZBA2 v3 encoding, decoding and integrity checks. All decoded slices borrow the mapping.
const std = @import("std");
const Allocator = std.mem.Allocator;
const Io = std.Io;
const cwd = Io.Dir.cwd;
const workspace = @import("../sema/workspace/mod.zig");
const Workspace = workspace.Workspace;
const lexer = @import("../front/lexer.zig");
const parser = @import("../front/parser/mod.zig");
const cas = @import("../cas.zig");
const slice = @import("item_slice.zig");
const Bytes = []const u8;
const bad = error.InvalidZbast;
const ValId = cas.ContentId;
const binary_ast = @import("../accel/binary_ast.zig");

// binary_ast caps SIMD scratch at 256 chunks. For larger slabs use the same
// chunk counters and tree reduction with dynamically sized scratch.
const Large = struct {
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

    fn part(key: CV, data: Bytes, out: []CV, i: usize, step: usize) void {
        const first = i * step;
        chunks(key, data, first, out[first..@min(first + step, out.len)]);
    }
};

pub fn digest(a: Allocator, data: Bytes) !ValId {
    var h = std.crypto.hash.Blake3.init(.{});
    h.update("blaze.zbast.v3:");
    h.update(data[0..32]);
    var key: ValId = undefined;
    h.final(&key);
    const body = data[64..];
    if (body.len <= 256 * 1024 or @import("builtin").cpu.arch.endian() != .little)
        return binary_ast.blake3KeyedFast(key, body, null);
    const cvs = try a.alloc(Large.CV, (body.len + 1023) / 1024);
    defer a.free(cvs);
    const words: Large.CV = @bitCast(key);
    const lanes = 8;
    const step = ((cvs.len + lanes * 4 - 1) / (lanes * 4)) * 4;
    {
        var threads: [lanes - 1]std.Thread = undefined;
        var started: usize = 0;
        defer for (threads[0..started]) |thread| thread.join();
        for (&threads, 0..) |*thread, i| {
            thread.* = try std.Thread.spawn(.{}, Large.part, .{ words, body, cvs, i, step });
            started += 1;
        }
        Large.part(words, body, cvs, lanes - 1, step);
    }
    return Large.merge(words, cvs);
}
pub fn narrow(n: usize) !u32 {
    return std.math.cast(u32, n) orelse error.ZbastTooLarge;
}

const schema_version: u32 = 3;
const maps = .{ "cfg_test_nodes", "cfg_disabled_nodes", "ignore_nodes", "should_panic_nodes", "test_nodes", "derive_flags", "match_arm_guards", "method_turbofish", "enum_variant_field_names", "default_nodes", "reprs", "link_names" };
const ranges = .{ "start", "end", "name_start", "name_end", "sig_start", "sig_end", "body_start", "body_end" };

pub const Writer = struct {
    a: Allocator,
    buf: std.ArrayListUnmanaged(u8) = .empty,
    pub fn init(a: Allocator) !Writer {
        var w = Writer{ .a = a };
        try w.raw(&(@as([64]u8, @splat(0))));
        return w;
    }
    pub fn raw(w: *Writer, b: Bytes) !void {
        try w.buf.appendSlice(w.a, b);
    }
    pub fn byte(w: *Writer, b: u8) !void {
        try w.buf.append(w.a, b);
    }
    pub fn num(w: *Writer, n: usize) !void {
        var b: [4]u8 = undefined;
        std.mem.writeInt(u32, &b, try narrow(n), .little);
        try w.raw(&b);
    }
    pub fn str(w: *Writer, b: Bytes) !void {
        try w.num(b.len);
        try w.raw(b);
    }
    pub fn words(w: *Writer, v: []const u32) !void {
        if (@import("builtin").cpu.arch.endian() == .little) return w.raw(std.mem.sliceAsBytes(v));
        for (v) |x| try w.num(x);
    }
    fn columns(w: *Writer, list: anytype, comptime fields: anytype) !void {
        try w.num(list.len);
        try w.raw(std.mem.sliceAsBytes(list.items(.tag)));
        inline for (fields) |f| try w.words(list.items(f));
    }
    fn sorted(w: *Writer, comptime K: type, m: anytype) ![]K {
        const keys = try w.a.alloc(K, m.count());
        var it = m.keyIterator();
        for (keys) |*k| k.* = it.next().?.*;
        std.mem.sortUnstable(K, keys, {}, std.sort.asc(K));
        try w.num(keys.len);
        return keys;
    }
    fn astData(w: *Writer, l: *const lexer.LexResult, ast: *const parser.Ast) !void {
        try w.columns(l.tokens, .{ .start, .len });
        try w.num(l.invalid_count);
        try w.num(l.doc_comment_count);
        try w.columns(ast.nodes, .{ .main_tok, .lhs, .rhs });
        try w.num(ast.extra_data.items.len);
        try w.words(ast.extra_data.items);
        inline for (comptime std.meta.fieldNames(parser.AstSummary)) |name| {
            const v = @field(ast.summary, name);
            if (@TypeOf(v) == bool) try w.byte(@intFromBool(v)) else try w.num(v);
        }
        inline for (maps) |name| {
            const m = @field(ast, name);
            for (try w.sorted(u32, m)) |k| {
                try w.num(k);
                const v = m.get(k).?;
                switch (@TypeOf(v)) {
                    void => {},
                    u32 => try w.num(v),
                    [2]u32 => try w.words(&v),
                    parser.DeriveFlags => try w.byte(@bitCast(v)),
                    parser.Repr => {
                        try w.byte(@intFromBool(v.is_c));
                        try w.num(v.min_align);
                        try w.byte(if (v.integer) |i| @as(u8, @backingInt(i)) + 1 else 0);
                    },
                    else => @compileError("unknown AST map"),
                }
            }
        }
    }
    pub fn file(w: *Writer, path: Bytes, cid: u32, original: Bytes, src: Bytes, content: ValId, l: *const lexer.LexResult, ast: *const parser.Ast) !u32 {
        const sliced = try slice.sliceSource(w.a, original);
        const pos = w.buf.items.len;
        try w.num(0);
        try w.str(path);
        try w.num(cid);
        try w.raw(&content);
        try w.str(original);
        try w.num(sliced.items.items.len);
        for (sliced.items.items) |s| {
            try w.byte(@backingInt(s.kind));
            inline for (ranges) |f| try w.num(@field(s, f));
            try w.raw(&s.sig_hash);
            try w.raw(&s.body_hash);
        }
        const expanded = !std.mem.eql(u8, original, src);
        try w.byte(@intFromBool(expanded));
        if (expanded) try w.str(src);
        try w.astData(l, ast);
        std.mem.writeInt(u32, w.buf.items[pos..][0..4], try narrow(w.buf.items.len - pos - 4), .little);
        return narrow(sliced.items.items.len);
    }
    pub fn seal(w: *Writer, n: u32, nc: u32, count: u32, tests: bool) !ValId {
        const b = w.buf.items;
        @memcpy(b[0..4], "ZBA2");
        for ([_]u32{ schema_version, n, nc, count, @intFromBool(tests) }, 1..) |v, i| std.mem.writeInt(u32, b[i * 4 ..][0..4], v, .little);
        std.mem.writeInt(u64, b[24..32], b.len, .little);
        const id = try digest(w.a, b);
        @memcpy(b[32..64], &id);
        return id;
    }
};

pub const Reader = struct {
    b: Bytes,
    pub fn take(r: *Reader, n: usize) !Bytes {
        if (n > r.b.len) return bad;
        const v = r.b[0..n];
        r.b = r.b[n..];
        return v;
    }
    pub fn byte(r: *Reader) !u8 {
        return (try r.take(1))[0];
    }
    pub fn flag(r: *Reader) !bool {
        return switch (try r.byte()) {
            0 => false,
            1 => true,
            else => bad,
        };
    }
    pub fn num(r: *Reader) !u32 {
        return std.mem.readInt(u32, (try r.take(4))[0..4], .little);
    }
    pub fn str(r: *Reader) !Bytes {
        return r.take(try r.num());
    }
    pub fn end(r: Reader) !void {
        if (r.b.len != 0) return bad;
    }
    pub fn words(r: *Reader, v: []u32) !void {
        if (@import("builtin").cpu.arch.endian() == .little) {
            const b = std.mem.sliceAsBytes(v);
            @memcpy(b, try r.take(b.len));
        } else for (v) |*x| x.* = try r.num();
    }
    fn columns(r: *Reader, a: Allocator, list: anytype, comptime fields: anytype) !void {
        const n = try r.num();
        if (n > r.b.len / (1 + 4 * fields.len)) return bad;
        try list.resize(a, n);
        const tags = list.items(.tag);
        const T = @TypeOf(tags[0]);
        const valid = comptime blk: {
            var table: [256]bool = @splat(false);
            for (std.enums.values(T)) |t| table[@backingInt(t)] = true;
            break :blk table;
        };
        const raw = try r.take(n);
        for (raw) |tag| if (!valid[tag]) return bad;
        @memcpy(std.mem.sliceAsBytes(tags), raw);
        inline for (fields) |f| try r.words(list.items(f));
    }
    fn astData(r: *Reader, a: Allocator, l: *lexer.LexResult, ast: *parser.Ast, src: Bytes) !void {
        try r.columns(a, &l.tokens, .{ .start, .len });
        if (l.tokens.len == 0 or l.tokens.items(.tag)[l.tokens.len - 1] != .eof) return bad;
        for (l.tokens.items(.start), l.tokens.items(.len)) |s, n| if (s > src.len or n > src.len - s) return bad;
        l.invalid_count = try r.num();
        l.doc_comment_count = try r.num();
        try r.columns(a, &ast.nodes, .{ .main_tok, .lhs, .rhs });
        const n = try r.num();
        if (n > r.b.len / 4) return bad;
        try ast.extra_data.resize(a, n);
        try r.words(ast.extra_data.items);
        if (ast.nodes.len == 0 or ast.nodes.items(.lhs)[0] > ast.nodes.items(.rhs)[0] or ast.nodes.items(.rhs)[0] > n) return bad;
        for (ast.rootItems()) |idx| if (idx >= ast.nodes.len) return bad;
        inline for (comptime std.meta.fieldNames(parser.AstSummary)) |name| {
            const v = &@field(ast.summary, name);
            v.* = if (@TypeOf(v.*) == bool) try r.flag() else try r.num();
        }
        inline for (maps) |name| {
            const m = &@field(ast, name);
            const count = try r.num();
            if (count > ast.nodes.len) return bad;
            for (0..count) |_| {
                const k = try r.num();
                if (k >= ast.nodes.len or m.contains(k)) return bad;
                const V = @TypeOf(m.get(k).?);
                const value: V = switch (V) {
                    void => {},
                    u32 => try r.num(),
                    [2]u32 => .{ try r.num(), try r.num() },
                    parser.DeriveFlags => @bitCast(try r.byte()),
                    parser.Repr => blk: {
                        var rep = parser.Repr{ .is_c = try r.flag(), .min_align = try r.num() };
                        const i = try r.byte();
                        if (i != 0) rep.integer = std.enums.fromInt(@TypeOf(rep.integer.?), i - 1) orelse return bad;
                        break :blk rep;
                    },
                    else => @compileError("unknown AST map"),
                };
                try m.put(a, k, value);
            }
        }
        try r.end();
    }
};

const Record = struct {
    raw: Bytes,
    path: Bytes,
    cid: u32,
    content: ValId,
    original: Bytes,
    count: u32,
    items: Bytes,
    tail: Bytes,
    fn read(r: *Reader) !Record {
        const raw = try r.str();
        var f = Reader{ .b = raw };
        const path = try f.str();
        const cid = try f.num();
        const content = (try f.take(32))[0..32].*;
        const original = try f.str();
        const count = try f.num();
        const stride = 1 + ranges.len * 4 + 64;
        if (count > f.b.len / stride) return bad;
        const items = try f.take(@as(usize, count) * stride);
        return .{ .raw = raw, .path = path, .cid = cid, .content = content, .original = original, .count = count, .items = items, .tail = f.b };
    }
    pub fn restore(f: Record, a: Allocator, ws: *Workspace) !void {
        var r = Reader{ .b = f.tail };
        const src = if (try r.flag()) try r.str() else f.original;
        if (!cas.idEql(f.content, cas.hashDomain("blaze.src.v1", src))) return bad;
        const data = try a.dupe(u8, src);
        errdefer a.free(data);
        var l = lexer.LexResult{ .tokens = .{}, .invalid_count = 0, .doc_comment_count = 0 };
        errdefer l.deinit(a);
        var ast: parser.Ast = .{};
        errdefer ast.deinit(a);
        try r.astData(a, &l, &ast, data);
        const path = try ws.interner.intern(a, f.path);
        ws.files.appendAssumeCapacity(.{ .path = path, .crate_id = f.cid, .src = data, .content_id = f.content, .owns_src = true, .lexed = l, .ast = ast });
    }
};

pub const Edge = struct { key: u64, child: u32, name: Bytes };
fn less(_: void, x: Edge, y: Edge) bool {
    return x.key < y.key;
}
pub fn writeEdges(w: *Writer, edges: []Edge) !void {
    std.mem.sortUnstable(Edge, edges, {}, less);
    try w.num(edges.len);
    for (edges) |e| {
        try w.num(@as(u32, @truncate(e.key)));
        try w.num(e.key >> 32);
        try w.num(e.child);
        try w.str(e.name);
    }
}
const item_store = @import("item_store.zig");
pub const Blob = struct {
    mapping: []align(std.heap.page_size_min) const u8,
    tests: bool,
    nc: u32,
    graph: Bytes,
    edges: []Edge,
    files: []Record,
    pub fn deinit(self: Blob) void {
        item_store.releaseMapping(self.mapping);
    }
    pub fn open(a: Allocator, io: Io, path: Bytes, id: ValId) !Blob {
        const file = try cwd().openFile(io, path, .{});
        defer file.close(io);
        const len = std.math.cast(usize, try file.length(io)) orelse return bad;
        if (len < 64) return bad;
        const data = try item_store.mapReadOnly(file, io, len);
        errdefer item_store.releaseMapping(data);
        if (!std.mem.eql(u8, data[0..4], "ZBA2")) return bad;
        var r = Reader{ .b = data[4..] };
        if (try r.num() != schema_version) return error.UnsupportedZbastVersion;
        const n = try r.num();
        const nc = try r.num();
        var total = try r.num();
        const flags = try r.num();
        if (flags > 1 or std.mem.readInt(u64, (try r.take(8))[0..8], .little) != data.len) return bad;
        if (!std.mem.eql(u8, try r.take(32), &id) or !cas.idEql(id, try digest(a, data))) return error.ValIdMismatch;
        const graph = try r.str();
        const ne = try r.num();
        if (ne > r.b.len / 16) return bad;
        const edges = try a.alloc(Edge, ne);
        for (edges) |*e| {
            const key = std.mem.readInt(u64, (try r.take(8))[0..8], .little);
            const child = try r.num();
            if (key >> 32 >= n or child >= n) return bad;
            e.* = .{ .key = key, .child = child, .name = try r.str() };
        }
        if (n > r.b.len / 48) return bad;
        const files = try a.alloc(Record, n);
        for (files) |*f| {
            f.* = try Record.read(&r);
            if (f.count > total or (f.cid >= nc and f.cid != workspace.NONE)) return bad;
            total -= f.count;
        }
        if (total != 0) return bad;
        try r.end();
        return .{ .mapping = data, .tests = flags == 1, .nc = nc, .graph = graph, .edges = edges, .files = files };
    }
};
