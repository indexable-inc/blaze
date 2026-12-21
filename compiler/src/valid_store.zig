//! ZBA2 v3. Lengths are little-endian u32 except the total byte count.
//! Root items are already a range in extra_data, indexed by node zero.
//! All borrowed wire views expire with the Blob mapping.
const std = @import("std");
const Allocator = std.mem.Allocator;
const Io = std.Io;
const cwd = Io.Dir.cwd;
const workspace = @import("sema/workspace/mod.zig");
const Workspace = workspace.Workspace;
const lexer = @import("front/lexer.zig");
const parser = @import("front/parser/mod.zig");
const macro = @import("front/macro/mod.zig");
const cas = @import("cas.zig");
const slice = @import("store/item_slice.zig");
const Bytes = []const u8;
const join = std.fs.path.join;
const bad = error.InvalidZbast;

pub const ValId = [32]u8;
/// Caller owns cache_path.
pub const ImportResult = struct { val_id: ValId, file_count: u32, item_count: u32, elapsed_ms: f64, cache_path: []u8 };
pub const PatchResult = struct { old_val_id: ValId, new_val_id: ValId, patched_items: u32, patched_files: u32, untouched_files: u32, elapsed_ms: f64 };
pub const ExportResult = struct { file_count: u32, total_bytes: usize };

pub fn formatValId(id: ValId) [67]u8 {
    return "b3:".* ++ cas.formatHex(id);
}
pub fn parseValId(text: Bytes) ?ValId {
    if (text.len != 67 or !std.mem.startsWith(u8, text, "b3:")) return null;
    var id: ValId = undefined;
    _ = std.fmt.hexToBytes(&id, text[3..]) catch return null;
    return id;
}
pub fn isValId(text: Bytes) bool {
    return parseValId(text) != null;
}

fn cacheDir(a: Allocator, override: ?Bytes, home: ?Bytes) ![]u8 {
    if (override) |p| return a.dupe(u8, p);
    if (home) |h| return join(a, &.{ h, ".blaze/cache/zig-v1" });
    return a.dupe(u8, "/tmp/blaze-cache-zig-v1");
}
pub fn resolveCacheDir(gpa: Allocator, environ: std.process.Environ) ![]u8 {
    if (@import("builtin").os.tag == .windows) return cacheDir(gpa, workspace.envVar("BLAZE_CACHE_DIR"), workspace.lookupEnv(environ, "HOME"));
    return cacheDir(gpa, environ.getPosix("BLAZE_CACHE_DIR"), environ.getPosix("HOME"));
}
threadlocal var test_cache: ?Bytes = null;
fn cachePath(a: Allocator, id: ValId) ![]u8 {
    if (@import("builtin").is_test) if (test_cache) |dir| return join(a, &.{ dir, "zbast", &(cas.formatHex(id) ++ ".zbast".*) });
    const dir = try cacheDir(a, workspace.envVar("BLAZE_CACHE_DIR"), workspace.lookupEnv(.empty, "HOME"));
    defer a.free(dir);
    return join(a, &.{ dir, "zbast", &(cas.formatHex(id) ++ ".zbast".*) });
}
fn atomic(io: Io, path: Bytes, data: Bytes) !void {
    return publish(cwd(), io, path, data, true);
}
fn publish(dir: Io.Dir, io: Io, path: Bytes, data: Bytes, make_path: bool) !void {
    var f = try dir.createFileAtomic(io, path, .{ .make_path = make_path, .replace = true });
    defer f.deinit(io);
    try f.file.writeStreamingAll(io, data);
    try f.replace(io);
}
const binary_ast = @import("accel/binary_ast.zig");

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

fn digest(a: Allocator, data: Bytes) !ValId {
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
fn now(io: Io) i96 {
    return Io.Clock.awake.now(io).toNanoseconds();
}
fn elapsed(io: Io, start: i96) f64 {
    return @as(f64, @floatFromInt(now(io) - start)) / 1e6;
}
fn narrow(n: usize) !u32 {
    return std.math.cast(u32, n) orelse error.ZbastTooLarge;
}

const schema_version: u32 = 3;
const maps = .{ "cfg_test_nodes", "cfg_disabled_nodes", "ignore_nodes", "should_panic_nodes", "test_nodes", "derive_flags", "match_arm_guards", "method_turbofish", "enum_variant_field_names", "default_nodes", "reprs", "link_names" };
const ranges = .{ "start", "end", "name_start", "name_end", "sig_start", "sig_end", "body_start", "body_end" };
const crate_fields = .{ "root_file", "file_start", "file_len", "dep_start", "dep_len" };

const Writer = struct {
    a: Allocator,
    buf: std.ArrayListUnmanaged(u8) = .empty,
    fn raw(w: *Writer, b: Bytes) !void {
        try w.buf.appendSlice(w.a, b);
    }
    fn byte(w: *Writer, b: u8) !void {
        try w.buf.append(w.a, b);
    }
    fn num(w: *Writer, n: usize) !void {
        var b: [4]u8 = undefined;
        std.mem.writeInt(u32, &b, try narrow(n), .little);
        try w.raw(&b);
    }
    fn str(w: *Writer, b: Bytes) !void {
        try w.num(b.len);
        try w.raw(b);
    }
    fn words(w: *Writer, v: []const u32) !void {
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
    fn file(w: *Writer, path: Bytes, cid: u32, original: Bytes, src: Bytes, content: ValId, l: *const lexer.LexResult, ast: *const parser.Ast) !u32 {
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
    fn finish(w: *Writer, a: Allocator, io: Io, n: u32, nc: u32, count: u32, tests: bool, start: i96) !ImportResult {
        const b = w.buf.items;
        @memcpy(b[0..4], "ZBA2");
        for ([_]u32{ schema_version, n, nc, count, @intFromBool(tests) }, 1..) |v, i| std.mem.writeInt(u32, b[i * 4 ..][0..4], v, .little);
        std.mem.writeInt(u64, b[24..32], b.len, .little);
        const id = try digest(a, b);
        @memcpy(b[32..64], &id);
        const path = try cachePath(a, id);
        errdefer a.free(path);
        try atomic(io, path, b);
        return .{ .val_id = id, .file_count = n, .item_count = count, .elapsed_ms = elapsed(io, start), .cache_path = path };
    }
};

const Reader = struct {
    b: Bytes,
    fn take(r: *Reader, n: usize) !Bytes {
        if (n > r.b.len) return bad;
        const v = r.b[0..n];
        r.b = r.b[n..];
        return v;
    }
    fn byte(r: *Reader) !u8 {
        return (try r.take(1))[0];
    }
    fn flag(r: *Reader) !bool {
        return switch (try r.byte()) {
            0 => false,
            1 => true,
            else => bad,
        };
    }
    fn num(r: *Reader) !u32 {
        return std.mem.readInt(u32, (try r.take(4))[0..4], .little);
    }
    fn str(r: *Reader) !Bytes {
        return r.take(try r.num());
    }
    fn end(r: Reader) !void {
        if (r.b.len != 0) return bad;
    }
    fn words(r: *Reader, v: []u32) !void {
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
        const items = try f.take(@as(usize, count) * (1 + 8 * 4 + 64));
        return .{ .raw = raw, .path = path, .cid = cid, .content = content, .original = original, .count = count, .items = items, .tail = f.b };
    }
    fn restore(f: Record, a: Allocator, ws: *Workspace) !void {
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

const Edge = struct { key: u64, child: u32, name: Bytes };
fn less(_: void, x: Edge, y: Edge) bool {
    return x.key < y.key;
}
fn writeEdges(w: *Writer, edges: []Edge) !void {
    std.mem.sortUnstable(Edge, edges, {}, less);
    try w.num(edges.len);
    for (edges) |e| {
        try w.num(@as(u32, @truncate(e.key)));
        try w.num(e.key >> 32);
        try w.num(e.child);
        try w.str(e.name);
    }
}
const item_store = @import("store/item_store.zig");
const Blob = struct {
    mapping: []align(std.heap.page_size_min) const u8,
    tests: bool,
    nc: u32,
    graph: Bytes,
    edges: []Edge,
    files: []Record,
    fn deinit(self: Blob) void {
        item_store.releaseMapping(self.mapping);
    }
    fn read(a: Allocator, io: Io, id: ValId) !Blob {
        const file = try cwd().openFile(io, try cachePath(a, id), .{});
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

pub fn loadWorkspace(gpa: Allocator, io: Io, val_id: ValId, include_tests: bool) !Workspace {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const blob = try Blob.read(arena.allocator(), io, val_id);
    defer blob.deinit();
    if (blob.tests != include_tests) return error.IncludeTestsMismatch;
    if (blob.nc > blob.graph.len / (9 + 4 * crate_fields.len)) return bad;
    var path_bytes: usize = 0;
    for (blob.files) |f| path_bytes += f.path.len;
    var ws = Workspace{
        .interner = try cas.StringInterner.initCapacity(gpa, blob.files.len + 2 * @as(usize, blob.nc), path_bytes + blob.graph.len),
        .include_tests = include_tests,
    };
    errdefer ws.deinit(gpa);
    try ws.files.ensureTotalCapacity(gpa, blob.files.len);
    try ws.crates.ensureTotalCapacity(gpa, blob.nc);
    var r = Reader{ .b = blob.graph };
    for (0..try r.num()) |_| {
        _ = try r.str();
        _ = try r.str();
    }
    for (0..blob.nc) |_| {
        var c: workspace.CrateRow = undefined;
        c.name = try ws.interner.intern(gpa, try r.str());
        c.edition = try ws.interner.intern(gpa, try r.str());
        c.sysroot_tier = std.enums.fromInt(workspace.SysrootTier, try r.byte()) orelse return bad;
        inline for (crate_fields) |f| @field(c, f) = try r.num();
        if (c.root_file != workspace.NONE and c.root_file >= blob.files.len) return bad;
        ws.recordSysrootTier(c.sysroot_tier);
        ws.crates.appendAssumeCapacity(c);
    }
    for (0..try r.num()) |_| {
        const from = try r.num();
        const to = try r.num();
        if (from >= blob.nc or to >= blob.nc) return bad;
        const alias = try ws.interner.intern(gpa, try r.str());
        try ws.crate_dep_edges.append(gpa, .{ .from = from, .to = to, .alias = alias });
    }
    for (0..try r.num()) |_| {
        const cid = try r.num();
        if (cid >= blob.nc) return bad;
        try ws.crate_dag_order.append(gpa, cid);
    }
    for (&ws.sysroot_present) |*v| v.* = try r.flag();
    try r.end();
    for (blob.files) |f| try f.restore(gpa, &ws);
    for (blob.edges) |e| {
        const idx: u32 = @truncate(e.key);
        if (idx >= ws.files.items(.ast)[e.key >> 32].nodes.len) return bad;
        try ws.mod_files.put(gpa, e.key, e.child);
    }
    return ws;
}

fn safe(path: Bytes) !Bytes {
    if (std.mem.eql(u8, path, "<memory>")) return "memory.rs";
    const p = if (std.fs.path.isAbsolute(path)) std.fs.path.basename(path) else path;
    var it = std.mem.splitScalar(u8, p, '/');
    while (it.next()) |part| {
        if (part.len == 0 or std.mem.eql(u8, part, ".") or std.mem.eql(u8, part, "..") or std.mem.findAny(u8, part, "\\:\x00") != null) return error.InvalidExportPath;
    }
    return p;
}
fn relative(path: Bytes, base: ?Bytes) !Bytes {
    if (base) |b| {
        if (std.mem.startsWith(u8, path, b) and path.len > b.len and path[b.len] == '/') return safe(path[b.len + 1 ..]);
    }
    if (std.mem.startsWith(u8, path, "./")) return safe(path[2..]);
    return safe(path);
}
pub fn importPath(gpa: Allocator, io: Io, path: Bytes, opts: workspace.LoadOptions) !ImportResult {
    const start = now(io);
    var ws = try Workspace.loadFromPathWithOptions(gpa, io, path, opts);
    defer ws.deinit(gpa);
    const single = workspace.isSource(path);
    var base = if (single) std.fs.path.dirname(path) orelse "." else path;
    if (single and std.mem.eql(u8, std.fs.path.basename(base), "src")) {
        const parent = std.fs.path.dirname(base) orelse ".";
        if (!try hasManifest(gpa, io, base) and try hasManifest(gpa, io, parent)) base = parent;
    }
    return save(gpa, io, &ws, opts.include_tests, base, single, start);
}
fn hasManifest(a: Allocator, io: Io, dir: Bytes) !bool {
    const path = try join(a, &.{ dir, "Cargo.toml" });
    defer a.free(path);
    cwd().access(io, path, .{}) catch |err| switch (err) {
        error.FileNotFound => return false,
        else => return err,
    };
    return true;
}
pub fn saveWorkspace(gpa: Allocator, io: Io, ws: *const Workspace, include_tests: bool) !ImportResult {
    return save(gpa, io, ws, include_tests, null, false, now(io));
}
fn save(gpa: Allocator, io: Io, ws: *const Workspace, tests: bool, base: ?Bytes, single: bool, start: i96) !ImportResult {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    var w = Writer{ .a = a };
    try w.raw(&(@as([64]u8, @splat(0))));
    try w.num(0);
    try w.num(0);
    var manifests: u32 = 0;
    var seen: std.StringHashMapUnmanaged(void) = .empty;
    if (base) |dir| {
        for (0..ws.files.len + 1) |i| {
            var parent: ?Bytes = if (i == 0) "" else std.fs.path.dirname(try relative(ws.interner.get(ws.files.items(.path)[i - 1]), if (single) dir else null));
            while (parent) |p| : (parent = std.fs.path.dirname(p)) {
                const rel = try join(a, &.{ p, "Cargo.toml" });
                if ((try seen.getOrPut(a, rel)).found_existing) break;
                const data = cwd().readFileAlloc(io, try join(a, &.{ dir, rel }), a, .limited(32 * 1024 * 1024)) catch |err| switch (err) {
                    error.FileNotFound => continue,
                    else => return err,
                };
                try w.str(rel);
                try w.str(data);
                manifests += 1;
            }
        }
    }
    std.mem.writeInt(u32, w.buf.items[68..72], manifests, .little);
    for (0..ws.crates.len) |i| {
        const c = ws.crates.get(i);
        try w.str(ws.interner.get(c.name));
        try w.str(ws.interner.get(c.edition));
        try w.byte(@backingInt(c.sysroot_tier));
        inline for (crate_fields) |f| try w.num(@field(c, f));
    }
    try w.num(ws.crate_dep_edges.items.len);
    for (ws.crate_dep_edges.items) |dep| {
        try w.num(dep.from);
        try w.num(dep.to);
        try w.str(ws.interner.get(dep.alias));
    }
    try w.num(ws.crate_dag_order.items.len);
    try w.words(ws.crate_dag_order.items);
    for (ws.sysroot_present) |v| try w.byte(@intFromBool(v));
    std.mem.writeInt(u32, w.buf.items[64..68], try narrow(w.buf.items.len - 68), .little);
    const edges = try a.alloc(Edge, ws.mod_files.count());
    var it = ws.mod_files.iterator();
    for (edges) |*e| {
        const entry = it.next().?;
        const k = entry.key_ptr.*;
        const f = ws.files.get(k >> 32);
        const tok = f.ast.nodes.items(.main_tok)[@as(u32, @truncate(k))];
        e.* = .{ .key = k, .child = entry.value_ptr.*, .name = f.lexed.slice(f.src, tok + 1) };
    }
    try writeEdges(&w, edges);
    var total: u32 = 0;
    for (0..ws.files.len) |i| {
        const f = ws.files.get(i);
        const path = ws.interner.get(f.path);
        const rel = try relative(path, if (single) base else null);
        var original = f.src;
        if (base) |dir| {
            const disk = if (single or std.fs.path.isAbsolute(path)) path else try join(a, &.{ dir, path });
            original = try cwd().readFileAlloc(io, disk, a, .limited(32 * 1024 * 1024));
            // The workspace discards pre-expansion text. Reject a racing edit
            // instead of pairing unrelated export bytes with an older AST.
            if (!std.mem.eql(u8, original, f.src)) {
                const cfg = macro.CfgEnv{ .is_test = tests };
                const expanded = try macro.MacroEngine.expandSource(a, original, &cfg, .{ .io = io, .base_dir = std.fs.path.dirname(disk) orelse "." }) orelse return error.SourceChanged;
                if (!std.mem.eql(u8, expanded, f.src)) return error.SourceChanged;
            }
        }
        total = try std.math.add(u32, total, try w.file(rel, f.crate_id, original, f.src, f.content_id, &f.lexed, &f.ast));
    }
    return w.finish(gpa, io, try narrow(ws.files.len), try narrow(ws.crates.len), total, tests, start);
}

pub fn exportRs(gpa: Allocator, io: Io, id: ValId, out_dir: Bytes) !ExportResult {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    const blob = try Blob.read(a, io, id);
    defer blob.deinit();
    var r = Reader{ .b = blob.graph };
    const count = try r.num();
    var seen: std.StringHashMapUnmanaged(void) = .empty;
    var total: usize = 0;
    var root = try cwd().createDirPathOpen(io, out_dir, .{});
    defer root.close(io);
    for (0..blob.files.len + count) |i| {
        const path = try safe(if (i < count) try r.str() else blob.files[i - count].path);
        const data = if (i < count) try r.str() else blob.files[i - count].original;
        if ((try seen.getOrPut(a, path)).found_existing) return error.DuplicateExportPath;
        try project(root, io, path, data);
        total += data.len;
    }
    return .{ .file_count = try narrow(blob.files.len), .total_bytes = total };
}
test "store API" {
    std.testing.refAllDecls(@This());
    // Cross the SIMD scratch limit with an odd tree and a partial final block.
    const a = std.testing.allocator;
    const bytes = try a.alloc(u8, 64 + 256 * 1024 + 37);
    defer a.free(bytes);
    for (bytes, 0..) |*b, i| b.* = @truncate(i ^ (i >> 10));
    const key = cas.hashRaw(&("blaze.zbast.v3:".* ++ bytes[0..32].*));
    var expected: ValId = undefined;
    std.crypto.hash.Blake3.hash(bytes[64..], &expected, .{ .key = key });
    try std.testing.expectEqualSlices(u8, &expected, &try digest(a, bytes));
}

const Edit = struct { start: u32, end: u32, text: Bytes };
fn splice(a: Allocator, src: Bytes, edits: []const Edit) !Bytes {
    var n = src.len;
    for (edits) |e| n = n - (e.end - e.start) + e.text.len;
    _ = try narrow(n);
    const dest = try a.alloc(u8, n);
    var tail = src.len;
    var i = edits.len;
    while (i > 0) {
        i -= 1;
        const e = edits[i];
        const gap = src[e.end..tail];
        n -= gap.len;
        @memcpy(dest[n..][0..gap.len], gap);
        n -= e.text.len;
        @memcpy(dest[n..][0..e.text.len], e.text);
        tail = e.start;
    }
    @memcpy(dest[0..n], src[0..tail]);
    return dest;
}

// A larger function body can move subsequent mod nodes. Retain links by name.
fn relink(edges: []Edge, fid: usize, ast: *const parser.Ast, l: *const lexer.LexResult, src: Bytes, tests: bool) !void {
    for (edges) |*e| {
        if (e.key >> 32 != fid) continue;
        for (ast.rootItems()) |node| {
            if (ast.nodes.items(.tag)[node] != .item_mod or ast.nodes.items(.rhs)[node] != parser.null_node) continue;
            if (ast.cfg_disabled_nodes.contains(node) or (!tests and ast.cfg_test_nodes.contains(node))) continue;
            const tok = ast.nodes.items(.main_tok)[node] + 1;
            if (tok < l.tokens.len and std.mem.eql(u8, e.name, l.slice(src, tok))) {
                e.key = (@as(u64, fid) << 32) | node;
                break;
            }
        } else return error.ModuleGraphChanged;
    }
}

pub fn patchValId(gpa: Allocator, io: Io, old_id: ValId, delta_path: Bytes) !PatchResult {
    const start = now(io);
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    const blob = try Blob.read(a, io, old_id);
    defer blob.deinit();
    if (blob.files.len == 0) return error.EmptyWorkspace;
    const delta = try cwd().readFileAlloc(io, delta_path, a, .limited(32 * 1024 * 1024));
    const sliced = try slice.sliceSource(a, delta);
    var replacements: std.StringHashMapUnmanaged(Bytes) = .empty;
    for (sliced.items.items) |s| {
        const name = s.nameSlice(delta);
        if (name.len != 0) try replacements.put(a, name, s.fullSlice(delta));
    }
    const changes = try a.alloc(?Bytes, blob.files.len);
    @memset(changes, null);
    var edits: std.ArrayListUnmanaged(Edit) = .empty;
    var matched: u32 = 0;
    for (blob.files, changes) |f, *change| {
        edits.clearRetainingCapacity();
        var r = Reader{ .b = f.items };
        var prev: u32 = 0;
        for (0..f.count) |_| {
            _ = try r.byte();
            const begin = try r.num();
            const end = try r.num();
            const ns = try r.num();
            const ne = try r.num();
            _ = try r.take(4 * 4 + 64);
            if (begin < prev or begin > end or end > f.original.len or ns > ne or ne > f.original.len) return bad;
            prev = end;
            if (replacements.get(f.original[ns..ne])) |text| try edits.append(a, .{ .start = begin, .end = end, .text = text });
        }
        if (edits.items.len != 0) {
            change.* = try splice(a, f.original, edits.items);
            matched += try narrow(edits.items.len);
        }
    }
    if (matched == 0) {
        changes[0] = try std.mem.concat(a, u8, &.{ blob.files[0].original, "\n", delta });
        matched = try narrow(sliced.items.items.len);
    }
    var w = Writer{ .a = a };
    try w.raw(&(@as([64]u8, @splat(0))));
    try w.str(blob.graph);
    const edge_start = w.buf.items.len;
    try writeEdges(&w, blob.edges);
    const edge_end = w.buf.items.len;
    var total: u32 = 0;
    var patched: u32 = 0;
    for (blob.files, changes, 0..) |f, change, fid| {
        const original = change orelse {
            try w.str(f.raw);
            total = try std.math.add(u32, total, f.count);
            continue;
        };
        patched += 1;
        const cfg = macro.CfgEnv{ .is_test = blob.tests };
        const src = try macro.MacroEngine.expandSource(a, original, &cfg, .{ .io = io, .base_dir = std.fs.path.dirname(f.path) orelse "." }) orelse original;
        const l = try lexer.lex(a, src);
        const ast = try parser.parseWithCfg(a, src, &l.tokens, &cfg);
        try relink(blob.edges, fid, &ast, &l, src, blob.tests);
        total = try std.math.add(u32, total, try w.file(f.path, f.cid, original, src, cas.hashDomain("blaze.src.v1", src), &l, &ast));
    }
    var table = Writer{ .a = a };
    try writeEdges(&table, blob.edges);
    @memcpy(w.buf.items[edge_start..edge_end], table.buf.items);
    const result = try w.finish(a, io, try narrow(blob.files.len), blob.nc, total, blob.tests, start);
    return .{ .old_val_id = old_id, .new_val_id = result.val_id, .patched_items = matched, .patched_files = patched, .untouched_files = result.file_count - patched, .elapsed_ms = result.elapsed_ms };
}

test "ZBA2 round trip, item patch and integrity" {
    const t = std.testing;
    const a = t.allocator;
    const io = t.io;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const base = try tmp.dir.realPathFileAlloc(io, ".", a);
    defer a.free(base);
    test_cache = base;
    defer test_cache = null;
    const input = try join(a, &.{ base, "input" });
    defer a.free(input);
    const output = try join(a, &.{ base, "output" });
    defer a.free(output);
    const delta = try join(a, &.{ base, "delta.rs" });
    defer a.free(delta);
    var tmp_buffer: [4096]u8 = undefined;
    const manifest = "[package]\nname = \"sample\"\nversion = \"0.1.0\"\nedition = \"2021\"\n";
    try atomic(io, try std.fmt.bufPrint(&tmp_buffer, "{s}/Cargo.toml", .{input}), manifest);
    try atomic(io, try std.fmt.bufPrint(&tmp_buffer, "{s}/src/lib.rs", .{input}), "fn one() {}\nmod child;\nfn two() {}\n");
    try atomic(io, try std.fmt.bufPrint(&tmp_buffer, "{s}/src/child.rs", .{input}), "#[cfg(any())] #[derive(Clone)] struct Foo;\n");
    const saved = try importPath(a, io, input, .{ .jobs = 1 });
    defer a.free(saved.cache_path);
    try t.expectEqual(saved.val_id, parseValId(&formatValId(saved.val_id)).?);
    try t.expectEqual(2, saved.file_count);
    try atomic(io, delta, "fn one() { let a = 123; }\nfn two() { one(); }");
    const p = try patchValId(a, io, saved.val_id, delta);
    var scratch = std.heap.ArenaAllocator.init(a);
    defer scratch.deinit();
    const before = try Blob.read(scratch.allocator(), io, saved.val_id);
    defer before.deinit();
    const after = try Blob.read(scratch.allocator(), io, p.new_val_id);
    defer after.deinit();
    for (before.files, after.files) |old, new| {
        if (std.mem.eql(u8, old.path, "src/child.rs")) try t.expectEqualSlices(u8, old.raw, new.raw);
    }
    const single = try importPath(a, io, try std.fmt.bufPrint(&tmp_buffer, "{s}/src/lib.rs", .{input}), .{});
    defer a.free(single.cache_path);
    const one = try Blob.read(scratch.allocator(), io, single.val_id);
    defer one.deinit();
    try t.expectEqualStrings("src/lib.rs", one.files[0].path);
    var graph = Reader{ .b = one.graph };
    try t.expectEqual(1, try graph.num());
    try t.expectEqual(2, p.patched_items);
    try t.expectEqual(1, p.untouched_files);
    var ws = try loadWorkspace(a, io, p.new_val_id, false);
    defer ws.deinit(a);
    try t.expectEqual(2, ws.totalFns());
    try t.expectEqual(1, ws.mod_files.count());
    var children = ws.mod_files.valueIterator();
    const child = ws.files.items(.ast)[children.next().?.*];
    try t.expect(child.cfg_disabled_nodes.contains(child.rootItems()[0]));
    _ = try exportRs(a, io, p.new_val_id, output);
    const out = try tmp.dir.readFileAlloc(io, "output/src/lib.rs", a, .limited(1024));
    defer a.free(out);
    try t.expectEqualStrings("fn one() { let a = 123; }\nmod child;\nfn two() { one(); }\n", out);
    const cargo = try tmp.dir.readFileAlloc(io, "output/Cargo.toml", a, .limited(1024));
    defer a.free(cargo);
    try t.expectEqualStrings(manifest, cargo);
    const bytes = try cwd().readFileAlloc(io, saved.cache_path, a, .unlimited);
    defer a.free(bytes);
    bytes[bytes.len - 1] ^= 1;
    try atomic(io, saved.cache_path, bytes);
    try t.expectError(error.ValIdMismatch, loadWorkspace(a, io, saved.val_id, false));
}

// Open one component at a time so a pre-existing symlink cannot redirect export.
fn project(root: Io.Dir, io: Io, path: Bytes, data: Bytes) !void {
    var dir = root;
    var owned = false;
    defer if (owned) dir.close(io);
    var parts = std.mem.splitScalar(u8, path, '/');
    var leaf = parts.next().?;
    while (parts.next()) |next| {
        const child = try dir.createDirPathOpen(io, leaf, .{ .open_options = .{ .follow_symlinks = false } });
        if (owned) dir.close(io);
        dir = child;
        owned = true;
        leaf = next;
    }
    try publish(dir, io, leaf, data, false);
}

test "ZBA2 in-memory save and append" {
    const t = std.testing;
    const a = t.allocator;
    const io = t.io;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const base = try tmp.dir.realPathFileAlloc(io, ".", a);
    defer a.free(base);
    test_cache = base;
    defer test_cache = null;
    var ws = try Workspace.loadFromSource(a, "sample", "fn initial() {}");
    defer ws.deinit(a);
    const saved = try saveWorkspace(a, io, &ws, false);
    defer a.free(saved.cache_path);
    const delta = try join(a, &.{ base, "delta.rs" });
    defer a.free(delta);
    try atomic(io, delta, "fn extra() {}");
    const patched = try patchValId(a, io, saved.val_id, delta);
    var loaded = try loadWorkspace(a, io, patched.new_val_id, false);
    defer loaded.deinit(a);
    try t.expectEqual(2, loaded.totalFns());
    try t.expectEqualStrings("fn initial() {}\nfn extra() {}", loaded.files.items(.src)[0]);
    try t.expect(!isValId("b3:bad"));
    try t.expectError(error.InvalidExportPath, safe("../escape.rs"));
}
