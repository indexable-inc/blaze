//! BZDH02LE. Tight SoA columns, u32 indices and lengths relative to any
//! page-aligned base. Bump the domain on frontend or column layout changes.
const std = @import("std");
const api = @import("../sema/workspace.zig");
const parser = @import("../front/parser.zig");
const lexer = @import("../front/lexer.zig");
const Cfg = @import("../front/macro.zig").CfgEnv;
const store = @import("item_store.zig");
const cas = @import("../cas.zig");
const A = std.mem.Allocator;
const B = []const u8;
const Io = std.Io;
const Id = cas.ContentId;
const magic = "BZDH02LE";
// Registry ValId binds package, source checksum, target and full cfg.
// Bind root too because file! observes paths.
pub fn identity(registry_id: Id, root: B) Id {
    return cas.hashDomain(magic, &(registry_id ++ cas.hashRaw(root)));
}
const Edge = extern struct { node: u32, child: u32 };
const File = struct { path: B, row: api.SourceFileRow, edges: []const Edge };
pub const Heap = struct {
    mapping: []align(std.heap.page_size_min) const u8,
    files: []const File,
    pub fn deinit(self: *Heap) void {
        store.releaseMapping(self.mapping);
        self.* = undefined;
    }
};
const maps = @typeInfo(parser.Ast).@"struct".field_names[5..];

const Encoder = struct {
    a: A,
    buf: std.ArrayList(u8) = .empty,
    fn word(e: *Encoder, n: usize) !void {
        const v = std.math.cast(u32, n) orelse return error.TooLarge;
        try e.buf.appendSlice(e.a, &std.mem.toBytes(v));
    }
    fn string(e: *Encoder, s: B) !void {
        try e.word(s.len);
        try e.buf.appendSlice(e.a, s);
        @memset(try e.buf.addManyAsSlice(e.a, -%s.len & 3), 0);
    }
    fn value(e: *Encoder, v: anytype) !void {
        switch (@TypeOf(v)) {
            void => {},
            bool => try e.word(@intFromBool(v)),
            u32 => try e.word(v),
            B => try e.string(v),
            [2]u32 => {
                try e.word(v[0]);
                try e.word(v[1]);
            },
            parser.DeriveFlags => try e.word(@as(u8, @bitCast(v))),
            parser.Repr => {
                try e.value(v.is_c);
                try e.word(v.min_align);
                try e.word(if (v.integer) |i| @as(u32, @backingInt(i)) + 1 else 0);
            },
            else => @compileError("missing AST codec"),
        }
    }
    fn columns(e: *Encoder, comptime T: type, list: std.MultiArrayList(T)) !void {
        try e.word(list.len);
        const size = @TypeOf(list).capacityInBytes(list.len);
        const bytes = try e.buf.addManyAsSlice(e.a, std.mem.alignForward(usize, size, 4));
        @memset(bytes[size..], 0);
        const tight = @TypeOf(list){ .bytes = bytes.ptr, .len = list.len, .capacity = list.len };
        inline for (@typeInfo(T).@"struct".field_names) |name| {
            const field = @field(@TypeOf(list).Field, name);
            @memcpy(tight.items(field), list.items(field));
        }
    }
    fn file(e: *Encoder, ws: *const api.Workspace, index: u32, start: u32, count: u32) !void {
        const row = ws.files.get(index);
        try e.string(ws.interner.get(row.path));
        try e.string(row.src);
        const id = if (cas.idEql(row.content_id, cas.zero_id)) cas.hashDomain("blaze.src.v1", row.src) else row.content_id;
        try e.buf.appendSlice(e.a, &id);
        try e.word(row.lexed.invalid_count);
        try e.word(row.lexed.doc_comment_count);
        try e.columns(lexer.Token, row.lexed.tokens);
        const ast = &row.ast;
        try e.columns(parser.AstNode, ast.nodes);
        try e.string(std.mem.sliceAsBytes(ast.extra_data.items));
        inline for (@typeInfo(parser.AstSummary).@"struct".field_names) |name| try e.value(@field(ast.summary, name));
        inline for (maps) |name| {
            const map = @field(ast, name);
            try e.word(map.count());
            var it = map.iterator();
            while (it.next()) |kv| {
                try e.word(kv.key_ptr.*);
                try e.value(kv.value_ptr.*);
            }
        }
        const pos = e.buf.items.len;
        try e.word(0);
        for (ast.rootItems()) |node| {
            const child = ws.lookupModFile(index, node) orelse continue;
            if (child < start or child - start >= count) return error.ExternalModule;
            try e.word(node);
            try e.word(child - start);
        }
        std.mem.writeInt(u32, e.buf.items[pos..][0..4], @intCast((e.buf.items.len - pos - 4) / 8), .little);
    }
};
pub fn write(a: A, io: Io, dir: Io.Dir, path: B, key: Id, ws: *const api.Workspace, crate_id: u32) !void {
    var e = Encoder{ .a = a };
    defer e.buf.deinit(a);
    try e.buf.resize(a, 72);
    @memcpy(e.buf.items[0..8], magic);
    e.buf.items[40..72].* = key;
    const crate = ws.crates.get(crate_id);
    try e.word(crate.file_len);
    for (0..crate.file_len) |i| try e.file(ws, crate.file_start + @as(u32, @intCast(i)), crate.file_start, crate.file_len);
    const payload = e.buf.items[40..];
    const leaves = try a.alloc(Id, blockCount(payload));
    defer a.free(leaves);
    for (leaves, 0..) |*leaf, i| leaf.* = blockHash(payload, i);
    e.buf.items[8..40].* = cas.hashRaw(std.mem.sliceAsBytes(leaves));
    var tmp = try dir.createFileAtomic(io, path, .{ .replace = true });
    defer tmp.deinit(io);
    try tmp.file.writeStreamingAll(io, e.buf.items);
    try tmp.file.sync(io);
    try tmp.replace(io);
}
const Decoder = struct {
    a: A,
    rest: B,
    fn take(d: *Decoder, n: usize) !B {
        const len = std.mem.alignForward(usize, n, 4);
        if (len > d.rest.len) return error.Corrupt;
        defer d.rest = d.rest[len..];
        return d.rest[0..n];
    }
    fn word(d: *Decoder) !u32 {
        return std.mem.readInt(u32, (try d.take(4))[0..4], .little);
    }
    fn string(d: *Decoder) !B {
        return d.take(try d.word());
    }
    fn value(d: *Decoder, comptime T: type) error{Corrupt}!T {
        return switch (T) {
            void => {},
            bool => switch (try d.word()) {
                0 => false,
                1 => true,
                else => error.Corrupt,
            },
            u32 => d.word(),
            B => d.string(),
            [2]u32 => .{ try d.word(), try d.word() },
            parser.DeriveFlags => @bitCast(std.math.cast(u8, try d.word()) orelse return error.Corrupt),
            parser.Repr => blk: {
                var r = parser.Repr{ .is_c = try d.value(bool), .min_align = try d.word() };
                const i = try d.word();
                const Integer = @typeInfo(@TypeOf(r.integer)).optional.child;
                if (i > @typeInfo(Integer).@"enum".field_names.len) return error.Corrupt;
                if (i != 0) r.integer = @as(Integer, @fromBackingInt(@intCast(i - 1)));
                break :blk r;
            },
            else => @compileError("missing AST codec"),
        };
    }
    fn columns(d: *Decoder, comptime T: type) !std.MultiArrayList(T) {
        const n: usize = try d.word();
        if (n == 0) return error.Corrupt;
        const b = try d.take(std.MultiArrayList(T).capacityInBytes(n));
        // MultiArrayList exposes mutable slices even to read-only consumers.
        // batch_owned excludes these borrowed columns from allocator frees.
        return .{ .bytes = @constCast(b.ptr), .len = n, .capacity = n };
    }
    fn file(d: *Decoder, id: u32, count: u32, cfg: Cfg, hash: bool) !File {
        const path = try d.string();
        const src = try d.string();
        const digest = (try d.take(32))[0..32].*;
        const invalid = try d.word();
        const docs = try d.word();
        const tokens = try d.columns(lexer.Token);
        var ast = parser.Ast{ .nodes = try d.columns(parser.AstNode) };
        const extra = try d.string();
        if (extra.len % 4 != 0) return error.Corrupt;
        ast.extra_data.items = @alignCast(std.mem.bytesAsSlice(u32, @constCast(extra)));
        ast.extra_data.capacity = ast.extra_data.items.len;
        if (ast.nodes.items(.lhs)[0] > ast.nodes.items(.rhs)[0] or ast.nodes.items(.rhs)[0] > ast.extra_data.items.len) return error.Corrupt;
        for (ast.rootItems()) |n| if (n >= ast.nodes.len) return error.Corrupt;
        inline for (@typeInfo(parser.AstSummary).@"struct".field_names) |name| {
            const v = &@field(ast.summary, name);
            v.* = try d.value(@TypeOf(v.*));
        }
        if (ast.summary.macro_call_count != 0) ast.cfg_env = cfg;
        inline for (maps) |name| {
            const map = &@field(ast, name);
            const n = try d.word();
            if (n > ast.nodes.len or n > d.rest.len / 4) return error.Corrupt;
            if (n != 0) try map.ensureTotalCapacity(d.a, n);
            for (0..n) |_| {
                const k = try d.word();
                if (k >= ast.nodes.len or map.contains(k)) return error.Corrupt;
                try map.put(d.a, k, try d.value(@FieldType(@TypeOf(map.*).KV, "value")));
            }
        }
        const edges: []const Edge = @alignCast(std.mem.bytesAsSlice(Edge, try d.take(@as(usize, try d.word()) * 8)));
        for (edges) |edge| if (edge.node >= ast.nodes.len or edge.child >= count) return error.Corrupt;
        return .{ .path = path, .edges = edges, .row = .{ .src = src, .path = .empty, .crate_id = id, .batch_owned = true, .owns_src = false, .content_id = if (hash) digest else cas.zero_id, .ast = ast, .lexed = .{ .tokens = tokens, .invalid_count = invalid, .doc_comment_count = docs } } };
    }
};
// Graph cfg strings die before the Workspace. Retain one snapshot per crate.
fn retain(a: A, cfg: Cfg) !Cfg {
    var out: Cfg = undefined;
    inline for (@typeInfo(Cfg).@"struct".field_names) |name| {
        const v = @field(cfg, name);
        @field(out, name) = switch (@TypeOf(v)) {
            bool => v,
            B => try a.dupe(u8, v),
            ?B => if (v) |s| try a.dupe(u8, s) else null,
            []const B => blk: {
                const items = try a.alloc(B, v.len);
                for (items, v) |*item, s| item.* = try a.dupe(u8, s);
                break :blk items;
            },
            else => @compileError("missing cfg codec"),
        };
    }
    return out;
}
// Hash independent 128 KiB leaves alongside source discovery. A single
// large crate must not serialize verification on the probe worker.
pub const block_size = 128 * 1024;
fn blockCount(payload: B) usize {
    return (payload.len + block_size - 1) / block_size;
}
fn blockHash(payload: B, i: usize) Id {
    const pos = i * block_size;
    return cas.hashRaw(payload[pos..@min(payload.len, pos + block_size)]);
}
pub const Pending = struct {
    mapping: []align(std.heap.page_size_min) const u8,
    leaves: []Id,

    pub fn deinit(self: Pending) void {
        store.releaseMapping(self.mapping);
    }
    pub fn hashBlock(self: Pending, i: usize) void {
        self.leaves[i] = blockHash(self.mapping[40..], i);
    }
    pub fn finish(self: Pending, a: A, id: u32, cfg: Cfg, hash: bool) !Heap {
        const b = self.mapping;
        if (!cas.idEql(b[8..40].*, cas.hashRaw(std.mem.sliceAsBytes(self.leaves)))) return error.Corrupt;
        return decode(a, b, id, cfg, hash);
    }
};
pub fn mapPending(a: A, io: Io, dir: Io.Dir, path: B, key: Id) !Pending {
    const f = try dir.openFile(io, path, .{});
    defer f.close(io);
    const len = try f.length(io);
    if (len < 72 or len > std.math.maxInt(u32)) return error.Corrupt;
    const b = try store.mapReadOnly(f, io, len);
    errdefer store.releaseMapping(b);
    if (!std.mem.eql(u8, b[0..8], magic) or !cas.idEql(b[40..72].*, key)) return error.Corrupt;
    return .{ .mapping = b, .leaves = try a.alloc(Id, blockCount(b[40..])) };
}
pub fn open(a: A, io: Io, dir: Io.Dir, path: B, key: Id, id: u32, cfg: Cfg, hash: bool) !Heap {
    const pending = try mapPending(a, io, dir, path, key);
    errdefer pending.deinit();
    for (0..pending.leaves.len) |i| pending.hashBlock(i);
    return pending.finish(a, id, cfg, hash);
}
fn decode(a: A, b: []align(std.heap.page_size_min) const u8, id: u32, cfg: Cfg, hash: bool) !Heap {
    var d = Decoder{ .a = a, .rest = b[72..] };
    const count = try d.word();
    if (count == 0 or count > d.rest.len / 128) return error.Corrupt;
    const files = try a.alloc(File, count);
    const snapshot = try retain(a, cfg);
    for (files) |*file| file.* = try d.file(id, count, snapshot, hash);
    if (d.rest.len != 0) return error.Corrupt;
    return .{ .mapping = b, .files = files };
}
