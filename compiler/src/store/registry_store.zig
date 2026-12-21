// The same immutable journal and BZEX01 extents as ArtifactCache, with
// a separate directory lifetime from workspace compaction and collection.
const std = @import("std");
const cache = @import("artifact_cache.zig");
// BZDH03LE. Tight SoA columns, u32 indices and lengths relative to any
// page-aligned base. Bump the domain on frontend or column layout changes.

const api = @import("../sema/workspace/mod.zig");
const parser = @import("../front/parser/mod.zig");
const lexer = @import("../front/lexer.zig");
const Cfg = @import("../front/macro/mod.zig").CfgEnv;
const store = @import("item_store.zig");
const cas = @import("../cas.zig");
const A = std.mem.Allocator;
const B = []const u8;
const Io = std.Io;
const Id = cas.ContentId;
const magic = "BZDH03LE";

pub const metadata = "@blaze.inputs";

pub const Key = struct {
    crate_name: []const u8,
    version: []const u8,
    source_blake3: Id,
    features_hash: Id,
    target_triple: []const u8,

    // Fold the fixed-width feature digest and final target field into
    // ArtifactCache's configuration digest. Its ValId frames name/version.
    fn artifact(self: Key) cache.Key {
        var h = std.crypto.hash.Blake3.init(.{});
        h.update("blaze.crates.io.dep-pack.v1");
        h.update(&self.features_hash);
        h.update(self.target_triple);
        var cfg: Id = undefined;
        h.final(&cfg);
        return .{ .crate_name = self.crate_name, .ver = self.version, .content_blake3 = self.source_blake3, .features_hash = cfg };
    }

    pub fn valId(self: Key) Id {
        return self.artifact().valId();
    }
};

pub const Pack = struct {
    owner: cache.Hit,
    tier: api.SysrootTier,
    macros: []const u8,

    pub fn deinit(self: *Pack) void {
        self.owner.deinit();
    }

    // Registry extents verify the entire content digest before exposing bytes.
    // Read only the first ZBP2 row written below. The extent owns the mapping,
    // so opening or unmapping the embedded pack as a standalone file is invalid.
    fn inputs(b: B, key: Id) !B {
        if (b.len < 64 or !std.mem.eql(u8, b[0..4], "ZBP2") or std.mem.readInt(u32, b[4..8], .little) != 1)
            return error.InvalidDepPack;
        const n: usize = std.mem.readInt(u32, b[8..12], .little);
        const slots: usize = std.mem.readInt(u32, b[12..16], .little);
        const names: usize = std.mem.readInt(u32, b[16..20], .little);
        const exports: usize = std.mem.readInt(u32, b[20..24], .little);
        const start = 64 + 48 * n + 4 * slots;
        if (n == 0 or start + names + exports != b.len or names < metadata.len or
            std.mem.readInt(u32, b[64..68], .little) != 0 or
            std.mem.readInt(u32, b[64 + 4 * n ..][0..4], .little) != metadata.len or
            !std.mem.eql(u8, b[start..][0..metadata.len], metadata) or
            !cas.idEql(b[64 + 8 * n ..][0..32].*, key) or
            std.mem.readInt(u32, b[64 + 40 * n ..][0..4], .little) != 0) return error.InvalidDepPack;
        const len = std.mem.readInt(u32, b[64 + 44 * n ..][0..4], .little);
        if (len == 0 or len > exports or b[start + names] > @backingInt(api.SysrootTier.std)) return error.InvalidDepPack;
        return b[start + names ..][0..len];
    }
};

pub const Registry = struct {
    storage: cache.ArtifactCache,
    heaps: bool = true,

    pub fn open(a: std.mem.Allocator, io: std.Io, home: std.Io.Dir) !Registry {
        return .{ .storage = .{ .a = a, .io = io, .dir = try home.createDirPathOpen(io, ".blaze/store/registry", .{}) } };
    }

    pub fn close(self: *Registry) void {
        self.storage.dir.close(self.storage.io);
        self.* = undefined;
    }

    pub fn get(self: *const Registry, key: Key) !?Pack {
        var hit = try self.storage.get(key.artifact()) orelse return null;
        errdefer hit.deinit();
        const data = try Pack.inputs(hit.bytes, key.valId());
        return .{ .owner = hit, .tier = @fromBackingInt(data[0]), .macros = data[1..] };
    }

    // The ZBP writer requires a path. Never probe or retain this staging file.
    pub fn publish(self: *const Registry, a: A, key: Key, entries: []const store.ExportEntry) !Pack {
        if (entries.len == 0 or !std.mem.eql(u8, entries[0].item_name, metadata)) return error.InvalidDepPack;
        if (!cas.idEql(entries[0].sig_hash, key.valId())) return error.DepPackChanged;
        const io = self.storage.io;
        const dir = self.storage.dir;
        var nonce: [16]u8 = undefined;
        io.random(&nonce);
        const name = std.fmt.bytesToHex(nonce, .lower) ++ ".tmp";
        const root = try dir.realPathFileAlloc(io, ".", a);
        defer a.free(root);
        const path = try std.fs.path.join(a, &.{ root, name });
        defer a.free(path);
        try store.writeZbpAtomic(a, path, entries);
        {
            errdefer dir.deleteFile(io, name) catch |err| std.log.err("registry staging cleanup {s}: {t}", .{ name, err });
            var pack = try store.openZbpMmapVerified(path);
            defer pack.deinit();
            _ = try Pack.inputs(pack.mapping, key.valId());
            try self.storage.put(key.artifact(), pack.mapping, false);
        }
        try dir.deleteFile(io, name);
        return try self.get(key) orelse error.MissingPack;
    }

    pub fn writeHeap(self: *const Registry, a: A, key: Id, ws: *const api.Workspace, crate_id: u32) !void {
        return self.writeSnapshot(a, key, ws, crate_id, null, null);
    }

    // Keep one BZDH layout. Immutable entries carry the rendered content ID.
    // Mutable entries carry a source fingerprint in the same digest column.
    // Their readers compute the rendered ID separately when requested.
    pub fn writeSnapshot(self: *const Registry, a: A, key: Id, ws: *const api.Workspace, crate_id: u32, indices: ?[]const u32, inputs: ?[]const Id) !void {
        const io = self.storage.io;
        const dir = self.storage.dir;
        const path = heapPath(key);
        var e = Encoder{ .a = a };
        defer e.buf.deinit(a);
        try e.buf.resize(a, 72);
        @memcpy(e.buf.items[0..8], magic);
        e.buf.items[40..72].* = key;
        const crate = ws.crates.get(crate_id);
        try e.word(crate.file_len);
        for (0..crate.file_len) |i| {
            const index = if (indices) |ids| ids[i] else crate.file_start + @as(u32, @intCast(i));
            try e.file(ws, index, crate.file_start, if (indices == null) crate.file_len else 0, if (inputs) |digests| digests[i] else null);
        }
        const payload = e.buf.items[40..];
        const leaves = try a.alloc(Id, blockCount(payload));
        defer a.free(leaves);
        for (leaves, 0..) |*leaf, i| leaf.* = blockHash(payload, i);
        e.buf.items[8..40].* = cas.hashRaw(std.mem.sliceAsBytes(leaves));
        var tmp = try dir.createFileAtomic(io, &path, .{ .replace = true });
        defer tmp.deinit(io);
        try tmp.file.writeStreamingAll(io, e.buf.items);
        try tmp.file.sync(io);
        try tmp.replace(io);
    }

    pub fn mapPending(self: *const Registry, a: A, key: Id) !Pending {
        const io = self.storage.io;
        const dir = self.storage.dir;
        const path = heapPath(key);
        const f = try dir.openFile(io, &path, .{});
        defer f.close(io);
        const len = try f.length(io);
        if (len < 72 or len > std.math.maxInt(u32)) return error.Corrupt;
        const b = try store.mapReadOnly(f, io, len);
        errdefer store.releaseMapping(b);
        if (!std.mem.eql(u8, b[0..8], magic) or !cas.idEql(b[40..72].*, key)) return error.Corrupt;
        return .{ .mapping = b, .leaves = try a.alloc(Id, blockCount(b[40..])) };
    }

    pub fn openHeap(self: *const Registry, a: A, key: Id, id: u32, cfg: Cfg, hash: bool) !Heap {
        const pending = try self.mapPending(a, key);
        errdefer pending.deinit();
        for (0..pending.leaves.len) |i| pending.hashBlock(i);
        return pending.finish(a, id, cfg, hash);
    }
};
pub fn heapPath(key: Id) [69]u8 {
    return (std.fmt.bytesToHex(key, .lower) ++ ".heap").*;
}
// Registry ValId binds package, source checksum, target and full cfg.
// Bind root too because file! observes paths.
pub fn identity(registry_id: Id, root: B) Id {
    return cas.hashDomain(magic, &(registry_id ++ cas.hashRaw(root)));
}
const Edge = extern struct { node: u32, child: u32 };
const File = struct { digest: Id, path: B, row: api.SourceFileRow, edges: []const Edge, traits: TraitSummary };
pub const Heap = struct {
    mapping: []align(std.heap.page_size_min) const u8,
    files: []File,
    pub fn restoreContentIds(self: Heap) void {
        for (self.files) |*file| file.row.content_id = cas.hashDomain("blaze.src.v1", file.row.src);
    }
    pub fn deinit(self: *Heap) void {
        store.releaseMapping(self.mapping);
        self.* = undefined;
    }
};
const maps = @typeInfo(parser.Ast).@"struct".field_names[5..];

const Encoder = struct {
    a: A,
    // Columns are written in place, so the bytes need their elements' alignment.
    buf: std.ArrayListAligned(u8, .@"4") = .empty,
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
        comptime for (std.enums.values(@TypeOf(list).Field)) |f| std.debug.assert(@alignOf(@FieldType(T, @tagName(f))) <= 4);
        const size = @TypeOf(list).capacityInBytes(list.len);
        const bytes = try e.buf.addManyAsSlice(e.a, std.mem.alignForward(usize, size, 4));
        @memset(bytes[size..], 0);
        const tight = @TypeOf(list){ .bytes = bytes.ptr, .len = list.len, .capacity = list.len };
        inline for (@typeInfo(T).@"struct".field_names) |name| {
            const field = @field(@TypeOf(list).Field, name);
            @memcpy(tight.items(field), list.items(field));
        }
    }
    fn file(e: *Encoder, ws: *const api.Workspace, index: u32, start: u32, count: u32, input: ?Id) !void {
        const row = ws.files.get(index);
        try e.string(ws.interner.get(row.path));
        try e.string(row.src);
        const id = input orelse if (cas.idEql(row.content_id, cas.zero_id)) cas.hashDomain("blaze.src.v1", row.src) else row.content_id;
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
            if (count == 0) break;
            const child = ws.lookupModFile(index, node) orelse continue;
            if (child < start or child - start >= count) return error.ExternalModule;
            try e.word(node);
            try e.word(child - start);
        }
        std.mem.writeInt(u32, e.buf.items[pos..][0..4], @intCast((e.buf.items.len - pos - 4) / 8), .little);
        try encodeTraits(e, ws, index);
    }
};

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
        return .{ .digest = digest, .path = path, .edges = edges, .traits = try decodeTraits(d, &ast), .row = .{ .src = src, .path = .empty, .crate_id = id, .batch_owned = true, .owns_src = false, .content_id = if (hash) digest else cas.zero_id, .ast = ast, .lexed = .{ .tokens = tokens, .invalid_count = invalid, .doc_comment_count = docs } } };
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

// Heap construction precedes interning, import resolution and ItemId assignment.
// Cache file-local discrimination keys. Only the workspace can rebind a spelling
// to its nominal owner. Member ranges reuse the AST's mapped u32 column.
const trait_magic = "BZTR01LE";
const resolve = @import("../sema/resolve/mod.zig");
const Name = extern struct {
    start: u32,
    len: u32,
    fn intern(buf: *std.ArrayList(u8), a: A, bytes: B) !Name {
        const start = std.math.cast(u32, buf.items.len) orelse return error.TooLarge;
        const len = std.math.cast(u32, bytes.len) orelse return error.TooLarge;
        try buf.appendSlice(a, bytes);
        return .{ .start = start, .len = len };
    }
    fn valid(name: Name, bytes: B) bool {
        return name.start <= bytes.len and name.len <= bytes.len - name.start;
    }
    fn get(name: Name, bytes: B) B {
        return bytes[name.start..][0..name.len];
    }
};
const Impl = extern struct {
    node: u32,
    trait_ty: u32,
    self_ty: u32,
    first: u32,
    count: u32,
    owner: Name,
    trait: Name,
};
const Method = extern struct {
    node: u32,
    name: Name,
    fn less(_: void, x: Method, y: Method) bool {
        return x.node < y.node;
    }
};
pub const TraitSummary = struct {
    impls: []const Impl,
    methods: []const Method,
    names: B,
    extra: []const u32,

    fn lookup(comptime T: type, rows: []const T, node: u32) ?T {
        var lo: usize = 0;
        var hi = rows.len;
        while (lo < hi) {
            const mid = lo + (hi - lo) / 2;
            if (rows[mid].node == node) return rows[mid];
            if (rows[mid].node < node) lo = mid + 1 else hi = mid;
        }
        return null;
    }
    pub fn implInfo(s: TraitSummary, node: u32) ?struct { info: parser.Ast.ImplInfo, owner: B, trait: B } {
        const row = lookup(Impl, s.impls, node) orelse return null;
        return .{ .owner = row.owner.get(s.names), .trait = row.trait.get(s.names), .info = .{
            .trait_ty = row.trait_ty,
            .self_ty = row.self_ty,
            .members = s.extra[row.first..][0..row.count],
        } };
    }
    pub fn methodName(s: TraitSummary, node: u32) ?B {
        const row = lookup(Method, s.methods, node) orelse return null;
        return row.name.get(s.names);
    }
};

pub fn traitSummaries(a: A, ws: *const api.Workspace) ![]?*const TraitSummary {
    const out = try a.alloc(?*const TraitSummary, ws.files.len);
    @memset(out, null);
    for (ws.dep_heaps.items) |heap| {
        const start = ws.crates.items(.file_start)[heap.files[0].row.crate_id];
        for (heap.files, start..) |*file, id| {
            // Expansion can replace a mapped file after publication.
            if (file.traits.impls.len != 0 and ws.files.items(.ast)[id].nodes.bytes == file.row.ast.nodes.bytes)
                out[id] = &file.traits;
        }
    }
    return out;
}

fn encodeTraits(e: *Encoder, ws: *const api.Workspace, id: u32) !void {
    const ast = &ws.files.items(.ast)[id];
    const lexed = &ws.files.items(.lexed)[id];
    const src = ws.files.items(.src)[id];
    var names: std.ArrayList(u8) = .empty;
    defer names.deinit(e.a);
    var methods: std.ArrayList(Method) = .empty;
    defer methods.deinit(e.a);
    try e.buf.appendSlice(e.a, trait_magic);
    const pos = e.buf.items.len;
    try e.word(0);
    const tags = ast.nodes.items(.tag);
    if (ast.summary.impl_count != 0) for (tags, 0..) |tag, i| {
        if (tag != .item_impl) continue;
        const node: u32 = @intCast(i);
        const info = ast.implInfo(node);
        if (info.is_negative or info.self_ty == parser.null_node) continue;
        const row = Impl{
            .node = node,
            .trait_ty = info.trait_ty,
            .self_ty = info.self_ty,
            .first = ast.nodes.items(.lhs)[node] + 2,
            .count = @intCast(info.members.len),
            .owner = try Name.intern(&names, e.a, resolve.extractTypeHead(ws, id, info.self_ty)),
            .trait = try Name.intern(&names, e.a, resolve.extractTypeHead(ws, id, info.trait_ty)),
        };
        try e.buf.appendSlice(e.a, std.mem.asBytes(&row));
        for (info.members) |member| {
            if (tags[member] != .item_fn) continue;
            const bytes = resolve.tokText(src, lexed, ast.fnInfo(member).name_tok);
            try methods.append(e.a, .{ .node = member, .name = try Name.intern(&names, e.a, bytes) });
        }
    };
    const n = (e.buf.items.len - pos - 4) / @sizeOf(Impl);
    std.mem.writeInt(u32, e.buf.items[pos..][0..4], @intCast(n), .little);
    std.mem.sortUnstable(Method, methods.items, {}, Method.less);
    try e.word(methods.items.len);
    try e.buf.appendSlice(e.a, std.mem.sliceAsBytes(methods.items));
    try e.string(names.items);
}

fn traitRows(d: *Decoder, comptime T: type, limit: usize) ![]const T {
    const n: usize = try d.word();
    if (n > limit or n > d.rest.len / @sizeOf(T) or @intFromPtr(d.rest.ptr) % @alignOf(T) != 0) return error.Corrupt;
    return @alignCast(std.mem.bytesAsSlice(T, try d.take(n * @sizeOf(T))));
}
fn decodeTraits(d: *Decoder, ast: *const parser.Ast) !TraitSummary {
    if (!std.mem.eql(u8, try d.take(8), trait_magic)) return error.Corrupt;
    const n = ast.nodes.len;
    const impls = try traitRows(d, Impl, n);
    const methods = try traitRows(d, Method, n);
    const names = try d.string();
    const extra = ast.extra_data.items;
    for (impls, 0..) |row, i| {
        if (row.node >= n or (i != 0 and row.node <= impls[i - 1].node) or
            row.self_ty >= n or (row.trait_ty != parser.null_node and row.trait_ty >= n) or
            row.first < 2 or row.first > extra.len or row.count > extra.len - row.first or
            !row.owner.valid(names) or !row.trait.valid(names)) return error.Corrupt;
        if (ast.nodes.items(.lhs)[row.node] != row.first - 2 or ast.nodes.items(.rhs)[row.node] != row.first + row.count or
            extra[row.first - 2] != row.trait_ty or extra[row.first - 1] != row.self_ty) return error.Corrupt;
        for (extra[row.first..][0..row.count]) |member| if (member >= n) return error.Corrupt;
    }
    for (methods, 0..) |row, i| {
        if (row.node >= n or (i != 0 and row.node <= methods[i - 1].node) or !row.name.valid(names)) return error.Corrupt;
    }
    return .{ .impls = impls, .methods = methods, .names = names, .extra = extra };
}

test "sema.registry BZTR01 relocatable impl and method names validate before lookup" {
    const t = std.testing;
    const a = t.allocator;
    var ws = try api.Workspace.loadFromSource(a, "dep", "struct X; trait T { fn run(); } impl T for X { fn run() {} }");
    defer ws.deinit(a);
    const ast = &ws.files.items(.ast)[0];
    var e = Encoder{ .a = a };
    defer e.buf.deinit(a);
    try encodeTraits(&e, &ws, 0);
    const b = e.buf.items;
    var d = Decoder{ .a = a, .rest = b };
    const index = try decodeTraits(&d, ast);
    try t.expectEqual(1, index.impls.len);
    const imp = index.implInfo(index.impls[0].node) orelse return error.MissingImpl;
    try t.expectEqualStrings("X", imp.owner);
    try t.expectEqualStrings("T", imp.trait);
    try t.expectEqual(1, imp.info.members.len);
    try t.expectEqualStrings("run", index.methodName(imp.info.members[0]) orelse return error.MissingMethod);
    for (0..b.len) |cut| {
        d.rest = b[0..cut];
        try t.expectError(error.Corrupt, decodeTraits(&d, ast));
    }
    for ([_]usize{ 0, 8, 12, 12 + @offsetOf(Impl, "first"), 12 + @offsetOf(Impl, "count"), 12 + @offsetOf(Impl, "owner"), 12 + @sizeOf(Impl), 16 + @sizeOf(Impl) + @offsetOf(Method, "name") }) |offset| {
        const orig = b[offset..][0..4].*;
        @memset(b[offset..][0..4], 255);
        d.rest = b;
        try t.expectError(error.Corrupt, decodeTraits(&d, ast));
        b[offset..][0..4].* = orig;
    }
}

test "sema.registry BZTR01 mapped summary rebinds IDs during resolution" {
    const t = std.testing;
    const a = t.allocator;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const scratch = arena.allocator();
    var scope = try Registry.open(a, t.io, tmp.dir);
    defer scope.close();
    const key: Id = @splat(28);
    var ws = try api.Workspace.loadFromSource(a, "dep", "struct X; trait T { fn run(); } impl T for X { fn run() {} }");
    defer ws.deinit(a);
    try scope.writeHeap(scratch, key, &ws, 0);
    try ws.dep_heaps.ensureUnusedCapacity(a, 1);
    ws.dep_heaps.appendAssumeCapacity(try scope.openHeap(scratch, key, 0, .{}, true));
    const original = ws.files.get(0);
    var mapped = ws.dep_heaps.items[0].files[0].row;
    mapped.path = original.path;
    ws.files.set(0, mapped);
    defer ws.files.set(0, original);
    const summaries = try traitSummaries(a, &ws);
    defer a.free(summaries);
    try t.expect(summaries[0] != null);
    var result = try resolve.resolveWorkspaceSerial(a, &ws);
    defer result.deinit(a);
    const owner = result.lookupType(try ws.interner.intern(a, "X")) orelse return error.MissingOwner;
    try t.expect(result.hasItemTraitImpl(owner, try ws.interner.intern(a, "T")));
    try t.expect(result.lookupItemMethod(owner, try ws.interner.intern(a, "run")) != null);
}
