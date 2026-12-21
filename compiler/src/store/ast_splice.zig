//! Item-local offsets keep trees valid across edits to earlier functions.
const std = @import("std");
const s = @import("item_slice.zig");
const artifacts = @import("artifact_cache.zig");
const extents = @import("extents.zig");
const lexer = @import("../front/lexer.zig");
const parser = @import("../front/parser/mod.zig");
const A = std.mem.Allocator;
const B = []const u8;
pub const FnValId = s.Hash;
pub fn blobKey(id: FnValId, context: s.Hash) @import("artifact_cache.zig").Key {
    return .{ .crate_name = "blaze.fn", .ver = "1", .content_blake3 = id, .features_hash = context };
}
pub const EditDelta = struct {
    kind: enum { unchanged_valid, body_only_changed, signature_or_structural } = .signature_or_structural,
    fn_id: ?FnValId = null,
    reparsed_items: usize = 0,
    skipped_items: usize = 0,
    total_items: usize,
    diff: s.DiffStats = .{},
};

const Tree = struct {
    arena: std.heap.ArenaAllocator,
    src: B,
    lex: lexer.LexResult,
    ast: parser.Ast,
    id: ?FnValId = null,
    sig: FnValId = undefined,
    fn deinit(t: *Tree, _: A) void {
        t.arena.deinit();
    }
    fn parse(parent: A, src: B, item: s.SlicedItem) !Tree {
        var arena = std.heap.ArenaAllocator.init(parent);
        errdefer arena.deinit();
        const a = arena.allocator();
        const bytes = try a.dupe(u8, item.fullSlice(src));
        errdefer a.free(bytes);
        var lex = try lexer.lex(a, bytes);
        errdefer lex.deinit(a);
        var ast = try parser.parse(a, bytes, &lex.tokens);
        errdefer ast.deinit(a);
        var tree = Tree{ .arena = undefined, .src = bytes, .lex = lex, .ast = ast };
        if (item.kind == .@"fn" and item.body_start < item.end and lex.invalid_count == 0 and ast.summary.error_count == 0)
            try tree.canonical(a, item.body_start - item.start);
        tree.arena = arena;
        return tree;
    }
    const Role = enum { literal, param, local, reference };
    const Binding = struct { name: B, depth: usize, active: bool };
    // Resolve only simple bindings and unqualified value paths. Preserve spelling
    // when opaque syntax could introduce additional bindings.
    fn canonical(t: *Tree, a: A, body: u32) !void {
        const roles = try a.alloc(Role, t.lex.tokens.len);
        defer a.free(roles);
        @memset(roles, .literal);
        const nodes = t.ast.nodes;
        const tags = nodes.items(.tag);
        const main = nodes.items(.main_tok);
        const lhs = nodes.items(.lhs);
        var simple = true;
        var functions: usize = 0;
        for (tags, 0..) |tag, i| switch (tag) {
            .item_fn => functions += 1,
            .fn_param, .stmt_let => {
                const pat = if (tag == .fn_param) lhs[i] else t.ast.extra_data.items[lhs[i]];
                if (pat == parser.null_node or !((tags[pat] == .pat_ident and lhs[pat] == parser.null_node) or (tags[pat] == .pat_path and nodes.items(.rhs)[pat] == lhs[pat] + 1 and t.lex.tokens.items(.tag)[main[pat]] == .ident))) {
                    simple = false;
                    continue;
                }
                roles[main[pat]] = if (tag == .fn_param) .param else .local;
            },
            .expr_path => if (nodes.items(.rhs)[i] == lhs[i] + 1) {
                roles[lhs[i]] = .reference;
            },
            .expr_closure, .expr_match, .expr_for, .expr_let_cond, .stmt_item, .expr_macro_call, .expr_struct_lit => simple = false,
            else => {},
        };
        if (functions != 1) return;
        var env: std.ArrayList(Binding) = .empty;
        defer env.deinit(a);
        var depth: usize = 0;
        var h = std.crypto.hash.Blake3.init(.{});
        h.update("blaze.fn.v1");
        var signed = false;
        for (t.lex.tokens.items(.tag), 0..) |tag, i| {
            if (!signed and t.lex.tokens.items(.start)[i] >= body) {
                var signature = h;
                signature.final(&t.sig);
                signed = true;
            }
            switch (tag) {
                .l_brace => depth += 1,
                .r_brace => {
                    if (depth == 0) return;
                    while (env.items.len > 0 and env.items[env.items.len - 1].depth == depth) _ = env.pop();
                    depth -= 1;
                },
                .semi => if (env.getLastOrNull()) |last| {
                    if (last.depth == depth) env.items[env.items.len - 1].active = true;
                },
                else => {},
            }
            const word = t.lex.slice(t.src, i);
            var slot: ?usize = null;
            if (simple) switch (roles[i]) {
                .param, .local => {
                    slot = env.items.len;
                    try env.append(a, .{ .name = word, .depth = depth, .active = roles[i] == .param });
                },
                .reference => {
                    var j = env.items.len;
                    while (j > 0) {
                        j -= 1;
                        const b = env.items[j];
                        if (b.active and std.mem.eql(u8, b.name, word)) {
                            slot = j;
                            break;
                        }
                    }
                },
                .literal => {},
            };
            var frame: [5]u8 = undefined;
            frame[0] = @intFromBool(slot != null);
            std.mem.writeInt(u32, frame[1..], @intCast(slot orelse word.len), .little);
            h.update(&frame);
            if (slot == null) h.update(word);
        }
        if (!signed or depth != 0) return;
        var id: FnValId = undefined;
        h.final(&id);
        t.id = id;
    }
};
const File = struct {
    src: []u8,
    index: s.SlicedFile,
    trees: []Tree,
    fn deinit(f: *File, a: A) void {
        for (f.trees) |*t| t.deinit(a);
        a.free(f.trees);
        f.index.deinit(a);
        a.free(f.src);
    }
    fn load(a: A, src: B) !File {
        var index = try s.sliceSource(a, src);
        errdefer index.deinit(a);
        const trees = try a.alloc(Tree, index.items.items.len);
        errdefer a.free(trees);
        var count: usize = 0;
        errdefer for (trees[0..count]) |*t| t.deinit(a);
        for (index.items.items, trees) |item, *t| {
            t.* = try Tree.parse(a, src, item);
            count += 1;
        }
        return .{ .src = try a.dupe(u8, src), .index = index, .trees = trees };
    }
};
fn shift(item: *s.SlicedItem, old: usize, new: usize) void {
    inline for (.{ "start", "end", "name_start", "name_end", "sig_start", "sig_end", "body_start", "body_end" }) |field| {
        @field(item, field) = @intCast(@field(item, field) + new - old);
    }
}
pub const WorkspaceAstCache = struct {
    /// One raw ValId column in source order, keyed by the exact source.
    /// Non-functions retain their content digest. No header or second directory.
    pub fn persistIndex(self: *WorkspaceAstCache, path: B, store: artifacts.ArtifactCache) !artifacts.Key {
        const f = self.files.getPtr(path) orelse return error.UnknownFile;
        const ids = try self.a.alloc(FnValId, f.trees.len);
        defer self.a.free(ids);
        for (ids, f.trees) |*id, *tree| id.* = tree.id orelse extents.hash(tree.src);
        const key = artifacts.Key{
            .crate_name = "blaze.item-index",
            .ver = "1",
            .content_blake3 = extents.hash(f.src),
            .features_hash = extents.hash(path),
        };
        try store.put(key, std.mem.sliceAsBytes(ids), false);
        return key;
    }

    a: A,
    files: std.StringHashMapUnmanaged(File) = .empty,
    pub fn init(a: A) WorkspaceAstCache {
        return .{ .a = a };
    }
    pub fn deinit(self: *WorkspaceAstCache) void {
        var it = self.files.iterator();
        while (it.next()) |entry| {
            entry.value_ptr.deinit(self.a);
            self.a.free(entry.key_ptr.*);
        }
        self.files.deinit(self.a);
    }
    pub fn applyEdit(self: *WorkspaceAstCache, path: B, src: B) !EditDelta {
        if (src.len > std.math.maxInt(u32)) return error.FileTooLarge;
        const old = self.files.getPtr(path);
        if (old) |f| {
            const start = std.mem.indexOfDiff(u8, f.src, src) orelse return .{
                .kind = .unchanged_valid,
                .total_items = f.trees.len,
                .skipped_items = f.trees.len,
                .diff = .{ .unchanged = @intCast(f.trees.len) },
            };
            const items = f.index.items.items;
            var lo: usize = 0;
            var hi = items.len;
            while (lo < hi) {
                const mid = lo + (hi - lo) / 2;
                if (items[mid].end <= start) lo = mid + 1 else hi = mid;
            }
            if (lo < items.len and items[lo].start < start) {
                const item = items[lo];
                const tail = f.src.len - item.end;
                if (src.len > start + tail and std.mem.endsWith(u8, src, f.src[item.end..])) {
                    if (try self.splice(f, lo, src, src.len - tail)) |delta| return delta;
                }
            }
        }
        var fresh = try File.load(self.a, src);
        errdefer fresh.deinit(self.a);
        const n = fresh.trees.len;
        var delta = EditDelta{ .total_items = n, .reparsed_items = n, .diff = .{ .sig_changed = @intCast(n) } };
        if (old) |f| {
            delta.diff = s.diffSlicedFiles(f.src, f.index.items.items, src, fresh.index.items.items);
            f.deinit(self.a);
            f.* = fresh;
        } else {
            const key = try self.a.dupe(u8, path);
            errdefer self.a.free(key);
            try self.files.put(self.a, key, fresh);
        }
        return delta;
    }
    fn splice(self: *WorkspaceAstCache, f: *File, i: usize, src: B, end: usize) !?EditDelta {
        const items = f.index.items.items;
        const prev = items[i];
        var one = s.sliceSource(self.a, src[prev.start..end]) catch |err| switch (err) {
            error.OutOfMemory => return err,
            else => return null,
        };
        defer one.deinit(self.a);
        if (one.items.items.len != 1) return null;
        var item = one.items.items[0];
        if (item.start != 0 or item.end != end - prev.start) return null;
        shift(&item, 0, prev.start);
        var next = try Tree.parse(self.a, src, item);
        errdefer next.deinit(self.a);
        const prior = &f.trees[i];
        var d = EditDelta{ .total_items = items.len, .skipped_items = items.len - 1, .reparsed_items = 1, .fn_id = next.id };
        if (next.id != null and prior.id != null and std.mem.eql(u8, &next.sig, &prior.sig)) {
            d.kind = if (std.mem.eql(u8, &next.id.?, &prior.id.?)) .unchanged_valid else .body_only_changed;
        }
        d.diff.unchanged = @intCast(items.len - 1);
        switch (d.kind) {
            .unchanged_valid => d.diff.unchanged += 1,
            .body_only_changed => d.diff.body_only_changed = 1,
            .signature_or_structural => d.diff.sig_changed = 1,
        }
        if (src.len == f.src.len) {
            @memcpy(f.src[prev.start..end], src[prev.start..end]);
        } else {
            const copy = try self.a.dupe(u8, src);
            self.a.free(f.src);
            f.src = copy;
            for (items[i + 1 ..]) |*later| shift(later, prev.end, end);
        }
        prior.deinit(self.a);
        prior.* = next;
        items[i] = item;
        return d;
    }
};
