//! A check-only result vector. Its index is the active declaration order,
//! so changing a dependency invalidates the snapshot as a whole. Lowering
//! needs the typed literal map and must never consume this projection.
const std = @import("std");
const cas = @import("../../cas.zig");
const store = @import("../../store/artifact_cache.zig");
const pool = @import("../../fast/work_pool.zig");
const workspace = @import("../workspace/mod.zig");
const Resolve = @import("../resolve/mod.zig").ResolveResult;
const Context = @import("../typeck/context.zig").TypeContext;
const A = std.mem.Allocator;
const S = []const u8;
const Hash = std.crypto.hash.Blake3;

fn frame(h: *Hash, s: S) void {
    var length: [8]u8 = undefined;
    std.mem.writeInt(u64, &length, s.len, .little);
    h.update(&length);
    h.update(s);
}

const Files = struct {
    ws: *const workspace.Workspace,
    ids: []cas.ContentId,
    fn digest(f: Files, i: usize, _: *pool.WorkerCtx) void {
        const row = f.ws.files.get(i);
        var h = Hash.init(.{});
        frame(&h, f.ws.interner.get(row.path));
        h.update(std.mem.asBytes(&row.crate_id));
        if (cas.idEql(row.content_id, cas.zero_id)) frame(&h, row.src) else h.update(&row.content_id);
        for (row.origins.runs.items) |run| {
            h.update(std.mem.asBytes(&run.start));
            h.update(&.{@backingInt(run.edition)});
        }
        var disabled = row.ast.cfg_disabled_nodes.keyIterator();
        while (disabled.next()) |k| h.update(std.mem.asBytes(k));
        h.final(&f.ids[i]);
    }
};

pub const Snapshot = struct {
    cache: store.ArtifactCache,
    key: store.Key,
    pub fn open(a: A, io: std.Io, opts: workspace.LoadOptions, ws: *const workspace.Workspace, res: *const Resolve) !?Snapshot {
        if (opts.heap_policy != .all or !opts.heapsEnabled() or ws.totalParseErrors() != 0 or res.error_count != 0 or ws.dep_packs.count() != 0) return null;
        const path = workspace.lookupEnv(opts.environ, "HOME") orelse return null;
        const home = try std.Io.Dir.openDirAbsolute(io, path, .{});
        defer home.close(io);
        const ids = try a.alloc(cas.ContentId, ws.files.len);
        defer a.free(ids);
        const lease = try pool.acquireSharedPool();
        defer lease.release();
        lease.pool.parallelForSteal(ids.len, Files{ .ws = ws, .ids = ids }, Files.digest);
        var h = Hash.init(.{});
        frame(&h, opts.target);
        h.update(&opts.featureKey());
        h.update(&.{@intFromBool(ws.include_tests)});
        for (ws.crates.items(.name), ws.crates.items(.edition)) |name, edition| {
            frame(&h, ws.interner.get(name));
            frame(&h, ws.interner.get(edition));
        }
        for (ws.crate_dep_edges.items) |e| {
            h.update(std.mem.asBytes(&e.from));
            h.update(std.mem.asBytes(&e.to));
            frame(&h, ws.interner.get(e.alias));
        }
        inline for (.{ "kind", "file_id", "scope", "ast_node", "impl_node", "flags" }) |field|
            frame(&h, std.mem.sliceAsBytes(res.items.items(@field(std.meta.FieldEnum(@import("../resolve/mod.zig").ItemRow), field))));
        var config: cas.ContentId = undefined;
        h.final(&config);
        return .{ .cache = .{ .a = a, .io = io, .dir = try home.createDirPathOpen(io, ".blaze/store/check", .{}) }, .key = .{
            .crate_name = "blaze.check",
            .ver = "3",
            .features_hash = config,
            .content_blake3 = cas.hashDomain("check.files", std.mem.sliceAsBytes(ids)),
        } };
    }
    pub fn close(s: Snapshot) void {
        s.cache.dir.close(s.cache.io);
    }
    pub fn restore(s: Snapshot, a: A, ctx: *Context, n: u32) !bool {
        var hit = try s.cache.get(s.key) orelse return false;
        defer hit.deinit();
        const bytes = hit.bytes;
        if (bytes.len < n) return error.InvalidBodySnapshot;
        var table = bytes[n..];
        var arena = ctx.diag_strings.promote(a);
        defer ctx.diag_strings = arena.state;
        const counts = &ctx.bodies.reasons;
        while (table.len > 0) {
            const len = table[0];
            if (len == 0 or table.len <= len or counts.contains(table[1..][0..len])) return error.InvalidBodySnapshot;
            try counts.put(a, try arena.allocator().dupe(u8, table[1..][0..len]), 0);
            table = table[1..][len..];
        }
        for (bytes[0..n]) |code| {
            if (code == 0) ctx.bodies.checked += 1 else if (code <= counts.count()) counts.values()[code - 1] += 1 else return error.InvalidBodySnapshot;
        }
        ctx.bodies.total = n;
        return true;
    }
    pub fn save(s: Snapshot, ctx: *const Context, results: anytype) !void {
        if (ctx.error_count != 0 or ctx.bodies.reasons.count() > 255) return;
        const a = s.cache.a;
        var bytes: std.ArrayList(u8) = .empty;
        defer bytes.deinit(a);
        for (results) |r| try bytes.append(a, switch (try r) {
            .checked => 0,
            .incomplete => |reason| @intCast(1 + ctx.bodies.reasons.getIndex(reason).?),
            .issue => return,
        });
        for (ctx.bodies.reasons.keys()) |reason| {
            if (reason.len == 0 or reason.len > 255) return;
            try bytes.append(a, @intCast(reason.len));
            try bytes.appendSlice(a, reason);
        }
        try s.cache.put(s.key, bytes.items, false);
    }
};
