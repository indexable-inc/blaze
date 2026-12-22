const std = @import("std");
const ty = @import("../rust/types/ty.zig");
const defs = @import("../rust/names/defs.zig");
const body = @import("../rust/body/mod.zig");
const now = @import("../accel/platform.zig").now;
const A = std.mem.Allocator;
const ladder = @import("mod.zig");

pub const Counts = struct {
    functions: u64 = 0,
    checked: u64 = 0,
    no_call: u64 = 0,
    initializers: u64 = 0,
    initialized: u64 = 0,
    checked_no_call: u64 = 0,
    bytes: u64 = 0,
    lines: u64 = 0,
    ns: u64 = 0,
    success_ns: u64 = 0,
    faults: std.StringArrayHashMapUnmanaged(usize) = .empty,
    snippets: std.StringArrayHashMapUnmanaged(Example) = .empty,

    pub fn done(self: Counts) usize {
        return self.checked + self.initialized;
    }

    pub fn total(self: Counts) usize {
        return self.functions + self.initializers;
    }

    pub fn examples(self: *const Counts, w: *std.Io.Writer) !void {
        for (self.snippets.keys(), self.snippets.values()) |key, x| {
            try w.print("    {s} {s}:{d}: {s}", .{ key, x.path, x.line, x.text });
            if (x.left.len != 0) try w.print(" [{s}", .{x.left});
            if (x.right.len != 0) try w.print(" / {s}", .{x.right});
            if (x.left.len != 0) try w.writeByte(']');
            try w.writeByte('\n');
        }
    }

    fn note(self: *Counts, keep: A, reason: Str, x: Example) !void {
        const key = if (self.faults.getIndex(reason)) |i| blk: {
            self.faults.values()[i] += 1;
            break :blk self.faults.keys()[i];
        } else blk: {
            const copy = try keep.dupe(u8, reason);
            try self.faults.put(keep, copy, 1);
            break :blk copy;
        };
        if (x.text.len == 0) return;
        if (self.snippets.get(key)) |old| {
            if (x.line == 0 or (old.line != 0 and old.text.len <= x.text.len)) return;
        }
        try self.snippets.put(keep, key, .{ .path = try keep.dupe(u8, x.path), .line = x.line, .left = try keep.dupe(u8, x.left), .right = try keep.dupe(u8, x.right), .text = try keep.dupe(u8, x.text[0..@min(x.text.len, 180)]) });
    }

    pub fn add(self: *Counts, other: Counts) void {
        inline for (.{ "functions", "checked", "no_call", "initializers", "initialized", "checked_no_call", "bytes", "lines", "ns", "success_ns" }) |f| @field(self, f) += @field(other, f);
    }

    pub fn print(self: Counts, w: *std.Io.Writer, wall: u64, threads: usize) !void {
        try w.print("bodies: {d}/{d} known functions checked, {d}/{d} without explicit calls\n", .{ self.checked, self.functions, self.checked_no_call, self.no_call });
        try w.print("{d}/{d} named constant and static initializers checked\n", .{ self.initialized, self.initializers });
        try w.print("wall {d:.1} ms on {d} threads; per core on checked functions including signature queries: {d:.2} MB/s, {d:.3} M lines/s ({d} bytes, {d} lines)\n", .{ @as(f64, @floatFromInt(wall)) / 1e6, threads, ladder.rate(self.bytes, self.success_ns), ladder.rate(self.lines, self.success_ns), self.bytes, self.lines });
    }
};

// Prefix data makes the measurement independent of the size and nesting
// of earlier bodies in the same file.
const Index = struct {
    line: u32,
    calls: u32,
    close: u32 = 0,
};

fn positions(a: A, src: *const defs.Source, bytes: []const u8) ![]Index {
    const starts = src.tokens.starts.?;
    const pos = try a.alloc(Index, starts.len);
    var braces: std.ArrayList(u32) = .empty;
    var line: u32 = 1;
    var last: u32 = 0;
    for (starts, src.tokens.tags, 0..) |start, tag, i| {
        line += @intCast(std.mem.countScalar(u8, bytes[last..start], '\n'));
        last = start;
        pos[i] = .{ .line = line, .calls = 0 };
        switch (tag) {
            .l_brace => try braces.append(a, @intCast(i)),
            .r_brace => pos[braces.pop() orelse return error.UnpairedBodyBrace].close = @intCast(i),
            else => {},
        }
    }
    for (src.tree.rows.items(.tag), src.tree.rows.items(.token)) |tag, token| switch (tag) {
        .expr_call, .expr_method => pos[@backingInt(token)].calls += 1,
        else => {},
    };
    var calls: u32 = 0;
    for (pos) |*p| {
        calls += p.calls;
        p.calls = calls;
    }
    return pos;
}

const rust = @import("../rust/mod.zig");
const names = @import("names.zig");
const Str = []const u8;
const Cache = @import("../rust/types/solve/root.zig").Cache;
const DB = rust.session.Database;
const Example = struct { path: Str = "", line: u32 = 0, text: Str = "", lines: u32 = 0, calls: bool = true, left: Str = "", right: Str = "" };

fn label(ts: ty.Types, q: *DB.Worker, t: ty.Term) Str {
    const k = ts.get(t);
    return switch (k) {
        .prim => |p| @tagName(p),
        .infer => |v| @tagName(v.kind),
        inline .adt, .fn_def, .alias, .is_projection => |v| q.text(q.name(v.def)),
        .is_trait => |v| q.text(q.name(v.trait)),
        else => @tagName(k),
    };
}

// Expanded bodies have no source-byte throughput. Report the outer call site
// without counting the invocation once per generated definition.
fn excerpt(a: A, c: *const rust.names.Crate, indexes: []?[]Index, place: defs.Place, fallback: Example) !Example {
    var p = place;
    for (0..256) |_| {
        const i = @backingInt(p.buffer);
        const src = &c.sources()[i];
        if (src.from == .call) {
            p = src.from.call;
            continue;
        }
        const starts = src.tokens.starts orelse return fallback;
        const bytes = c.data.items[i].src;
        const token = @backingInt(src.tree.token(p.node));
        if (token >= starts.len or starts[token] >= bytes.len) return fallback;
        const at = starts[token];
        if (indexes[i] == null) indexes[i] = try positions(a, src, bytes);
        const start = at -| 72;
        const prefix = bytes[start..at];
        const begin = if (std.mem.lastIndexOfScalar(u8, prefix, '\n')) |j| start + j + 1 else start;
        const line = bytes[begin..@min(bytes.len, @as(usize, begin) + 180)];
        const text = std.mem.trim(u8, line[0 .. std.mem.indexOfScalar(u8, line, '\n') orelse line.len], " \t\r");
        if (text.len == 0) return fallback;
        return .{ .path = src.from.file, .line = indexes[i].?[token].line, .text = text };
    }
    return error.ExpansionTraceDepth;
}

fn example(a: A, c: *const rust.names.Crate, indexes: []?[]Index, p: defs.Place) !Example {
    const i = @backingInt(p.buffer);
    const src = &c.sources()[i];
    if (src.from != .file or src.tokens.starts == null or src.tree.errors.items.len != 0) return .{};
    const bytes = c.data.items[i].src;
    if (indexes[i] == null) indexes[i] = try positions(a, src, bytes);
    const pos = indexes[i].?;
    const tr = &src.tree;
    const first = @backingInt(tr.token(p.node));
    const open = @backingInt(tr.token(tr.as(.item_fn, p.node).body));
    if (first > open or open >= pos.len) return .{};
    const close = pos[open].close;
    if (close <= open) return .{};
    const starts = src.tokens.starts.?;
    return .{ .path = src.from.file, .line = pos[first].line, .text = bytes[starts[first] .. starts[close] + 1], .lines = pos[close].line - pos[first].line + 1, .calls = pos[close].calls != pos[open].calls };
}

pub fn score(s: *rust.session.Session, db: *DB, keep: A, scratch: A, targets: []const ?*names.Result, flow: bool) !void {
    var q = db.worker(s.a, 0);
    q.query_scratch = scratch;
    var cache: Cache = .{};
    const local = try scratch.create(ty.Types.Local);
    defer scratch.destroy(local);
    try local.init(scratch);
    defer local.deinit();
    const ts: ty.Types = .{ .global = db.types.global, .local = local };
    var arena = std.heap.ArenaAllocator.init(scratch);
    defer arena.deinit();
    for (targets, db.crates) |target, root| {
        const r = target orelse continue;
        q.current = root.options.id;
        var files = std.heap.ArenaAllocator.init(scratch);
        defer files.deinit();
        const indexes = try files.allocator().alloc(?[]Index, root.sources().len);
        @memset(indexes, null);
        for (root.rows.items(.kind), 0..) |kind, i| {
            if (kind != .fn_ and kind != .assoc_fn and kind != .const_ and kind != .assoc_const and kind != .static) continue;
            const d = try rust.ids.Def.init(root.options.id, @intCast(i));
            const p = root.row(d).place;
            const is_fn = kind == .fn_ or kind == .assoc_fn;
            switch (root.ast(p.buffer).get(p.node)) {
                .item_fn => |x| if (x.body == .none) continue,
                inline .item_const, .item_static => |x| if (x.value == .none) continue,
                else => {
                    try r.count(keep, "unexpected body origin");
                    try r.bodies.note(keep, "unexpected body origin", .{});
                    continue;
                },
            }
            const x = if (is_fn) try example(files.allocator(), root, indexes, p) else Example{ .text = root.text(q.name(d)), .path = root.options.file };
            if (is_fn) {
                r.bodies.functions += 1;
                r.bodies.no_call += @intFromBool(!x.calls);
            } else r.bodies.initializers += 1;
            if (flow) r.flow.known += 1;
            _ = arena.reset(.{ .retain_with_limit = 1 << 20 });
            const prior = q.faults.items.len;
            const typed = r.flow.typed;
            var fault: ?rust.typed.Fault = null;
            const reason = one(&fault, arena.allocator(), ts, &q, root, d, &cache, r, x, is_fn, flow) catch |err| switch (err) {
                error.OutOfMemory => return error.OutOfMemory,
                else => if (q.faults.items.len > prior) q.faults.items[prior].reason else @errorName(err),
            };
            if (reason) |key| {
                try r.count(keep, key);
                if (r.flow.typed != typed) {
                    try r.flow.note(keep, key);
                } else {
                    var sample = if (fault) |f| try excerpt(files.allocator(), root, indexes, f.origin.place, x) else if (x.line != 0) x else try excerpt(files.allocator(), root, indexes, p, x);
                    if (fault) |f| {
                        if (f.a != ty.Term.err) sample.left = label(ts, &q, f.a);
                        if (sample.left.len != 0 and f.b != ty.Term.err) sample.right = label(ts, &q, f.b);
                    }
                    try r.bodies.note(keep, key, sample);
                }
            }
        }
    }
}

fn one(fault: *?rust.typed.Fault, a: A, ts: ty.Types, q: *DB.Worker, root: *const rust.names.Crate, d: rust.ids.Def, cache: *Cache, r: *names.Result, x: Example, is_fn: bool, flow: bool) !?Str {
    const start = now();
    var h: rust.hir.Body = undefined;
    const t = blk: {
        defer r.bodies.ns += now() - start;
        h = try body.lower(a, root, d, root.symbols);
        break :blk try body.checkCached(a, ts, q, &h, root.options.edition, cache);
    };
    if (t.faults.len != 0) {
        fault.* = t.faults[0];
        return @tagName(t.faults[0].code);
    }
    if (is_fn) {
        r.bodies.checked += 1;
        r.bodies.checked_no_call += @intFromBool(!x.calls);
        if (x.text.len != 0) {
            r.bodies.success_ns += now() - start;
            r.bodies.bytes += x.text.len;
            r.bodies.lines += x.lines;
        }
    } else r.bodies.initialized += 1;
    if (flow) return r.flow.lower(a, ts, q, d, &h, &t);
    return null;
}

pub fn run(a: A, io: std.Io, roots: []const Str, opts: ladder.Options, w: *std.Io.Writer) !u8 {
    if (opts.all_files or opts.oracle) return error.BodiesRequirePackageRoots;
    return names.runStage(a, io, roots, opts.top, opts.names_root, opts.jobs, opts.unlocked, .bodies, opts.failures, w);
}

test "rust.body rust.session body and flow measurements share one database and separate diagnostics" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const Source = struct {
        fn read(_: A, _: Str) !Str {
            return
            \\fn id(x: u8) -> u8 { x }
            \\fn bad() -> bool {
            \\    42u8
            \\}
            ;
        }
    };
    var session = try rust.session.Session.init(a, &.{});
    _ = try session.add(.{
        .symbols = session.symbols,
        .id = @fromBackingInt(0),
        .name = "sample",
        .file = "lib.rs",
        .read = Source.read,
        .edition = .rust2021,
    });
    var db = try session.queries(1);
    var worker = db.worker(a, 0);
    try worker.buildIndex();
    var r: names.Result = .{};
    try score(&session, &db, a, t.allocator, &.{&r}, true);
    try t.expectEqual(2, r.bodies.total());
    try t.expectEqual(1, r.bodies.done());
    try t.expectEqual(1, r.bodies.faults.count());
    const sample = r.bodies.snippets.get("mismatched_types") orelse return error.MissingSample;
    try t.expectEqual(3, sample.line);
    try t.expectEqualStrings("42u8", sample.text);
    try t.expectEqualStrings("u8", sample.left);
    try t.expectEqualStrings("bool", sample.right);
    try t.expectEqual(2, r.flow.total());
    try t.expectEqual(1, r.flow.done());
    try t.expectEqual(0, r.flow.faults.count());
}
