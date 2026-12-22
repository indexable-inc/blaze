const std = @import("std");
const ty = @import("../rust/types/ty.zig");
const defs = @import("../rust/names/defs.zig");
const body = @import("../rust/body/mod.zig");
const now = @import("../accel/platform.zig").now;
const A = std.mem.Allocator;
const ladder = @import("mod.zig");
const Meter = @import("meter.zig").Meter;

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
    instructions: u64 = 0,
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

    fn record(self: *Counts, keep: A, d: rust.ids.Def, reason: Str, x: Example) !void {
        const line = x.text[0 .. std.mem.indexOfScalar(u8, x.text, '\n') orelse x.text.len];
        try self.every.append(keep, try std.fmt.allocPrint(keep, "{x:0>12} {s} {s}:{d}: {s} [{s} / {s}]", .{ d.raw(), reason, x.path, x.line, line, x.left, x.right }));
    }

    fn note(self: *Counts, keep: A, reason: Str, x: Example) !void {
        return self.noteMany(keep, reason, 1, x);
    }

    fn noteMany(self: *Counts, keep: A, reason: Str, n: usize, x: Example) !void {
        const key = if (self.faults.getIndex(reason)) |i| blk: {
            self.faults.values()[i] += n;
            break :blk self.faults.keys()[i];
        } else blk: {
            const copy = try keep.dupe(u8, reason);
            try self.faults.put(keep, copy, n);
            break :blk copy;
        };
        if (x.text.len == 0) return;
        if (self.snippets.get(key)) |old| {
            if (x.line == 0 or (old.line != 0 and !x.shorter(old))) return;
        }
        try self.snippets.put(keep, key, .{ .path = try keep.dupe(u8, x.path), .line = x.line, .left = try keep.dupe(u8, x.left), .right = try keep.dupe(u8, x.right), .text = try keep.dupe(u8, x.text[0..@min(x.text.len, 180)]) });
    }

    pub fn add(self: *Counts, other: Counts) void {
        inline for (.{ "functions", "checked", "no_call", "initializers", "initialized", "checked_no_call", "bytes", "lines", "ns", "instructions", "success_ns" }) |f| @field(self, f) += @field(other, f);
    }

    pub fn join(self: *Counts, keep: A, part: *const Counts) !void {
        self.add(part.*);
        for (part.faults.keys(), part.faults.values()) |key, n| try self.noteMany(keep, key, n, part.snippets.get(key) orelse .{});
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
const Fault = body.stored.Checked.Fault;
const Team = @import("team.zig").Team;
const Keys = @import("keys.zig").Keys;
const ledger = @import("ledger.zig");
pub const Example = struct {
    offset: u32 = 0,
    path: Str = "",
    line: u32 = 0,
    text: Str = "",
    lines: u32 = 0,
    calls: bool = true,
    left: Str = "",
    right: Str = "",

    // A total order, so that the choice does not depend on which lane came first.
    fn shorter(x: Example, y: Example) bool {
        if (x.text.len != y.text.len) return x.text.len < y.text.len;
        if (x.line != y.line) return x.line < y.line;
        return std.mem.lessThan(u8, x.path, y.path);
    }
};

// Expanded bodies have no source-byte throughput. Report the outer call site
// without counting the invocation once per generated definition.
pub fn excerpt(c: *const rust.names.Crate, place: defs.Place, first: ?u32, fallback: Example) !Example {
    return excerptAt(c, place, first, fallback, true);
}

pub fn excerptAt(c: *const rust.names.Crate, place: defs.Place, first: ?u32, fallback: Example, line_number: bool) !Example {
    var p = place;
    var explicit = first;
    for (0..256) |_| {
        const i = @backingInt(p.buffer);
        if (i >= c.sources().len) return fallback;
        const src = &c.sources()[i];
        if (src.from == .call) {
            explicit = null;
            p = src.from.call;
            continue;
        }
        const starts = src.tokens.starts orelse return fallback;
        const bytes = c.data.items[i].src;
        const token = explicit orelse if (p.node != .none) @backingInt(src.tree.token(p.node)) else return fallback;
        if (token >= starts.len or starts[token] >= bytes.len) return fallback;
        const at = starts[token];
        // Start at the line, unless a generated file has it all on one.
        const start = at -| 72;
        const begin = if (std.mem.lastIndexOfScalar(u8, bytes[start..at], '\n')) |j| start + j + 1 else start;
        const line = bytes[begin..@min(bytes.len, @as(usize, begin) + 180)];
        const text = std.mem.trim(u8, line[0 .. std.mem.indexOfScalar(u8, line, '\n') orelse line.len], " \t\r");
        if (text.len == 0) return fallback;
        return .{ .path = src.from.file, .offset = at, .line = if (line_number) @intCast(1 + std.mem.countScalar(u8, bytes[0..at], '\n')) else 0, .text = text };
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

const Target = struct { def: rust.ids.Def, x: Example, is_fn: bool };

/// What one core owns while it checks bodies.
const Lane = struct {
    q: DB.Worker,
    /// Query answers outlive the lane, in the session's arena.
    answers: std.heap.ArenaAllocator,
    scratch: std.heap.ArenaAllocator,
    notes: std.heap.ArenaAllocator,
    local: ty.Types.Local = undefined,
    cache: Cache = .{},
    results: []names.Result,
    failed: ?anyerror = null,

    fn check(lanes: *Shared, lane: usize, i: usize) void {
        const l = &lanes.lanes[lane];
        if (l.failed == null) l.body(lanes.db, lanes.targets[i], lanes.flow, lanes.keys) catch |err| {
            l.failed = err;
        };
    }

    fn body(l: *Lane, db: *DB, target: Target, flow: bool, keys: *Keys) !void {
        const keep = l.notes.allocator();
        const root = db.crates[target.def.crate];
        const r = &l.results[target.def.crate];
        l.q.current = root.options.id;
        _ = l.scratch.reset(.{ .retain_with_limit = 1 << 20 });
        const prior = l.q.faults.items.len;
        const typed = r.flow.typed;
        const ts: ty.Types = .{ .global = db.types.global, .local = &l.local };
        var fault: ?Fault = null;
        var mark: ledger.Mark = .wrong;
        const reason = one(&fault, l.scratch.allocator(), ts, &l.q, target.def, &l.cache, r, target.x, target.is_fn, flow) catch |err| switch (err) {
            error.OutOfMemory => return err,
            // Without a fault of its own, the query met something that was refused before.
            error.Reported, error.Cycle => if (l.q.faults.items.len > prior) blk: {
                mark = .of(l.q.faults.items[prior].state);
                break :blk l.q.faults.items[prior].reason;
            } else blk: {
                mark = .blocked;
                break :blk "uses a refused item";
            },
            else => blk: {
                mark = .of(.of(err));
                break :blk @errorName(err);
            },
        } orelse {
            if (r.checking) return;
            try r.rows.ok.getPtr(.bodies).append(keep, keys.get(target.def));
            if (flow) try r.rows.ok.getPtr(.flow).append(keep, keys.get(target.def));
            return;
        };
        if (fault) |f| mark = .of(f.code.state());
        if (r.checking) {
            if (mark != .wrong or (fault == null and r.flow.fault == null)) r.incomplete = true;
            const origin = if (fault) |f| f.origin else if (r.flow.fault) |f| f.origin else null;
            r.flow.fault = null;
            try r.countAt(keep, reason, root, if (origin) |o| o.place else root.row(target.def).place, if (origin) |o| @backingInt(o.token) else null);
            return;
        }
        try r.count(keep, reason);
        const flowed = r.flow.typed != typed;
        const origin = if (fault) |f| f.origin else if (r.flow.fault) |f| f.origin else null;
        r.flow.fault = null;
        var row = try keys.row(keep, target.def, if (flowed) .flow else .bodies, mark, reason, if (origin) |o| .{ .place = o.place, .token = @backingInt(o.token) } else null);
        if (flowed) {
            try r.rows.ok.getPtr(.bodies).append(keep, row.key);
            try r.rows.bad.append(keep, row);
            return;
        }
        const place = root.row(target.def).place;
        var sample = if (fault) |f| try excerpt(root, f.origin.place, null, target.x) else if (target.x.line != 0) target.x else try excerpt(root, place, null, target.x);
        if (fault) |f| {
            sample.left = f.left;
            if (f.left.len != 0) sample.right = f.right;
        }
        try r.bodies.note(keep, reason, sample);
        if (sample.left.len != 0) row.detail = try std.fmt.allocPrint(keep, "{s} [{s} / {s}]", .{ row.detail, sample.left, sample.right });
        try r.rows.bad.append(keep, row);
    }
};
const Shared = struct { db: *DB, lanes: []Lane, targets: []const Target, flow: bool, keys: *Keys };

pub fn score(s: *rust.session.Session, db: *DB, keep: A, backing: A, results: []const ?*names.Result, flow: bool, team: Team, keys: *Keys) !void {
    var files = std.heap.ArenaAllocator.init(backing);
    defer files.deinit();
    var targets: std.ArrayList(Target) = .empty;
    var namer = db.worker(s.a, 0);
    for (results, db.crates) |result, root| {
        const r = result orelse continue;
        const indexes = try files.allocator().alloc(?[]Index, root.sources().len);
        @memset(indexes, null);
        for (root.rows.items(.kind), 0..) |kind, i| {
            const d = try rust.ids.Def.init(root.options.id, @intCast(i));
            const default = kind == .anon_const and root.row(root.row(d).parent).kind == .field;
            if (kind != .fn_ and kind != .assoc_fn and kind != .const_ and kind != .assoc_const and kind != .static and !default) continue;
            const p = root.row(d).place;
            const is_fn = kind == .fn_ or kind == .assoc_fn;
            if (!default) switch (root.ast(p.buffer).get(p.node)) {
                .item_fn => |x| if (x.body == .none) continue,
                inline .item_const, .item_static => |x| if (x.value == .none) continue,
                else => {
                    try r.count(keep, "unexpected body origin");
                    if (!r.checking) try r.rows.bad.append(keep, try keys.row(keep, d, .bodies, .wrong, "unexpected body origin", null));
                    continue;
                },
            };
            const x = if (is_fn) try example(files.allocator(), root, indexes, p) else Example{ .text = root.text(namer.name(d)), .path = root.options.file };
            if (is_fn) {
                r.bodies.functions += 1;
                r.bodies.no_call += @intFromBool(!x.calls);
            } else r.bodies.initializers += 1;
            if (flow) r.flow.known += 1;
            try targets.append(files.allocator(), .{ .def = d, .x = x, .is_fn = is_fn });
        }
    }
    const lanes = try files.allocator().alloc(Lane, team.size());
    var ready: usize = 0;
    defer for (lanes[0..ready]) |*l| {
        body.stored.release(&l.q);
        l.local.deinit();
        l.scratch.deinit();
        l.notes.deinit();
    };
    for (lanes, 0..) |*l, i| {
        l.* = .{
            .q = undefined,
            .answers = .init(s.a),
            .scratch = .init(backing),
            .notes = .init(backing),
            .results = try files.allocator().alloc(names.Result, results.len),
        };
        @memset(l.results, .{});
        for (results, l.results) |target, *part| if (target) |r| {
            part.checking = r.checking;
        };
        l.q = db.worker(l.answers.allocator(), @intCast(i));
        l.q.query_scratch = backing;
        try l.local.init(backing);
        ready += 1;
    }
    var shared: Shared = .{ .db = db, .lanes = lanes, .targets = targets.items, .flow = flow, .keys = keys };
    team.each(targets.items.len, &shared, Lane.check);
    for (lanes) |*l| {
        if (l.failed) |err| return err;
        for (results, l.results) |result, *part| if (result) |r| try r.join(keep, part);
    }
}

fn one(fault: *?Fault, a: A, ts: ty.Types, q: *DB.Worker, d: rust.ids.Def, cache: *Cache, r: *names.Result, x: Example, is_fn: bool, flow: bool) !?Str {
    const start = now();
    const prior = q.faults.items.len;
    const found = blk: {
        const meter = Meter.start(.thread);
        defer {
            r.bodies.ns += now() - start;
            r.bodies.instructions += meter.spent();
        }
        // Cheap when something else needed this body first.
        break :blk try body.stored.checked(q, d);
    };
    const checked = switch (found.*) {
        .body => |*b| b,
        .fault => |f| {
            fault.* = f;
            return @tagName(f.code);
        },
        .refused => |x| {
            try x.recall(q, prior);
            return x.err;
        },
    };
    if (is_fn) {
        r.bodies.checked += 1;
        r.bodies.checked_no_call += @intFromBool(!x.calls);
        if (x.text.len != 0) {
            r.bodies.success_ns += now() - start;
            r.bodies.bytes += x.text.len;
            r.bodies.lines += x.lines;
        }
    } else r.bodies.initialized += 1;
    if (flow) return r.flow.lower(a, ts, q, cache, d, &checked.h, &checked.t);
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
    var keys = try Keys.init(a, db.crates, &.{});
    try keys.make(0);
    try score(&session, &db, a, t.allocator, &.{&r}, true, .{}, &keys);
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
    try t.expectEqual(1, r.rows.bad.items.len);
    try t.expectEqualDeep(ledger.Row{ .key = keys.made[0].?[2], .rung = .bodies, .mark = .wrong, .path = "sample::bad", .reason = "mismatched_types", .file = "lib.rs", .line = 3, .detail = "42u8 [u8 / bool]" }, r.rows.bad.items[0]);
}

test "rust.body rust.mono scores, closures and instances check each body once" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const Source = struct {
        fn read(_: A, _: Str) !Str {
            return
            \\#![no_core]
            \\#[lang="sized"] trait Sized {}
            \\#[lang="copy"] trait Copy {} impl Copy for i32 {}
            \\const N: usize = 2;
            \\fn pair(x: i32) -> [i32; N] { [x, x] }
            \\fn id<T>(x: T) -> T { x }
            \\fn capture(y: i32) -> i32 { let f = move || y; y }
            \\fn first() -> i32 { id(1); id(2) }
            \\fn second() -> bool { first(); id(true) }
            ;
        }
    };
    var session = try rust.session.Session.init(a, &.{});
    const root = try session.add(.{ .symbols = session.symbols, .id = @fromBackingInt(0), .name = "sample", .file = "lib.rs", .read = Source.read, .edition = .rust2021 });
    try t.expectEqual(0, root.faults().len);
    var db = try session.queries(1);
    var worker = db.worker(a, 0);
    try worker.buildIndex();
    var r: names.Result = .{};
    var keys = try Keys.init(a, db.crates, &.{});
    try keys.make(0);
    try score(&session, &db, a, t.allocator, &.{&r}, true, .{}, &keys);
    errdefer for (r.rows.bad.items) |row| std.debug.print("{s}: {s}\n", .{ row.path, row.reason });
    try t.expectEqual(6, r.bodies.done());
    var asked: usize = 0;
    for (0..root.rows.len) |i| {
        const d = try rust.ids.Def.init(root.options.id, @intCast(i));
        if (worker.kind(d) == .fn_) asked += (try worker.closures(d)).len;
    }
    try t.expectEqual(1, asked);
    var out: rust.mono.Product = .{};
    var coverage: rust.mono.Coverage = .{ .root = root.options.id };
    try rust.mono.fromDatabase(a, &db, root, null, &out, .{ .backing = t.allocator, .coverage = &coverage });
    try t.expect(coverage.done.items.len != 0);
    for (db.checks, 0..) |*n, i| {
        const d = try rust.ids.Def.init(root.options.id, @intCast(i));
        errdefer std.debug.print("{t} {d}\n", .{ worker.kind(d), i });
        // Only a constant that something needs is checked.
        if (worker.kind(d) == .anon_const and n.load(.monotonic) == 0) continue;
        const expected: u32 = switch (worker.kind(d)) {
            .fn_, .const_, .anon_const => 1,
            else => 0,
        };
        try t.expectEqual(expected, n.load(.monotonic));
    }
}
