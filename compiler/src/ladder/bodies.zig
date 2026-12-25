const std = @import("std");
const ty = @import("../rust/types/ty.zig");
const defs = @import("../rust/names/defs.zig");
const body = @import("../rust/body/mod.zig");
const A = std.mem.Allocator;
const ladder = @import("mod.zig");
const ArrayList = std.ArrayList;
const Io = std.Io;
const debug = std.debug;
const heap = std.heap;
const mem = std.mem;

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

    pub fn examples(self: *const Counts, w: *Io.Writer) !void {
        for (self.snippets.keys(), self.snippets.values()) |key, x| {
            try w.print("    {s} {s}:{d}: {s}", .{ key, x.path, x.line, x.text });
            if (x.left.len != 0) try w.print(" [{s}", .{x.left});
            if (x.right.len != 0) try w.print(" / {s}", .{x.right});
            if (x.left.len != 0) try w.writeByte(']');
            try w.writeByte('\n');
        }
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
        try self.snippets.put(keep, key, .{
            .path = try keep.dupe(u8, x.path),
            .line = x.line,
            .left = try keep.dupe(u8, x.left),
            .right = try keep.dupe(u8, x.right),
            .text = try keep.dupe(u8, x.text[0..@min(x.text.len, 180)]),
        });
    }

    pub fn add(self: *Counts, other: Counts) void {
        inline for (.{
            "functions",       "checked", "no_call", "initializers", "initialized",
            "checked_no_call", "bytes",   "lines",   "ns",           "instructions",
            "success_ns",
        }) |f| {
            @field(self, f) += @field(other, f);
        }
    }

    pub fn join(self: *Counts, keep: A, part: *const Counts) !void {
        self.add(part.*);
        for (part.faults.keys(), part.faults.values()) |key, n| {
            try self.noteMany(keep, key, n, part.snippets.get(key) orelse .{});
        }
    }

    pub fn print(self: Counts, w: *Io.Writer, wall: u64, threads: usize) !void {
        try w.print("bodies: {d}/{d} known functions checked, {d}/{d} without explicit calls\n", .{
            self.checked,
            self.functions,
            self.checked_no_call,
            self.no_call,
        });
        try w.print("{d}/{d} named constant and static initializers checked\n", .{
            self.initialized,
            self.initializers,
        });
        try w.print(
            "wall {d:.1} ms on {d} threads; per core on checked functions including signature queries: {d:.2} MB/s, {d:.3} M lines/s ({d} bytes, {d} lines)\n",
            .{
                @as(f64, @floatFromInt(wall)) / 1e6,      threads,
                ladder.rate(self.bytes, self.success_ns), ladder.rate(self.lines, self.success_ns),
                self.bytes,                               self.lines,
            },
        );
    }
};

// Prefix data makes the measurement independent of the size and nesting
// of earlier bodies in the same file.
const Index = struct {
    line: u32,
    calls: u32,
    close: u32 = 0,
};

fn positions(a: A, src: *const defs.Source, text: *const @import("../rust/names/text.zig").Text) ![]Index {
    const starts = src.tokens.starts.?;
    const pos = try a.alloc(Index, starts.len());
    var braces: ArrayList(u32) = .empty;
    var line: u32 = 1;
    for (src.tokens.tags, 0..) |tag, i| {
        while (line < text.lines.len and text.lines[line] <= starts.at(i)) line += 1;
        pos[i] = .{ .line = line, .calls = 0 };
        switch (tag) {
            .l_brace => try braces.append(a, @intCast(i)),
            .r_brace => pos[braces.pop() orelse return error.UnpairedBodyBrace].close = @intCast(i),
            else => {},
        }
    }
    for (0..src.tree.len()) |i| {
        const n: @import("../rust/syntax/tree.zig").Index = @fromBackingInt(@as(u32, @intCast(i)));
        switch (src.tree.tag(n)) {
            .expr_call, .expr_method => pos[@backingInt(src.tree.token(n))].calls += 1,
            else => {},
        }
    }
    var calls: u32 = 0;
    for (pos) |*p| {
        calls += p.calls;
        p.calls = calls;
    }
    return pos;
}

const rust = @import("../rust/mod.zig");
const names = @import("names.zig");
const texts = @import("texts.zig");
const Str = []const u8;
const Cache = @import("../rust/types/solve/root.zig").Cache;
const DB = rust.session.Database;
const Fault = rust.body.stored.Checked.Fault;
const Team = @import("../fast/team.zig").Team;
const Keys = @import("keys.zig").Keys;
const Spent = @import("keys.zig").Spent;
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
        return mem.lessThan(u8, x.path, y.path);
    }
};

pub fn excerpt(c: *const rust.names.Crate, place: defs.Place, first: ?u32, fallback: Example) !Example {
    return excerptAt(c, place, first, fallback, true);
}

pub fn excerptAt(
    c: *const rust.names.Crate,
    place: defs.Place,
    first: ?u32,
    fallback: Example,
    line_number: bool,
) !Example {
    const at = try c.find(place, first) orelse return fallback;
    // Start at the line, unless a generated file has it all on one.
    const begin = @max(at.offset -| 72, at.text.lines[at.line() - 1]);
    const bytes = try texts.of(at.text);
    const line = bytes[begin..@min(bytes.len, @as(usize, begin) + 180)];
    const text = mem.trim(u8, line[0 .. mem.indexOfScalar(u8, line, '\n') orelse line.len], " \t\r");
    if (text.len == 0) return fallback;
    return .{ .path = at.file, .offset = at.offset, .line = if (line_number) at.line() else 0, .text = text };
}

fn example(a: A, c: *const rust.names.Crate, indexes: []?[]Index, p: defs.Place) !Example {
    const i = @backingInt(p.buffer);
    const src = &c.sources()[i];
    if (src.from != .file or src.tokens.starts == null or src.tree.faults().len != 0) return .{};
    const text = c.texts.getPtr(p.buffer).?;
    if (indexes[i] == null) indexes[i] = try positions(a, src, text);
    const pos = indexes[i].?;
    const tr = &src.tree;
    const first = @backingInt(tr.token(p.node));
    const open = @backingInt(tr.token(tr.as(.item_fn, p.node).body));
    if (first > open or open >= pos.len) return .{};
    const close = pos[open].close;
    if (close <= open) return .{};
    const starts = src.tokens.starts.?;
    return .{
        .path = src.from.file,
        .line = pos[first].line,
        .text = (try texts.of(text))[starts.at(first) .. starts.at(close) + 1],
        .lines = pos[close].line - pos[first].line + 1,
        .calls = pos[close].calls != pos[open].calls,
    };
}

const Target = struct { def: rust.ids.Def, x: Example, is_fn: bool };

/// What one core owns while it checks bodies.
const Lane = struct {
    q: DB.Worker,
    /// Query answers outlive the lane, in the session's arena.
    answers: heap.ArenaAllocator,
    scratch: heap.ArenaAllocator,
    notes: heap.ArenaAllocator,
    local: ty.Types.Local = undefined,
    cache: Cache = .{},
    results: []names.Result,
    spent: ArrayList(Spent) = .empty,
    failed: ?anyerror = null,

    fn check(lanes: *Shared, lane: usize, i: usize) void {
        const l = &lanes.lanes[lane];
        if (l.failed == null) l.body(lanes.db, lanes.targets[i], lanes.depth, lanes.keys) catch |err| {
            l.failed = err;
        };
    }

    fn body(l: *Lane, db: *DB, target: Target, depth: rust.check.Depth, keys: *Keys) !void {
        const flow = depth != .types;
        const keep = l.notes.allocator();
        const root = db.crates.unkept[target.def.crate];
        const r = &l.results[target.def.crate];
        l.q.current = root.options.id;
        _ = l.scratch.reset(.{ .retain_with_limit = @import("../fast/arena.zig").scratch_kept });
        l.q.why = null;
        const typed = r.flow.typed;
        const paid = r.bodies.instructions + r.flow.instructions;
        defer l.spent.appendAssumeCapacity(.{
            .def = target.def,
            .rung = .bodies,
            .instructions = r.bodies.instructions + r.flow.instructions - paid,
        });
        try l.spent.ensureUnusedCapacity(keep, 1);
        const ts: ty.Types = .{ .global = db.types.global, .local = &l.local };
        var fault: ?Fault = null;
        var mark: ledger.Mark = .wrong;
        var refused: ?rust.ids.Def = null;
        const reason = one(
            &fault,
            l.scratch.allocator(),
            ts,
            &l.q,
            target.def,
            &l.cache,
            r,
            target.x,
            target.is_fn,
            depth,
        ) catch |err| switch (err) {
            error.OutOfMemory => return err,
            // Which body meets an item's fault first is chance, so all that need the item have the same row.
            // It is no `.blocked` row, because a score need not measure the items themselves.
            error.Reported, error.Cycle => blk: {
                const why = l.q.behind(err);
                mark = if (why) |f| .of(f.state) else .blocked;
                refused = if (why) |f| f.def else null;
                break :blk try keys.waits(l.scratch.allocator(), why);
            },
            else => blk: {
                mark = .of(.of(err));
                break :blk @errorName(err);
            },
        } orelse {
            try r.rows.ok.getPtr(.bodies).append(keep, keys.get(target.def));
            if (flow) try r.rows.ok.getPtr(.flow).append(keep, keys.get(target.def));
            return;
        };
        if (fault) |f| mark = .of(f.code.state());
        try r.count(keep, reason);
        const flowed = r.flow.typed != typed;
        const origin = if (fault) |f| f.origin else if (r.flow.fault) |f| f.origin else null;
        r.flow.fault = null;
        var row = try keys.row(
            keep,
            target.def,
            if (flowed) .flow else .bodies,
            mark,
            reason,
            if (origin) |o| .{ .place = o.place, .token = @backingInt(o.token) } else null,
        );
        if (flowed) {
            try r.rows.ok.getPtr(.bodies).append(keep, row.key);
            try r.rows.bad.append(keep, row);
            return;
        }
        if (refused) |d| {
            if (d != target.def and d.crate < db.crates.unkept.len) {
                row.detail = try std.fmt.allocPrint(keep, "{s} [waits for {s}]", .{
                    row.detail,
                    try keys.path(l.scratch.allocator(), d),
                });
            }
        }
        const place = root.row(target.def).place;
        var sample = if (fault) |f|
            try excerpt(root, f.origin.place, null, target.x)
        else if (target.x.line != 0)
            target.x
        else
            try excerpt(root, place, null, target.x);
        if (fault) |f| {
            sample.left = f.left;
            if (f.left.len != 0) sample.right = f.right;
        }
        try r.bodies.note(keep, reason, sample);
        if (sample.left.len != 0) {
            row.detail = try std.fmt.allocPrint(keep, "{s} [{s} / {s}]", .{ row.detail, sample.left, sample.right });
        }
        try r.rows.bad.append(keep, row);
    }
};
const Shared = struct { db: *DB, lanes: []Lane, targets: []const Target, depth: rust.check.Depth, keys: *Keys };

pub fn score(
    s: *rust.session.Session,
    db: *DB,
    keep: A,
    backing: A,
    results: []const ?*names.Result,
    depth: rust.check.Depth,
    team: Team,
    keys: *Keys,
) !void {
    const flow = depth != .types;
    var files = heap.ArenaAllocator.init(backing);
    defer files.deinit();
    var targets: ArrayList(Target) = .empty;
    var namer = db.worker(s.a, 0);
    for (results, db.crates.unkept) |result, root| {
        const r = result orelse continue;
        // Each body goes through both, and the last names what to run alone.
        r.enter(if (flow) .flow else .bodies);
        const indexes = try files.allocator().alloc(?[]Index, root.sources().len);
        @memset(indexes, null);
        for (root.rows.items(.kind), 0..) |kind, i| {
            const d = try rust.ids.Def.init(root.options.id, @intCast(i));
            if (!rust.check.hasBody(root, d, kind)) continue;
            const p = root.row(d).place;
            const is_fn = kind == .fn_ or kind == .assoc_fn;
            const x = if (is_fn)
                try example(files.allocator(), root, indexes, p)
            else
                Example{ .text = root.text(namer.name(d)), .path = root.options.file };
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
        rust.body.stored.release(&l.q);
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
        l.q = db.worker(l.answers.allocator(), @intCast(i));
        l.q.query_scratch = backing;
        l.cache.wide = try .create(files.allocator());
        try l.local.init(backing);
        ready += 1;
    }
    var shared: Shared = .{ .db = db, .lanes = lanes, .targets = targets.items, .depth = depth, .keys = keys };
    team.each(targets.items.len, &shared, Lane.check);
    for (lanes) |*l| {
        if (l.failed) |err| return err;
        for (results, l.results) |result, *part| if (result) |r| try r.join(keep, part);
    }
    // Cheap enough to always do, and only a score keeps it.
    var spent: ArrayList(Spent) = .empty;
    for (results, 0..) |result, i| {
        if (result) |r| {
            spent.clearRetainingCapacity();
            for (lanes) |*l| {
                for (l.spent.items) |unit| if (unit.def.crate == i) try spent.append(files.allocator(), unit);
            }
            try keys.dearest(keep, files.allocator(), &r.costs, spent.items);
        }
    }
}

fn one(
    fault: *?Fault,
    a: A,
    ts: ty.Types,
    q: *DB.Worker,
    d: rust.ids.Def,
    cache: *Cache,
    r: *names.Result,
    x: Example,
    is_fn: bool,
    depth: rust.check.Depth,
) !?Str {
    const flow = depth != .types;
    var cost: rust.check.Cost = .{};
    defer {
        r.bodies.ns += cost.body_ns;
        r.flow.ns += cost.flow_ns;
        r.bodies.instructions += cost.body_instructions;
        r.flow.instructions += cost.flow_instructions;
        if (cost.typed) {
            if (is_fn) {
                r.bodies.checked += 1;
                r.bodies.checked_no_call += @intFromBool(!x.calls);
                if (x.text.len != 0) {
                    r.bodies.success_ns += cost.body_ns;
                    r.bodies.bytes += x.text.len;
                    r.bodies.lines += x.lines;
                }
            } else r.bodies.initialized += 1;
            if (flow) r.flow.typed += 1;
        }
    }
    switch (try rust.check.body(a, ts, q, cache, d, depth, &cost)) {
        .ok => {},
        .typed => |fs| {
            fault.* = fs[0];
            return @tagName(fs[0].code);
        },
        .flow => |f| {
            r.flow.fault = f;
            return @tagName(f.code);
        },
    }
    if (flow) {
        r.flow.success_ns += cost.flow_ns;
        r.flow.nodes += cost.nodes;
        r.flow.lowered += 1;
    }
    return null;
}

pub fn run(a: A, io: Io, roots: []const Str, opts: ladder.Options, w: *Io.Writer) !u8 {
    if (opts.all_files or opts.oracle) return error.BodiesRequirePackageRoots;
    return names.runStage(a, io, roots, opts, .bodies, w);
}

test "rust.body rust.session body and flow measurements share one database and separate diagnostics" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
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
    var keys = try Keys.init(a, db.crates.unkept, &.{});
    try keys.make(0);
    try score(&session, &db, a, t.allocator, &.{&r}, .flow, .{}, &keys);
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
    try t.expectEqualDeep(
        ledger.Row{
            .key = keys.made[0].?[2],
            .rung = .bodies,
            .mark = .wrong,
            .path = "sample::bad",
            .reason = "mismatched_types",
            .file = "lib.rs",
            .line = 3,
            .detail = "42u8 [u8 / bool]",
        },
        r.rows.bad.items[0],
    );
}

test "rust.body rust.session a row that waits for a refused item says why" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const Source = struct {
        fn read(_: A, file: Str) !Str {
            if (mem.eql(u8, file, "library")) return
            \\#![no_core]
            \\#[lang="sized"] pub trait Sized {}
            \\pub struct G<T> { pub x: T }
            \\pub struct Low { pub x: G }
            ;
            return
            \\#![no_core] use library::{G, Low};
            \\pub struct Unnamed { x: Missing }
            \\pub struct Own { x: G<i32, i32, i32> }
            \\pub fn first(w: Own) { w.x; }
            \\pub fn second(w: Own) { w.x; }
            \\pub fn third(w: Low) { w.x; }
            \\pub fn fourth(w: Low) { w.x; }
            \\pub fn fifth(w: Unnamed) { w.x; }
            ;
        }
    };
    var low = try rust.session.Session.init(a, &.{});
    const library = try low.add(.{
        .symbols = low.symbols,
        .id = @fromBackingInt(0),
        .name = "library",
        .file = "library",
        .read = Source.read,
        .edition = .rust2021,
    });
    var base = try low.queries(1);
    var reader = base.worker(a, 0);
    try reader.buildIndex();
    rust.body.stored.release(&reader);
    defer rust.body.stored.dismiss(&base);
    var high = try rust.session.Session.init(a, &.{library});
    high.base = &base;
    _ = try high.add(.{
        .symbols = high.symbols,
        .id = @fromBackingInt(1),
        .name = "program",
        .file = "program",
        .read = Source.read,
        .edition = .rust2021,
        .deps = &.{.{ .name = "library", .crate = library }},
    });
    var db = try high.queries(1);
    var r: names.Result = .{};
    const targets = [_]?*names.Result{ null, &r };
    try @import("items.zig").score(&high, &db, a, t.allocator, &targets, .items, ladder.here, .{}, &.{}, null);
    var keys = try Keys.init(a, db.crates.unkept, &.{});
    try keys.make(1);
    try score(&high, &db, a, t.allocator, &targets, .flow, .{}, &keys);
    errdefer for (r.rows.bad.items) |row|
        debug.print("{t} {t} {s}: {s}\n", .{ row.rung, row.mark, row.path, row.reason });
    var waiting: usize = 0;
    for (r.rows.bad.items) |row| {
        try t.expect(!mem.eql(u8, row.reason, @import("keys.zig").unexplained));
        if (row.rung != .bodies or !mem.startsWith(u8, row.reason, "blocked by items: ")) continue;
        waiting += 1;
        try t.expectEqual(.wrong, row.mark);
        try t.expectEqualStrings("blocked by items: E0107 (field/field)", row.reason);
        const item = if (mem.endsWith(u8, row.path, "first") or mem.endsWith(u8, row.path, "second")) "Own" else "Low";
        const waits = mem.indexOf(u8, row.detail, " [waits for ") orelse return error.RefusedItemUnnamed;
        try t.expect(mem.indexOf(u8, row.detail[waits..], item) != null);
    }
    try t.expectEqual(4, waiting);
    // The plan counts one cause because the item's own row has the same words.
    for (r.rows.bad.items) |row| {
        if (row.rung == .items and row.mark == .wrong and mem.eql(u8, row.reason, "E0107 (field/field)")) break;
    } else return error.CauseWithoutRow;
}

test "rust.body rust.mono scores, closures and instances check each body once" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const Source = struct {
        fn read(_: A, _: Str) !Str {
            return
            \\#![no_core]
            \\#[lang="sized"] trait Sized {}
            \\#[lang="copy"] trait Copy {} impl Copy for i32 {}
            \\fn pair(x: i32) -> [i32; N] { [x, x] }
            \\const N: usize = 2;
            \\fn id<T>(x: T) -> T { x }
            \\fn capture(y: i32) -> i32 { let f = move || y; y }
            \\fn first() -> i32 { id(1); id(2) }
            \\fn second() -> bool { first(); id(true) }
            ;
        }
    };
    for (std.enums.values(rust.check.Depth)) |depth| {
        var session = try rust.session.Session.init(a, &.{});
        const root = try session.add(.{
            .symbols = session.symbols,
            .id = @fromBackingInt(0),
            .name = "sample",
            .file = "lib.rs",
            .read = Source.read,
            .edition = .rust2021,
            .cfg = .{ .flags = &.{"overflow_checks"} },
        });
        try t.expectEqual(0, root.faults().len);
        var db = try session.queries(1);
        var waiting: @TypeOf(db.passing.?).Memory = .init(t.allocator);
        defer waiting.deinit();
        db.passing = .{ .until = .{ .readers = .{ .memory = &waiting, .judged = &.{depth.opens()}, .programs = 1 } } };
        var worker = db.worker(a, 0);
        defer rust.body.stored.release(&worker);
        try worker.buildIndex();
        var r: names.Result = .{};
        var keys = try Keys.init(a, db.crates.unkept, &.{});
        try keys.make(0);
        try score(&session, &db, a, t.allocator, &.{&r}, depth, .{}, &keys);
        errdefer for (r.rows.bad.items) |row| debug.print("{s}: {s}\n", .{ row.path, row.reason });
        try t.expectEqual(6, r.bodies.done());
        var asked: usize = 0;
        for (0..root.rows.len) |i| {
            const d = try rust.ids.Def.init(root.options.id, @intCast(i));
            if (worker.kind(d) == .fn_) asked += (try worker.closures(d)).len;
        }
        try t.expectEqual(1, asked);
        if (depth == .graph) {
            // The check left the graphs, and an instance is made of those alone: here the memory of the bodies is not
            // even mapped any more.
            const part = waiting.parts.getPtr(.graph);
            part.deinit();
            part.* = .init(t.allocator);
        }
        var out: rust.mono.Product = .{};
        var coverage: rust.mono.Coverage = .{ .root = root.options.id };
        try rust.mono.fromDatabase(a, &db, root, null, &out, .{ .backing = t.allocator, .coverage = &coverage });
        try t.expect(coverage.done.items.len != 0);
        for (0..root.rows.len) |i| {
            const d = try rust.ids.Def.init(root.options.id, @intCast(i));
            if (worker.kind(d) == .fn_) {
                try t.expectEqual(0, (try rust.body.stored.sound(&worker, d)).bytes.len);
                // Two instances have the graph of `id`, and nothing tells which is the last.
                const family = (try rust.flow.stored.graph(&worker, d, false)).family;
                const many = (try worker.generics(d)).count() != 0;
                try t.expectEqual(many, family.body.bytes.len != 0);
                // Nothing calls the closure.
                for (family.children) |child| try t.expect(child.bytes.len != 0);
                if (!many) try t.expectError(error.GapPassedBody, family.body.body(a));
            }
            // Nobody told the constant of this reader, so it fails although the bytes are there.
            if (worker.kind(d) == .const_) {
                try t.expectError(error.GapPassedBody, (try rust.body.stored.sound(&worker, d)).open(a, .file));
            }
        }
        for (db.checks, 0..) |*n, i| {
            const d = try rust.ids.Def.init(root.options.id, @intCast(i));
            errdefer debug.print("{t} {d}\n", .{ worker.kind(d), i });
            // Only a constant that something needs is checked.
            if (worker.kind(d) == .anon_const and n.load(.monotonic) == 0) continue;
            const expected: u32 = switch (worker.kind(d)) {
                .fn_, .const_, .anon_const => 1,
                else => 0,
            };
            try t.expectEqual(expected, n.load(.monotonic));
        }
    }
}

test "rust.body programs over one library share its answers and none of theirs" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const Source = struct {
        fn read(_: A, file: Str) !Str {
            if (mem.eql(u8, file, "library")) return
            \\#![no_core]
            \\#[lang="sized"] pub trait Sized {}
            \\#[lang="copy"] pub trait Copy {} impl Copy for i32 {}
            \\pub trait Name { fn name(&self) -> i32; }
            \\impl Name for i32 { fn name(&self) -> i32 { 1 } }
            \\pub struct Pair<T>(pub T);
            \\pub fn id<T>(x: T) -> T { x }
            \\pub fn twice(x: i32) -> i32 { id(id(x)) }
            \\pub fn wrong() -> i32 { true }
            \\pub fn rests<T>(x: &T) -> i32 { x.name() }
            \\pub fn broken(_: Missing) {}
            ;
            return
            \\#![no_core] use library::{Name, Pair};
            \\pub struct Mine; impl<T> Name for Pair<T> { fn name(&self) -> i32 { 2 } }
            \\impl Name for Mine { fn name(&self) -> i32 { library::twice(3) } }
            \\pub fn both(x: Mine) -> i32 { let p = library::id(Pair(x)); p.name() }
            ;
        }
    };
    var low = try rust.session.Session.init(a, &.{});
    const library = try low.add(.{
        .symbols = low.symbols,
        .id = @fromBackingInt(0),
        .name = "library",
        .file = "library",
        .read = Source.read,
        .edition = .rust2021,
    });
    var base = try low.queries(1);
    var first = base.worker(a, 0);
    try first.buildIndex();
    rust.body.stored.release(&first);
    defer rust.body.stored.dismiss(&base);
    var answers: [2][]const *const anyopaque = undefined;
    for (&answers) |*answer| {
        var high = try rust.session.Session.init(a, &.{library});
        high.base = &base;
        const root = try high.add(.{
            .symbols = high.symbols,
            .id = @fromBackingInt(1),
            .name = "program",
            .file = "program",
            .read = Source.read,
            .edition = .rust2021,
            .deps = &.{.{ .name = "library", .crate = library }},
        });
        try t.expectEqual(0, root.faults().len);
        var db = try high.queries(1);
        var q = db.worker(a, 0);
        defer rust.body.stored.release(&q);
        try q.buildIndex();
        var seen: ArrayList(*const anyopaque) = .empty;
        for ([_]*const rust.names.Crate{ library, root }) |c| {
            for (0..c.rows.len) |i| {
                const d = try rust.ids.Def.init(c.options.id, @intCast(i));
                if (q.kind(d) != .fn_ and q.kind(d) != .assoc_fn) continue;
                const known = rust.body.stored.checked(&q, d) catch |err| {
                    try t.expectEqual(error.Reported, err);
                    continue;
                };
                if (c == library) try seen.append(a, known);
                const name = c.text(q.name(d));
                const good = !mem.eql(u8, name, "wrong") and
                    !mem.eql(u8, name, "rests") and
                    !mem.eql(u8, name, "broken");
                errdefer debug.print("{s} {t}\n", .{ name, known.* });
                if (q.row(d).place.node != .none and !(mem.eql(u8, name, "name") and q.kind(q.parent(d).?) == .trait)) {
                    try t.expectEqual(good, known.* == .body);
                }
            }
        }
        answer.* = seen.items;
        // Each program reports the library's fault once, whoever met it first.
        var missing: usize = 0;
        for (q.faults.items) |f| missing += @intFromBool(f.def.crate == 0);
        try t.expectEqual(1, missing);
        // The same term from either side has one id, and only a program's own is in its layer.
        const mine = root.children(root.table.root);
        const pair = for (library.children(library.table.root)) |d| {
            if (mem.eql(u8, library.text(q.name(d)), "Pair")) break d;
        } else unreachable;
        const w = try q.reader();
        const number: rust.ty.Kind = .{ .adt = .{ .def = pair, .args = try q.types.list(&.{.of(.ty, .i32)}) } };
        try t.expectEqual(try w.types.make(number), try q.types.make(number));
        const own = for (mine) |d| {
            if (q.kind(d) == .struct_) break try q.typeOf(d);
        } else unreachable;
        try t.expectEqual(1, rust.ty.layerOf(own));
        try t.expectEqual(
            1,
            rust.ty.layerOf(try q.types.make(.{ .ref = .{ .region = .re_erased, .ty = own, .mutability = .not } })),
        );
        // The library cannot ask about the program.
        const prior = w.faults.items.len;
        try t.expectError(error.Reported, w.typeOf(mine[1]));
        try t.expectEqualStrings("the library asks about a crate above it", w.text(w.faults.items[prior].reason));
    }
    try t.expectEqualSlices(*const anyopaque, answers[0], answers[1]);
    for (base.checks, 0..) |*n, i| {
        const d = try rust.ids.Def.init(library.options.id, @intCast(i));
        errdefer debug.print("{t} {d}\n", .{ library.row(d).kind, i });
        try t.expect(n.load(.monotonic) <= 1);
    }
}
