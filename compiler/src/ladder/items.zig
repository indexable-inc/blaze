//! Share discovery, dependency order, source boundaries and accounting with names.
const std = @import("std");
const A = std.mem.Allocator;
const Io = std.Io;
const Str = []const u8;
const path = std.fs.path;
const now = @import("../accel/platform.zig").now;
const rust = @import("../rust/mod.zig");
const Options = @import("mod.zig").Options;
const carry = @import("carry.zig");
const ladder = @import("names.zig");
const Keys = @import("keys.zig").Keys;

const Meter = @import("../fast/meter.zig").Meter;
const Database = rust.session.Database;
const Team = @import("../fast/team.zig").Team;
const Lane = struct {
    q: Database.Worker,
    /// Query answers outlive the lane, in the session's arena.
    answers: std.heap.ArenaAllocator,
    answered: []usize,
    /// Definitions that a pass refused. A fault says why, unless it lies at something they use.
    refused: std.ArrayList(struct { def: rust.ids.Def, why: ?rust.items.Fault }) = .empty,
    out_of_memory: bool = false,

    fn refuse(l: *Lane, d: rust.ids.Def, err: anyerror) void {
        if (err == error.OutOfMemory) l.out_of_memory = true;
        l.refused.append(l.q.a, .{ .def = d, .why = l.q.why }) catch {
            l.out_of_memory = true;
        };
    }
};
const Shared = struct {
    db: *Database,
    first: usize,
    lanes: []Lane,
    targets: []const ?*ladder.Result,

    fn answer(self: *Shared, lane: usize, i: usize) void {
        const l = &self.lanes[lane];
        const d = self.db.definitions[self.first + i];
        if (self.targets[d.crate] == null) return;
        l.q.answer(d) catch |err| {
            l.refuse(d, err);
            return;
        };
        l.answered[d.crate] += 1;
    }

    fn check(self: *Shared, lane: usize, i: usize) void {
        const l = &self.lanes[lane];
        const d = self.db.definitions[self.first + i];
        if (self.targets[d.crate] == null) return;
        inline for (rust.check.rules) |pass| {
            pass(&l.q, d) catch |err| l.refuse(d, err);
        }
    }
};

/// The result at `i`, unless an earlier crate of the same package had it.
pub fn firstOf(targets: []const ?*ladder.Result, i: usize) ?*ladder.Result {
    const r = targets[i] orelse return null;
    return if (std.mem.findScalar(?*ladder.Result, targets[0..i], r) == null) r else null;
}

/// By crate: where its rows go. The programs of one package share a result.
pub fn score(s: *rust.session.Session, db: *Database, keep: A, backing: A, targets: []const ?*ladder.Result, stage: ladder.Stage, triple: []const u8, team: Team, known: []const ?[]const u64, watch: ?*carry.Watch) !void {
    const start = now();
    const meter = Meter.start(if (team.pool == null) .thread else .process);
    const lanes = try s.a.alloc(Lane, team.size());
    var ready: usize = 0;
    defer for (lanes[0..ready]) |*l| rust.body.stored.release(&l.q);
    for (lanes, 0..) |*l, i| {
        l.* = .{ .q = undefined, .answers = .init(s.a), .answered = try s.a.alloc(usize, targets.len) };
        @memset(l.answered, 0);
        l.q = db.worker(l.answers.allocator(), @intCast(i));
        l.q.query_scratch = backing;
        ready += 1;
    }
    lanes[0].q.buildIndex() catch |err| switch (err) {
        error.OutOfMemory, error.GapTermSpace => return err,
        error.Cycle, error.Reported => {
            for (0..targets.len) |i| if (firstOf(targets, i)) |r| try r.count(keep, "incomplete impl index");
        },
    };
    var keys = try Keys.init(s.a, db.crates, known);
    for (targets, 0..) |target, i| if (target != null) try keys.make(i);
    if (ladder.covers(stage, .items)) {
        for (targets) |target| if (target) |r| r.enter(.items);
        var first = db.definitions.len;
        var end = first;
        for (targets, 0..) |target, i| {
            if (target == null) continue;
            first = @min(first, db.offsets[i]);
            end = if (i + 1 == db.offsets.len) db.definitions.len else db.offsets[i + 1];
        }
        var shared: Shared = .{ .db = db, .lanes = lanes, .targets = targets, .first = first };
        team.each(end - first, &shared, Shared.answer);
        if (db.indexed) team.each(end - first, &shared, Shared.check);
        const elapsed = now() - start;
        const instructions = meter.spent();
        var count: usize = 0;
        for (targets) |target| if (target != null) {
            count += 1;
        };
        for (targets) |target| if (target) |r| {
            r.query_ns += elapsed / count;
            r.query_instructions += instructions / count;
        };
        for (targets, 0..) |target, i| if (target) |r| {
            try r.rows.ok.getPtr(.items).appendSlice(keep, keys.made[i].?);
        };
        for (lanes) |*l| {
            if (l.out_of_memory) return error.OutOfMemory;
            for (targets, l.answered) |target, n| if (target) |r| {
                r.answered += n;
            };
            for (l.refused.items) |x| {
                try targets[x.def.crate].?.rows.bad.append(keep, try keys.row(keep, x.def, .items, .blocked, try keys.waits(keep, x.why), null));
            }
            for (l.q.faults.items) |f| {
                const key = try keys.cause(keep, f);
                const row = try keys.row(keep, f.def, .items, .of(f.state), key, null);
                if (targets[f.def.crate]) |r| try r.rows.bad.append(keep, row) else for (0..targets.len) |i| if (firstOf(targets, i)) |r| try r.rows.bad.append(keep, row);
                if (targets[f.def.crate]) |r| {
                    try r.countAt(keep, key, db.crates[f.def.crate], l.q.row(f.def).place, null);
                } else {
                    for (0..targets.len) |i| if (firstOf(targets, i)) |r| try r.count(keep, key);
                }
            }
        }
    }
    for (targets) |target| if (target) |r| {
        r.item_faults = r.counts.count();
    };
    if (ladder.depthOf(stage)) |depth| try @import("bodies.zig").score(s, db, keep, backing, targets, depth, team, &keys);
    if (!ladder.covers(stage, .code)) return;
    const left = try s.a.dupe(?*ladder.Result, targets);
    if (watch) |w| for (targets, 0..) |target, i| {
        const r = target orelse continue;
        if (firstOf(targets, i) == null or !try w.carry(&lanes[0].q, keep, r, &keys)) continue;
        r.carried = true;
        for (left) |*x| if (x.* == r) {
            x.* = null;
        };
    };
    try @import("code.zig").score(db, keep, backing, left, stage, triple, team.pool, &keys);
}

pub fn run(comptime _: type, a: A, io: Io, roots: []const Str, opts: Options, w: *Io.Writer) !u8 {
    return ladder.runStage(a, io, roots, opts, .items, w);
}

fn matches(types: rust.ty.Types, t: rust.ty.Term, s: Str) bool {
    switch (types.get(t)) {
        .prim => |p| return std.mem.eql(u8, s, @tagName(p)),
        .param => |p| return p.index == 0 and std.mem.eql(u8, s, "Self"),
        .tuple => return t == rust.ty.Term.unit and std.mem.eql(u8, s, "()"),
        inline .ref, .ptr => |v, k| {
            const prefix: Str = if (k == .ref) (if (v.mutability == .mut) "&mut " else "&") else (if (v.mutability == .mut) "*mut " else "*const ");
            return std.mem.startsWith(u8, s, prefix) and matches(types, v.ty, s[prefix.len..]);
        },
        else => return false,
    }
}

// items_oracle.py supplies declarations and rustdoc's types in source order.
// Measure the queries alone, excluding parser, names fixture and comparison.
pub fn oracle(a: A, io: Io, dir: Str, w: *Io.Writer) !u8 {
    const fixture = @import("../rust/items/fixture.zig");
    const source = try Io.Dir.cwd().readFileAlloc(io, try path.join(a, &.{ dir, "sample.rs" }), a, .limited(16 << 20));
    const expected = try Io.Dir.cwd().readFileAlloc(io, try path.join(a, &.{ dir, "expected.tsv" }), a, .limited(16 << 20));
    const symbols = try a.create(@import("../rust/symbols.zig").Symbols);
    try symbols.init(a);
    const cr = try fixture.parse(a, symbols, source);
    const global = try a.create(rust.ty.Global);
    try global.init(a);
    const start = now();
    var db = try rust.items.Database(fixture.Crate).init(a, symbols, global, &.{&cr}, &.{cr.count()}, 1, null);
    var q = db.worker(a, 0);
    for (db.definitions) |d| try q.answer(d);
    try q.buildIndex();
    const elapsed = now() - start;
    var lines = std.mem.tokenizeScalar(u8, expected, '\n');
    var count: usize = 0;
    for (db.definitions) |d| {
        if (q.kind(d) != .assoc_fn) continue;
        const sig = try q.signature(d);
        const s = q.types.get(sig.sig).sig;
        const line = lines.next() orelse return error.MissingSignature;
        var fields = std.mem.splitScalar(u8, line, '\t');
        var ok = std.mem.eql(u8, fields.next().?, if (sig.constness == .const_) "1" else "0");
        ok = std.mem.eql(u8, fields.next() orelse return error.MissingFlags, if (s.flags.is_unsafe) "1" else "0") and ok;
        for (q.types.items(s.tys)) |arg| ok = matches(q.types, arg.term(), fields.next() orelse return error.MissingType) and ok;
        if (!ok or fields.next() != null) {
            std.debug.print("signature {s} expected {s}\n", .{ q.text(q.name(d)), line });
            return error.SignatureMismatch;
        }
        count += 1;
    }
    if (lines.next() != null or count == 0) return error.SignatureCount;
    try w.print("items oracle: {d} signatures matched, {d} definitions, {d} bytes, {d} ns, {d:.2} MB/s per core\n", .{ count, cr.count(), source.len, elapsed, @as(f64, @floatFromInt(source.len)) * 1000 / @as(f64, @floatFromInt(elapsed)) });
    return 0;
}
const Cluster = struct {
    key: []const u8,
    example: []const u8,
    sole: usize = 0,
    crates: usize = 0,
    faults: usize = 0,

    fn before(_: void, x: Cluster, y: Cluster) bool {
        if (x.sole != y.sole) return x.sole > y.sole;
        if (x.crates != y.crates) return x.crates > y.crates;
        if (x.faults != y.faults) return x.faults > y.faults;
        return std.mem.lessThan(u8, x.key, y.key);
    }
    // Most roots fail the code rung for several reasons, so rank its causes by instances.
    fn instances(_: void, x: Cluster, y: Cluster) bool {
        return if (x.faults != y.faults) x.faults > y.faults else before({}, x, y);
    }
};

pub fn summarize(a: A, packages: []const ladder.Package, results: []ladder.Result, elapsed: u64, workers: usize, stage: ladder.Stage, planned: bool, corpus: bool, exceeded: bool, top: usize, failures: bool, w: *Io.Writer) !u8 {
    const queries = stage == .items;
    var clusters: std.StringArrayHashMapUnmanaged(Cluster) = .empty;
    var passed: usize = 0;
    var measured: usize = 0;
    var sum: ladder.Result = .{};
    for (packages, results) |pkg, *r| {
        if (r.failed) |err| try r.count(a, if (err == error.OutOfMemory and exceeded) "CorpusMemoryLimit" else @errorName(err));
        sum.bodies.add(r.bodies);
        sum.flow.add(r.flow);
        sum.code.add(r.code);
        if (queries) {
            r.total = r.definitions;
            r.resolved = r.answered;
            r.ns = r.query_ns;
            if (r.ns == 0) r.bytes = 0;
            if (r.answered != r.definitions and r.counts.count() == 0) try r.count(a, "unreported item failure");
        }
        if (failures and r.counts.count() != 0) {
            try w.print("{s}: {d}/{d}\n", .{ pkg.root, r.resolved, r.total });
            for (r.counts.keys(), r.counts.values(), 0..) |key, n, i| {
                try w.print("  {d} {s}\n", .{ n, key });
                if (r.sites.get(i)) |site| try w.print("      {s}\n", .{site});
            }
        }
        sum.bytes += r.bytes;
        sum.ns += r.ns;
        sum.resolved += r.resolved;
        sum.total += r.total;
        if (r.ns != 0) measured += 1;
        if (r.counts.count() == 0) passed += 1;
        for (r.counts.keys(), r.counts.values(), 0..) |key, n, index| {
            const e = try clusters.getOrPut(a, key);
            if (!e.found_existing) e.value_ptr.* = .{ .key = key, .example = r.sites.get(index) orelse pkg.root };
            e.value_ptr.faults += n;
            e.value_ptr.crates += 1;
            if (r.counts.count() == 1) e.value_ptr.sole += 1;
        }
    }
    const code = stage == .code or stage == .twice;
    if (code) std.mem.sortUnstable(Cluster, clusters.values(), {}, Cluster.instances) else std.mem.sortUnstable(Cluster, clusters.values(), {}, Cluster.before);
    if (code) try sum.code.print(passed, results.len, w) else if (stage == .bodies) try sum.bodies.print(w, elapsed, workers) else if (stage == .flow) try sum.flow.print(w, elapsed, workers) else {
        if (queries) try w.print("items: {d}/{d} crates complete, {d}/{d} known definitions answered, {d} crates measured\n", .{ passed, results.len, sum.resolved, sum.total, measured }) else try w.print("names: {d}/{d} crates fully expanded and resolved, {d}/{d} paths resolved in {d} measured crates (Apple silicon, {s})\n", .{ passed, results.len, sum.resolved, sum.total, measured, if (planned) "planned features" else "explicit packages" });
        try w.print("wall {d:.2} ms on {d} workers, {d} bytes", .{ @as(f64, @floatFromInt(elapsed)) / 1e6, workers, sum.bytes });
        if (sum.ns != 0) {
            const rate = @as(f64, @floatFromInt(sum.bytes)) * 1000 / @as(f64, @floatFromInt(sum.ns));
            try w.print(", {d:.2} MB/s per core\n", .{rate});
        } else try w.writeAll(", throughput unavailable\n");
    }
    if (corpus) {
        var retries: usize = 0;
        var unresolved: usize = 0;
        for (results) |r| {
            retries += @intFromBool(r.docs_retry);
            unresolved += @intFromBool(r.compile_error);
        }
        try w.print("docs.rs features: {d} roots retried, {d} still blocked by compile_error\n", .{ retries, unresolved });
        for (packages, results) |pkg, r| {
            if (!r.compile_error and !r.docs_retry) continue;
            const status = if (r.failed) |err| @errorName(err) else if (r.compile_error) "compile_error" else if (r.counts.count() != 0) "other faults" else "resolved";
            try w.print("    {s} ({s}): {s}\n", .{ path.basename(pkg.root), if (r.docs_retry) "docs.rs" else "defaults", status });
        }
    }
    for (clusters.values()[0..@min(top, clusters.count())]) |c| try w.print("{d} sole, {d} crates, {d} {s}: {s}\n    {s}\n", .{ c.sole, c.crates, c.faults, if (stage == .bodies or stage == .flow) "failures" else "faults", c.key, c.example });
    if (stage == .bodies or stage == .flow) for (results) |*r| try r.bodies.examples(w);
    if (failures and stage != .names) for (results) |*r| {
        try r.rows.settle(a);
        for (r.rows.bad.items) |row| try row.print(w);
    };
    for (results) |r| {
        if (r.failed != null) continue;
        for (r.rows.bad.items) |row| {
            if (row.rung == .graph) break;
        } else break;
    } else if (clusters.count() != 0) {
        try w.print("error: nothing was checked: {s}\n", .{clusters.values()[0].key});
        return ladder.nothing_checked;
    }
    return @intFromBool(passed != results.len);
}

test "rust.names ladder groups packages missing build targets" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(t.io, .{ .sub_path = "Cargo.toml", .data = "[workspace]\nmembers = ['a', 'b']\n" });
    for ([_][]const u8{ "b", "a" }) |name| {
        var dir = try tmp.dir.createDirPathOpen(t.io, name, .{});
        defer dir.close(t.io);
        try dir.writeFile(t.io, .{
            .sub_path = "Cargo.toml",
            .data =
            \\[package]
            \\name = "x"
            \\edition = "2021"
            ,
        });
    }
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var out = Io.Writer.Allocating.init(a);
    const base = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    errdefer std.debug.print("{s}", .{out.written()});
    try t.expectEqual(ladder.nothing_checked, try ladder.runStage(a, t.io, &.{base}, .{ .top = 5, .jobs = 1 }, .names, &out.writer));
    try t.expect(std.mem.startsWith(u8, out.written(), "names: 0/2 crates"));
    try t.expect(std.mem.indexOf(u8, out.written(), "2 sole, 2 crates, 2 faults: NoBuildTargets") != null);
    try t.expect(std.mem.endsWith(u8, out.written(), "error: nothing was checked: NoBuildTargets\n"));
}
