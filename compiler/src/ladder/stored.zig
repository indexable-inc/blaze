//! Whether the files of `project/bodies.zig` change a program. Each crate is made three times: from nothing, from what
//! the crates before it left in the store, with its own bodies read from the files before any code, and from a store
//! that has everything. All must give the same machine code for each function, before the optimiser that sees more than
//! one, and the same data.
const std = @import("std");
const rust = @import("../rust/mod.zig");
const mono = @import("../rust/mono/mod.zig");
const digest = ssa.digest;
const ssa = @import("../ir/ssa/mod.zig");
const arm = @import("../codegen/aarch64/types.zig");
const compileFunction = @import("../codegen/aarch64/function.zig").compileFunction;
const session = @import("../rust/session.zig");
const verdicts = @import("../project/verdicts.zig");
const Bodies = @import("../project/bodies.zig").Bodies;
const Package = @import("../project/package.zig").Package;
const Team = @import("../fast/team.zig").Team;
const Budget = @import("../fast/budget.zig").Budget;
const Meter = @import("../fast/meter.zig").Meter;
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;
const ArrayList = std.ArrayList;

pub const Store = struct {
    io: Io,
    /// Has a `.blaze/store` of its own.
    dir: S,
    /// Names the library.
    base: verdicts.Key,
    w: *Io.Writer,
    budget: *Budget,
    lock: Io.Mutex = .init,
    same: usize = 0,
    differs: usize = 0,
    /// Has an error, or ended before any function was made, so the runs say nothing.
    empty: usize = 0,
    sums: [3]u64 = @splat(0),

    pub fn init(a: A, io: Io, dir: S, library: []const *const rust.names.Crate, budget: *Budget, w: *Io.Writer) !Store {
        var out: Store = .{ .io = io, .dir = undefined, .base = nameOf(library), .budget = budget, .w = w };
        try Io.Dir.cwd().createDirPath(io, dir);
        out.dir = try Io.Dir.cwd().realPathFileAlloc(io, dir, a);
        return out;
    }

    pub fn end(s: *Store) !u8 {
        try s.w.print(
            "stored: {d} crates have the same code, {d} differ, {d} ended with nothing to compare; {d:.1} G instructions from nothing, {d:.1} with the files of other crates, {d:.1} with all\n",
            .{ s.same, s.differs, s.empty, giga(s.sums[0]), giga(s.sums[1]), giga(s.sums[2]) },
        );
        try s.w.flush();
        return @intFromBool(s.differs != 0 or s.empty != 0);
    }
};

/// For a score: bodies that earlier scores left, also those of a compiler with other later stages. Lanes share it.
pub const Kept = struct {
    io: Io,
    dir: S,
    base: verdicts.Key,
    /// When this program began. What was used since then stays, so that a store which is too small for all crates has
    /// the same ones in each score, and not always those that come next.
    since: i96,
    limit: u64,
    /// Bytes in the store, as far as this program knows.
    size: std.atomic.Value(u64),
    full: std.atomic.Value(bool) = .init(false),
    lock: Io.Mutex = .init,

    /// With no write budget, only the seed can supply a body. Do not evict it or populate it during replay.
    pub fn init(a: A, backing: A, io: Io, dir: S, library: []const *const rust.names.Crate, limit: ?u64) !Kept {
        if (limit == null) {
            return .{
                .io = io,
                .dir = try Io.Dir.cwd().realPathFileAlloc(io, dir, a),
                .base = nameOf(library),
                .since = 0,
                .limit = 0,
                .size = .init(0),
                .full = .init(true),
            };
        }
        try Io.Dir.cwd().createDirPath(io, dir);
        var out: Kept = .{
            .io = io,
            .dir = try Io.Dir.cwd().realPathFileAlloc(io, dir, a),
            .base = nameOf(library),
            .since = Io.Clock.real.now(io).nanoseconds,
            .limit = limit.?,
            .size = .init(0),
        };
        const store = try (try Io.Dir.cwd().openDir(io, out.dir, .{})).createDirPathOpen(
            io,
            ".blaze/store/bodies-1",
            .{},
        );
        defer store.close(io);
        try out.prune(backing, store);
        return out;
    }

    fn prune(k: *Kept, backing: A, store: Io.Dir) !void {
        const now = Io.Clock.real.now(k.io).nanoseconds;
        const size = try Bodies.prune(
            k.io,
            store,
            backing,
            now,
            k.since,
            try @import("../store/gc.zig").volume(k.io, store),
            k.limit,
        );
        k.size.store(size, .monotonic);
        k.full.store(size >= k.limit, .monotonic);
    }

    pub fn open(
        k: *const Kept,
        a: A,
        backing: A,
        p: *Package,
        db: *session.Database,
        first: usize,
        team: Team,
    ) !Bodies {
        return .open(
            a,
            backing,
            k.io,
            k.dir,
            db,
            first,
            k.base,
            try keysOf(a, p, .{ .home = k.dir, .base = k.base }, first, team),
            team,
            &p.front,
        );
    }

    pub fn keep(k: *Kept, backing: A, bodies: *const Bodies, team: Team) !void {
        if (k.full.load(.monotonic)) return;
        const written = bodies.keep(backing, team) catch |err|
            return if (err == error.NoSpaceLeft) k.full.store(true, .monotonic) else err;
        if (k.size.fetchAdd(written.bytes, .monotonic) + written.bytes < k.limit) return;
        try k.lock.lock(k.io);
        defer k.lock.unlock(k.io);
        if (k.size.load(.monotonic) >= k.limit and !k.full.load(.monotonic)) try k.prune(backing, bodies.dir);
    }
};

fn nameOf(library: []const *const rust.names.Crate) verdicts.Key {
    var h = std.crypto.hash.Blake3.init(.{});
    for (library) |c| h.update(&verdicts.content(c));
    var out: verdicts.Key = undefined;
    h.final(&out);
    return out;
}

/// By the number of a crate above the library, its key.
fn keysOf(a: A, p: *Package, at: verdicts.At, first: usize, team: Team) ![]const ?verdicts.Key {
    const all = try verdicts.keys(a, &p.plan, p.keys, at, team);
    const own = try a.alloc(?verdicts.Key, p.front.crates.items.len - first);
    @memset(own, null);
    for (p.plan.built, all) |built, key| {
        if (built) |c| {
            own[@backingInt(c.options.id) - first] = key;
        }
    }
    return own;
}

fn giga(n: u64) f64 {
    return @as(f64, @floatFromInt(n)) / 1e9;
}

const Run = struct {
    digests: mono.Digests,
    done: usize = 0,
    failed: usize = 0,
    err: ?anyerror = null,
    instructions: u64 = 0,
    /// The most memory it held above what was there before. Exact with one job.
    peak: usize = 0,
    /// Checked bodies and graphs that this program made.
    bodies: u32 = 0,

    fn same(x: *const Run, y: *const Run) bool {
        return x.done == y.done and
            x.failed == y.failed and
            x.err == y.err and
            x.digests.data == y.digests.data and
            std.mem.eql(u64, x.digests.code.items, y.digests.code.items);
    }
};

/// The machine code of one function, with what the linker puts into it, or why it has none.
fn machineCode(a: A, f: *const ssa.Function) A.Error!u64 {
    var words: ArrayList(u32) = .empty;
    var calls: ArrayList(arm.CallPatch) = .empty;
    var addresses: ArrayList(arm.FnAddrPatch) = .empty;
    var rodata: ArrayList(arm.RodataPatch) = .empty;
    var globals: ArrayList(arm.GlobalPatch) = .empty;
    var externs: ArrayList(arm.ExternPatch) = .empty;
    var unwind: arm.Unwind = .{};
    const frame = compileFunction(
        a,
        a,
        a,
        f,
        .native,
        .native(),
        null,
        &words,
        &calls,
        &addresses,
        &rodata,
        &globals,
        &externs,
        &unwind,
        null,
    ) catch |err|
        return if (err == error.OutOfMemory) error.OutOfMemory else std.hash.Wyhash.hash(digest.of(f), @errorName(err));
    // The rest of `saved` is not set.
    const kept: ?struct { u8, u32, []const @TypeOf(unwind.frame.?).Saved } = if (unwind.frame) |*x|
        .{ x.base, x.size, x.saved[0..x.len] }
    else
        null;
    return digest.of(&.{ frame, words, calls, addresses, rodata, globals, externs, unwind.landings, kept });
}

pub fn compare(
    s: *Store,
    a: A,
    backing: A,
    p: *Package,
    name: S,
    first: usize,
    root: *const rust.names.Crate,
    target: S,
    team: Team,
) !void {
    // The records of other programs would stand for the bodies. The run between the two gets a layer of its own, so a
    // program on one writes files and one without reads them.
    const shared = p.front.common;
    const layer: ?*session.Common = if (shared != null) try .create(s.budget, std.math.maxInt(usize)) else null;
    defer if (layer) |l| l.destroy();
    const own = try keysOf(a, p, .{ .home = s.dir, .base = s.base }, first, team);
    var runs: [3]Run = undefined;
    var files: usize = 0;
    var bytes: usize = 0;
    var refused: ?anyerror = null;
    var checked: u8 = undefined;
    for (&runs, 0..) |*run, i| {
        const start = Meter.start(if (team.pool == null) .thread else .process);
        run.* = .{ .digests = .{ .a = a, .of = &machineCode } };
        s.budget.begin(0);
        const held = s.budget.used();
        p.front.common = if (i == 1) if (layer) |l| .{ .of = l, .own = shared.?.own } else null else null;
        var db = try p.front.queries(team.size());
        var bodies: ?Bodies = if (i == 0)
            null
        else
            try .open(a, backing, s.io, s.dir, &db, first, s.base, own, team, &p.front);
        defer if (bodies) |*b| b.close();
        if (bodies) |b| {
            for (b.refused) |err| {
                if (err) |e| {
                    refused = e;
                }
            }
        }
        var arena = std.heap.ArenaAllocator.init(backing);
        defer arena.deinit();
        var coverage: mono.Coverage = .{ .root = root.options.id, .digests = &run.digests };
        var out: mono.Product = .{ .bytes = root.bytes, .target = try @import("code.zig").convention(target) };
        // As `blaze build` does: check everything, leave memory for the files, then make code. The others check on
        // demand.
        if (i == 1) {
            var relief: Bodies.Relief = try .init(&bodies.?, arena.allocator(), backing, team);
            checked = (try verdicts.judge(
                arena.allocator(),
                backing,
                s.io,
                &db,
                try p.crates(a),
                &p.plan,
                p.keys,
                null,
                null,
                team,
                .graph,
                relief.pause(),
                null,
            )).status();
            _ = try bodies.?.settle(backing, team);
        }
        mono.fromDatabase(arena.allocator(), &db, root, team.pool, &out, .{
            .backing = backing,
            .coverage = &coverage,
        }) catch |err| {
            if (err == error.OutOfMemory) return err;
            run.err = err;
        };
        run.done = coverage.done.items.len;
        run.failed = coverage.failures.items.len;
        run.bodies = db.memo.bodies.load(.monotonic);
        run.instructions = start.spent();
        run.peak = s.budget.peak() -| held;
        if (bodies) |b| {
            const kept = try b.keep(backing, team);
            if (i == 1) {
                files = b.past.written.files;
                bytes = b.past.written.bytes;
            } else if (kept.files != 0) refused = refused orelse error.WroteAgain;
        }
    }
    const same = runs[0].same(&runs[1]) and runs[0].same(&runs[2]);
    s.lock.lockUncancelable(s.io);
    defer s.lock.unlock(s.io);
    // `blaze build` makes no code of a program with an error, and here the check has reported it already.
    const faulty = !same and checked != 0 and runs[0].same(&runs[2]);
    const empty = faulty or (same and runs[0].err != null and runs[0].done == 0);
    if (empty) s.empty += 1 else if (same) s.same += 1 else s.differs += 1;
    for (&s.sums, runs) |*sum, run| sum.* += run.instructions;
    try s.w.print("stored: {s} {s} {d} instances", .{
        name,
        if (faulty) "DOES NOT CHECK" else if (empty) "NOTHING MADE" else if (same) "same" else "DIFFERS",
        runs[0].done,
    });
    // Two compilers whose lines agree here made the same machine code and data.
    try s.w.print(", code {x:0>16}", .{std.hash.Wyhash.hash(
        runs[0].digests.data,
        std.mem.sliceAsBytes(runs[0].digests.code.items),
    )});
    for (runs) |run| {
        try s.w.print(", {d:.2} G {d} bodies {d} MiB", .{ giga(run.instructions), run.bodies, run.peak >> 20 });
    }
    try s.w.print(", wrote {d} files {d} kB", .{ files, bytes / 1000 });
    if (refused) |err| try s.w.print(", {t}", .{err});
    if (runs[0].err) |err| try s.w.print(", ends with {t}", .{err});
    if (!same) {
        for (runs[1..], 1..) |*run, i| {
            const at = std.mem.findDiff(u64, runs[0].digests.code.items, run.digests.code.items);
            if (!runs[0].same(run)) {
                try s.w.print("; run {d}: done {d} failed {d}/{d} err {?t} first {?d} of {d} data {}", .{
                    i,                          run.done,
                    run.failed,                 runs[0].failed,
                    run.err,                    at,
                    run.digests.code.items.len, run.digests.data == runs[0].digests.data,
                });
            }
        }
    }
    try s.w.writeAll("\n");
    try s.w.flush();
}
