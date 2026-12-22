//! What the store lacks of the programs that a score asks for: the outputs of build scripts, and the programs that run
//! macros. Without them a crate fails for a cause that is not the compiler's, so a score does not start.
const std = @import("std");
const graph = @import("../rust/package/mod.zig");
const session = @import("../rust/session.zig");
const names = @import("names.zig");
const pool = @import("../fast/work_pool.zig");
const Replay = @import("../project/replay.zig").Replay;
const host = @import("../rust/host/mod.zig");
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;
const path = std.fs.path;

pub const Count = struct {
    programs: usize = 0,
    lacking: usize = 0,
    /// Roots that ask for a program that is lacking.
    roots: usize = 0,
    /// Roots for which the store has an output that is not what its script wrote.
    broken: usize = 0,
    /// The lacking programs that a run refused, by what they need, most roots first.
    refused: []const Group = &.{},
    /// Those that no run tried, most roots first. Those that only wait for a refused one are not here.
    unexplained: []const Program = &.{},

    /// A refusal is a result, and its crates say so. Anything else that lacks would be counted against the compiler.
    pub fn enough(c: Count) bool {
        return c.unexplained.len + c.broken == 0;
    }

    pub fn print(c: Count, w: *Io.Writer) !void {
        try w.print("{d} programs of build scripts and macros are asked for: {d} have no output here, {d} of them unexplained; {d} crates wait for one\n", .{ c.programs, c.lacking, c.unexplained.len, c.roots });
        for (c.refused) |g| {
            try w.print("  {d} roots  refused, {s}: {d} programs, such as {s}\n", .{ g.roots, g.needs, g.programs, g.name });
            for (g.of, 0..) |root, i| try w.print("{s}{s}", .{ if (i == 0) "    " else " ", root });
            if (g.of.len != 0) try w.writeByte('\n');
        }
        for (c.unexplained[0..@min(c.unexplained.len, 40)]) |p| try w.print("  {d} roots  unexplained, {s}: the {s} has no {s}\n", .{ p.roots, p.name, if (p.macros) "macro crate" else "script", if (p.compiled) "output" else "program" });
        if (c.broken != 0) try w.print("{d} more crates ask for an output that was changed after its script ran, or could not be read\n", .{c.broken});
    }
};

const Id = [32]u8;

/// `of` are its roots, by name.
pub const Group = struct { needs: S, name: S, programs: usize = 0, roots: usize = 0, of: []const S = &.{} };

pub const Program = struct {
    /// Empty when it is there.
    name: S = "",
    macros: bool = false,
    compiled: bool = false,
    roots: usize = 0,
    /// Empty when nothing says why it lacks.
    needs: S = "",
};

fn more(comptime T: type) fn (void, T, T) bool {
    return struct {
        fn before(_: void, a: T, b: T) bool {
            return if (a.roots != b.roots) a.roots > b.roots else std.mem.lessThan(u8, a.name, b.name);
        }
    }.before;
}

fn earlier(_: void, x: S, y: S) bool {
    return std.mem.lessThan(u8, x, y);
}

const waits = "waits for a refused one";

const Lane = struct {
    keep: std.heap.ArenaAllocator,
    scratch: std.heap.ArenaAllocator,
    registry: graph.Cache,
    replay: Replay,
    /// The programs asked for.
    seen: std.AutoHashMapUnmanaged(Id, Program) = .empty,
    /// The roots that lack something, by why.
    groups: std.StringHashMapUnmanaged(std.ArrayList(S)) = .empty,
    roots: usize = 0,
    broken: usize = 0,
    failed: ?anyerror = null,

    fn root(l: *Lane, dir: S, target: S) !void {
        _ = l.scratch.reset(.{ .retain_with_limit = 64 << 20 });
        const a = l.scratch.allocator();
        // The names rung reports what cannot be planned.
        const units = graph.plan(a, &l.registry, dir, .{ .use_lock = false, .target = target }) catch |err| return if (err == error.OutOfMemory) err else {};
        const main = session.mainUnits(a, units, dir) catch |err| return if (err == error.NoTargets) {} else err;
        var plan = try session.Plan.init(a, units, main);
        const uses = l.replay.outputs(a, &plan) catch |err| {
            if (err == error.OutOfMemory) return err;
            l.broken += 1;
            return;
        };
        var waiting = false;
        // One root counts once for each cause.
        var met: std.ArrayList(S) = .empty;
        for (uses.programs) |p| {
            const lacks = p.by == null or p.without_output;
            const known = try l.seen.getOrPutValue(l.keep.allocator(), p.id, .{});
            if (lacks) {
                const unit = units[p.unit];
                if (known.value_ptr.name.len == 0) {
                    const keep = l.keep.allocator();
                    const after = for (unit.metadata_sources) |src| {
                        if (plan.scripts[src.script] == null) break true;
                    } else false;
                    known.value_ptr.* = .{ .name = try keep.dupe(u8, path.basename(unit.package.dir)), .macros = unit.target.kind == .proc_macro, .compiled = p.by != null, .needs = if (try l.replay.store.refusal(a, p.id)) |why| try host.causes.named(keep, why.err, why.detail) else if (after) waits else "" };
                }
                known.value_ptr.roots += 1;
                const why = known.value_ptr.needs;
                for (met.items) |old| {
                    if (std.mem.eql(u8, old, why)) break;
                } else {
                    try met.append(a, why);
                    const group = try l.groups.getOrPutValue(l.keep.allocator(), why, .empty);
                    try group.value_ptr.append(l.keep.allocator(), try l.keep.allocator().dupe(u8, path.basename(dir)));
                }
            }
            waiting = waiting or lacks;
        }
        l.roots += @intFromBool(waiting);
    }
};

const Batch = struct {
    lanes: []Lane,
    roots: []const names.Package,
    target: S,

    fn one(b: *const Batch, i: usize, worker: *pool.WorkerCtx) void {
        const l = &b.lanes[worker.worker_id];
        if (l.failed == null) l.root(b.roots[i].root, b.target) catch |err| {
            l.failed = err;
        };
    }
};

/// Null when nothing ran with the keys of this source.
pub fn count(gpa: A, io: Io, corpus: S, roots: []const names.Package, target: S, jobs: u32) !?Count {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    const lease = try pool.acquirePool(io, jobs);
    defer lease.release();
    const lanes = try a.alloc(Lane, lease.pool.threadCount());
    var open: usize = 0;
    defer for (lanes[0..open]) |*l| {
        l.replay.close();
        l.scratch.deinit();
        l.keep.deinit();
    };
    for (lanes) |*l| {
        l.* = .{ .keep = .init(gpa), .scratch = .init(gpa), .registry = undefined, .replay = undefined };
        errdefer l.keep.deinit();
        const keep = l.keep.allocator();
        l.registry = .{ .a = keep, .io = io, .src_dir = roots[0].base, .index_dir = try path.join(keep, &.{ corpus, "index" }) };
        l.replay = try Replay.open(keep, io, corpus, null) orelse {
            l.keep.deinit();
            return null;
        };
        open += 1;
    }
    var batch: Batch = .{ .lanes = lanes, .roots = roots, .target = target };
    lease.pool.parallelForSteal(roots.len, &batch, Batch.one);
    var all: std.AutoHashMapUnmanaged(Id, Program) = .empty;
    var result: Count = .{};
    for (lanes) |*l| {
        if (l.failed) |err| return err;
        result.roots += l.roots;
        result.broken += l.broken;
        var it = l.seen.iterator();
        while (it.next()) |e| {
            const one = try all.getOrPutValue(a, e.key_ptr.*, .{});
            if (one.value_ptr.name.len == 0) one.value_ptr.* = e.value_ptr.* else one.value_ptr.roots += e.value_ptr.roots;
        }
    }
    var groups: std.StringArrayHashMapUnmanaged(Group) = .empty;
    var unexplained: std.ArrayList(Program) = .empty;
    var it = all.valueIterator();
    while (it.next()) |p| if (p.name.len != 0) {
        result.lacking += 1;
        if (p.needs.len == 0) {
            try unexplained.append(gpa, .{ .name = try gpa.dupe(u8, p.name), .macros = p.macros, .compiled = p.compiled, .roots = p.roots });
            continue;
        }
        const group = try groups.getOrPut(a, p.needs);
        if (!group.found_existing) group.value_ptr.* = .{ .needs = try gpa.dupe(u8, p.needs), .name = "" };
        group.value_ptr.programs += 1;
        // The one that most roots ask for is the example.
        if (group.value_ptr.name.len == 0 or p.roots > group.value_ptr.roots) {
            group.value_ptr.name = p.name;
            group.value_ptr.roots = p.roots;
        }
    };
    for (groups.keys(), groups.values()) |name, *group| {
        group.name = try gpa.dupe(u8, group.name);
        var of: std.ArrayList(S) = .empty;
        for (lanes) |*l| if (l.groups.get(name)) |some| for (some.items) |root| try of.append(gpa, try gpa.dupe(u8, root));
        std.mem.sortUnstable(S, of.items, {}, earlier);
        group.of = of.items;
        group.roots = of.items.len;
    }
    std.mem.sortUnstable(Program, unexplained.items, {}, more(Program));
    std.mem.sortUnstable(Group, groups.values(), {}, more(Group));
    result.programs = all.count();
    result.unexplained = unexplained.items;
    result.refused = try gpa.dupe(Group, groups.values());
    return result;
}

test "rust.session a score starts when each lacking program has a cause" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const unexplained = [_]Program{.{ .name = "a", .roots = 1 }};
    try t.expect((Count{ .programs = 9, .lacking = 5, .refused = &.{.{ .needs = "needs cmake", .name = "b", .programs = 5, .roots = 2 }} }).enough());
    try t.expect(!(Count{ .programs = 1000, .lacking = 1, .unexplained = &unexplained }).enough());
    try t.expect(!(Count{ .programs = 1000, .broken = 1 }).enough());
    const one = Group{ .needs = "needs cmake", .name = "b-1.0.0", .programs = 2, .roots = 2, .of = &.{ "c-1.0.0", "d-1.0.0" } };
    var out: Io.Writer.Allocating = .init(a);
    try (Count{ .programs = 9, .lacking = 2, .roots = 2, .refused = &.{one} }).print(&out.writer);
    try t.expectStringEndsWith(out.written(), "  2 roots  refused, needs cmake: 2 programs, such as b-1.0.0\n    c-1.0.0 d-1.0.0\n");
}
