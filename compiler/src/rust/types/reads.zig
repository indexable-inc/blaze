//! What each answer about a program's own crates was made from, while one lane makes it. `reuse.zig` keeps this for the
//! next check, which then does again only what reads something that changed.
//!
//! An answer that a cache gives is a read of all that it was made from, by a reference to it. A question that finds
//! nothing is a read too: of the bucket or the scope that has nothing. What the crates below say is never recorded,
//! because a check on others starts from nothing.
const std = @import("std");
const A = std.mem.Allocator;
const Def = @import("../ids.zig").Def;
const IdMap = @import("../map.zig").Map;
const ArrayList = std.ArrayList;

pub const Kind = enum(u2) {
    /// Of this lane: what one answer in a cache was made from.
    node,
    /// An answer of `cache.zig`, by its place in the table.
    step,
    /// One `Part` of a definition's source, by `Reads.fact`.
    fact,
    /// Of this lane: a key of the impl index.
    bucket,
};
pub const Ref = packed struct(u32) {
    index: u30,
    kind: Kind,

    pub const none: Ref = .{ .index = std.math.maxInt(u30), .kind = .node };
    /// Something was refused on the way, so whoever read it is asked again each time.
    pub const faulty: Ref = .{ .index = 0, .kind = .fact };
};
/// What can change in a definition without the rest: its declaration, what follows `=` or stands in its braces, which
/// definitions lie in it, and the traits that are in scope in a module.
pub const Part = enum(u2) { shell, body, children, scope };

/// Every use of a database crate names its dependency. Zig fields are public, so even the
/// backing slice names the only context where arbitrary reads are free (setup, replay and tests).
pub fn Crates(comptime Names: type) type {
    return struct {
        const Self = @This();
        const defs = @import("../names/defs.zig");
        pub const Crate = Names;
        unkept: []const *const Names,

        pub inline fn fact(c: Self, q: anytype, d: Def, part: Part) *const Names {
            q.read(d, part);
            return c.unkept[d.crate];
        }

        /// Reuse.world covers `options`, loaded crates, root attributes, name faults and language items. A body-only
        /// splice cannot change these. What only the expansion of a crate reads is in no key of a
        /// body of the program's own crates.
        pub inline fn inReuseKey(c: Self) []const *const Names {
            return c.unkept;
        }

        pub inline fn forReport(c: Self, i: usize) *const Names {
            return c.unkept[i];
        }

        /// Facts names a definition by its parent, kind and name. Never expose other columns here.
        pub inline fn identity(
            c: Self,
            d: Def,
            comptime field: enum { parent, kind, name },
        ) @FieldType(defs.Row, @tagName(field)) {
            return c.unkept[d.crate].column(d, @field(std.meta.FieldEnum(defs.Row), @tagName(field)));
        }

        /// The caller has asked for a bucket containing both impls, in source order.
        pub inline fn bucketOrder(c: Self, d: Def, other: Def) bool {
            return c.unkept[d.crate].follows(d, other);
        }

        pub inline fn traitsInScope(c: Self, q: anytype, p: defs.Place) []const Def {
            const home = c.unkept[@backingInt(q.current)];
            if (comptime @hasDecl(Names, "scopeAt")) {
                const module = home.scopeAt(p) orelse return &.{};
                q.read(module, .scope);
            }
            return home.traitsInScope(p);
        }
    };
}

/// Owner, kind, payload and name, as the impl index spells its keys.
pub const Bucket = [4]u32;
/// What `check.zig` asks about one definition.
pub const Ask = enum(u2) { answer, rule, body };
/// A question that found nothing wrong.
pub const Unit = struct { position: u32, ask: Ask, from: Ref };
pub const Step = struct { slot: u32, from: Ref };
pub const Range = struct { start: u32 = 0, len: u32 = 0 };

pub const Reads = struct {
    a: A,
    /// Where the definitions of each crate start, and how many lie below the program's own.
    offsets: []const usize,
    below: usize,
    /// Topics of a definition: those of `cache.zig`, then the type that a use gives a constant argument.
    width: usize,

    nodes: ArrayList(Range) = .empty,
    edges: ArrayList(Ref) = .empty,
    steps: ArrayList(Step) = .empty,
    units: ArrayList(Unit) = .empty,
    buckets: std.array_hash_map.Auto(Bucket, void) = .empty,
    /// What was read for a node after its frame was closed.
    late: IdMap(Late, void) = .empty,

    open_frames: ArrayList(Frame) = .empty,
    /// Those inside the innermost of `open_frames` that found no memory. Then `broken` is set.
    lost_frames: u32 = 0,
    pending: ArrayList(Ref) = .empty,
    serial: u32 = 0,
    recent: [1 << recent_bits]u64 = @splat(0),
    /// Memory ran out or there is too much, so nothing of it may be kept.
    broken: bool = false,

    const recent_bits = 10;
    const Frame = struct { start: u32, serial: u32, id: ?u30 = null };
    const Late = struct { node: u32, ref: Ref };

    fn own(r: *const Reads, d: Def) ?usize {
        const at = r.offsets[d.crate] + d.index;
        return if (at < r.below) null else at - r.below;
    }

    pub fn touch(r: *Reads, ref: Ref) void {
        if (ref == Ref.none or r.open_frames.items.len == 0) return;
        const frame = &r.open_frames.items[r.open_frames.items.len - 1];
        // An answer that this frame made and takes again.
        if (ref.kind == .node and frame.id == ref.index) return;
        const serial = frame.serial;
        const key = @as(u64, serial) << 32 | @as(u32, @bitCast(ref));
        const slot = &r.recent[(key *% 0x9e3779b97f4a7c15) >> (64 - recent_bits)];
        if (slot.* == key) return;
        slot.* = key;
        r.pending.append(r.a, ref) catch {
            r.broken = true;
        };
    }

    pub fn fact(r: *Reads, d: Def, part: Part) void {
        const at = r.own(d) orelse return;
        r.touch(.{ .kind = .fact, .index = @intCast(factAt(at, part)) });
    }

    /// Zero is `faulty`.
    pub fn factAt(position: usize, part: Part) usize {
        return 1 + position * std.enums.values(Part).len + @backingInt(part);
    }

    pub fn step(r: *Reads, d: Def, topic: usize) void {
        const at = r.own(d) orelse return;
        r.touch(.{ .kind = .step, .index = @intCast(at * r.width + topic) });
    }

    /// What the innermost open frame reads makes this answer of `d`, which is no question of its own.
    pub fn give(r: *Reads, d: Def, topic: usize) void {
        const at = r.own(d) orelse return;
        r.steps.append(r.a, .{ .slot = @intCast(at * r.width + topic), .from = r.here() }) catch {
            r.broken = true;
        };
    }

    pub fn bucket(r: *Reads, key: Bucket) void {
        const slot = r.buckets.getOrPut(r.a, key) catch {
            r.broken = true;
            return;
        };
        r.touch(.{ .kind = .bucket, .index = @intCast(slot.index) });
    }

    pub fn open(r: *Reads) void {
        r.serial +%= 1;
        // A number that comes again would hide reads.
        if (r.serial == 0) r.broken = true;
        // Each `close` takes the frame of its `open`.
        if (r.lost_frames == 0) {
            if (r.open_frames.append(r.a, .{ .start = @intCast(r.pending.items.len), .serial = r.serial })) {
                return;
            } else |_| {}
        }
        r.broken = true;
        r.lost_frames += 1;
    }

    /// What was read since `open`. The caller tells the frame around it, if that depends on it.
    pub fn close(r: *Reads) Ref {
        if (r.endLost()) return .faulty;
        const f = r.open_frames.pop().?;
        const list = r.pending.items[f.start..];
        defer r.pending.shrinkRetainingCapacity(f.start);
        if (f.id == null) switch (list.len) {
            0 => return .none,
            1 => return list[0],
            else => {},
        };
        const id = f.id orelse r.node() orelse return .faulty;
        r.nodes.items[id] = .{ .start = @intCast(r.edges.items.len), .len = @intCast(list.len) };
        r.edges.appendSlice(r.a, list) catch {
            r.broken = true;
        };
        return .{ .kind = .node, .index = id };
    }

    fn endLost(r: *Reads) bool {
        if (r.lost_frames == 0) return false;
        r.lost_frames -= 1;
        return true;
    }

    fn node(r: *Reads) ?u30 {
        const id = std.math.cast(u30, r.nodes.items.len) orelse {
            r.broken = true;
            return null;
        };
        r.nodes.append(r.a, .{}) catch {
            r.broken = true;
            return null;
        };
        return id;
    }

    /// What the innermost open frame will have read when it closes, for an answer that is stored before that.
    pub fn here(r: *Reads) Ref {
        if (r.open_frames.items.len == 0 or r.lost_frames != 0) return .faulty;
        const f = &r.open_frames.items[r.open_frames.items.len - 1];
        if (f.id == null) f.id = r.node() orelse return .faulty;
        return .{ .kind = .node, .index = f.id.? };
    }

    /// Whoever read `node`, which `here` gave, has read `ref` too, also if its frame is closed.
    pub fn also(r: *Reads, of_: Ref, ref: Ref) void {
        if (of_.kind != .node or ref == Ref.none or ref == of_) return;
        r.late.put(r.a, .{ .node = of_.index, .ref = ref }, {}) catch {
            r.broken = true;
        };
    }

    /// A question about `d` that found nothing wrong. One about a crate below is kept with that crate.
    pub fn unit(r: *Reads, d: Def, ask: Ask, from_: Ref) void {
        const at = r.own(d) orelse return;
        r.units.append(r.a, .{ .position = @intCast(at), .ask = ask, .from = from_ }) catch {
            r.broken = true;
        };
    }

    /// After the last question of the lane.
    pub fn finish(r: *Reads) void {
        std.debug.assert(r.open_frames.items.len == 0 and r.lost_frames == 0);
        r.join() catch {
            r.broken = true;
        };
    }

    fn join(r: *Reads) A.Error!void {
        const list = try r.a.alloc(Late, r.late.count());
        var it = r.late.keyIterator();
        for (list) |*x| x.* = it.next().?.*;
        std.mem.sort(Late, list, {}, struct {
            fn before(_: void, x: Late, y: Late) bool {
                return if (x.node != y.node) x.node < y.node else @as(u32, @bitCast(x.ref)) < @as(u32, @bitCast(y.ref));
            }
        }.before);
        var at: usize = 0;
        while (at < list.len) {
            const id = list[at].node;
            // What its frame read becomes a node of its own.
            const first = r.node() orelse return;
            r.nodes.items[first] = r.nodes.items[id];
            const start = r.edges.items.len;
            try r.edges.append(r.a, .{ .kind = .node, .index = first });
            while (at < list.len and list[at].node == id) : (at += 1) try r.edges.append(r.a, list[at].ref);
            r.nodes.items[id] = .{ .start = @intCast(start), .len = @intCast(r.edges.items.len - start) };
        }
    }

    pub fn of(r: *const Reads, id: u30) []const Ref {
        const n = r.nodes.items[id];
        return r.edges.items[n.start..][0..n.len];
    }

    /// A finished copy in `a`, so the caller's per-program arena can be released.
    pub fn clone(r: *const Reads, a: A) A.Error!*Reads {
        std.debug.assert(r.open_frames.items.len == 0);
        std.debug.assert(r.lost_frames == 0);
        const out = try a.create(Reads);
        var buckets: std.array_hash_map.Auto(Bucket, void) = .empty;
        try buckets.ensureTotalCapacity(a, r.buckets.count());
        for (r.buckets.keys()) |key| buckets.putAssumeCapacity(key, {});
        out.* = .{
            .a = a,
            .offsets = r.offsets,
            .below = r.below,
            .width = r.width,
            .nodes = .fromOwnedSlice(try a.dupe(Range, r.nodes.items)),
            .edges = .fromOwnedSlice(try a.dupe(Ref, r.edges.items)),
            .steps = .fromOwnedSlice(try a.dupe(Step, r.steps.items)),
            .units = .fromOwnedSlice(try a.dupe(Unit, r.units.items)),
            .buckets = buckets,
            .broken = r.broken,
        };
        return out;
    }
};

/// By key, what each answer of a table was made from. Without a recorder it does nothing.
pub fn Origins(comptime K: type) type {
    return struct {
        at: IdMap(K, Ref) = .empty,

        const Self = @This();

        /// The answer of `key` is taken.
        pub fn met(o: *const Self, r: ?*Reads, key: K) void {
            if (r) |x| x.touch(o.of(key));
        }

        pub fn of(o: *const Self, key: K) Ref {
            return o.at.get(key) orelse .faulty;
        }

        /// The answer of `key` is made from what the innermost frame reads.
        pub fn made(o: *Self, r: ?*Reads, key: K) void {
            if (r) |x| o.put(x, key, x.here());
        }

        /// Closes the frame that was opened for the answer of `key`. Whoever asked depends on it, also when there is
        /// none.
        pub fn close(o: *Self, r: ?*Reads, key: K) void {
            const x = r orelse return;
            const from_ = x.close();
            x.touch(from_);
            o.put(x, key, from_);
        }

        fn put(o: *Self, r: *Reads, key: K, ref: Ref) void {
            o.at.put(r.a, key, ref) catch {
                r.broken = true;
            };
        }
    };
}

/// What the fields of a struct that outlives one question keep from it. An answer that is taken from one without a word
/// about what it was made from is a read that no later check knows of, so the struct names every field here or does not
/// compile.
pub const Keeps = struct {
    /// Answers. Taking one tells the recorder what it was made from.
    recorded: []const []const u8 = &.{},
    /// Answers that nobody takes while reads are recorded, or that only a program has whose graph is never kept: see
    /// `keeping` in `check.zig`.
    unkept: []const []const u8 = &.{},
    /// No answers: what the check was given, what the running question needs, memory, counts for tests.
    nothing: []const []const u8 = &.{},

    pub fn names(comptime k: Keeps, comptime T: type) void {
        @setEvalBranchQuota(20_000);
        const all = k.recorded ++ k.unkept ++ k.nothing;
        const fields = @typeInfo(T).@"struct".field_names;
        for (fields) |field| {
            var times: usize = 0;
            for (all) |x| times += @intFromBool(std.mem.eql(u8, x, field));
            if (times != 1) {
                @compileError("'" ++
                    field ++
                    "' of " ++
                    @typeName(T) ++
                    " outlives a question: name it once in `keeps`, and if it holds answers, record what each was made from");
            }
        }
        if (all.len != fields.len) {
            @compileError("`keeps` of " ++ @typeName(T) ++ " names a field that it does not have");
        }
    }
};

/// For an answer that is kept beside no cache: what `here` gives, and `none` without a recorder.
pub inline fn origin(q: anytype) Ref {
    return if (from(q)) |r| r.here() else .none;
}

/// An answer with this `origin` is taken.
pub inline fn met(q: anytype, ref: Ref) void {
    if (from(q)) |r| r.touch(ref);
}

/// The recorder of `q`, a worker or a stand-in of a small test. Null when nobody keeps what is read.
pub inline fn from(q: anytype) ?*Reads {
    return if (comptime @hasField(std.meta.Child(@TypeOf(q)), "reads")) q.reads else null;
}

test "rust.reads a frame holds each read once, and one that was named early is found whole" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    var r: Reads = .{ .a = arena.allocator(), .offsets = &.{ 0, 10 }, .below = 10, .width = 4 };
    const below: Def = .{ .crate = 0, .index = 3 };
    const d: Def = .{ .crate = 1, .index = 2 };
    r.open();
    r.fact(below, .shell);
    r.step(below, 1);
    try t.expectEqual(Ref.none, r.close());
    r.open();
    r.fact(d, .shell);
    r.fact(d, .shell);
    const one = r.close();
    try t.expectEqual(Ref{ .kind = .fact, .index = 9 }, one);
    r.open();
    r.touch(one);
    r.open();
    const early = r.here();
    // The same read in an inner frame counts there too.
    r.touch(one);
    r.step(d, 3);
    try t.expectEqual(early, r.here());
    try t.expectEqual(early, r.close());
    r.touch(early);
    r.touch(one);
    r.bucket(.{ 1, 2, 3, 0 });
    const all = r.close();
    try t.expectEqualSlices(Ref, &.{ one, .{ .kind = .step, .index = 11 } }, r.of(early.index));
    try t.expectEqualSlices(Ref, &.{ one, early, .{ .kind = .bucket, .index = 0 } }, r.of(all.index));
    try t.expectEqual(Ref.faulty, r.here());
    // Read for `early` after it closed, twice.
    const step: Ref = .{ .kind = .step, .index = 8 };
    for (0..2) |_| r.also(early, step);
    r.also(early, .none);
    var table: Origins(Def) = .{};
    r.open();
    table.met(&r, d);
    r.open();
    r.step(d, 0);
    table.close(&r, d);
    table.met(&r, d);
    const both = r.close();
    try t.expectEqual(step, table.of(d));
    r.finish();
    try t.expectEqualSlices(Ref, &.{ .faulty, step }, r.of(both.index));
    const now = r.of(early.index);
    try t.expectEqual(2, now.len);
    try t.expectEqual(step, now[1]);
    try t.expectEqualSlices(Ref, &.{ one, .{ .kind = .step, .index = 11 } }, r.of(now[0].index));
    try t.expect(!r.broken);
}

test "rust.reads without memory every frame still closes and nothing may be kept" {
    const t = std.testing;
    const d: Def = .{ .crate = 1, .index = 2 };
    var failed: usize = 0;
    for (0..100) |n| {
        var arena = std.heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        var failing = std.testing.FailingAllocator.init(arena.allocator(), .{ .fail_index = n });
        var r: Reads = .{ .a = failing.allocator(), .offsets = &.{ 0, 10 }, .below = 10, .width = 4 };
        // Deep enough to grow the list of frames more than once.
        for (0..40) |i| {
            r.open();
            r.step(d, i);
            if (i % 3 == 0) _ = r.here();
        }
        for (0..40) |i| {
            // Others open and close inside it first.
            if (i % 3 != 0) {
                r.open();
                r.fact(d, .shell);
                r.open();
                r.step(d, i);
                _ = r.close();
                r.touch(r.close());
            }
            r.touch(r.close());
        }
        r.finish();
        try t.expectEqual(0, r.pending.items.len);
        try t.expectEqual(failing.has_induced_failure, r.broken);
        failed += @intFromBool(r.broken);
        if (!r.broken) break;
    } else return error.NeverWhole;
    try t.expect(failed > 5);
}
