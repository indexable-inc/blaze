//! What a check keeps for the next one of the same program, so that this one asks again only what reads something that
//! changed: each question that found nothing wrong, with all that it read, down to the digests of `facts.zig`.
//!
//! A part of the source that changed makes suspect the answers that were made from it. Each is made again, and where
//! its digest is the old one, nothing above it is looked at: an edit in a body reaches those who need only the
//! signature no more than a comment does. What has no digest, such as a checked body, counts as changed.
const std = @import("std");
const ids = @import("ids.zig");
const cache = @import("types/cache.zig");
const constant = @import("types/solve/constant.zig");
const reads = @import("types/reads.zig");
const digest = @import("types/digest.zig");
const facts_mod = @import("facts.zig");
const Facts = facts_mod.Facts;
const Reads = reads.Reads;
const Database = @import("session.zig").Database;
const Team = @import("../fast/team.zig").Team;
const IdMap = @import("map.zig").Map;
const Def = ids.Def;
const A = std.mem.Allocator;
const List = std.ArrayList;
const DynamicBitSetUnmanaged = std.DynamicBitSetUnmanaged;
const heap = std.heap;
const math = std.math;
const mem = std.mem;
const query = @import("types/query.zig");
const assert = std.debug.assert;
const meta = std.meta;
pub const Scope = @import("types/portable.zig").CrateScope;
const hash = std.hash;

/// Topics of a definition in a step: see `Reads.width`.
pub const width = cache.Table.width + 1;
const version = 5;

const Kind = enum(u3) { fact, bucket, node, step, unit, piece };
/// The same in the graph of a check and in its file.
const Vertex = packed struct(u32) {
    index: u29,
    kind: Kind,
    /// The first fact, which always counts as changed.
    const faulty: Vertex = .{ .kind = .fact, .index = 0 };
    const nothing: Vertex = .{ .kind = .fact, .index = math.maxInt(u29) };
};
/// `what` is a place in `names` times four plus a `reads.Part`.
const Fact = extern struct { digest: u128, what: u32, pad: [3]u32 = @splat(0) };
const Bucket = extern struct { name: u128, digest: u128 };
/// `what` is a place in `names` times `width` plus a topic. The digest is zero for what is never compared.
const Step = extern struct { digest: u128, what: u32, from: Vertex, pad: [2]u32 = @splat(0) };
/// `what` is a place in `names` times four plus a `reads.Ask`.
const Unit = extern struct { what: u32, from: Vertex };
const Node = extern struct { start: u32, len: u32 };
/// What `Also` made: a name of its own, and where it is in `bytes`.
const Piece = extern struct { name: u128, from: Vertex, start: u32, len: u32, pad: u32 = 0 };

const Head = extern struct {
    /// Of all that follows. By Wyhash, as for images: XxHash3 of the standard library takes twenty times as long.
    sum: u64 = undefined,
    pad: u64 = 0,
    key: Key,
    counts: [9]u32,
    last: [3]u32 = @splat(0),
};
pub const Key = [32]u8;
pub const head_size = @sizeOf(Head);

/// Fallback reuse graph covering only a contiguous shared library prefix `below .. limit`.
pub const Seed = struct {
    key: Key,
    bytes: []align(16) const u8,
    limit: usize,
};

/// Validated graph and its definition place map borrowed from an earlier target on the same shelf.
pub const Donor = struct {
    graph: Graph,
    places: []const u32,

    pub fn unitName(d: *const Donor, unit: u32) u128 {
        assert(unit < d.graph.units.len);
        return d.graph.names[d.graph.units[unit].what / 4];
    }
};

/// Pre-validated shared library-prefix reuse graph kept across targets on one shelf.
pub const LoadedSeed = struct {
    read_key: Key,
    old: Graph,
    places: []const u32,
    red: DynamicBitSetUnmanaged,
    buckets: IdMap(u128, u128),
    all_held: bool = false,

    pub fn cloneDonor(l: *const LoadedSeed, a: A) A.Error!Donor {
        return .{
            .graph = try l.old.cloneDonorGraph(a),
            .places = try a.dupe(u32, l.places),
        };
    }
};

/// Immutable lookup tables derived once from `Facts` and `db.index`, shared across targets on one shelf.
pub const Lookup = struct {
    a: A,
    buckets: IdMap(u128, u128),
    names: ?IdMap(u128, u32) = null,

    pub fn init(a: A, facts: *const Facts) A.Error!Lookup {
        return .{ .a = a, .buckets = try facts.buckets(a) };
    }

    pub fn initNames(a: A, facts: *const Facts) A.Error!IdMap(u128, u32) {
        var out: IdMap(u128, u32) = .empty;
        try out.ensureTotalCapacity(a, @intCast(facts.names.len));
        for (facts.names, 0..) |name, i| out.putAssumeCapacity(name, @intCast(i));
        return out;
    }

    pub fn namePositions(l: *Lookup, facts: *const Facts) A.Error!*const IdMap(u128, u32) {
        if (l.names == null) l.names = try initNames(l.a, facts);
        return &l.names.?;
    }
};

/// A validated reuse graph together with the world key it matched.
pub const VerifiedGraph = struct {
    key: Key,
    graph: Graph,
};

/// The columns of a file, in its order: larger alignments first.
const Graph = struct {
    names: []const u128 = &.{},
    facts: []const Fact = &.{},
    buckets: []const Bucket = &.{},
    steps: []const Step = &.{},
    pieces: []const Piece = &.{},
    units: []const Unit = &.{},
    nodes: []const Node = &.{},
    edges: []const Vertex = &.{},
    text: []const u8 = &.{},

    const columns = meta.fieldNames(Graph);

    fn cloneDonorGraph(g: *const Graph, a: A) A.Error!Graph {
        var out: Graph = .{};
        inline for (.{ "names", "facts", "buckets", "steps", "units", "nodes", "edges" }) |name| {
            const col = @field(g, name);
            if (col.len != 0) @field(out, name) = try a.dupe(meta.Elem(@FieldType(Graph, name)), col);
        }
        return out;
    }

    const checksum_chunk: usize = 1 << 20;
    const checksum_stack_chunks: usize = 2048; // 2 GiB stack budget before streaming fallback.

    fn checksumChunk(payload: []const u8, i: usize) u64 {
        const start = i * checksum_chunk;
        const end = @min(start + checksum_chunk, payload.len);
        return mem.nativeToLittle(u64, hash.Wyhash.hash(0, payload[start..end]));
    }

    fn checksumStream(payload: []const u8) u64 {
        const chunks = (payload.len + checksum_chunk - 1) / checksum_chunk;
        var h = hash.Wyhash.init(0);
        for (0..chunks) |i| {
            const s = checksumChunk(payload, i);
            h.update(mem.asBytes(&s));
        }
        return h.final();
    }

    /// Deterministic fixed-chunk Wyhash over `payload`. Produces the exact same checksum for any `team` size.
    fn checksum(payload: []const u8, team: Team) u64 {
        if (payload.len <= checksum_chunk) return hash.Wyhash.hash(0, payload);
        const chunks = (payload.len + checksum_chunk - 1) / checksum_chunk;
        var stack_sums: [checksum_stack_chunks]u64 = undefined;
        if (chunks > stack_sums.len) return checksumStream(payload);
        const sums = stack_sums[0..chunks];
        if (team.size() <= 1) {
            for (sums, 0..) |*s, i| s.* = checksumChunk(payload, i);
        } else {
            const Ctx = struct {
                payload: []const u8,
                sums: []u64,

                fn one(ctx: *@This(), _: usize, i: usize) void {
                    ctx.sums[i] = checksumChunk(ctx.payload, i);
                }
            };
            var ctx: Ctx = .{ .payload = payload, .sums = sums };
            team.each(chunks, &ctx, Ctx.one);
        }
        return hash.Wyhash.hash(0, mem.sliceAsBytes(sums));
    }

    fn bytes(g: *const Graph, a: A, key: Key, team: Team) A.Error![]align(16) u8 {
        var head: Head = .{ .key = key, .counts = undefined };
        var size: usize = @sizeOf(Head);
        inline for (columns, &head.counts) |name, *n| {
            n.* = @intCast(@field(g, name).len);
            size += mem.sliceAsBytes(@field(g, name)).len;
        }
        const out = try a.alignedAlloc(u8, .@"16", size);
        var at: usize = @sizeOf(Head);
        inline for (columns) |name| {
            const from = mem.sliceAsBytes(@field(g, name));
            @memcpy(out[at..][0..from.len], from);
            at += from.len;
        }
        @memcpy(out[0..@sizeOf(Head)], mem.asBytes(&head));
        const sum = checksum(out[16..], team);
        @memcpy(out[0..8], mem.asBytes(&sum));
        return out;
    }

    /// Null for another key, and for a file that was not written to its end.
    fn read(from: []align(16) const u8, key: Key, team: Team) ?Graph {
        if (from.len < @sizeOf(Head)) return null;
        const head: *const Head = @ptrCast(from.ptr);
        if (!mem.eql(u8, &head.key, &key)) return null;
        var g: Graph = .{};
        var at: usize = @sizeOf(Head);
        inline for (columns, head.counts) |name, n| {
            const T = meta.Elem(@FieldType(Graph, name));
            const len = @as(usize, n) * @sizeOf(T);
            if (from.len - at < len) return null;
            @field(g, name) = @as([*]const T, @ptrCast(@alignCast(from[at..].ptr)))[0..n];
            at += len;
        }
        if (at != from.len) return null;
        if (head.sum != checksum(from[16..], team)) return null;
        return g;
    }
};

/// What a check gets from who keeps the files, and leaves there.
pub const Past = struct {
    /// All that decides about a verdict and is not in the program's own crates.
    key: Key,
    /// What the last check left, of this program or of another one.
    bytes: []align(16) const u8 = &.{},
    /// Optional shared library-prefix graph to seed from on miss and write back when updated.
    shared: ?Seed = null,
    /// What to leave for the next. Null when the old stays as it is.
    left: ?[]align(16) const u8 = null,
    /// What to leave for the shared library-prefix cache. Null when unchanged or inapplicable.
    shared_left: ?[]align(16) const u8 = null,
    counts: Counts = .{},
    /// The bodies that were checked.
    bodies: []const Def = &.{},
    /// Of the program that was checked, and the key of what is left. Null when nothing was compared or kept.
    facts: ?Facts = null,
    world: Key = undefined,
    also: ?Also = null,
    /// What the check's lanes read, for answers that a build makes from theirs.
    lanes: []const *const Reads = &.{},
};

/// Someone with questions of their own, once the check has asked its own.
pub const Also = struct {
    exact: ?*[]const Key = null,
    of: *anyopaque,
    run: *const fn (*anyopaque, *Database, ?Keeping) A.Error!void,
};
/// For `Also`: bytes that it makes are kept with what was read for them. `reads` is of a worker that nobody else has.
pub const Keeping = struct { reuse: *Reuse, reads: *Reads };

/// What a check without a fault says to every later one with the same definitions: its graph, with who reads what, and
/// its facts by position. A later one compares itself with this one, not with the last.
pub const Base = struct {
    names: []u128,
    digests: []u128,
    graph: Graph,
    places: []const u32,
    /// By `Reuse.flat`, where its readers start.
    offsets: []const u32,
    readers: []const Vertex,
    /// By position times four plus `reads.Part`.
    fact_at: []const u32,
    /// Questions that nobody asked, by position times four plus `reads.Ask`: a verdict of the whole crate stood for
    /// them.
    rest: []const u32 = &.{},
    bodies: usize = 0,
    /// Of the crates from the images below, which count in the report as well.
    below: usize = 0,

    /// Null when the check left no graph.
    pub fn of(a: A, backing: A, past: *const Past) A.Error!?Base {
        const facts = past.facts orelse return null;
        const from = past.left orelse past.bytes;
        const g = Graph.read(from, past.world, .{}) orelse return null;
        if (g.units.len == 0) return null;
        const places = try Reuse.placesOf(a, backing, &facts, &g);
        const fact_at = try a.alloc(u32, facts.names.len * 4);
        @memset(fact_at, Reuse.gone);
        for (g.facts[1..], 1..) |f, i| {
            if (places[f.what / 4] == Reuse.gone) return null;
            fact_at[places[f.what / 4] * 4 + f.what % 4] = @intCast(i);
        }
        const turned: Reuse.Turned = try .of(a, &g);
        return .{
            .names = @constCast(facts.names),
            .digests = @constCast(facts.digests),
            .graph = g,
            .places = places,
            .offsets = turned.offsets,
            .readers = turned.readers,
            .fact_at = fact_at,
        };
    }

    /// Marks the questions that the graph has, by position times four plus `reads.Ask`.
    pub fn asked(b: *const Base, out: *DynamicBitSetUnmanaged) void {
        for (b.graph.units) |u| {
            const at = b.places[u.what / 4];
            // A graph that says all that a new one would can have questions about a definition that an edit took away.
            if (at != Reuse.gone) out.set(at * 4 + u.what % 4);
        }
    }
};

test "rust.reuse a kept question about a definition that is gone counts for none" {
    const t = std.testing;
    const nothing: Vertex = .nothing;
    const base: Base = .{
        .names = &.{},
        .digests = &.{},
        .graph = .{ .units = &.{
            .{ .what = 0 * 4 + 2, .from = nothing }, .{ .what = 1 * 4 + 1, .from = nothing },
            .{ .what = 2 * 4, .from = nothing },
        } },
        .places = &.{ 1, Reuse.gone, 0 },
        .offsets = &.{},
        .readers = &.{},
        .fact_at = &.{},
    };
    var out: DynamicBitSetUnmanaged = try .initEmpty(t.allocator, 8);
    defer out.deinit(t.allocator);
    base.asked(&out);
    try t.expectEqual(2, out.count());
    try t.expect(out.isSet(1 * 4 + 2) and out.isSet(0));
}

/// A program that differs from `base` in these functions, some of them new in what is `around` them, and in nothing
/// else. They have definitions that the old ones had not, and those that are `gone` are in the database no more.
pub const Edit = struct {
    base: *const Base,
    edited: []const Def,
    added: []const Def,
    gone: []const Def,
    around: []const Def,
    sought: []const @import("items/index.zig").Key,
};
/// By `reads.Ask`, the questions that were asked, and the answers that were only compared.
pub const Counts = struct { asked: [3]usize = @splat(0), compared: usize = 0 };

pub const Reuse = struct {
    a: A,
    backing: A,
    db: *Database,
    facts: Facts,
    /// Of this run, by name.
    buckets: IdMap(u128, u128),
    key: Key,
    /// Key matching `old`: equals `key` for a full-world file, or `worldUpTo(seed.key, seed.limit)` for a seed.
    read_key: Key = undefined,
    /// True when `old` was loaded from the shared library-prefix seed rather than the target's own file.
    from_seed: bool = false,
    /// Unit count of the existing valid shared library-prefix seed file, or null if absent/mismatched.
    seed_units: ?usize = null,
    old: Graph = .{},
    /// By a place in `old.names`.
    places: []const u32 = &.{},
    /// By `flat`: what changed, or reads something that did.
    red: DynamicBitSetUnmanaged = .{},
    /// True when `redden` short-circuited with zero invalidated units or pieces.
    all_held: bool = false,
    /// By position times four plus `reads.Ask`: what holds as before.
    holds: DynamicBitSetUnmanaged,
    compared: usize = 0,
    /// By name, a place in `old.pieces`.
    piece_at: IdMap(u128, u32) = .empty,
    /// The old ones that this run took. Null while nobody asked, and then all that hold stay.
    taken: ?DynamicBitSetUnmanaged = null,
    made: List(struct { name: u128, from: reads.Ref, text: []const u8 }) = .empty,

    /// After the index is built and before any question about a unit.
    pub fn start(a: A, backing: A, db: *Database, past: *const Past, team: Team) !Reuse {
        const facts: Facts = try .read(a, backing, db, team);
        var r: Reuse = .{
            .a = a,
            .backing = backing,
            .db = db,
            .facts = facts,
            .buckets = try facts.buckets(a),
            .key = undefined,
            .holds = try .initEmpty(a, facts.names.len * 4),
        };
        r.key = r.world(past.key);
        r.read_key = r.key;
        if (Graph.read(past.bytes, r.key, team)) |g| {
            r.old = g;
            if (past.shared) |seed| {
                const seed_key = r.worldUpTo(seed.key, seed.limit);
                if (Graph.read(seed.bytes, seed_key, team)) |sg| r.seed_units = sg.units.len;
            }
        } else if (past.shared) |seed| {
            const seed_key = r.worldUpTo(seed.key, seed.limit);
            if (Graph.read(seed.bytes, seed_key, team)) |g| {
                r.old = g;
                r.read_key = seed_key;
                r.from_seed = true;
                r.seed_units = g.units.len;
            }
        }
        try r.piece_at.ensureTotalCapacity(a, @intCast(r.old.pieces.len));
        for (r.old.pieces, 0..) |p, i| r.piece_at.putAssumeCapacity(p.name, @intCast(i));
        return r;
    }

    /// After an edit of bodies alone. All is as in `base` but for `left`.
    pub fn after(a: A, backing: A, db: *Database, edit: Edit) !Reuse {
        const base = edit.base;
        const lower = db.base.?;
        const facts: Facts = .{
            .db = db,
            .crates = lower.offsets.len,
            .below = lower.definitions.len,
            .names = base.names,
            .digests = base.digests,
        };
        facts.call(base.names, edit.added);
        return .{
            .a = a,
            .backing = backing,
            .db = db,
            .facts = facts,
            .buckets = .empty,
            .key = undefined,
            .holds = .{},
            .old = base.graph,
            .places = base.places,
        };
    }

    /// The piece that an earlier run made under this name, if all that it read is as it was.
    pub fn piece(r: *Reuse, name: u128) A.Error!?[]const u8 {
        if (r.taken == null) r.taken = try .initEmpty(r.a, r.old.pieces.len);
        const at = r.piece_at.get(name) orelse return null;
        if (r.red.isSet(flat(&r.old, .{ .kind = .piece, .index = @intCast(at) }))) return null;
        r.taken.?.set(at);
        return r.last(name);
    }

    /// The same, also when it says something else today.
    pub fn last(r: *const Reuse, name: u128) ?[]const u8 {
        const p = r.old.pieces[r.piece_at.get(name) orelse return null];
        return r.old.text[p.start..][0..p.len];
    }

    /// It says something else today, or is not wanted.
    pub fn drop(r: *Reuse, name: u128) void {
        if (r.piece_at.get(name)) |at| if (r.taken) |*t| t.unset(at);
    }

    /// Keeps a piece that was made from what `from` says. `text` is copied.
    pub fn keepPiece(r: *Reuse, name: u128, from: reads.Ref, text: []const u8) A.Error!void {
        r.drop(name);
        try r.made.append(r.a, .{ .name = name, .from = from, .text = try r.a.dupe(u8, text) });
    }

    /// Null for a place without a definition, or none.
    fn definition(r: *const Reuse, place: u32) ?Def {
        if (place == gone) return null;
        const d = r.db.definitions[r.facts.below + place];
        return if (d == Def.none) null else d;
    }

    /// By `reads.Ask`, what has to be asked, but for what is new.
    pub fn left(r: *Reuse, edit: Edit, workers: []const *Database.Worker, team: Team) ![3][]const Def {
        const g = &r.old;
        var arena: heap.ArenaAllocator = .init(r.backing);
        defer arena.deinit();
        const a = arena.allocator();
        r.red = try .initEmpty(r.a, total(g));
        r.red.set(0);
        var queue: List(u32) = .empty;
        try queue.append(a, 0);
        for (try r.facts.again(a, r.backing, edit.base.digests, edit.edited, edit.around)) |part| {
            const at = edit.base.fact_at[part];
            if (at == gone) continue;
            r.red.set(at);
            try queue.append(a, at);
        }
        // What named one of these can stand in a body that says what it did.
        for (edit.gone) |d| {
            for (edit.base.fact_at[r.facts.position(d).? * facts_mod.parts ..][0..facts_mod.parts]) |at| {
                if (at != gone and !r.red.isSet(at)) {
                    r.red.set(at);
                    try queue.append(a, at);
                }
            }
        }
        for (edit.sought) |k| {
            const name = r.facts.bucketName(.{ k.owner, k.tag, k.payload, @backingInt(k.name) });
            for (g.buckets, g.facts.len..) |b, i| {
                if (b.name == name) {
                    r.red.set(i);
                    try queue.append(a, @intCast(i));
                }
            }
        }
        var out: [3]List(Def) = @splat(.empty);
        const units = flat(g, .{ .kind = .unit, .index = 0 });
        for (try r.spread(
            a,
            &queue,
            .{ .offsets = edit.base.offsets, .readers = edit.base.readers },
            workers,
            team,
        )) |at| {
            if (at >= units and at < units + g.units.len) {
                const what = g.units[at - units].what;
                if (r.definition(r.places[what / 4])) |d| try out[what % 4].append(r.a, d);
            }
        }
        for (edit.base.rest) |what| if (r.definition(what / 4)) |d| try out[what % 4].append(r.a, d);
        for (&out) |*list| mem.sort(Def, list.items, {}, struct {
            fn before(_: void, x: Def, y: Def) bool {
                return if (x.crate != y.crate) x.crate < y.crate else x.index < y.index;
            }
        }.before);
        return .{ out[0].items, out[1].items, out[2].items };
    }

    fn hashCrate(h: *std.crypto.hash.Blake3, facts: *const Facts, c: *const @import("names/crate.zig").Crate) void {
        c.options.hash(h);
        // `TypeId` crate digests hash each dependency's crate identity.
        h.update(mem.asBytes(&c.options.deps.len));
        for (c.options.deps) |dep| h.update(mem.asBytes(&@as(u32, @backingInt(dep.crate.options.id))));
        h.update(&.{@intFromBool(c.quotes)});
        // Knowing a dependency does not load its impls. A path can load it without changing any impl.
        h.update(mem.asBytes(&c.loaded.items.len));
        h.update(mem.sliceAsBytes(c.loaded.items));
        h.update(&.{@intFromBool(c.procedural)});
        // Foreign hooks are declarations, absent from the provider index above.
        for (c.langItems()) |entry| {
            const parent = c.column(entry.def, .parent);
            if (parent == Def.none or c.column(parent, .kind) != .foreign_mod) continue;
            h.update(mem.asBytes(&facts.name(entry.def)));
            const name = c.symbols.get(entry.name);
            h.update(mem.asBytes(&name.len));
            h.update(name);
        }
        h.update(mem.asBytes(&@as(u128, 0)));
        for (c.foreign.items) |other| {
            h.update(mem.asBytes(&if (other) |x|
                @as(u32, @backingInt(x.options.id))
            else
                @as(u32, math.maxInt(u32))));
        }
        // What a wrong name hides can be missing anywhere.
        for (c.faults()) |f| {
            h.update(mem.asBytes(&[2]u32{ @backingInt(f.code), @intCast(f.text.len) }));
            h.update(f.text);
        }
        // Its attributes switch features on, everywhere in the crate.
        if (c.rootModule()) |root| {
            h.update(mem.asBytes(&facts.digests[
                facts.position(root).? * facts_mod.parts +
                    @backingInt(reads.Part.shell)
            ]));
        }
    }

    /// With what no question says that it reads, covering crates in `facts.crates .. scope.limit` plus optional
    /// isolated target crate `scope.extra`.
    /// A crate's settings are in it whole, and what only its expansion read is not: that is in the definitions,
    /// which `facts.zig` compares.
    pub fn worldKeyScoped(db: *const Database, facts: *const Facts, key: Key, scope: Scope) Key {
        assert(scope.limit >= facts.crates);
        assert(scope.limit <= db.crates.unkept.len);
        if (scope.extra) |extra| {
            assert(extra >= scope.limit);
            assert(extra < db.crates.unkept.len);
        }
        if (scope.limit < db.crates.unkept.len) {
            for (db.crates.unkept[scope.limit..]) |c| assert(c.langItems().len == 0);
        }
        var h = std.crypto.hash.Blake3.init(.{});
        h.update(&.{ version, @intFromBool(db.obligations), @intFromBool(db.quotes) });
        h.update(&key);
        for (std.enums.values(query.LangItem)) |item| {
            h.update(mem.asBytes(&if (db.langs.get(item)) |d| facts.name(d) else @as(u128, 0)));
        }
        h.update(mem.asBytes(&db.teardowns.items.len));
        for (db.teardowns.items) |d| h.update(mem.asBytes(&@as(u128, facts.name(d))));
        for (db.crates.unkept[facts.crates..scope.limit]) |c| hashCrate(&h, facts, c);
        if (scope.extra) |extra| hashCrate(&h, facts, db.crates.unkept[extra]);
        var out: Key = undefined;
        h.final(&out);
        return out;
    }

    pub fn worldKey(db: *const Database, facts: *const Facts, key: Key, limit: usize) Key {
        return worldKeyScoped(db, facts, key, .{ .limit = limit });
    }

    /// Validates `bytes` once against `worldKeyScoped(db, facts, key, scope)` without copying or running `redden`.
    pub fn readMatchingScoped(
        db: *const Database,
        facts: *const Facts,
        key: Key,
        bytes: []align(16) const u8,
        scope: Scope,
        team: Team,
    ) ?VerifiedGraph {
        const expected = worldKeyScoped(db, facts, key, scope);
        const g = Graph.read(bytes, expected, team) orelse return null;
        return .{ .key = expected, .graph = g };
    }

    /// Validates `bytes` once against `worldKey(db, facts, key, limit)` without copying or running `redden`.
    pub fn readMatching(
        db: *const Database,
        facts: *const Facts,
        key: Key,
        bytes: []align(16) const u8,
        limit: usize,
        team: Team,
    ) ?VerifiedGraph {
        return readMatchingScoped(db, facts, key, bytes, .{ .limit = limit }, team);
    }

    /// Returns the unit count from a graph header if `bytes` starts with a header matching `key`
    /// and its declared column sizes exactly equal `total_graph_bytes`.
    pub fn graphHeaderUnits(bytes: []align(16) const u8, key: Key, total_graph_bytes: usize) ?usize {
        if (bytes.len < @sizeOf(Head) or total_graph_bytes < @sizeOf(Head)) return null;
        const head: *const Head = @ptrCast(bytes.ptr);
        if (!mem.eql(u8, &head.key, &key)) return null;
        var at: usize = @sizeOf(Head);
        inline for (Graph.columns, head.counts) |name, n| {
            const T = meta.Elem(@FieldType(Graph, name));
            const len = @as(usize, n) * @sizeOf(T);
            if (total_graph_bytes - at < len) return null;
            at += len;
        }
        if (at != total_graph_bytes) return null;
        const unit_column = comptime meta.fieldIndex(Graph, "units").?;
        return head.counts[unit_column];
    }

    fn worldUpTo(r: *const Reuse, key: Key, limit: usize) Key {
        return worldKey(r.db, &r.facts, key, limit);
    }

    fn world(r: *const Reuse, key: Key) Key {
        return r.worldUpTo(key, r.db.crates.unkept.len);
    }

    /// Opens a `beside` reuse view from an already-validated graph using shared bucket and name-position tables.
    pub fn besideVerified(
        a: A,
        backing: A,
        db: *Database,
        known: Facts,
        buckets: IdMap(u128, u128),
        name_positions: *const IdMap(u128, u32),
        key: Key,
        verified: VerifiedGraph,
        from_seed: bool,
        own_scope: Scope,
        workers: []const *Database.Worker,
        team: Team,
    ) !Reuse {
        const own_key = if (from_seed) worldKeyScoped(db, &known, key, own_scope) else verified.key;
        var r: Reuse = .{
            .a = a,
            .backing = backing,
            .db = db,
            .facts = known,
            .buckets = buckets,
            .key = own_key,
            .read_key = verified.key,
            .from_seed = from_seed,
            .seed_units = if (from_seed) verified.graph.units.len else null,
            .old = verified.graph,
            .holds = .{},
        };
        try r.reddenWith(name_positions, workers, team);
        return r;
    }

    /// Opens an empty `beside` reuse view when neither the target's own file nor a seed matched.
    pub fn besideEmpty(
        a: A,
        backing: A,
        db: *Database,
        known: Facts,
        buckets: IdMap(u128, u128),
        key: Key,
        own_scope: Scope,
    ) Reuse {
        const own_key = worldKeyScoped(db, &known, key, own_scope);
        return .{
            .a = a,
            .backing = backing,
            .db = db,
            .facts = known,
            .buckets = buckets,
            .key = own_key,
            .read_key = own_key,
            .holds = .{},
        };
    }

    /// Parses and validates a shared library-prefix graph once so later targets on the same shelf skip re-validation.
    pub fn loadSeedWithLookup(
        a: A,
        backing: A,
        db: *Database,
        known: Facts,
        lookup: *Lookup,
        seed: Seed,
        workers: []const *Database.Worker,
        team: Team,
    ) !?LoadedSeed {
        const verified = readMatching(db, &known, seed.key, seed.bytes, seed.limit, team) orelse return null;
        const name_positions = try lookup.namePositions(&known);
        const r = try besideVerified(
            a,
            backing,
            db,
            known,
            lookup.buckets,
            name_positions,
            seed.key,
            verified,
            true,
            .{ .limit = db.crates.unkept.len },
            workers,
            team,
        );
        return .{
            .read_key = verified.key,
            .old = r.old,
            .places = r.places,
            .red = r.red,
            .buckets = r.buckets,
            .all_held = r.all_held,
        };
    }

    /// Opens a `beside` reuse view backed by a pre-validated `LoadedSeed` without re-reading or re-running `redden`.
    pub fn besideFromSeed(
        a: A,
        backing: A,
        db: *Database,
        known: Facts,
        key: Key,
        own_scope: Scope,
        loaded: *const LoadedSeed,
    ) Reuse {
        return .{
            .a = a,
            .backing = backing,
            .db = db,
            .facts = known,
            .buckets = loaded.buckets,
            .key = worldKeyScoped(db, &known, key, own_scope),
            .read_key = loaded.read_key,
            .from_seed = true,
            .seed_units = loaded.old.units.len,
            .old = loaded.old,
            .places = loaded.places,
            .red = loaded.red,
            .all_held = loaded.all_held,
            .holds = .{},
        };
    }

    /// Clones only this target's validated graph columns and place map into `a` for later targets to borrow.
    pub fn cloneDonor(r: *const Reuse, a: A) A.Error!Donor {
        assert(r.old.units.len != 0);
        assert(r.places.len == r.old.names.len);
        return .{
            .graph = try r.old.cloneDonorGraph(a),
            .places = try a.dupe(u32, r.places),
        };
    }

    /// Clones only the subgraph reachable from `units` into `a`, renumbering the copied units to `0 .. units.len`.
    pub fn cloneDonorSubset(r: *const Reuse, a: A, backing: A, units: []const u32) A.Error!Donor {
        assert(r.old.units.len != 0);
        assert(r.places.len == r.old.names.len);
        assert(units.len != 0);
        var scratch_arena: heap.ArenaAllocator = .init(backing);
        defer scratch_arena.deinit();
        var sub: SubsetCopy = .{ .s = scratch_arena.allocator(), .g = &r.old, .places = r.places };
        if (r.old.facts.len != 0) try sub.facts.append(sub.s, r.old.facts[0]);
        const out_units = try a.alloc(Unit, units.len);
        for (units, out_units) |old_idx, *to| {
            assert(old_idx < r.old.units.len);
            const old_u = r.old.units[old_idx];
            const new_name = try sub.copyName(old_u.what / 4);
            to.* = .{
                .what = new_name * 4 + old_u.what % 4,
                .from = try sub.copyVertex(old_u.from),
            };
        }
        try sub.drain();
        assert(sub.out_places.items.len == sub.names.items.len);
        return .{
            .graph = .{
                .names = if (sub.names.items.len != 0) try a.dupe(u128, sub.names.items) else &.{},
                .facts = if (sub.facts.items.len != 0) try a.dupe(Fact, sub.facts.items) else &.{},
                .buckets = if (sub.buckets.items.len != 0) try a.dupe(Bucket, sub.buckets.items) else &.{},
                .steps = if (sub.steps.items.len != 0) try a.dupe(Step, sub.steps.items) else &.{},
                .units = out_units,
                .nodes = if (sub.nodes.items.len != 0) try a.dupe(Node, sub.nodes.items) else &.{},
                .edges = if (sub.edges.items.len != 0) try a.dupe(Vertex, sub.edges.items) else &.{},
            },
            .places = if (sub.out_places.items.len != 0) try a.dupe(u32, sub.out_places.items) else &.{},
        };
    }

    const SubsetCopy = struct {
        s: A,
        g: *const Graph,
        places: []const u32,
        names: List(u128) = .empty,
        out_places: List(u32) = .empty,
        facts: List(Fact) = .empty,
        buckets: List(Bucket) = .empty,
        steps: List(Step) = .empty,
        nodes: List(Node) = .empty,
        edges: List(Vertex) = .empty,
        name_map: IdMap(u32, u32) = .empty,
        fact_map: IdMap(u32, u32) = .empty,
        bucket_map: IdMap(u32, u32) = .empty,
        step_map: IdMap(u32, u32) = .empty,
        node_map: IdMap(u32, u32) = .empty,
        work: List(Work) = .empty,

        const Work = union(enum) {
            node: struct { old: u32, new: u32 },
            step: struct { old: u32, new: u32 },
        };

        fn copyName(c: *SubsetCopy, old_idx: u32) A.Error!u32 {
            const slot = try c.name_map.getOrPut(c.s, old_idx);
            if (!slot.found_existing) {
                const next: u32 = @intCast(c.names.items.len);
                slot.value_ptr.* = next;
                try c.names.append(c.s, c.g.names[old_idx]);
                try c.out_places.append(c.s, c.places[old_idx]);
            }
            return slot.value_ptr.*;
        }

        fn copyVertex(c: *SubsetCopy, v: Vertex) A.Error!Vertex {
            if (v == Vertex.nothing) return .nothing;
            switch (v.kind) {
                .fact => {
                    if (v.index == 0) return .faulty;
                    const slot = try c.fact_map.getOrPut(c.s, v.index);
                    if (!slot.found_existing) {
                        const old_f = c.g.facts[v.index];
                        const new_name = try c.copyName(old_f.what / 4);
                        const next: u32 = @intCast(c.facts.items.len);
                        slot.value_ptr.* = next;
                        try c.facts.append(c.s, .{
                            .digest = old_f.digest,
                            .what = new_name * 4 + old_f.what % 4,
                        });
                    }
                    return .{ .kind = .fact, .index = @intCast(slot.value_ptr.*) };
                },
                .bucket => {
                    const slot = try c.bucket_map.getOrPut(c.s, v.index);
                    if (!slot.found_existing) {
                        const next: u32 = @intCast(c.buckets.items.len);
                        slot.value_ptr.* = next;
                        try c.buckets.append(c.s, c.g.buckets[v.index]);
                    }
                    return .{ .kind = .bucket, .index = @intCast(slot.value_ptr.*) };
                },
                .node => {
                    const slot = try c.node_map.getOrPut(c.s, v.index);
                    if (!slot.found_existing) {
                        const next: u32 = @intCast(c.nodes.items.len);
                        slot.value_ptr.* = next;
                        try c.nodes.append(c.s, .{ .start = 0, .len = 0 });
                        try c.work.append(c.s, .{ .node = .{ .old = v.index, .new = next } });
                    }
                    return .{ .kind = .node, .index = @intCast(slot.value_ptr.*) };
                },
                .step => {
                    const slot = try c.step_map.getOrPut(c.s, v.index);
                    if (!slot.found_existing) {
                        const old_s = c.g.steps[v.index];
                        const new_name = try c.copyName(@intCast(old_s.what / width));
                        const next: u32 = @intCast(c.steps.items.len);
                        slot.value_ptr.* = next;
                        try c.steps.append(c.s, .{
                            .digest = old_s.digest,
                            .what = @intCast(@as(usize, new_name) * width + old_s.what % width),
                            .from = .nothing,
                        });
                        try c.work.append(c.s, .{ .step = .{ .old = v.index, .new = next } });
                    }
                    return .{ .kind = .step, .index = @intCast(slot.value_ptr.*) };
                },
                .unit, .piece => unreachable,
            }
        }

        fn drain(c: *SubsetCopy) A.Error!void {
            while (c.work.pop()) |w| switch (w) {
                .node => |x| {
                    const old_n = c.g.nodes[x.old];
                    const first: u32 = @intCast(c.edges.items.len);
                    try c.edges.ensureUnusedCapacity(c.s, old_n.len);
                    for (c.g.edges[old_n.start..][0..old_n.len]) |e| {
                        c.edges.appendAssumeCapacity(try c.copyVertex(e));
                    }
                    c.nodes.items[x.new] = .{ .start = first, .len = old_n.len };
                },
                .step => |x| {
                    const from = try c.copyVertex(c.g.steps[x.old].from);
                    c.steps.items[x.new].from = from;
                },
            };
        }
    };

    /// The name of old answer `i`, or null where it does not hold.
    pub fn heldBeside(r: *const Reuse, i: usize) ?u128 {
        return if (r.red.isSet(flat(&r.old, .{ .kind = .unit, .index = @intCast(i) })))
            null
        else
            r.old.names[r.old.units[i].what / 4];
    }

    pub fn stands(r: *const Reuse, d: Def, question: reads.Ask) bool {
        // A crate below the program's own has one verdict for all of it.
        const at = r.facts.position(d) orelse return false;
        return r.holds.isSet(at * 4 + @backingInt(question));
    }

    fn flat(g: *const Graph, v: Vertex) usize {
        var at: usize = v.index;
        if (v.kind == .fact) return at;
        at += g.facts.len;
        if (v.kind == .bucket) return at;
        at += g.buckets.len;
        if (v.kind == .node) return at;
        at += g.nodes.len;
        if (v.kind == .step) return at;
        at += g.steps.len;
        if (v.kind == .unit) return at;
        return at + g.units.len;
    }

    fn total(g: *const Graph) usize {
        return flat(g, .{ .kind = .piece, .index = @intCast(g.pieces.len) });
    }

    /// Finds what holds. `workers` are of this run's lanes, whose faults the caller drops.
    pub fn verify(r: *Reuse, workers: []const *Database.Worker, team: Team) !void {
        const g = &r.old;
        try r.redden(workers, team);
        for (g.units, 0..) |u, i| {
            if (!r.red.isSet(flat(g, .{ .kind = .unit, .index = @intCast(i) }))) {
                const at = r.places[u.what / 4];
                if (at != gone) r.holds.set(at * 4 + u.what % 4);
            }
        }
    }

    fn redden(r: *Reuse, workers: []const *Database.Worker, team: Team) !void {
        return r.reddenWith(null, workers, team);
    }

    fn reddenWith(
        r: *Reuse,
        name_positions: ?*const IdMap(u128, u32),
        workers: []const *Database.Worker,
        team: Team,
    ) !void {
        const g = &r.old;
        if (g.units.len + g.pieces.len == 0) return;
        var arena: heap.ArenaAllocator = .init(r.backing);
        defer arena.deinit();
        const a = arena.allocator();
        r.places = if (name_positions) |at|
            try placesOfWith(r.a, at, g)
        else
            try placesOf(r.a, r.backing, &r.facts, g);
        r.red = try .initEmpty(r.a, total(g));
        var queue: List(u32) = .empty;
        for (g.facts, 0..) |f, i| {
            if (i == 0 or r.factOf(f.what) != f.digest) {
                r.red.set(i);
                try queue.append(a, @intCast(i));
            }
        }
        for (g.buckets, g.facts.len..) |b, i| {
            if ((r.buckets.get(b.name) orelse 0) != b.digest) {
                r.red.set(i);
                try queue.append(a, @intCast(i));
            }
        }
        if (queue.items.len == 1 and !hasFaultyReader(g)) {
            r.all_held = true;
            return;
        }
        _ = try r.spread(a, &queue, try .of(a, g), workers, team);
    }

    fn hasFaultyReader(g: *const Graph) bool {
        const edges: []const u32 = @ptrCast(g.edges);
        if (mem.indexOfScalar(u32, edges, @bitCast(Vertex.faulty)) != null) return true;
        for (g.steps) |s| if (s.from == Vertex.faulty) return true;
        for (g.units) |u| if (u.from == Vertex.faulty) return true;
        for (g.pieces) |p| if (p.from == Vertex.faulty) return true;
        return false;
    }

    /// Clears unreachable faulty nodes and steps after stripping faulty units so future zero-edit loads skip `Turned.of`.
    fn clearBadVertices(k: *Keep, bad: *const DynamicBitSetUnmanaged, only_new: bool) void {
        const node_count = k.nodes.items.len;
        if (only_new) {
            for (k.new_nodes.items) |ni| {
                if (!bad.isSet(ni)) continue;
                const n = &k.nodes.items[ni];
                @memset(k.edges.items[n.start..][0..n.len], .nothing);
                n.* = .{ .start = 0, .len = 0 };
            }
            for (k.fresh.items) |f| {
                if (bad.isSet(node_count + f.step)) k.steps.items[f.step].from = .nothing;
            }
        } else {
            for (k.nodes.items, 0..) |*n, ni| {
                if (!bad.isSet(ni)) continue;
                @memset(k.edges.items[n.start..][0..n.len], .nothing);
                n.* = .{ .start = 0, .len = 0 };
            }
            for (k.steps.items, 0..) |*s, si| {
                if (bad.isSet(node_count + si)) s.from = .nothing;
            }
        }
        assert(!hasFaultyReader(&.{
            .steps = k.steps.items,
            .units = k.units.items,
            .pieces = k.pieces.items,
            .edges = k.edges.items,
        }));
    }

    /// Fast path when no old/donor vertex directly references `.faulty`: propagates `.faulty` over `new_nodes` and
    /// `fresh_steps` only. Returns null if any fresh step reaches `.faulty` (which could taint old vertices) or if
    /// fixed point is not reached within `max_passes`.
    fn badNewVertices(
        a: A,
        g: *const Graph,
        new_nodes: []const u32,
        fresh_steps: []const Keep.Fresh,
    ) A.Error!?DynamicBitSetUnmanaged {
        var bad: DynamicBitSetUnmanaged = try .initEmpty(a, g.nodes.len + g.steps.len);
        const max_passes = 8;
        var converged = false;
        for (0..max_passes) |_| {
            var changed = false;
            var i = new_nodes.len;
            while (i > 0) {
                i -= 1;
                const ni = new_nodes[i];
                if (bad.isSet(ni)) continue;
                const n = g.nodes[ni];
                for (g.edges[n.start..][0..n.len]) |e| {
                    if (isFaulty(g, &bad, e)) {
                        bad.set(ni);
                        changed = true;
                        break;
                    }
                }
            }
            i = fresh_steps.len;
            while (i > 0) {
                i -= 1;
                const si = fresh_steps[i].step;
                const bit = g.nodes.len + si;
                if (bad.isSet(bit)) continue;
                if (isFaulty(g, &bad, g.steps[si].from)) {
                    bad.set(bit);
                    changed = true;
                }
            }
            if (!changed) {
                converged = true;
                break;
            }
        }
        if (!converged) return null;
        for (fresh_steps) |f| {
            if (bad.isSet(g.nodes.len + f.step)) return null;
        }
        return bad;
    }

    fn isFaulty(g: *const Graph, bad: *const DynamicBitSetUnmanaged, v: Vertex) bool {
        return switch (v.kind) {
            .fact => v.index == 0,
            .node => bad.isSet(v.index),
            .step => bad.isSet(g.nodes.len + v.index),
            .bucket, .unit, .piece => false,
        };
    }

    /// Marks every node and step that can reach vertex 0 (`.faulty`).
    fn badVertices(a: A, g: *const Graph) A.Error!DynamicBitSetUnmanaged {
        var bad: DynamicBitSetUnmanaged = try .initEmpty(a, g.nodes.len + g.steps.len);
        const max_passes = 8;
        for (0..max_passes) |_| {
            var changed = false;
            var i = g.nodes.len;
            while (i > 0) {
                i -= 1;
                if (bad.isSet(i)) continue;
                const n = g.nodes[i];
                for (g.edges[n.start..][0..n.len]) |e| {
                    if (isFaulty(g, &bad, e)) {
                        bad.set(i);
                        changed = true;
                        break;
                    }
                }
            }
            i = g.steps.len;
            while (i > 0) {
                i -= 1;
                const bit = g.nodes.len + i;
                if (bad.isSet(bit)) continue;
                if (isFaulty(g, &bad, g.steps[i].from)) {
                    bad.set(bit);
                    changed = true;
                }
            }
            if (!changed) return bad;
        }
        // Bounded fallback for deep reverse-numbered chains or cycles.
        const by: Turned = try .of(a, g);
        var full: DynamicBitSetUnmanaged = try .initEmpty(a, by.offsets.len);
        var queue: List(u32) = .empty;
        full.set(0);
        try queue.append(a, 0);
        while (queue.pop()) |v| {
            for (by.readers[by.offsets[v]..by.offsets[v + 1]]) |x| {
                const at = flat(g, x);
                if (full.isSet(at)) continue;
                full.set(at);
                try queue.append(a, @intCast(at));
            }
        }
        for (0..g.nodes.len) |ni| {
            if (full.isSet(flat(g, .{ .kind = .node, .index = @intCast(ni) }))) bad.set(ni);
        }
        for (0..g.steps.len) |si| {
            if (full.isSet(flat(g, .{ .kind = .step, .index = @intCast(si) }))) bad.set(g.nodes.len + si);
        }
        return bad;
    }

    const gone = math.maxInt(u32);

    fn placesOf(a: A, backing: A, facts: *const Facts, g: *const Graph) A.Error![]const u32 {
        var at = try Lookup.initNames(backing, facts);
        defer at.deinit(backing);
        return placesOfWith(a, &at, g);
    }

    fn placesOfWith(a: A, at: *const IdMap(u128, u32), g: *const Graph) A.Error![]const u32 {
        const places = try a.alloc(u32, g.names.len);
        for (places, g.names) |*to, name| to.* = at.get(name) orelse gone;
        return places;
    }

    /// Who reads each vertex, by `flat`.
    const Turned = struct {
        offsets: []const u32,
        readers: []const Vertex,

        fn of(a: A, g: *const Graph) A.Error!Turned {
            const offsets = try a.alloc(u32, total(g) + 1);
            @memset(offsets, 0);
            const readers = try a.alloc(Vertex, g.edges.len + g.steps.len + g.units.len + g.pieces.len);
            inline for (.{ false, true }) |place| {
                for (g.nodes, 0..) |n, i| {
                    for (g.edges[n.start..][0..n.len]) |e| {
                        reader(g, offsets, readers, place, e, .{ .kind = .node, .index = @intCast(i) });
                    }
                }
                for (g.steps, 0..) |s, i| {
                    reader(g, offsets, readers, place, s.from, .{ .kind = .step, .index = @intCast(i) });
                }
                for (g.units, 0..) |u, i| {
                    reader(g, offsets, readers, place, u.from, .{ .kind = .unit, .index = @intCast(i) });
                }
                for (g.pieces, 0..) |p, i| {
                    reader(g, offsets, readers, place, p.from, .{ .kind = .piece, .index = @intCast(i) });
                }
                if (!place) {
                    var sum: u32 = 0;
                    for (offsets) |*o| {
                        sum += o.*;
                        o.* = sum;
                    }
                }
            }
            return .{ .offsets = offsets, .readers = readers };
        }
    };

    /// Makes red what reads something red, but for answers that are the same when they are made again. `queue` has the
    /// first ones. Gives those that it adds.
    fn spread(
        r: *Reuse,
        a: A,
        queue: *List(u32),
        by: Turned,
        workers: []const *Database.Worker,
        team: Team,
    ) ![]const u32 {
        const g = &r.old;
        const offsets = by.offsets;
        const readers = by.readers;
        var out: List(u32) = .empty;
        var seen: DynamicBitSetUnmanaged = try .initEmpty(a, g.steps.len);
        var suspects: List(u32) = .empty;
        const walks = try a.alloc(Answers, workers.len);
        for (walks, workers) |*w, q| w.* = .init(q.a, r, q);
        while (true) {
            while (queue.pop()) |v| {
                for (readers[offsets[v]..offsets[v + 1]]) |x| {
                    const at = flat(g, x);
                    if (r.red.isSet(at)) continue;
                    if (x.kind == .step) {
                        if (seen.isSet(x.index)) continue;
                        seen.set(x.index);
                        const s = g.steps[x.index];
                        if (s.digest != 0 and r.definition(r.places[s.what / width]) != null) {
                            try suspects.append(a, x.index);
                            continue;
                        }
                    }
                    r.red.set(at);
                    try queue.append(a, @intCast(at));
                    try out.append(a, @intCast(at));
                }
            }
            if (suspects.items.len == 0) break;
            const same = try a.alloc(bool, suspects.items.len);
            var again: Again = .{ .r = r, .walks = walks, .steps = suspects.items, .same = same };
            team.each(same.len, &again, Again.one);
            if (again.failed.load(.monotonic)) return error.OutOfMemory;
            r.compared += same.len;
            for (suspects.items, same) |i, yes| {
                if (!yes) {
                    const at = flat(g, .{ .kind = .step, .index = @intCast(i) });
                    r.red.set(at);
                    try queue.append(a, @intCast(at));
                }
            }
            suspects.clearRetainingCapacity();
        }
        return out.items;
    }

    /// First counts, then places from the end of each part.
    fn reader(g: *const Graph, offsets: []u32, readers: []Vertex, comptime place: bool, of: Vertex, x: Vertex) void {
        if (of == Vertex.nothing) return;
        const at = flat(g, of);
        if (!place) {
            offsets[at] += 1;
        } else {
            offsets[at] -= 1;
            readers[offsets[at]] = x;
        }
    }

    fn factOf(r: *const Reuse, what: u32) u128 {
        const at = r.places[what / 4];
        return if (at == gone) 0 else r.facts.digests[at * facts_mod.parts + what % 4];
    }

    const Again = struct {
        r: *const Reuse,
        walks: []Answers,
        steps: []const u32,
        same: []bool,
        failed: std.atomic.Value(bool) = .init(false),

        fn one(s: *Again, lane: usize, i: usize) void {
            const step = s.r.old.steps[s.steps[i]];
            const d = s.r.db.definitions[s.r.facts.below + s.r.places[step.what / width]];
            const w = &s.walks[lane];
            s.same[i] = false;
            switch (@as(
                cache.Topic,
                @fromBackingInt(@as(@typeInfo(cache.Topic).@"enum".tag_type, @intCast(step.what % width))),
            )) {
                inline else => |topic| {
                    w.q.current = d.owner();
                    ask(w.q, d, topic) catch |err|
                        return if (err == error.OutOfMemory) s.failed.store(true, .monotonic);
                    const now = w.of(topic, d) catch return s.failed.store(true, .monotonic);
                    s.same[i] = now == step.digest;
                },
            }
        }
    };

    /// Keeps the questions of this run that found nothing wrong, and the old ones that hold. `lanes` are finished.
    pub fn save(
        r: *Reuse,
        a: A,
        lanes: []const *const Reads,
        workers: []const *Database.Worker,
        team: Team,
    ) !?[]align(16) const u8 {
        for (lanes) |l| if (l.broken) return null;
        if (r.unchanged(lanes)) return null;
        var arena: heap.ArenaAllocator = .init(r.backing);
        defer arena.deinit();
        var k: Keep = try .init(arena.allocator(), r, lanes, &.{}, null, false);
        for (lanes, 0..) |l, lane| {
            for (l.units.items) |u| {
                const at = u.position * 4 + @backingInt(u.ask);
                if (r.holds.isSet(at)) return error.CheckedTwice;
                r.holds.set(at);
                try k.unit(u.position, u.ask, try k.now(lane, u.from));
            }
        }
        const g = &r.old;
        for (g.units, 0..) |u, i| {
            if (r.places.len != 0 and !r.red.isSet(flat(g, .{ .kind = .unit, .index = @intCast(i) }))) {
                const at = r.places[u.what / 4];
                if (at != gone) {
                    try k.unit(at, @fromBackingInt(@as(u2, @intCast(u.what % 4))), try k.before(0, u.from));
                }
            }
        }
        for (r.made.items) |p| try k.piece(p.name, try k.now(0, p.from), p.text);
        for (g.pieces, 0..) |p, i| {
            if (if (r.taken) |*t| !t.isSet(i) else r.red.isSet(flat(g, .{ .kind = .piece, .index = @intCast(i) }))) {
                continue;
            }
            try k.piece(p.name, try k.before(0, p.from), g.text[p.start..][0..p.len]);
        }
        try k.drain();
        const out = try r.writtenWithKey(a, &k, workers, team, r.key);
        r.old = .{};
        return out;
    }

    /// Keeps only checked units whose definitions and reads lie strictly below crate `limit`.
    /// Never overwrites a valid shared seed with fewer surviving units (e.g. a partial or type-only check).
    /// Must be called before `save`, which clears `r.old`.
    pub fn saveShared(
        r: *const Reuse,
        a: A,
        lanes: []const *const Reads,
        workers: []const *Database.Worker,
        team: Team,
        seed: Seed,
    ) !?[]align(16) const u8 {
        const limit = seed.limit;
        assert(limit > r.facts.crates);
        assert(limit < r.db.crates.unkept.len);
        for (lanes) |l| if (l.broken) return null;
        var has_new_shared = false;
        for (lanes) |l| {
            for (l.units.items) |u| {
                const d = r.db.definitions[r.facts.below + u.position];
                if (d != Def.none and d.crate < limit) {
                    has_new_shared = true;
                    break;
                }
            }
            if (has_new_shared) break;
        }
        if (r.seed_units != null and !has_new_shared) {
            if (!r.from_seed) return null;
            if (r.old.facts.len != 0 and r.red.bit_length != 0 and r.red.count() == 1) return null;
        }
        var arena: heap.ArenaAllocator = .init(r.backing);
        defer arena.deinit();
        var k: Keep = try .init(arena.allocator(), r, lanes, &.{}, .{ .limit = limit }, false);
        var seen: DynamicBitSetUnmanaged = try .initEmpty(k.a, r.facts.names.len * 4);
        for (lanes, 0..) |l, lane| {
            for (l.units.items) |u| {
                const d = r.db.definitions[r.facts.below + u.position];
                if (d == Def.none or d.crate >= limit) continue;
                const at = u.position * 4 + @backingInt(u.ask);
                if (seen.isSet(at)) continue;
                seen.set(at);
                try k.unit(u.position, u.ask, try k.now(lane, u.from));
            }
        }
        const g = &r.old;
        for (g.units, 0..) |u, i| {
            if (r.places.len != 0 and !r.red.isSet(flat(g, .{ .kind = .unit, .index = @intCast(i) }))) {
                const pos = r.places[u.what / 4];
                if (pos == gone) continue;
                const d = r.db.definitions[r.facts.below + pos];
                if (d == Def.none or d.crate >= limit) continue;
                const at = pos * 4 + u.what % 4;
                if (seen.isSet(at)) continue;
                seen.set(at);
                try k.unit(pos, @fromBackingInt(@as(u2, @intCast(u.what % 4))), try k.before(0, u.from));
            }
        }
        if (k.units.items.len == 0) return null;
        try k.drain();
        if (k.saw_faulty) {
            const built: Graph = .{
                .names = k.names.items,
                .facts = k.facts.items,
                .buckets = k.buckets.items,
                .steps = k.steps.items,
                .units = k.units.items,
                .nodes = k.nodes.items,
                .edges = k.edges.items,
            };
            const bad = try badVertices(k.a, &built);
            var n: usize = 0;
            for (k.units.items) |u| {
                if (!isFaulty(&built, &bad, u.from)) {
                    k.units.items[n] = u;
                    n += 1;
                }
            }
            k.units.shrinkRetainingCapacity(n);
            if (n == 0) return null;
            clearBadVertices(&k, &bad, false);
        }
        const seed_world_key = r.worldUpTo(seed.key, limit);
        if (r.seed_units) |existing| {
            if (k.units.items.len < existing) {
                const surviving = try r.survivingUnits(k.a, seed.bytes, seed_world_key, limit, team);
                if (k.units.items.len < surviving) return null;
            }
        }
        return try r.writtenWithKey(a, &k, workers, team, seed_world_key);
    }

    fn survivingUnits(
        r: *const Reuse,
        a: A,
        bytes: []align(16) const u8,
        key: Key,
        limit: usize,
        team: Team,
    ) A.Error!usize {
        const sg = Graph.read(bytes, key, team) orelse return 0;
        const places = if (r.from_seed) r.places else try placesOf(a, r.backing, &r.facts, &sg);
        var count: usize = 0;
        for (sg.units) |u| {
            const pos = places[u.what / 4];
            if (pos == gone) continue;
            const d = r.db.definitions[r.facts.below + pos];
            if (d != Def.none and d.crate < limit) count += 1;
        }
        return count;
    }

    /// An answer of `beside`: one that a lane made, an old one by its number, or one from a borrowed donor graph.
    pub const Beside = struct {
        name: u128,
        from: union(enum) {
            made: struct { lane: usize, ref: reads.Ref },
            held: u32,
            donor: struct { id: u32, unit: u32 },
        },
    };

    /// A graph of `list`. Clears those of `keep` that read something which went wrong or that nobody recorded: they
    /// would never hold.
    pub fn saveBeside(
        r: *Reuse,
        a: A,
        list: []const Beside,
        keep: []bool,
        lanes: []const *const Reads,
        donors: []const Donor,
        workers: []const *Database.Worker,
        team: Team,
        scope: ?Scope,
    ) !?[]align(16) const u8 {
        const out = try r.saveBesideWith(a, list, keep, lanes, donors, workers, team, r.key, scope) orelse return null;
        r.old = .{};
        return out;
    }

    /// Like `saveBeside`, keeping only entries whose reads stay strictly below crate `limit`.
    /// Must be called before `saveBeside`, which clears `r.old`.
    pub fn saveBesideShared(
        r: *const Reuse,
        a: A,
        list: []const Beside,
        keep: []bool,
        lanes: []const *const Reads,
        donors: []const Donor,
        workers: []const *Database.Worker,
        team: Team,
        shared_key: Key,
        limit: usize,
    ) !?[]align(16) const u8 {
        assert(limit > r.facts.crates);
        assert(limit < r.db.crates.unkept.len);
        return r.saveBesideWith(
            a,
            list,
            keep,
            lanes,
            donors,
            workers,
            team,
            r.worldUpTo(shared_key, limit),
            .{ .limit = limit },
        );
    }

    /// Evaluates which `keep` candidates have dependency subgraphs staying strictly inside `scope`, using the exact
    /// same `Keep` reachability and forbidden-bucket checks as `saveBesideShared` without serializing a graph.
    pub fn filterSharedScope(
        r: *const Reuse,
        list: []const Beside,
        keep: []bool,
        lanes: []const *const Reads,
        donors: []const Donor,
        limit: usize,
    ) !bool {
        assert(limit > r.facts.crates);
        assert(limit < r.db.crates.unkept.len);
        for (lanes) |l| {
            if (l.broken) {
                @memset(keep, false);
                return false;
            }
        }
        var arena: heap.ArenaAllocator = .init(r.backing);
        defer arena.deinit();
        var k: Keep = try .init(arena.allocator(), r, lanes, donors, .{ .limit = limit }, false);
        for (list, keep) |x, yes| {
            if (!yes) continue;
            const from = switch (x.from) {
                .made => |m| try k.now(m.lane, m.ref),
                .held => |i| k.before(0, r.old.units[i].from) catch |err| switch (err) {
                    error.StaleRead => {
                        @memset(keep, false);
                        return false;
                    },
                    else => return err,
                },
                .donor => |d| blk: {
                    assert(d.id < donors.len);
                    assert(d.unit < donors[d.id].graph.units.len);
                    break :blk k.before(1 + d.id, donors[d.id].graph.units[d.unit].from) catch |err| switch (err) {
                        error.StaleRead => {
                            @memset(keep, false);
                            return false;
                        },
                        else => return err,
                    };
                },
            };
            try k.units.append(k.a, .{ .what = @intCast(k.names.items.len * 4), .from = from });
            try k.names.append(k.a, x.name);
        }
        k.drain() catch |err| switch (err) {
            error.StaleRead => {
                @memset(keep, false);
                return false;
            },
            else => return err,
        };
        if (k.saw_faulty) {
            const g: Graph = .{
                .names = k.names.items,
                .facts = k.facts.items,
                .buckets = k.buckets.items,
                .steps = k.steps.items,
                .units = k.units.items,
                .nodes = k.nodes.items,
                .edges = k.edges.items,
            };
            const fast_bad = if (!k.old_saw_faulty)
                try badNewVertices(k.a, &g, k.new_nodes.items, k.fresh.items)
            else
                null;
            const bad = fast_bad orelse try badVertices(k.a, &g);
            var i: usize = 0;
            for (keep) |*yes| {
                if (yes.*) {
                    yes.* = !isFaulty(&g, &bad, k.units.items[i].from);
                    i += 1;
                }
            }
        }
        return true;
    }

    fn saveBesideWith(
        r: *const Reuse,
        a: A,
        list: []const Beside,
        keep: []bool,
        lanes: []const *const Reads,
        donors: []const Donor,
        workers: []const *Database.Worker,
        team: Team,
        out_key: Key,
        scope: ?Scope,
    ) !?[]align(16) const u8 {
        for (lanes) |l| if (l.broken) return null;
        var arena: heap.ArenaAllocator = .init(r.backing);
        defer arena.deinit();
        const try_prefix = r.all_held and r.old.units.len != 0 and r.old.facts.len != 0 and
            r.places.len == r.old.names.len and blk: {
            const old_src: Donor = .{ .graph = r.old, .places = r.places };
            var from_old: usize = 0;
            for (list, keep) |x, yes| {
                if (!yes) continue;
                switch (x.from) {
                    .held => from_old += 1,
                    .donor => |d| {
                        if (d.id < donors.len and Keep.sameDonorSource(&old_src, &donors[d.id])) from_old += 1;
                    },
                    .made => {},
                }
            }
            break :blk from_old * 2 >= r.old.units.len;
        };
        var k: Keep = try .init(arena.allocator(), r, lanes, donors, scope, try_prefix);
        for (list, keep) |x, yes| {
            if (!yes) continue;
            if (k.identity_source_0) {
                const old_unit: ?u32 = switch (x.from) {
                    .held => |i| i,
                    .donor => |d| if (k.source_alias[1 + d.id] == 0) d.unit else null,
                    .made => null,
                };
                if (old_unit) |i| {
                    const old_u = r.old.units[i];
                    assert(k.names.items[old_u.what / 4] == x.name);
                    try k.units.append(k.a, old_u);
                    continue;
                }
            }
            const from = switch (x.from) {
                .made => |m| try k.now(m.lane, m.ref),
                .held => |i| try k.before(0, r.old.units[i].from),
                .donor => |d| blk: {
                    assert(d.id < donors.len);
                    assert(d.unit < donors[d.id].graph.units.len);
                    break :blk try k.before(1 + d.id, donors[d.id].graph.units[d.unit].from);
                },
            };
            try k.units.append(k.a, .{ .what = @intCast(k.names.items.len * 4), .from = from });
            try k.names.append(k.a, x.name);
        }
        try k.drain();
        const g: Graph = .{
            .names = k.names.items,
            .facts = k.facts.items,
            .buckets = k.buckets.items,
            .steps = k.steps.items,
            .units = k.units.items,
            .nodes = k.nodes.items,
            .edges = k.edges.items,
        };
        if (k.saw_faulty) {
            const fast_bad = if (!k.old_saw_faulty)
                try badNewVertices(k.a, &g, k.new_nodes.items, k.fresh.items)
            else
                null;
            const bad = fast_bad orelse try badVertices(k.a, &g);
            var n: usize = 0;
            var i: usize = 0;
            for (keep) |*yes| {
                if (yes.*) {
                    yes.* = !isFaulty(&g, &bad, k.units.items[i].from);
                    if (yes.*) {
                        k.units.items[n] = k.units.items[i];
                        n += 1;
                    }
                    i += 1;
                }
            }
            k.units.shrinkRetainingCapacity(n);
            clearBadVertices(&k, &bad, fast_bad != null);
        }
        if (scope != null and scope.?.extra == null and k.units.items.len == 0) return null;
        return try r.writtenWithKey(a, &k, workers, team, out_key);
    }

    fn writtenWithKey(
        r: *const Reuse,
        a: A,
        k: *Keep,
        workers: []const *Database.Worker,
        team: Team,
        out_key: Key,
    ) ![]align(16) const u8 {
        // Digests of the new answers.
        const walks = try k.a.alloc(Answers, workers.len);
        for (walks, workers) |*w, q| w.* = .init(q.a, r, q);
        var digesting: Digesting = .{ .r = r, .k = k, .walks = walks };
        team.each(k.fresh.items.len, &digesting, Digesting.one);
        if (digesting.failed.load(.monotonic)) return error.OutOfMemory;
        const out: Graph = .{
            .names = k.names.items,
            .facts = k.facts.items,
            .buckets = k.buckets.items,
            .steps = k.steps.items,
            .pieces = k.pieces.items,
            .units = k.units.items,
            .nodes = k.nodes.items,
            .edges = k.edges.items,
            .text = k.text.items,
        };
        return try out.bytes(a, out_key, team);
    }

    /// Whether the old graph says all that a new one would.
    fn unchanged(r: *const Reuse, lanes: []const *const Reads) bool {
        if (r.from_seed) return false;
        for (lanes) |l| if (l.units.items.len != 0) return false;
        // The first fact is always red.
        if (r.old.facts.len == 0 or r.red.bit_length == 0 or r.red.count() != 1 or r.made.items.len != 0) return false;
        return if (r.taken) |*t| t.count() == r.old.pieces.len else true;
    }

    const Digesting = struct {
        r: *const Reuse,
        k: *Keep,
        walks: []Answers,
        failed: std.atomic.Value(bool) = .init(false),

        fn one(s: *Digesting, lane: usize, i: usize) void {
            const f = s.k.fresh.items[i];
            const topic = f.slot % width;
            // The type that a use gives a constant has no answer of its own to compare.
            if (topic == cache.Table.width) return;
            const d = s.r.db.definitions[s.r.facts.below + f.slot / width];
            switch (@as(cache.Topic, @fromBackingInt(@as(@typeInfo(cache.Topic).@"enum".tag_type, @intCast(topic))))) {
                inline else => |t| s.k.steps.items[f.step].digest = s.walks[lane].of(t, d) catch
                    return s.failed.store(true, .monotonic),
            }
        }
    };
};

fn ask(q: *Database.Worker, d: Def, comptime topic: cache.Topic) !void {
    _ = switch (topic) {
        .scalar => try constant.written(q, d),
        // Another question may have given it a type meanwhile, which `typeOf` takes without one of its own.
        .typeOf => (try cache.ask(q, d, .typeOf, @import("items/lower.zig").typeOf)).*,
        .contracts => try @import("flow/contracts.zig").ask(q, d),
        else => try @field(Database.Worker, @tagName(topic))(q, d),
    };
}

/// Digests of the answers in the table.
const Answers = struct {
    q: *Database.Worker,
    walk: digest.Walk(digest.Quick, Names),

    const Names = struct {
        facts: *const Facts,

        pub fn definition(n: Names, d: Def) error{OutOfMemory}!u128 {
            return if (d == Def.none) 0 else n.facts.name(d);
        }
    };

    fn init(a: A, r: *const Reuse, q: *Database.Worker) Answers {
        return .{ .q = q, .walk = .{ .a = a, .ts = q.types, .text = q.db.symbols, .names = .{ .facts = &r.facts } } };
    }

    /// Zero for an answer that cannot be compared.
    fn of(w: *Answers, comptime topic: cache.Topic, d: Def) A.Error!u128 {
        if (cache.Answer(topic) == query.Stored) return 0;
        const db = w.q.db;
        const x = db.memo.clean(topic, db.position(d)) orelse return 0;
        var h: digest.Quick = .{};
        w.walk.value(&h, x.*) catch |err| return switch (err) {
            error.OutOfMemory => error.OutOfMemory,
            error.TypeTooDeep, error.GapCrateIdentity => 0,
        };
        return h.end();
    }
};

/// Copies what the kept questions read, old and new, into one graph.
const Keep = struct {
    a: A,
    r: *const Reuse,
    lanes: []const *const Reads,
    names: List(u128) = .empty,
    facts: List(Fact) = .empty,
    buckets: List(Bucket) = .empty,
    steps: List(Step) = .empty,
    units: List(Unit) = .empty,
    nodes: List(Node) = .empty,
    edges: List(Vertex) = .empty,
    pieces: List(Piece) = .empty,
    text: List(u8) = .empty,
    /// Steps whose answers this run made.
    fresh: List(Fresh) = .empty,
    /// Indices of nodes created from `lanes` (`.node`), excluding copied `.old_node` and bulk-prefix nodes.
    new_nodes: List(u32) = .empty,
    work: List(Work) = .empty,
    /// Where each thing stands in the new graph, or `none`: definitions by position, facts by position and part,
    /// steps by slot, nodes and buckets by their number in the lane or in the old graph.
    name_at: []u32,
    fact_at: []u32,
    step_at: []u32,
    lane_node: [][]u32,
    lane_bucket: [][]u32,
    /// Source 0 is `r.old`; sources `1..` are borrowed `Donor` graphs from earlier targets on the same shelf.
    sources: []const Donor,
    /// Maps each source index to the first identical source index `<= s` so shared graphs are never duplicated.
    source_alias: []u32,
    source_node: [][]u32,
    source_bucket: [][]u32,
    bucket_at: IdMap(u128, u32) = .empty,
    /// By slot: the lane that made the answer, and the place in its `steps`.
    made: []Made,
    /// Optional crate scope restricting facts, buckets, and steps to permitted crates.
    scope: ?Scope = null,
    /// Indexed bucket names whose owner or self-key definition lies outside `scope`.
    forbidden_buckets: IdMap(u128, void) = .empty,
    /// True when `r.old` was bulk-copied as the identity prefix of `k`'s columns.
    identity_source_0: bool = false,
    saw_faulty: bool = false,
    old_saw_faulty: bool = false,

    fn markFaulty(k: *Keep) Vertex {
        k.saw_faulty = true;
        return .faulty;
    }

    fn inScope(k: *const Keep, d: Def) bool {
        const s = k.scope orelse return true;
        return s.allowsDef(d);
    }

    fn posInScope(k: *const Keep, position: usize) bool {
        const s = k.scope orelse return true;
        const d = k.r.db.definitions[k.r.facts.below + position];
        return d != Def.none and s.allowsCrate(d.crate);
    }

    fn sameDonorSource(a: *const Donor, b: *const Donor) bool {
        return a.graph.nodes.ptr == b.graph.nodes.ptr and
            a.graph.nodes.len == b.graph.nodes.len and
            a.graph.edges.ptr == b.graph.edges.ptr and
            a.graph.edges.len == b.graph.edges.len and
            a.graph.steps.ptr == b.graph.steps.ptr and
            a.graph.facts.ptr == b.graph.facts.ptr and
            a.graph.buckets.ptr == b.graph.buckets.ptr and
            a.places.ptr == b.places.ptr and
            a.places.len == b.places.len;
    }

    const Fresh = struct { slot: u32, step: u32 };
    const none = math.maxInt(u32);
    const Made = struct { lane: u32 = none, at: u32 = 0 };
    const SourceRef = struct { source: u32, index: u32 };
    /// A node to fill, or a step to give its `from`.
    const Work = union(enum) {
        node: struct { lane: u32, from: u32, to: u32 },
        old_node: struct { source: u32, from: u32, to: u32 },
        step: struct { slot: u32, to: u32 },
        old_step: struct { source: u32, from: u32, to: u32 },
    };

    fn blank(a: A, n: usize) A.Error![]u32 {
        const out = try a.alloc(u32, n);
        @memset(out, none);
        return out;
    }

    fn init(
        a: A,
        r: *const Reuse,
        lanes: []const *const Reads,
        donors: []const Donor,
        scope: ?Scope,
        try_prefix: bool,
    ) A.Error!Keep {
        const count = r.facts.names.len;
        const made = try a.alloc(Made, count * width);
        @memset(made, .{});
        const nodes = try a.alloc([]u32, lanes.len);
        const buckets = try a.alloc([]u32, lanes.len);
        for (lanes, nodes, buckets, 0..) |l, *n, *b, lane| {
            n.* = try blank(a, l.nodes.items.len);
            b.* = try blank(a, l.buckets.count());
            // One that is given twice says the same twice.
            for (l.steps.items, 0..) |s, i| made[s.slot] = .{ .lane = @intCast(lane), .at = @intCast(i) };
        }
        const sources = try a.alloc(Donor, 1 + donors.len);
        sources[0] = .{ .graph = r.old, .places = r.places };
        @memcpy(sources[1..], donors);
        const source_alias = try a.alloc(u32, sources.len);
        const source_node = try a.alloc([]u32, sources.len);
        const source_bucket = try a.alloc([]u32, sources.len);
        var cap_names: usize = 0;
        var cap_facts: usize = 0;
        var cap_buckets: usize = 0;
        var cap_steps: usize = 0;
        var cap_units: usize = 0;
        var cap_nodes: usize = 0;
        var cap_edges: usize = 0;
        for (sources, 0..) |src, s| {
            assert(src.graph.units.len == 0 or src.places.len == src.graph.names.len);
            source_alias[s] = @intCast(s);
            for (0..s) |prev| {
                if (sameDonorSource(&sources[prev], &src)) {
                    source_alias[s] = source_alias[prev];
                    break;
                }
            }
            source_node[s] = &.{};
            source_bucket[s] = &.{};
            cap_names = @max(cap_names, src.graph.names.len);
            cap_facts = @max(cap_facts, src.graph.facts.len);
            cap_buckets = @max(cap_buckets, src.graph.buckets.len);
            cap_steps = @max(cap_steps, src.graph.steps.len);
            cap_units = @max(cap_units, src.graph.units.len);
            cap_nodes = @max(cap_nodes, src.graph.nodes.len);
            cap_edges = @max(cap_edges, src.graph.edges.len);
        }
        const effective_scope: ?Scope = if (scope) |sc|
            if (sc.restricts(r.db.crates.unkept.len)) sc else null
        else
            null;
        var k: Keep = .{
            .a = a,
            .r = r,
            .lanes = lanes,
            .name_at = try blank(a, count),
            .fact_at = try blank(a, count * facts_mod.parts),
            .step_at = try blank(a, count * width),
            .lane_node = nodes,
            .lane_bucket = buckets,
            .sources = sources,
            .source_alias = source_alias,
            .source_node = source_node,
            .source_bucket = source_bucket,
            .made = made,
            .scope = effective_scope,
        };
        if (effective_scope) |sc| {
            if (cap_buckets != 0) {
                const Tag = meta.Tag(query.SelfKey);
                var it = r.db.index.ranges.iterator();
                while (it.next()) |e| {
                    const owner = Def.fromRaw(e.key_ptr.owner);
                    const payload_bad = (e.key_ptr.tag == @backingInt(Tag.def) or
                        e.key_ptr.tag == @backingInt(Tag.dynamic)) and
                        !sc.allowsDef(Def.fromRaw(e.key_ptr.payload));
                    if (!sc.allowsDef(owner) or payload_bad) {
                        const key: reads.Bucket = .{
                            e.key_ptr.owner,
                            e.key_ptr.tag,
                            e.key_ptr.payload,
                            @backingInt(e.key_ptr.name),
                        };
                        try k.forbidden_buckets.put(a, r.facts.bucketName(key), {});
                    }
                }
            }
            try r.facts.addForbiddenProviderBuckets(a, sc, &k.forbidden_buckets);
        }
        // Most edits leave a graph of about the old or donor size.
        try k.names.ensureTotalCapacity(a, cap_names + cap_names / 8);
        try k.facts.ensureTotalCapacity(a, cap_facts + cap_facts / 8);
        try k.buckets.ensureTotalCapacity(a, cap_buckets + cap_buckets / 8);
        try k.steps.ensureTotalCapacity(a, cap_steps + cap_steps / 8);
        try k.units.ensureTotalCapacity(a, cap_units + cap_units / 8);
        try k.nodes.ensureTotalCapacity(a, cap_nodes + cap_nodes / 8);
        try k.edges.ensureTotalCapacity(a, cap_edges + cap_edges / 8);
        if (try_prefix and try k.trySeedPrefix()) {
            k.identity_source_0 = true;
        } else {
            try k.work.ensureTotalCapacity(a, cap_nodes + cap_steps);
            try k.facts.append(a, .{ .digest = 0, .what = none });
        }
        for (sources, 0..) |src, s| {
            const canon = source_alias[s];
            if (k.identity_source_0 and canon == 0) continue;
            if (canon == s) {
                source_node[s] = try blank(a, src.graph.nodes.len);
                source_bucket[s] = try blank(a, src.graph.buckets.len);
            } else {
                source_node[s] = source_node[canon];
                source_bucket[s] = source_bucket[canon];
            }
        }
        return k;
    }

    /// Bulk-copies `r.old` directly as the identity prefix of `k` when every fact, bucket, and step is valid and
    /// unique in `k.scope`, skipping per-node worklist traversal for all vertices in `r.old`.
    fn trySeedPrefix(k: *Keep) A.Error!bool {
        const g = &k.r.old;
        const places = k.r.places;
        assert(k.r.all_held);
        assert(g.facts.len != 0);
        assert(places.len == g.names.len);
        // Validate every fact, bucket, and step before committing any column copy.
        for (g.facts[1..], 1..) |f, i| {
            const pos = places[f.what / 4];
            if (pos == Reuse.gone or !k.posInScope(pos)) {
                k.rollbackSeedPrefix(i, 0);
                return false;
            }
            const fi = pos * facts_mod.parts + f.what % 4;
            if (k.r.facts.digests[fi] != f.digest or k.fact_at[fi] != none) {
                k.rollbackSeedPrefix(i, 0);
                return false;
            }
            k.fact_at[fi] = @intCast(i);
        }
        for (g.steps, 0..) |s, i| {
            const pos = places[s.what / width];
            if (pos == Reuse.gone or !k.posInScope(pos)) {
                k.rollbackSeedPrefix(g.facts.len, i);
                return false;
            }
            const slot = pos * width + s.what % width;
            if (k.step_at[slot] != none) {
                k.rollbackSeedPrefix(g.facts.len, i);
                return false;
            }
            k.step_at[slot] = @intCast(i);
        }
        if (k.forbidden_buckets.count() != 0) {
            for (g.buckets) |b| {
                if (k.forbidden_buckets.contains(b.name)) {
                    k.rollbackSeedPrefix(g.facts.len, g.steps.len);
                    return false;
                }
            }
        }
        try k.bucket_at.ensureTotalCapacity(k.a, @intCast(g.buckets.len + g.buckets.len / 8));
        for (g.buckets, 0..) |b, i| {
            const slot = k.bucket_at.getOrPutAssumeCapacity(b.name);
            if (slot.found_existing) {
                k.bucket_at.clearRetainingCapacity();
                k.rollbackSeedPrefix(g.facts.len, g.steps.len);
                return false;
            }
            slot.value_ptr.* = @intCast(i);
        }
        for (places, 0..) |pos, i| {
            if (pos != Reuse.gone and k.name_at[pos] == none) k.name_at[pos] = @intCast(i);
        }
        k.names.appendSliceAssumeCapacity(g.names);
        k.facts.appendSliceAssumeCapacity(g.facts);
        k.buckets.appendSliceAssumeCapacity(g.buckets);
        k.steps.appendSliceAssumeCapacity(g.steps);
        k.nodes.appendSliceAssumeCapacity(g.nodes);
        k.edges.appendSliceAssumeCapacity(g.edges);
        for (g.steps, 0..) |s, i| {
            const slot: u32 = @intCast(places[s.what / width] * width + s.what % width);
            if (k.made[slot].lane != none) {
                k.steps.items[i].digest = 0;
                k.steps.items[i].from = .nothing;
                try k.fresh.append(k.a, .{ .slot = slot, .step = @intCast(i) });
                try k.work.append(k.a, .{ .step = .{ .slot = slot, .to = @intCast(i) } });
            }
        }
        return true;
    }

    fn rollbackSeedPrefix(k: *Keep, facts_done: usize, steps_done: usize) void {
        const g = &k.r.old;
        const places = k.r.places;
        for (g.facts[1..facts_done]) |f| {
            const pos = places[f.what / 4];
            k.fact_at[pos * facts_mod.parts + f.what % 4] = none;
        }
        for (g.steps[0..steps_done]) |s| {
            const pos = places[s.what / width];
            k.step_at[pos * width + s.what % width] = none;
        }
    }

    fn name(k: *Keep, position: usize) A.Error!u32 {
        const at = &k.name_at[position];
        if (at.* == none) {
            at.* = @intCast(k.names.items.len);
            try k.names.append(k.a, k.r.facts.names[position]);
        }
        return at.*;
    }

    fn unit(k: *Keep, position: usize, question: reads.Ask, from: Vertex) A.Error!void {
        try k.units.append(k.a, .{ .what = try k.name(position) * 4 + @backingInt(question), .from = from });
    }

    fn piece(k: *Keep, called: u128, from: Vertex, text: []const u8) A.Error!void {
        if (k.text.items.len + text.len > math.maxInt(u32)) return error.OutOfMemory;
        try k.pieces.append(k.a, .{
            .name = called,
            .from = from,
            .start = @intCast(k.text.items.len),
            .len = @intCast(text.len),
        });
        try k.text.appendSlice(k.a, text);
    }

    fn fact(k: *Keep, position: usize, part: usize) A.Error!Vertex {
        if (!k.posInScope(position)) return k.markFaulty();
        const i = position * facts_mod.parts + part;
        const at = &k.fact_at[i];
        if (at.* == none) {
            at.* = @intCast(k.facts.items.len);
            try k.facts.append(k.a, .{
                .digest = k.r.facts.digests[i],
                .what = @intCast(try k.name(position) * 4 + part),
            });
        }
        return .{ .kind = .fact, .index = @intCast(at.*) };
    }

    fn bucket(k: *Keep, at: *u32, called: u128) A.Error!Vertex {
        if (at.* == none) {
            const slot = try k.bucket_at.getOrPut(k.a, called);
            if (!slot.found_existing) {
                slot.value_ptr.* = @intCast(k.buckets.items.len);
                try k.buckets.append(k.a, .{ .name = called, .digest = k.r.buckets.get(called) orelse 0 });
            }
            at.* = slot.value_ptr.*;
        }
        return .{ .kind = .bucket, .index = @intCast(at.*) };
    }

    fn node(k: *Keep, at: *u32, work: anytype, comptime tag: meta.Tag(Work)) A.Error!Vertex {
        if (at.* == none) {
            at.* = @intCast(k.nodes.items.len);
            try k.nodes.append(k.a, .{ .start = 0, .len = 0 });
            if (comptime tag == .node) try k.new_nodes.append(k.a, at.*);
            var w = work;
            w.to = at.*;
            try k.work.append(k.a, @unionInit(Work, @tagName(tag), w));
        }
        return .{ .kind = .node, .index = @intCast(at.*) };
    }

    /// An answer that this run made is taken before an old one, which can hold and still have read other things.
    fn step(k: *Keep, slot: u32, old: ?SourceRef) A.Error!Vertex {
        if (!k.posInScope(slot / width)) return k.markFaulty();
        const at = &k.step_at[slot];
        if (at.* == none) {
            const fresh = k.made[slot].lane != none;
            // Nobody made it or its maker met a fault, so the question that led here says that too.
            if (!fresh and old == null) return k.markFaulty();
            at.* = @intCast(k.steps.items.len);
            try k.steps.append(k.a, .{
                .digest = if (fresh) 0 else k.sources[old.?.source].graph.steps[old.?.index].digest,
                .what = @intCast(try k.name(slot / width) * width + slot % width),
                .from = .nothing,
            });
            if (fresh) try k.fresh.append(k.a, .{ .slot = slot, .step = at.* });
            try k.work.append(
                k.a,
                if (fresh)
                    .{ .step = .{ .slot = slot, .to = at.* } }
                else
                    .{ .old_step = .{ .source = old.?.source, .from = old.?.index, .to = at.* } },
            );
        }
        return .{ .kind = .step, .index = @intCast(at.*) };
    }

    /// Something that `lane` read.
    fn now(k: *Keep, lane: usize, ref: reads.Ref) A.Error!Vertex {
        if (ref == reads.Ref.none) return .nothing;
        if (ref == reads.Ref.faulty) return k.markFaulty();
        return switch (ref.kind) {
            .node => k.node(
                &k.lane_node[lane][ref.index],
                @as(@FieldType(Work, "node"), .{ .lane = @intCast(lane), .from = ref.index, .to = 0 }),
                .node,
            ),
            .step => k.step(ref.index, null),
            .fact => k.fact((ref.index - 1) / facts_mod.parts, (ref.index - 1) % facts_mod.parts),
            .bucket => blk: {
                const key = k.lanes[lane].buckets.keys()[ref.index];
                const called = k.r.facts.bucketName(key);
                if (k.scope != null) {
                    if (!k.inScope(.fromRaw(key[0]))) break :blk k.markFaulty();
                    const Tag = meta.Tag(query.SelfKey);
                    if (key[1] == @backingInt(Tag.def) or key[1] == @backingInt(Tag.dynamic)) {
                        if (!k.inScope(.fromRaw(key[2]))) break :blk k.markFaulty();
                    } else if (key[1] == @import("items/index.zig").Key.provider_tag) {
                        if (k.forbidden_buckets.contains(called)) break :blk k.markFaulty();
                    }
                }
                break :blk k.bucket(&k.lane_bucket[lane][ref.index], called);
            },
        };
    }

    /// Something of an old or donor graph that holds, so that all it read is still there.
    fn before(k: *Keep, source: u32, v: Vertex) (A.Error || error{StaleRead})!Vertex {
        if (v == Vertex.nothing) return v;
        assert(source < k.sources.len);
        const canon = k.source_alias[source];
        if (k.identity_source_0 and canon == 0) return v;
        const src = &k.sources[canon];
        const g = &src.graph;
        switch (v.kind) {
            .fact => {
                const what = g.facts[v.index].what;
                if (v.index == 0 or src.places[what / 4] == Reuse.gone) return error.StaleRead;
                return k.fact(src.places[what / 4], what % 4);
            },
            .bucket => {
                const called = g.buckets[v.index].name;
                if (k.forbidden_buckets.contains(called)) return k.markFaulty();
                return k.bucket(&k.source_bucket[canon][v.index], called);
            },
            .node => return k.node(
                &k.source_node[canon][v.index],
                @as(@FieldType(Work, "old_node"), .{ .source = canon, .from = v.index, .to = 0 }),
                .old_node,
            ),
            .step => {
                const what = g.steps[v.index].what;
                if (src.places[what / width] == Reuse.gone) return error.StaleRead;
                return k.step(
                    @intCast(src.places[what / width] * width + what % width),
                    .{ .source = canon, .index = v.index },
                );
            },
            .unit, .piece => return error.StaleRead,
        }
    }

    fn drain(k: *Keep) !void {
        while (k.work.pop()) |w| switch (w) {
            .node => |x| {
                const from = k.lanes[x.lane].of(@intCast(x.from));
                const first = k.edges.items.len;
                try k.edges.ensureUnusedCapacity(k.a, from.len);
                for (from) |ref| {
                    const to = try k.now(x.lane, ref);
                    if (to != Vertex.nothing) k.edges.appendAssumeCapacity(to);
                }
                k.nodes.items[x.to] = .{ .start = @intCast(first), .len = @intCast(k.edges.items.len - first) };
            },
            .old_node => |x| {
                const g = &k.sources[x.source].graph;
                const n = g.nodes[x.from];
                const first = k.edges.items.len;
                try k.edges.ensureUnusedCapacity(k.a, n.len);
                for (g.edges[n.start..][0..n.len]) |v| {
                    const to = try k.before(x.source, v);
                    if (to == Vertex.faulty) k.old_saw_faulty = true;
                    k.edges.appendAssumeCapacity(to);
                }
                k.nodes.items[x.to] = .{ .start = @intCast(first), .len = n.len };
            },
            .step => |x| {
                const m = k.made[x.slot];
                const from = try k.now(m.lane, k.lanes[m.lane].steps.items[m.at].from);
                k.steps.items[x.to].from = from;
            },
            .old_step => |x| {
                const from = try k.before(x.source, k.sources[x.source].graph.steps[x.from].from);
                if (from == Vertex.faulty) k.old_saw_faulty = true;
                k.steps.items[x.to].from = from;
            },
        };
        if (k.edges.items.len > math.maxInt(u29) or k.nodes.items.len >= math.maxInt(u29)) return error.OutOfMemory;
    }
};

test "rust.reuse badVertices matches reverse-BFS on DAGs, deep reverse chains, and cycles" {
    const t = std.testing;
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // Case 1: Deep reverse-numbered chain (12 nodes > max_passes=8) + cycle reaching faulty + clean branch.
    // Node 0 -> faulty; Node k -> Node k-1 for k in 1..12 (worst-case order for reverse scan, forces fallback).
    // Nodes 12 <-> 13 cycle reaching Node 0.
    // Node 14 -> clean fact 1.
    // Step 0 -> Node 11 (bad), Step 1 -> Node 13 (bad), Step 2 -> Node 14 (clean).
    var nodes: [15]Node = undefined;
    var edges: [16]Vertex = undefined;
    edges[0] = .faulty;
    nodes[0] = .{ .start = 0, .len = 1 };
    for (1..12) |k| {
        edges[k] = .{ .kind = .node, .index = @intCast(k - 1) };
        nodes[k] = .{ .start = @intCast(k), .len = 1 };
    }
    // Cycle 12 -> {13, 0}, 13 -> {12}
    edges[12] = .{ .kind = .node, .index = 13 };
    edges[13] = .faulty;
    nodes[12] = .{ .start = 12, .len = 2 };
    edges[14] = .{ .kind = .node, .index = 12 };
    nodes[13] = .{ .start = 14, .len = 1 };
    // Clean node 14 -> fact 1
    edges[15] = .{ .kind = .fact, .index = 1 };
    nodes[14] = .{ .start = 15, .len = 1 };

    const facts = [_]Fact{ .{ .digest = 0, .what = 0 }, .{ .digest = 1, .what = 0 } };
    const steps = [_]Step{
        .{ .digest = 0, .what = 0, .from = .{ .kind = .node, .index = 11 } },
        .{ .digest = 0, .what = 1, .from = .{ .kind = .node, .index = 13 } },
        .{ .digest = 0, .what = 2, .from = .{ .kind = .node, .index = 14 } },
    };
    const g: Graph = .{ .facts = &facts, .nodes = &nodes, .edges = &edges, .steps = &steps };
    const bad = try Reuse.badVertices(a, &g);
    for (0..14) |k| try t.expect(bad.isSet(k));
    try t.expect(!bad.isSet(14));
    try t.expect(Reuse.isFaulty(&g, &bad, .{ .kind = .step, .index = 0 }));
    try t.expect(Reuse.isFaulty(&g, &bad, .{ .kind = .step, .index = 1 }));
    try t.expect(!Reuse.isFaulty(&g, &bad, .{ .kind = .step, .index = 2 }));
    try t.expect(Reuse.hasFaultyReader(&g));

    // Clean graph has no faulty reader.
    const clean_edges = [_]Vertex{.{ .kind = .fact, .index = 1 }};
    const clean_nodes = [_]Node{.{ .start = 0, .len = 1 }};
    const clean_g: Graph = .{ .facts = &facts, .nodes = &clean_nodes, .edges = &clean_edges };
    try t.expect(!Reuse.hasFaultyReader(&clean_g));
}

test "rust.reuse badNewVertices matches badVertices when fresh steps are clean and falls back when tainted" {
    const t = std.testing;
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // Old nodes 0, 1: node 0 -> fact 1 (clean), node 1 -> step 0.
    // New nodes 2, 3, 4: node 2 -> faulty, node 3 -> node 2 (bad), node 4 -> fact 1 (clean).
    const facts = [_]Fact{ .{ .digest = 0, .what = 0 }, .{ .digest = 1, .what = 0 } };
    const edges = [_]Vertex{
        .{ .kind = .fact, .index = 1 },
        .{ .kind = .step, .index = 0 },
        .faulty,
        .{ .kind = .node, .index = 2 },
        .{ .kind = .fact, .index = 1 },
    };
    const nodes = [_]Node{
        .{ .start = 0, .len = 1 },
        .{ .start = 1, .len = 1 },
        .{ .start = 2, .len = 1 },
        .{ .start = 3, .len = 1 },
        .{ .start = 4, .len = 1 },
    };
    const new_nodes = [_]u32{ 2, 3, 4 };
    const fresh = [_]Keep.Fresh{.{ .slot = 0, .step = 0 }};

    // Case A: fresh step 0 points to clean node 4 -> fast path succeeds and matches full badVertices.
    const clean_steps = [_]Step{.{ .digest = 0, .what = 0, .from = .{ .kind = .node, .index = 4 } }};
    const g_clean: Graph = .{ .facts = &facts, .nodes = &nodes, .edges = &edges, .steps = &clean_steps };
    const fast = (try Reuse.badNewVertices(a, &g_clean, &new_nodes, &fresh)).?;
    const full = try Reuse.badVertices(a, &g_clean);
    for (0..nodes.len + clean_steps.len) |bit| try t.expectEqual(full.isSet(bit), fast.isSet(bit));
    try t.expect(!fast.isSet(0) and !fast.isSet(1) and fast.isSet(2) and fast.isSet(3) and !fast.isSet(4));

    // Case B: fresh step 0 points to bad node 3 -> fast path returns null so caller falls back and taints old node 1.
    const tainted_steps = [_]Step{.{ .digest = 0, .what = 0, .from = .{ .kind = .node, .index = 3 } }};
    const g_tainted: Graph = .{ .facts = &facts, .nodes = &nodes, .edges = &edges, .steps = &tainted_steps };
    try t.expectEqual(@as(?DynamicBitSetUnmanaged, null), try Reuse.badNewVertices(a, &g_tainted, &new_nodes, &fresh));
    const full_tainted = try Reuse.badVertices(a, &g_tainted);
    try t.expect(!full_tainted.isSet(0) and full_tainted.isSet(1));
    try t.expect(full_tainted.isSet(2) and full_tainted.isSet(3) and !full_tainted.isSet(4));
}

test "rust.reuse Graph checksum is identical across serial, parallel, and streaming paths and catches corruption" {
    const t = std.testing;
    const work = @import("../fast/work_pool.zig");
    const lease = try work.acquirePool(t.io, 4);
    defer lease.release();
    const par: Team = .{ .pool = lease.pool };

    // Empty, small (<= 1 MiB), exact 1 MiB, 1 MiB + 1, and multi-chunk (> 3 MiB) payloads match serial vs parallel.
    try t.expectEqual(Graph.checksum(&.{}, .{}), Graph.checksum(&.{}, par));
    const small = try t.allocator.alloc(u8, 4096);
    defer t.allocator.free(small);
    for (small, 0..) |*b, i| b.* = @truncate(i *% 31 +% 7);
    try t.expectEqual(Graph.checksum(small, .{}), Graph.checksum(small, par));

    const big_len = Graph.checksum_chunk * 3 + 12345;
    const big = try t.allocator.alloc(u8, big_len);
    defer t.allocator.free(big);
    for (big, 0..) |*b, i| b.* = @truncate((i *% 131) ^ (i >> 9));
    for ([_]usize{ Graph.checksum_chunk, Graph.checksum_chunk + 1, big_len }) |len| {
        const slice = big[0..len];
        const serial_sum = Graph.checksum(slice, .{});
        try t.expectEqual(serial_sum, Graph.checksum(slice, par));
        if (len > Graph.checksum_chunk) try t.expectEqual(serial_sum, Graph.checksumStream(slice));
    }

    // Roundtrip a multi-chunk Graph through Graph.bytes and Graph.read with serial and parallel teams.
    const text = try t.allocator.alloc(u8, Graph.checksum_chunk * 2 + 777);
    defer t.allocator.free(text);
    for (text, 0..) |*b, i| b.* = @truncate(i *% 17 +% 3);
    const key: Key = @splat(0x5a);
    const g: Graph = .{ .text = text };
    const encoded_par = try g.bytes(t.allocator, key, par);
    defer t.allocator.free(encoded_par);
    const encoded_ser = try g.bytes(t.allocator, key, .{});
    defer t.allocator.free(encoded_ser);
    try t.expectEqualSlices(u8, encoded_ser, encoded_par);

    const decoded_par = Graph.read(encoded_par, key, par) orelse return error.TestUnexpectedResult;
    try t.expectEqualSlices(u8, text, decoded_par.text);
    const decoded_ser = Graph.read(encoded_par, key, .{}) orelse return error.TestUnexpectedResult;
    try t.expectEqualSlices(u8, text, decoded_ser.text);

    // Bit flips in the first, middle, and final chunks must be rejected.
    for ([_]usize{ @sizeOf(Head), @sizeOf(Head) + Graph.checksum_chunk + 17, encoded_par.len - 1 }) |pos| {
        encoded_par[pos] ^= 0x01;
        try t.expect(Graph.read(encoded_par, key, par) == null);
        try t.expect(Graph.read(encoded_par, key, .{}) == null);
        encoded_par[pos] ^= 0x01;
    }

    // Truncated buffer is rejected before full checksum.
    try t.expect(Graph.read(encoded_par[0 .. encoded_par.len - 1], key, par) == null);
}
