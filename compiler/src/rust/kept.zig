//! What a build leaves for the next one of the same program: the instances that only this program has, each with all
//! that it was made from. The next build makes again those that read something that changed: `reuse.zig` says which.
//! Where the bytes lie, and what else decides about them, is the caller's.
const std = @import("std");
const ids = @import("ids.zig");
const ty = @import("types/ty.zig");
const ssa = @import("../ir/ssa/mod.zig");
const portable = @import("types/portable.zig");
const digest = @import("types/digest.zig");
const reads = @import("types/reads.zig");
const reuse = @import("reuse.zig");
const record = @import("mono/record.zig");
const defs = @import("names/defs.zig");
const paths = @import("paths.zig");
const Facts = @import("facts.zig").Facts;
const DB = @import("items/mod.zig").CrateDatabase;
const LockedAllocator = @import("../fast/sync.zig").LockedAllocator;
const os_fast = @import("../fast/os_fast.zig");
const Team = @import("../fast/team.zig").Team;
const IdMap = @import("map.zig").Map;
const Def = ids.Def;
const Record = record.Record;
const Need = record.Need;
const T = ty.Term;
const A = std.mem.Allocator;
const S = []const u8;
const mem = std.mem;
const crypto = std.crypto;
const assert = std.debug.assert;
const ArrayList = std.ArrayList;
const heap = std.heap;
const stored = @import("body/stored.zig");
const meta = std.meta;
const math = std.math;

const WantedOne = struct {
    code: u32,
    words: bool,
    swapped: bool,
    in: [ssa.Encoded.most]ssa.Machine.One.Part,
    count: u8,
    out: ssa.Machine.One.Part,

    fn from(one: ssa.Machine.One) WantedOne {
        assert(one.count > 0);
        assert(one.count <= ssa.Encoded.most);
        var in: [ssa.Encoded.most]ssa.Machine.One.Part = @splat(.{ .offset = 0, .size = 0 });
        for (0..one.count) |i| in[i] = one.in[i];
        return .{
            .code = @bitCast(one.code),
            .words = one.words,
            .swapped = one.swapped,
            .in = in,
            .count = one.count,
            .out = one.out,
        };
    }

    fn to(self: WantedOne) ?ssa.Machine.One {
        if (self.count == 0 or self.count > ssa.Encoded.most) return null;
        return .{
            .code = @bitCast(self.code),
            .words = self.words,
            .swapped = self.swapped,
            .in = self.in,
            .count = self.count,
            .out = self.out,
        };
    }
};

comptime {
    // Keep `Wanted.machine`, `buildWritten`, `decodeRow`, and `canShareRow` in lockstep with `ssa.Machine`.
    assert(meta.fieldNames(ssa.Machine).len == 10);
    assert(meta.fieldNames(ssa.Machine.One).len == 6);
}

/// `Need`, where a place in the program's own crates is a node of its item, by `Facts.nodes`.
const Wanted = union(enum) {
    function: Need.Callee,
    demanded: @FieldType(Need, "demanded"),
    address: @FieldType(Need, "address"),
    bounds,
    machine: struct {
        code: S,
        alignment: u32,
        frame: u32,
        text: [2]u32,
        cfi: []const ssa.Machine.Cfi,
        vendor: bool,
        touches: @FieldType(ssa.Machine, "touches"),
        one: ?WantedOne,
        signature: ty.FnShape,
    },
    table: @FieldType(Need, "table"),
    recast: @FieldType(Need, "recast"),
    virtual_site: @FieldType(Need, "virtual_site"),
    routine: @FieldType(Need, "routine"),
    static: @FieldType(Need, "static"),
    personality,
    @"resume",
    end: @FieldType(Need, "end"),
    site: struct { site: @import("code/constants.zig").Site, called: bool },
    own_site: struct { item: Def, node: u32, called: bool },
};
/// `ssa.Function` as columns.
const Body = struct {
    name: S,
    distinct: u32,
    attrs: ssa.Attributes,
    params: []const ssa.IrType,
    result: ssa.IrType,
    convention: @FieldType(ssa.Function, "convention"),
    op: []const @FieldType(ssa.Inst, "op"),
    ty: []const ssa.IrType,
    lhs: []const u32,
    rhs: []const u32,
    aux: []const u32,
    blocks: []const ssa.BlockInfo,
    preds: []const ssa.BlockId,
    phis: []const ssa.PhiIncoming,
    args: []const ssa.ValueId,
};
const Written = struct {
    summary: ?record.Summary,
    needs: []const Wanted,
    deepest: u64,
    body: Body,
    sites: []const record.Site,
    data: []const record.Datum,
    calls: []const u32,
    pure: []const u32,
    passes: @FieldType(record.Code, "passes"),
    ways: @FieldType(record.Code, "ways"),
    effects: @FieldType(record.Code, "effects"),
    made: bool,
};

pub const Kept = struct {
    a: A,
    /// Mutex wrapper backing `Side.decode`: wraps `a` by default, or the shelf arena when `decode_in_shelf` is true.
    locked: LockedAllocator,
    /// Mutex wrapper backing `Side.seed_decode`: wraps the shelf arena when `seed_decode_in_shelf` is true, else `a`.
    seed_locked: LockedAllocator,
    backing: A,
    db: *DB,
    team: Team,
    reuse: reuse.Reuse,
    /// Crate scope of this target's own `instances-1` file (`0..limit` plus optional isolated target crate `extra`).
    scope: reuse.Scope,
    /// What the lanes of the check read, then `sides`, then `main`.
    checked: []const *const reads.Reads,
    sides: []Side,
    workers: []const *DB.Worker,
    main: reads.Reads,
    lanes: ?[]const *const reads.Reads = null,
    file: ?*portable.Record,
    /// By name, the old answers that hold.
    rows: IdMap(u128, u32) = .empty,
    /// Number of instance units in `file` (excluding any trailing program receipt unit).
    row_count: usize = 0,
    /// Those that this build used.
    used: ArrayList(Used) = .empty,
    summaries: record.Summaries = .empty,
    /// Instances that could not be kept when the file was written.
    lost: u32,
    /// The final unit covers the program outside individual instance records.
    /// Its receipt also depends on every instance unit in the same graph.
    program: ?reads.Ref = null,
    positions: bool = false,
    proof: ?reuse.Key = null,
    shared: ?*Shared = null,
    /// Optional validated shared library-prefix seed layered underneath a thin per-target overlay.
    seed: ?*const LoadedSeed = null,
    /// True when this target opened from a thin per-target overlay file.
    thin: bool = false,
    /// Graph hash of the active opened `instances-1` file (used when `reuse.from_seed` emits a thin overlay).
    graph_key: ?reuse.Key = null,
    /// True when `reuse.old` and `reuse.places` are borrowed from a shelf-owned `LoadedSeed` arena.
    borrowed_donor: bool = false,
    /// True when `Side.decode` allocates directly into the shelf arena so `.held` records promote zero-copy.
    decode_in_shelf: bool = false,
    /// True when `Side.seed_decode` allocates directly into the shelf arena so `.seed` records promote zero-copy.
    seed_decode_in_shelf: bool = false,
    /// Optional read-only file mapping backing `reuse.old` and `file`, released in `close`.
    mapped: ?[]align(heap.page_size_min) const u8 = null,
    /// Optional read-only file mapping backing `seed` on single-target loads, released in `close`.
    seed_mapped: ?[]align(heap.page_size_min) const u8 = null,

    /// Global terms belong to this database. Only the completed program
    /// publishes, so workers of the next one need no lock.
    pub const Shared = struct {
        options: ?record.Options = null,
        entries: IdMap(T, record.Keeper.Found) = .empty,
        /// Settled effect summaries for deferred `saveSharedFromShelf` serialization, kept separate from
        /// `entries` so cross-target effect checking never mixes summaries from different builds.
        summaries: record.Summaries = .empty,
        donors: ArrayList(reuse.Donor) = .empty,

        pub fn join(s: *Shared, k: *Kept, options: record.Options) void {
            if (s.options) |old| {
                if (!meta.eql(old, options)) {
                    s.entries.clearRetainingCapacity();
                    s.summaries.clearRetainingCapacity();
                    s.donors.clearRetainingCapacity();
                }
            }
            s.options = options;
            k.shared = s;
        }
    };

    /// Pre-validated shared library-prefix seed kept in a shelf arena and shared across targets.
    pub const LoadedSeed = struct {
        reuse: reuse.LoadedSeed,
        file: ?*portable.Record,
        rows: IdMap(u128, u32),
        row_count: usize,
        lost: u32,
        limit: usize,
        graph_key: reuse.Key,
    };

    pub const SharedSaved = struct {
        parts: []const S,
        units: usize,
        graph_key: reuse.Key,
        names: IdMap(u128, void) = .empty,
    };

    /// How `saveThin` selects shared library rows to omit from a per-target thin overlay.
    pub const Thin = union(enum) {
        /// Omit rows already present in `k.seed` (or in `k.rows` when `k.reuse.from_seed`).
        seed: void,
        /// Omit rows in the exact name set just written to `lib-*` by `saveSharedWith`.
        written: struct { graph_key: reuse.Key, names: IdMap(u128, void) },
        /// Cold multi-target build: omit rows whose reads stay strictly below `limit` and will be written at `finish`.
        scope: struct { world_key: portable.Key, limit: usize },
    };

    const From = record.From;
    const Used = struct { name: u128, key: T, record: *const Record, from: From };
    const thin_none: u32 = 0;
    const thin_seed_graph: u32 = 1;
    const thin_scope_facts: u32 = 2;
    const Head = extern struct {
        magic: u64 = 0x35736e69_6f625a42,
        graph: u64,
        lost: u32,
        program: u32 = 0,
        thin: u32 = 0,
        omitted: u32 = 0,
    };

    /// Fallback shared library-prefix instances-1 file used when the target's own file misses.
    pub const Seed = struct {
        key: portable.Key,
        bytes: []align(16) const u8,
        limit: usize,
    };

    const Parsed = struct {
        head: Head,
        graph: []align(16) const u8,
        receipt_key: ?reuse.Key = null,
        omitted: []align(16) const u128 = &.{},
        body: []align(8) const u8,
    };

    pub const header_probe_size = start + reuse.head_size;
    pub const body_probe_size = @sizeOf(portable.Header);

    comptime {
        assert(@sizeOf(Head) == start);
    }

    fn passKey(given: portable.Key) portable.Key {
        var key = given;
        const left_out = mem.readInt(u64, key[0..8], .little) ^ @import("../ir/passes.zig").key();
        mem.writeInt(u64, key[0..8], left_out, .little);
        return key;
    }

    pub fn sharedWorldKey(db: *const DB, facts: *const Facts, given: portable.Key, limit: usize) portable.Key {
        return reuse.Reuse.worldKey(db, facts, passKey(given), limit);
    }

    pub fn isThinFile(bytes: []align(16) const u8) bool {
        const f = parseFile(bytes) orelse return false;
        return f.head.thin != 0;
    }

    fn parseFile(bytes: []align(16) const u8) ?Parsed {
        if (bytes.len < @sizeOf(Head)) return null;
        const head = mem.bytesToValue(Head, bytes[0..@sizeOf(Head)]);
        if (head.magic != (Head{ .graph = 0, .lost = 0 }).magic or
            bytes.len < start or
            head.graph > bytes.len - start or
            pad(@intCast(head.graph)) > bytes.len - start - head.graph)
        {
            return null;
        }
        if (head.thin > thin_scope_facts) return null;
        if (head.thin == thin_none and head.omitted != 0) return null;
        if (head.thin == thin_scope_facts and head.omitted == 0) return null;
        const graph: []align(16) const u8 = @alignCast(bytes[start..][0..@intCast(head.graph)]);
        const after_graph = start + graph.len + pad(graph.len);
        var receipt_key: ?reuse.Key = null;
        var omitted: []align(16) const u128 = &.{};
        var body_offset = after_graph;
        if (head.thin != thin_none and head.omitted != 0) {
            const rem = bytes.len - after_graph;
            if (rem < @sizeOf(reuse.Key)) return null;
            const omitted_count: usize = head.omitted;
            if (omitted_count > (rem - @sizeOf(reuse.Key)) / @sizeOf(u128)) return null;
            const omitted_bytes = omitted_count * @sizeOf(u128);
            receipt_key = bytes[after_graph..][0..@sizeOf(reuse.Key)].*;
            const omitted_slice: []align(16) const u8 = @alignCast(
                bytes[after_graph + @sizeOf(reuse.Key) ..][0..omitted_bytes],
            );
            omitted = mem.bytesAsSlice(u128, omitted_slice);
            body_offset = after_graph + @sizeOf(reuse.Key) + omitted_bytes;
        }
        const body: []align(8) const u8 = @alignCast(bytes[body_offset..]);
        return .{
            .head = head,
            .graph = graph,
            .receipt_key = receipt_key,
            .omitted = omitted,
            .body = body,
        };
    }

    /// Returns the offset of the portable record body if `front_prefix` begins a structurally valid header matching
    /// `db`, `facts`, `given`, `limit`, and `file_size`, along with its unit count.
    pub fn probeSharedFront(
        db: *const DB,
        facts: *const Facts,
        given: portable.Key,
        limit: usize,
        file_size: usize,
        front_prefix: []align(16) const u8,
    ) ?struct { units: usize, body_offset: usize, world_key: portable.Key } {
        if (front_prefix.len < header_probe_size or file_size < header_probe_size + body_probe_size) return null;
        const head = mem.bytesToValue(Head, front_prefix[0..@sizeOf(Head)]);
        if (head.magic != (Head{ .graph = 0, .lost = 0 }).magic or head.thin != 0 or head.omitted != 0) return null;
        const graph_len = math.cast(usize, head.graph) orelse return null;
        if (graph_len < reuse.head_size or graph_len > file_size - start) return null;
        const padding = pad(graph_len);
        if (padding > file_size - start - graph_len) return null;
        const body_offset = start + graph_len + padding;
        if (file_size - body_offset < body_probe_size) return null;
        const world_key = reuse.Reuse.worldKey(db, facts, passKey(given), limit);
        const units = reuse.Reuse.graphHeaderUnits(
            @alignCast(front_prefix[start..][0..reuse.head_size]),
            world_key,
            graph_len,
        ) orelse return null;
        return .{ .units = units, .body_offset = body_offset, .world_key = world_key };
    }

    /// Validates the portable record header of a probed shared instances-1 file against its remaining file size.
    pub fn probeSharedBody(world_key: portable.Key, body_size: usize, body_prefix: []align(8) const u8) bool {
        return portable.headerMatches(body_prefix, world_key, body_size);
    }

    /// Full in-memory probe helper for callers that already have the file bytes.
    pub fn probeSharedUnits(
        db: *const DB,
        facts: *const Facts,
        given: portable.Key,
        limit: usize,
        bytes: []align(16) const u8,
    ) ?usize {
        const front = probeSharedFront(db, facts, given, limit, bytes.len, bytes) orelse return null;
        const body: []align(8) const u8 = @alignCast(bytes[front.body_offset..]);
        if (!probeSharedBody(front.world_key, body.len, body)) return null;
        return front.units;
    }

    /// What one thread needs. Its worker asks what `reuse.zig` compares, and its reads are those of the thread's lane
    /// too.
    pub const Side = struct {
        reads: reads.Reads,
        worker: DB.Worker,
        walk: digest.Walk(digest.Quick, Names),
        arena: heap.ArenaAllocator,
        /// Per-worker arena backed by `Kept.locked` (`Kept.a`, or the shelf arena when `decode_in_shelf` is true) so
        /// parallel decoding never contends on the backing arena. Not deinited in `close`: slabs stay owned by that
        /// arena until it ends.
        decode: heap.ArenaAllocator,
        /// Per-worker arena backed by `Kept.seed_locked` (`shelf_decode` when layered on a shelf seed, else `Kept.a`).
        seed_decode: heap.ArenaAllocator,
        nodes: IdMap(Def, []const defs.Place) = .empty,

        fn name(s: *Side, key: T) A.Error!?u128 {
            return s.walk.term(key) catch |err| switch (err) {
                error.OutOfMemory => |e| e,
                error.TypeTooDeep, error.GapCrateIdentity => null,
            };
        }

        fn nodesOf(s: *Side, facts: *const Facts, item: Def) A.Error![]const defs.Place {
            if (s.nodes.get(item)) |known| return known;
            const found = try facts.nodes(s.arena.allocator(), s.arena.allocator(), item);
            try s.nodes.put(s.arena.allocator(), item, found);
            return found;
        }
    };
    const Names = struct {
        facts: *const Facts,

        pub fn definition(n: Names, d: Def) error{OutOfMemory}!u128 {
            return if (d == Def.none) 0 else n.facts.name(d);
        }
    };

    /// `a` can be used by many threads. `past` is what a check of the same database left, and `key` names all that
    /// decides about an instance and is not in the program's own crates, but for the passes that are left out.
    pub fn open(
        a: A,
        backing: A,
        db: *DB,
        past: ?*const reuse.Past,
        given: portable.Key,
        bytes: []align(16) const u8,
        team: Team,
    ) !*Kept {
        return openWithSeed(a, backing, db, past, given, bytes, null, team);
    }

    fn initSides(
        side_a: A,
        reads_a: A,
        backing: A,
        db: *DB,
        count: usize,
    ) !struct { sides: []Side, workers: []*DB.Worker } {
        const sides = try side_a.alloc(Side, count);
        const workers = try side_a.alloc(*DB.Worker, sides.len);
        for (sides, workers, 0..) |*s, *w, i| {
            s.* = .{
                .reads = freshReads(reads_a, db),
                .worker = db.worker(db.a, @intCast(i)),
                .walk = undefined,
                .arena = .init(backing),
                .decode = undefined,
                .seed_decode = undefined,
            };
            s.worker.reads = &s.reads;
            s.worker.query_scratch = backing;
            w.* = &s.worker;
        }
        return .{ .sides = sides, .workers = workers };
    }

    /// Parses and validates a shared library-prefix instances-1 file once into `a` so later targets on the same shelf
    /// reuse its validated graph, portable record, and row index without re-reading disk or re-running `redden`.
    pub fn loadSeed(
        a: A,
        backing: A,
        db: *DB,
        facts: Facts,
        lookup: *reuse.Lookup,
        given: portable.Key,
        limit: usize,
        bytes: []align(16) const u8,
        team: Team,
        out_lanes: *ArrayList(*const reads.Reads),
    ) !?LoadedSeed {
        assert(db.indexed);
        const sf = parseFile(bytes) orelse return null;
        if (sf.head.thin != 0) return null;
        var tmp_arena: heap.ArenaAllocator = .init(backing);
        defer tmp_arena.deinit();
        const lane_state = try initSides(tmp_arena.allocator(), a, backing, db, team.size());
        defer for (lane_state.sides) |*s| {
            stored.release(&s.worker);
            s.arena.deinit();
        };
        const loaded_reuse = try reuse.Reuse.loadSeedWithLookup(
            a,
            backing,
            db,
            facts,
            lookup,
            .{ .key = passKey(given), .bytes = sf.graph, .limit = limit },
            lane_state.workers,
            team,
        ) orelse return null;
        for (lane_state.sides) |*s| {
            s.reads.finish();
            s.worker.reads = null;
            if (s.reads.steps.items.len != 0) {
                const kept_reads = try a.create(reads.Reads);
                kept_reads.* = s.reads;
                try out_lanes.append(a, kept_reads);
            }
            s.worker.faults.clearRetainingCapacity();
        }
        db.told.clearRetainingCapacity();
        const tmp_reuse: reuse.Reuse = .{
            .a = a,
            .backing = backing,
            .db = db,
            .facts = facts,
            .buckets = loaded_reuse.buckets,
            .key = loaded_reuse.read_key,
            .read_key = loaded_reuse.read_key,
            .from_seed = true,
            .seed_units = loaded_reuse.old.units.len,
            .old = loaded_reuse.old,
            .places = loaded_reuse.places,
            .red = loaded_reuse.red,
            .all_held = loaded_reuse.all_held,
            .holds = .{},
        };
        const n = if (loaded_reuse.old.units.len == 0)
            0
        else
            loaded_reuse.old.units.len - @as(usize, @intFromBool(sf.head.program == 1));
        var rows: IdMap(u128, u32) = .empty;
        const name_positions = try lookup.namePositions(&facts);
        const file = try openPortable(a, db, &tmp_reuse, name_positions, sf.body, n, loaded_reuse.read_key, &rows);
        return .{
            .reuse = loaded_reuse,
            .file = file,
            .rows = rows,
            .row_count = n,
            .lost = sf.head.lost,
            .limit = limit,
            .graph_key = graphKey(sf.graph),
        };
    }

    /// Opens a `Kept` backed by a pre-validated `LoadedSeed` on the same shelf without re-reading disk or re-running
    /// `redden` or `portable.Record.open`. `loaded` must outlive any `Shared` table this `Kept` publishes into.
    /// When `shelf_decode` is provided, decoded `.held` records are allocated directly into that shelf arena so
    /// `publish` promotes them zero-copy.
    pub fn openWithLoadedSeed(
        a: A,
        backing: A,
        db: *DB,
        past: *const reuse.Past,
        given: portable.Key,
        scope: reuse.Scope,
        loaded: *const LoadedSeed,
        shelf_decode: ?A,
        team: Team,
    ) !*Kept {
        assert(db.indexed);
        assert(past.facts != null);
        const key = passKey(given);
        const k = try a.create(Kept);
        const lane_state = try initSides(a, a, backing, db, team.size());
        k.* = .{
            .a = a,
            .locked = .{ .child = shelf_decode orelse a },
            .seed_locked = .{ .child = a },
            .backing = backing,
            .db = db,
            .team = team,
            .reuse = reuse.Reuse.besideFromSeed(a, backing, db, past.facts.?, key, scope, &loaded.reuse),
            .scope = scope,
            .checked = past.lanes,
            .sides = lane_state.sides,
            .workers = lane_state.workers,
            .main = freshReads(a, db),
            .file = loaded.file,
            .rows = loaded.rows,
            .row_count = loaded.row_count,
            .lost = loaded.lost,
            .graph_key = loaded.graph_key,
            .borrowed_donor = true,
            .decode_in_shelf = shelf_decode != null,
        };
        k.initSideWalks();
        if (k.rows.count() != 0) {
            try k.used.ensureTotalCapacity(a, k.rows.count());
            try k.summaries.ensureTotalCapacity(a, @intCast(k.rows.count()));
        }
        return k;
    }

    fn initSideWalks(k: *Kept) void {
        const decode_a = k.locked.allocator();
        const seed_decode_a = if (k.seed_decode_in_shelf and k.seed_locked.child.ptr != k.locked.child.ptr)
            k.seed_locked.allocator()
        else
            decode_a;
        for (k.sides) |*s| {
            s.decode = .init(decode_a);
            s.seed_decode = .init(seed_decode_a);
            s.walk = .{
                .a = s.arena.allocator(),
                .ts = .{ .global = k.db.types.global },
                .text = k.db.symbols,
                .names = .{ .facts = &k.reuse.facts },
            };
        }
    }

    /// Validates `bytes` once against `given` and `scope` and opens `Kept` on match, returning null with zero
    /// allocations in `a` on miss.
    pub fn tryOpen(
        a: A,
        backing: A,
        db: *DB,
        past: ?*const reuse.Past,
        facts: Facts,
        lookup: ?*reuse.Lookup,
        given: portable.Key,
        scope: reuse.Scope,
        bytes: []align(16) const u8,
        team: Team,
    ) !?*Kept {
        return tryOpenWithSeed(a, backing, db, past, facts, lookup, given, scope, bytes, null, null, team);
    }

    /// Like `tryOpen`, attaching a pre-validated shared library-prefix `seed` underneath when `bytes` is a thin
    /// per-target overlay.
    pub fn tryOpenWithSeed(
        a: A,
        backing: A,
        db: *DB,
        past: ?*const reuse.Past,
        facts: Facts,
        lookup: ?*reuse.Lookup,
        given: portable.Key,
        scope: reuse.Scope,
        bytes: []align(16) const u8,
        seed: ?*const LoadedSeed,
        shelf_decode: ?A,
        team: Team,
    ) !?*Kept {
        const f = parseFile(bytes) orelse return null;
        const key = passKey(given);
        const verified = reuse.Reuse.readMatchingScoped(db, &facts, key, f.graph, scope, team) orelse return null;
        const active_seed = if (f.head.thin != 0) seed else null;
        return try finishOpen(
            a,
            backing,
            db,
            past,
            facts,
            lookup,
            key,
            scope,
            verified,
            false,
            f,
            active_seed,
            if (active_seed != null) shelf_decode else null,
            team,
        );
    }

    /// Validates a shared library-prefix `seed` once and opens `Kept` on match, returning null on miss.
    pub fn tryOpenSeed(
        a: A,
        backing: A,
        db: *DB,
        past: ?*const reuse.Past,
        facts: Facts,
        lookup: ?*reuse.Lookup,
        given: portable.Key,
        scope: reuse.Scope,
        seed: Seed,
        team: Team,
    ) !?*Kept {
        const sf = parseFile(seed.bytes) orelse return null;
        if (sf.head.thin != 0) return null;
        const verified = reuse.Reuse.readMatching(
            db,
            &facts,
            passKey(seed.key),
            sf.graph,
            seed.limit,
            team,
        ) orelse return null;
        return try finishOpen(
            a,
            backing,
            db,
            past,
            facts,
            lookup,
            passKey(given),
            scope,
            verified,
            true,
            sf,
            null,
            null,
            team,
        );
    }

    /// Opens an empty `Kept` when neither the target's own file nor any shared seed matched.
    pub fn openEmpty(
        a: A,
        backing: A,
        db: *DB,
        past: ?*const reuse.Past,
        facts: Facts,
        lookup: ?*reuse.Lookup,
        given: portable.Key,
        scope: reuse.Scope,
        team: Team,
    ) !*Kept {
        return try finishOpen(
            a,
            backing,
            db,
            past,
            facts,
            lookup,
            passKey(given),
            scope,
            null,
            false,
            null,
            null,
            null,
            team,
        );
    }

    fn finishOpen(
        a: A,
        backing: A,
        db: *DB,
        past: ?*const reuse.Past,
        facts: Facts,
        lookup: ?*reuse.Lookup,
        key: portable.Key,
        scope: reuse.Scope,
        verified: ?reuse.VerifiedGraph,
        from_seed: bool,
        active: ?Parsed,
        seed: ?*const LoadedSeed,
        seed_decode: ?A,
        team: Team,
    ) !*Kept {
        const k = try a.create(Kept);
        var main_reads = freshReads(a, db);
        // A check that found every verdict in its file asked nothing, not even for the index.
        if (!db.indexed) {
            var q = db.worker(db.a, 0);
            q.reads = &main_reads;
            try q.buildIndex();
        }
        const lane_state = try initSides(a, a, backing, db, team.size());
        const buckets = if (lookup) |l| l.buckets else try facts.buckets(a);
        var local_names: IdMap(u128, u32) = .empty;
        defer local_names.deinit(backing);
        const name_positions: ?*const IdMap(u128, u32) = if (verified != null) blk: {
            if (lookup) |l| break :blk try l.namePositions(&facts);
            local_names = try reuse.Lookup.initNames(backing, &facts);
            break :blk &local_names;
        } else null;
        const r = if (verified) |v|
            try reuse.Reuse.besideVerified(
                a,
                backing,
                db,
                facts,
                buckets,
                name_positions.?,
                key,
                v,
                from_seed,
                scope,
                lane_state.workers,
                team,
            )
        else
            reuse.Reuse.besideEmpty(a, backing, db, facts, buckets, key, scope);
        k.* = .{
            .a = a,
            .locked = .{ .child = a },
            .seed_locked = .{ .child = seed_decode orelse a },
            .backing = backing,
            .db = db,
            .team = team,
            .reuse = r,
            .scope = scope,
            .checked = if (past) |p| p.lanes else &.{},
            .sides = lane_state.sides,
            .workers = lane_state.workers,
            .main = main_reads,
            .file = null,
            .lost = if (active) |f| f.head.lost else 0,
            .seed = seed,
            .thin = if (active) |f| f.head.thin != 0 else false,
            .seed_decode_in_shelf = seed_decode != null,
        };
        k.initSideWalks();
        if (active) |f| try k.loadActive(a, f, name_positions.?);
        // Whoever makes one again hears of what went wrong here.
        db.told.clearRetainingCapacity();
        for (lane_state.sides) |*s| s.worker.faults.clearRetainingCapacity();
        return k;
    }

    /// Like `open`, falling back to `seed` (a shared library-prefix instances-1 file) when `bytes` misses.
    pub fn openWithSeed(
        a: A,
        backing: A,
        db: *DB,
        past: ?*const reuse.Past,
        given: portable.Key,
        bytes: []align(16) const u8,
        seed: ?Seed,
        team: Team,
    ) !*Kept {
        const facts = if (past) |p| p.facts orelse try Facts.read(a, backing, db, team) else try Facts.read(
            a,
            backing,
            db,
            team,
        );
        const scope: reuse.Scope = .{ .limit = db.crates.unkept.len };
        if (bytes.len != 0) {
            if (try tryOpen(a, backing, db, past, facts, null, given, scope, bytes, team)) |k| return k;
        }
        if (seed) |s| {
            if (try tryOpenSeed(a, backing, db, past, facts, null, given, scope, s, team)) |k| return k;
        }
        return try openEmpty(a, backing, db, past, facts, null, given, scope, team);
    }

    fn loadActive(k: *Kept, a: A, f: Parsed, name_positions: *const IdMap(u128, u32)) !void {
        k.graph_key = graphKey(f.graph);
        if (k.reuse.old.units.len == 0) return;
        const n = k.reuse.old.units.len - @as(usize, @intFromBool(f.head.program == 1));
        k.row_count = n;
        k.file = try openPortable(a, k.db, &k.reuse, name_positions, f.body, n, k.reuse.read_key, &k.rows);
        if (k.rows.count() != 0) {
            try k.used.ensureTotalCapacity(a, k.rows.count());
            try k.summaries.ensureTotalCapacity(a, @intCast(k.rows.count()));
        }
        if (!k.reuse.from_seed and
            f.head.program == 1 and
            k.lost == 0 and
            k.file != null and
            k.rows.count() == n)
        {
            if (k.reuse.heldBeside(n)) |layout| {
                if (layout == k.layoutKey(layout & 1 != 0)) {
                    if (f.head.thin == thin_none or f.omitted.len == 0) {
                        k.proof = k.graph_key.?;
                    } else if (k.seed) |sd| {
                        const receipt_ok = sd.file != null and switch (f.head.thin) {
                            thin_seed_graph => mem.eql(u8, &sd.graph_key, &f.receipt_key.?),
                            thin_scope_facts => mem.eql(
                                u8,
                                &scopeFactsKey(k.db, &k.reuse.facts, sd.reuse.read_key, sd.limit),
                                &f.receipt_key.?,
                            ),
                            else => false,
                        };
                        if (receipt_ok) {
                            const all_held = for (f.omitted) |name| {
                                if (!sd.rows.contains(name)) break false;
                            } else true;
                            if (all_held) k.proof = thinProof(f.head.thin, f.graph, f.receipt_key.?, f.omitted);
                        }
                    }
                }
            }
        }
    }

    const zeros: [16]u8 = @splat(0);
    const start = mem.alignForward(usize, @sizeOf(Head), 16);

    pub fn freshReads(a: A, db: *const DB) reads.Reads {
        return .{
            .a = a,
            .offsets = db.offsets,
            .below = if (db.base) |b| b.definitions.len else 0,
            .width = reuse.width,
        };
    }

    /// For `mono.Product`.
    pub fn keeper(k: *Kept) !record.Keeper {
        const lanes = try k.a.alloc(*reads.Reads, k.sides.len);
        for (lanes, k.sides) |*to, *s| to.* = &s.reads;
        return .{
            .of = k,
            .first_lane = k.checked.len,
            .positions = &k.positions,
            .lanes = lanes,
            .main = &k.main,
            .take = take,
            .begin = begin,
            .use = use,
            .summaries = &k.summaries,
            .allocator = k.a,
        };
    }

    /// The numbers of the crates below stay as long as the key is the same.
    fn cratesOf(a: A, count: usize) ![]const portable.Key {
        const out = try a.alloc(portable.Key, count);
        for (out, 0..) |*to, i| {
            to.* = @splat(0);
            mem.writeInt(u32, to[0..4], @intCast(i), .little);
        }
        return out;
    }

    fn crates(k: *const Kept) ![]const portable.Key {
        return cratesOf(k.a, k.reuse.facts.crates);
    }

    fn openPortable(
        a: A,
        db: *DB,
        r: *const reuse.Reuse,
        name_positions: *const IdMap(u128, u32),
        bytes: []align(8) const u8,
        count: usize,
        record_key: portable.Key,
        rows: *IdMap(u128, u32),
    ) !?*portable.Record {
        var numbers: std.AutoHashMapUnmanaged(portable.Key, u11) = .empty;
        for (try cratesOf(a, r.facts.crates), 0..) |x, i| try numbers.put(a, x, @intCast(i));
        const file = portable.Record.open(
            a,
            bytes,
            record_key,
            db.types,
            db.symbols,
            &numbers,
        ) catch |err| switch (err) {
            error.OutOfMemory, error.GapTermSpace => |e| return e,
            // A file that cannot be read has nothing.
            error.TornRecord, error.OutOfStep, error.OtherRecord, error.MissingCrate => return null,
        };
        const names = file.find(0, .names) orelse return null;
        if (names.rest.len % @sizeOf(u128) != 0) return null;
        const own = try a.alloc(Def, names.rest.len / @sizeOf(u128));
        for (own, 0..) |*d, i| {
            const name = mem.bytesToValue(u128, names.rest[i * @sizeOf(u128) ..][0..@sizeOf(u128)]);
            d.* = if (name_positions.get(name)) |p| db.definitions[r.facts.below + p] else .none;
        }
        file.own = own;
        if (count != 0) {
            if (r.all_held) {
                try rows.ensureTotalCapacity(a, @intCast(count));
                for (0..count) |i| {
                    rows.putAssumeCapacity(r.old.names[r.old.units[i].what / 4], @intCast(i));
                }
            } else {
                var held: usize = 0;
                for (0..count) |i| held += @intFromBool(r.heldBeside(i) != null);
                try rows.ensureTotalCapacity(a, @intCast(held));
                for (0..count) |i| {
                    if (r.heldBeside(i)) |name| rows.putAssumeCapacity(name, @intCast(i));
                }
            }
        }
        return file;
    }

    /// The old instance of `key`, if it holds. Threads ask at once, each with its side.
    fn take(of: *anyopaque, lane: usize, key: T) A.Error!?record.Keeper.Found {
        const k: *const Kept = @ptrCast(@alignCast(of));
        if (k.shared) |s| {
            if (s.entries.get(key)) |x| {
                assert(x.from != .held);
                assert(x.from != .seed);
                return x;
            }
        }
        const side = &k.sides[lane];
        const name = try side.name(key) orelse return null;
        if (k.file) |file| {
            if (k.rows.get(name)) |i| {
                if (try k.decodeRow(side, file, i, side.decode.allocator(), k.thin)) |rec| {
                    return .{ .record = rec, .from = .{ .held = i } };
                }
            }
        }
        if (k.seed) |sd| {
            if (sd.file) |file| {
                if (sd.rows.get(name)) |i| {
                    if (try k.decodeRow(side, file, i, side.seed_decode.allocator(), true)) |rec| {
                        return .{ .record = rec, .from = .{ .seed = i } };
                    }
                }
            }
        }
        return null;
    }

    fn decodeRow(
        k: *const Kept,
        side: *Side,
        file: *portable.Record,
        i: u32,
        alloc: A,
        clear_summary: bool,
    ) A.Error!?*const Record {
        const row = file.find(i, .instance) orelse return null;
        const x = file.one(alloc, Written, row.rest) catch |err|
            return if (err == error.OutOfMemory) error.OutOfMemory else null;
        const needs = try alloc.alloc(Need, x.needs.len);
        for (x.needs, needs) |from, *to| to.* = switch (from) {
            .machine => |m| .{ .machine = .{
                .code = .{
                    .code = m.code,
                    .alignment = m.alignment,
                    .refs = &.{},
                    .fields = &.{},
                    .cfi = m.cfi,
                    .frame = m.frame,
                    .text = m.text,
                    .vendor = m.vendor,
                    .touches = m.touches,
                    .one = if (m.one) |one| (one.to() orelse return null) else null,
                },
                .signature = m.signature,
            } },
            .site => |s| .{ .site = .{ .site = s.site, .called = s.called } },
            .own_site => |s| blk: {
                const nodes = try side.nodesOf(&k.reuse.facts, s.item);
                if (s.node >= nodes.len) return null;
                const place = nodes[s.node];
                const tree = k.db.crates.unkept[s.item.crate].ast(place.buffer);
                break :blk .{ .site = .{
                    .site = .{ .crate = s.item.crate, .origin = .{ .place = place, .token = tree.token(place.node) } },
                    .called = s.called,
                } };
            },
            inline .function,
            .demanded,
            .address,
            .table,
            .recast,
            .virtual_site,
            .routine,
            .static,
            .end,
            => |v, tag| @unionInit(
                Need,
                @tagName(tag),
                v,
            ),
            inline .bounds, .personality, .@"resume" => |_, tag| @unionInit(Need, @tagName(tag), {}),
        };
        const b = &x.body;
        if (b.params.len > ssa.MAX_PARAMS) return null;
        var f: ssa.Function = .{
            .name = b.name,
            .param_noalias_mask = b.distinct,
            .attrs = b.attrs,
            .param_count = @intCast(b.params.len),
            .ret_type = b.result,
            .convention = b.convention,
        };
        @memcpy(f.param_types[0..b.params.len], b.params);
        try f.insts.resize(alloc, b.op.len);
        inline for (.{ "op", "ty", "lhs", "rhs", "aux" }, .{ .op, .ty, .lhs, .rhs, .aux }) |name, field| {
            if (@field(b, name).len != b.op.len) return null;
            @memcpy(f.insts.items(field), @field(b, name));
        }
        f.blocks = .fromOwnedSlice(@constCast(b.blocks));
        f.block_preds = .fromOwnedSlice(@constCast(b.preds));
        f.phi_incomings = .fromOwnedSlice(@constCast(b.phis));
        f.call_args = .fromOwnedSlice(@constCast(b.args));
        const out = try alloc.create(Record);
        out.* = .{
            .needs = needs,
            .deepest = @intCast(x.deepest),
            .result = .{
                .code = .{
                    .needs = needs,
                    .function = f,
                    // Thin overlays combine two independent cache graphs (`k.file` and `k.seed`); clear cached
                    // summaries so effect checking never pairs a caller summary from one build with a callee from
                    // another.
                    .summary = if (clear_summary) null else x.summary,
                    .sites = x.sites,
                    .data = x.data,
                    .calls = x.calls,
                    .pure = x.pure,
                    .passes = x.passes,
                    .ways = x.ways,
                    .effects = x.effects,
                    .made = x.made,
                },
            },
        };
        return out;
    }

    /// Who makes an instance reads the item that its caller locations are nodes of.
    fn begin(of: *anyopaque, lane: usize, key: T) void {
        const k: *const Kept = @ptrCast(@alignCast(of));
        const def = k.db.types.get(key).fn_def.def;
        if (def.crate < k.reuse.facts.crates) return;
        const r = &k.sides[lane].reads;
        const item = k.reuse.facts.home(def);
        r.fact(item, .shell);
        r.fact(item, .body);
    }

    /// The program links `r`, which a lane of a side made or `take` found.
    fn use(of: *anyopaque, key: T, r: *const Record, from: From) A.Error!void {
        const k: *Kept = @ptrCast(@alignCast(of));
        if (r.result != .code or r.result.code == null) return;
        try k.summaries.put(k.a, key, null);
        const name = switch (from) {
            .held => |idx| k.reuse.old.names[k.reuse.old.units[idx].what / 4],
            .seed => |idx| k.seed.?.reuse.old.names[k.seed.?.reuse.old.units[idx].what / 4],
            .donor => |d| k.shared.?.donors.items[d.id].unitName(d.unit),
            .made => try k.sides[0].name(key) orelse return,
        };
        try k.used.append(k.a, .{
            .name = name,
            .key = key,
            .record = r,
            .from = from,
        });
    }

    fn besideFrom(from: From, seed_donor: ?u32) @FieldType(reuse.Reuse.Beside, "from") {
        return switch (from) {
            .held => |old| .{ .held = old },
            .seed => |old| .{ .donor = .{ .id = seed_donor.?, .unit = old } },
            .made => |m| .{ .made = .{ .lane = m.lane, .ref = m.ref } },
            .donor => |d| .{ .donor = .{ .id = d.id, .unit = d.unit } },
        };
    }

    const SourceRow = union(enum) {
        used: struct { key: T, record: *const Record, summary: ?record.Summary },
        carried: u32,
        carried_seed: u32,
    };

    /// Constructs the serializable `Written` view of one instance using `buf` for small need lists.
    /// When `populate_nodes` is false (parallel encode phase), `k.sides[0].nodes` must already contain every
    /// `.own_site` item populated during the sequential intern pass.
    fn buildWritten(
        k: *const Kept,
        x_key: T,
        rec: *const Record,
        summary: ?record.Summary,
        buf: *[64]Wanted,
        row_a: A,
        comptime populate_nodes: bool,
    ) A.Error!?Written {
        const code = &rec.result.code.?;
        const f = &code.function;
        if (f.machine != null) return null;
        const needs = if (rec.needs.len <= buf.len) buf[0..rec.needs.len] else try row_a.alloc(Wanted, rec.needs.len);
        for (rec.needs, needs) |from, *to| to.* = switch (from) {
            .machine => |m| blk: {
                if (m.code.refs.len != 0 or m.code.fields.len != 0) return null;
                break :blk .{ .machine = .{
                    .code = m.code.code,
                    .alignment = m.code.alignment,
                    .frame = m.code.frame,
                    .text = m.code.text,
                    .cfi = m.code.cfi,
                    .vendor = m.code.vendor,
                    .touches = m.code.touches,
                    .one = if (m.code.one) |one| WantedOne.from(one) else null,
                    .signature = m.signature,
                } };
            },
            .site => |s| blk: {
                if (s.site.crate < k.reuse.facts.crates) {
                    break :blk .{ .site = .{ .site = s.site, .called = s.called } };
                }
                const item_of = k.reuse.facts.home(k.db.types.get(x_key).fn_def.def);
                const place = s.site.origin.place;
                // A place of a constant in another item, or a token that is not the node's own.
                if (item_of.crate != s.site.crate or place.node == .none) return null;
                if (k.db.crates.unkept[s.site.crate].ast(place.buffer).token(place.node) != s.site.origin.token) {
                    return null;
                }
                const nodes = if (populate_nodes)
                    try @constCast(&k.sides[0]).nodesOf(&k.reuse.facts, item_of)
                else
                    k.sides[0].nodes.get(item_of).?;
                const node = for (nodes, 0..) |p, i| {
                    if (meta.eql(p, place)) break i;
                } else return null;
                break :blk .{ .own_site = .{ .item = item_of, .node = @intCast(node), .called = s.called } };
            },
            inline .function,
            .demanded,
            .address,
            .table,
            .recast,
            .virtual_site,
            .routine,
            .static,
            .end,
            => |v, tag| @unionInit(
                Wanted,
                @tagName(tag),
                v,
            ),
            inline .bounds, .personality, .@"resume" => |_, tag| @unionInit(Wanted, @tagName(tag), {}),
        };
        return .{
            .summary = summary,
            .needs = needs,
            .deepest = rec.deepest,
            .body = .{
                .name = f.name,
                .distinct = f.param_noalias_mask,
                .attrs = f.attrs,
                .params = f.param_types[0..f.param_count],
                .result = f.ret_type,
                .convention = f.convention,
                .op = f.insts.items(.op),
                .ty = f.insts.items(.ty),
                .lhs = f.insts.items(.lhs),
                .rhs = f.insts.items(.rhs),
                .aux = f.insts.items(.aux),
                .blocks = f.blocks.items,
                .preds = f.block_preds.items,
                .phis = f.phi_incomings.items,
                .args = f.call_args.items,
            },
            .sites = code.sites,
            .data = code.data,
            .calls = code.calls,
            .pure = code.pure,
            .passes = code.passes,
            .ways = code.ways,
            .effects = code.effects,
            .made = code.made,
        };
    }

    fn internUsed(
        k: *Kept,
        w: *portable.Writer,
        row_a: A,
        x_key: T,
        rec: *const Record,
        summary: ?record.Summary,
    ) !bool {
        if (w.own) |own| {
            if (own.scope != null) {
                _ = w.out(T, x_key);
                if (w.failed) |err| {
                    w.failed = null;
                    return if (err == error.OutOfMemory) error.OutOfMemory else false;
                }
            }
        }
        var buf: [64]Wanted = undefined;
        const row = try k.buildWritten(x_key, rec, summary, &buf, row_a, true) orelse return false;
        w.intern(Written, &row);
        if (w.failed) |err| {
            w.failed = null;
            return if (err == error.OutOfMemory) error.OutOfMemory else false;
        }
        return true;
    }

    fn encodeParts(
        k: *const Kept,
        a: A,
        scratch: A,
        w: *portable.Writer,
        out_key: portable.Key,
        sources: []const SourceRow,
        keep: []const bool,
        graph: []const u8,
        lost: u32,
        program: bool,
        thin_kind: u32,
        receipt_key: ?reuse.Key,
        omitted_names: []const u128,
    ) ![]const S {
        assert(sources.len == keep.len);
        var kept_indices: ArrayList(u32) = .empty;
        var count: usize = 0;
        for (keep) |yes| count += @intFromBool(yes);
        try kept_indices.ensureTotalCapacity(scratch, count);
        for (keep, 0..) |yes, i| if (yes) kept_indices.appendAssumeCapacity(@intCast(i));

        const n = kept_indices.items.len;
        const chunk_count: usize = if (n == 0)
            0
        else if (n <= 64 or k.team.size() <= 1)
            1
        else
            @min(n, k.team.size() * 4);
        const Chunk = struct {
            start: usize = 0,
            end: usize = 0,
            base: u64 = 0,
            bytes: []const u8 = &.{},
        };
        const chunks = try scratch.alloc(Chunk, chunk_count);
        for (chunks, 0..) |*ch, c| {
            ch.* = .{ .start = c * n / chunk_count, .end = (c + 1) * n / chunk_count };
        }
        const rows = try w.rows.addManyAsSlice(scratch, n + 1);
        var out_locked: LockedAllocator = .{ .child = a };
        const lookup = w.lookup();
        const EncodeCtx = struct {
            k: *const Kept,
            lookup: *const portable.Writer.Lookup,
            out_locked: *LockedAllocator,
            sources: []const SourceRow,
            kept: []const u32,
            chunks: []Chunk,
            rows: []portable.Row,
            err_oom: std.atomic.Value(bool) = .init(false),
            err_body: std.atomic.Value(bool) = .init(false),

            fn encodeChunk(ctx: *@This(), _: usize, c: usize) void {
                const ch = &ctx.chunks[c];
                var est: usize = 0;
                for (ch.start..ch.end) |item| {
                    switch (ctx.sources[ctx.kept[item]]) {
                        .used => |u| est += u.record.result.code.?.function.insts.len * 14 + 128,
                        .carried => |old_i| est += if (ctx.k.file.?.find(old_i, .instance)) |r|
                            r.rest.len + 16
                        else
                            256,
                        .carried_seed => |old_i| est += if (ctx.k.seed.?.file.?.find(old_i, .instance)) |r|
                            r.rest.len + 16
                        else
                            256,
                    }
                }
                var b = ctx.lookup.bytes(ctx.out_locked.allocator());
                b.bytes.ensureTotalCapacity(b.a, est) catch {
                    ctx.err_oom.store(true, .monotonic);
                    return;
                };
                var row_arena: heap.ArenaAllocator = .init(ctx.k.backing);
                defer row_arena.deinit();
                var buf: [64]Wanted = undefined;
                for (ch.start..ch.end) |item| {
                    _ = row_arena.reset(.{ .retain_with_limit = @import("../fast/arena.zig").scratch_kept });
                    const row_a = row_arena.allocator();
                    const written: Written = switch (ctx.sources[ctx.kept[item]]) {
                        .used => |u| (ctx.k.buildWritten(u.key, u.record, u.summary, &buf, row_a, false) catch {
                            ctx.err_oom.store(true, .monotonic);
                            return;
                        }).?,
                        .carried => |old_i| blk: {
                            const old_row = ctx.k.file.?.find(old_i, .instance).?;
                            var carried = ctx.k.file.?.one(row_a, Written, old_row.rest) catch {
                                ctx.err_oom.store(true, .monotonic);
                                return;
                            };
                            // Clear carried summaries so a unioned `lib-*` never pairs stale callers with fresh
                            // callees.
                            carried.summary = null;
                            break :blk carried;
                        },
                        .carried_seed => |old_i| blk: {
                            const old_row = ctx.k.seed.?.file.?.find(old_i, .instance).?;
                            var carried = ctx.k.seed.?.file.?.one(row_a, Written, old_row.rest) catch {
                                ctx.err_oom.store(true, .monotonic);
                                return;
                            };
                            carried.summary = null;
                            break :blk carried;
                        },
                    };
                    const rel_at = b.bytes.items.len;
                    b.one(Written, &written) catch {
                        ctx.err_oom.store(true, .monotonic);
                        return;
                    };
                    const len = math.cast(u32, b.bytes.items.len - rel_at) orelse {
                        ctx.err_body.store(true, .monotonic);
                        return;
                    };
                    ctx.rows[item] = .{
                        .item = @intCast(item),
                        .topic = .instance,
                        .at = rel_at,
                        .len = len,
                        .front = 0,
                        .sum = 0,
                    };
                }
                ch.bytes = b.bytes.items;
            }

            fn hashChunk(ctx: *@This(), _: usize, c: usize) void {
                const ch = &ctx.chunks[c];
                for (ctx.rows[ch.start..ch.end]) |*r| {
                    const rel: usize = @intCast(r.at);
                    const abs = ch.base + rel;
                    r.at = abs;
                    r.sum = portable.Sum.hash(abs, ch.bytes[rel..][0..r.len]);
                }
            }
        };
        var total_bodies: u64 = 0;
        if (chunk_count != 0) {
            var ctx: EncodeCtx = .{
                .k = k,
                .lookup = &lookup,
                .out_locked = &out_locked,
                .sources = sources,
                .kept = kept_indices.items,
                .chunks = chunks,
                .rows = rows,
            };
            k.team.each(chunk_count, &ctx, EncodeCtx.encodeChunk);
            if (ctx.err_oom.load(.monotonic)) return error.OutOfMemory;
            if (ctx.err_body.load(.monotonic)) return error.GapBodySize;
            for (chunks) |*ch| {
                ch.base = total_bodies;
                total_bodies += ch.bytes.len;
            }
            k.team.each(chunk_count, &ctx, EncodeCtx.hashChunk);
        }
        const own_names_bytes = try a.dupe(u8, mem.sliceAsBytes(w.own_names.items));
        rows[n] = .{
            .item = 0,
            .topic = .names,
            .at = total_bodies,
            .len = math.cast(u32, own_names_bytes.len) orelse return error.GapBodySize,
            .front = 0,
            .sum = portable.Sum.hash(total_bodies, own_names_bytes),
        };
        total_bodies += own_names_bytes.len;
        const head_bytes = try w.finishHead(a, out_key, try k.crates(), total_bodies);
        const omitted_u32 = math.cast(u32, omitted_names.len) orelse return error.GapBodySize;
        const head: Head = .{
            .graph = graph.len,
            .lost = lost,
            .program = @intFromBool(program),
            .thin = thin_kind,
            .omitted = if (thin_kind != thin_none) omitted_u32 else 0,
        };
        const front = try a.alloc(u8, start);
        @memset(front, 0);
        @memcpy(front[0..@sizeOf(Head)], mem.asBytes(&head));
        const pad_len = pad(graph.len);
        var parts: ArrayList(S) = .empty;
        try parts.ensureTotalCapacity(a, 7 + chunk_count);
        parts.appendAssumeCapacity(front);
        if (graph.len != 0) parts.appendAssumeCapacity(graph);
        if (pad_len != 0) parts.appendAssumeCapacity(zeros[0..pad_len]);
        if (thin_kind != thin_none and omitted_names.len != 0) {
            parts.appendAssumeCapacity(try a.dupe(u8, &receipt_key.?));
            parts.appendAssumeCapacity(try a.dupe(u8, mem.sliceAsBytes(omitted_names)));
        }
        parts.appendAssumeCapacity(head_bytes);
        for (chunks) |ch| if (ch.bytes.len != 0) parts.appendAssumeCapacity(ch.bytes);
        if (own_names_bytes.len != 0) parts.appendAssumeCapacity(own_names_bytes);
        return parts.items;
    }

    fn graphKey(graph: S) reuse.Key {
        var key: reuse.Key = undefined;
        crypto.hash.sha2.Sha256.hash(graph, &key, .{});
        return key;
    }

    fn thinProof(kind: u32, graph: S, receipt_key: reuse.Key, omitted: []const u128) reuse.Key {
        var h = crypto.hash.sha2.Sha256.init(.{});
        h.update("thin proof 2");
        h.update(mem.asBytes(&kind));
        h.update(mem.asBytes(&@as(u64, graph.len)));
        h.update(graph);
        h.update(&receipt_key);
        h.update(mem.asBytes(&@as(u64, omitted.len)));
        h.update(mem.sliceAsBytes(omitted));
        var key: reuse.Key = undefined;
        h.final(&key);
        return key;
    }

    /// Digests all definition facts strictly below `limit` together with `world_key`, binding cold `.scope` thin
    /// proofs so any change in the shared library prefix invalidates the receipt even if `lib-*` is replaced.
    fn scopeFactsKey(db: *const DB, f: *const Facts, world_key: portable.Key, limit: usize) reuse.Key {
        assert(f.digests.len == f.names.len * 4);
        var h = crypto.hash.sha2.Sha256.init(.{});
        h.update("thin scope facts 1");
        h.update(&world_key);
        h.update(mem.asBytes(&@as(u64, limit)));
        var count: u64 = 0;
        for (db.definitions[f.below..], f.names, 0..) |d, name, i| {
            if (d == Def.none or d.crate >= limit) continue;
            h.update(mem.asBytes(&name));
            h.update(mem.sliceAsBytes(f.digests[i * 4 ..][0..4]));
            count += 1;
        }
        h.update(mem.asBytes(&count));
        var key: reuse.Key = undefined;
        h.final(&key);
        return key;
    }

    /// Hashes the filename as `locations.zig` prints it, without the worktree prefix.
    fn hashPrinted(h: *crypto.hash.sha2.Sha256, printed: ?@import("names/crate.zig").Printed, file: S) void {
        const add = ssa.digest.add;
        if (printed) |p| {
            if (paths.below(p.dir, file)) |rel| {
                const sep_len: usize = @intFromBool(p.as.len != 0);
                add(h, p.as.len + sep_len + rel.len);
                if (p.as.len != 0) {
                    h.update(p.as);
                    h.update("/");
                }
                if (std.fs.path.sep == '/') {
                    h.update(rel);
                } else {
                    for (rel) |c| {
                        const ch: [1]u8 = .{if (c == std.fs.path.sep) '/' else c};
                        h.update(&ch);
                    }
                }
                return;
            }
        }
        add(h, file);
    }

    fn hashLayoutCrate(h: *crypto.hash.sha2.Sha256, c: *const @import("names/crate.zig").Crate, positions: bool) void {
        const add = ssa.digest.add;
        add(h, c.sources().len);
        for (c.sources(), 0..) |src, i| {
            const text = c.texts.getPtr(@fromBackingInt(@as(u32, @intCast(i)))) orelse continue;
            add(h, i);
            hashPrinted(h, c.options.printed, text.file);
            if (!positions) continue;
            add(h, .{ text.lines, text.rest, text.len });
            if (src.tokens.starts) |starts| {
                add(h, starts.len());
                for (0..starts.len()) |j| add(h, starts.at(@intCast(j)));
            }
        }
    }

    // Facts deliberately ignore numbering and places. A linked program cannot:
    // new definitions may add roots and caller locations carry line and column.
    fn layoutKey(k: *const Kept, positions: bool) u128 {
        const add = ssa.digest.add;
        var h = crypto.hash.sha2.Sha256.init(.{});
        const f = &k.reuse.facts;
        const restricted = k.scope.restricts(k.db.crates.unkept.len);
        var count: usize = 0;
        for (k.db.definitions[f.below..], f.names) |d, name| {
            if (restricted and !k.scope.allowsDef(d)) continue;
            add(&h, name);
            count += 1;
        }
        add(&h, .{ count, positions });
        if (restricted) {
            for (k.db.crates.unkept[f.crates..k.scope.limit]) |c| hashLayoutCrate(&h, c, positions);
            if (k.scope.extra) |extra| hashLayoutCrate(&h, k.db.crates.unkept[extra], positions);
        } else {
            for (k.db.crates.unkept[f.crates..]) |c| hashLayoutCrate(&h, c, positions);
        }
        return mem.readInt(u128, h.finalResult()[0..16], .little) & ~@as(u128, 1) | @intFromBool(positions);
    }

    /// The entry, adapters, effects and test grouping also read declarations
    /// outside the stored instances. Only an ordinary runtime body can be
    /// absent: constants and opaque return types can feed other definitions.
    pub fn watch(k: *Kept, owners: []const Def) void {
        const f = &k.reuse.facts;
        const r = &k.main;
        const restricted = k.scope.restricts(k.db.crates.unkept.len);
        r.open();
        for (k.db.definitions[f.below..]) |d| {
            if (d == Def.none) continue;
            if (restricted and !k.scope.allowsDef(d)) continue;
            r.fact(d, .shell);
            r.fact(d, .scope);
            r.fact(d, .children);
            const c = k.db.crates.unkept[d.crate];
            const row = c.row(d);
            if (row.kind == .opaque_type and row.parent != Def.none) r.fact(f.home(row.parent), .body);
            if (row.kind == .fn_ or row.kind == .assoc_fn) {
                const p = row.place;
                if (p.node != .none and c.ast(p.buffer).tag(p.node) == .item_fn) {
                    const fun = c.ast(p.buffer).as(.item_fn, p.node);
                    // A method can inherit constness from a const trait impl.
                    const method = row.kind == .assoc_fn and c.metadata.items[0].features.items.len != 0;
                    if (!method and !fun.flags.is_const and !fun.flags.suspends() and
                        !c.options.edition.isBlaze() and c.definesOpaque(p).len == 0 and
                        (fun.ret == .none or !c.ast(p.buffer).inferred(fun.ret))) continue;
                }
            }
            r.fact(d, .body);
        }
        for (owners) |d| {
            if (!d.isMade() and d.crate >= f.crates and (!restricted or k.scope.allowsDef(d))) {
                r.fact(f.home(d), .body);
            }
        }
        k.program = r.close();
    }

    /// Finishes this program's read lanes without writing scratch-owned pointers into `k.shared`.
    pub fn finishLocal(k: *Kept, a: A) ![]const *const reads.Reads {
        const lanes = try a.alloc(*const reads.Reads, k.checked.len + k.sides.len + 1);
        @memcpy(lanes[0..k.checked.len], k.checked);
        for (lanes[k.checked.len..][0..k.sides.len], k.sides) |*to, *s| {
            s.reads.finish();
            s.worker.reads = null;
            to.* = &s.reads;
        }
        k.main.finish();
        lanes[lanes.len - 1] = &k.main;
        k.lanes = lanes;
        return lanes;
    }

    /// Every lane has ended. Those whose answers the next program of this database finds.
    pub fn finish(k: *Kept, a: A) ![]const *const reads.Reads {
        if (k.shared) |s| {
            var donor_id: ?u32 = null;
            var seed_donor_id: ?u32 = null;
            for (k.used.items) |x| {
                if (x.key.isLocal()) continue;
                const from: From = switch (x.from) {
                    .made, .donor => x.from,
                    .held => |old| blk: {
                        const id = donor_id orelse new_id: {
                            const next: u32 = @intCast(s.donors.items.len);
                            try s.donors.append(a, try k.reuse.cloneDonor(a));
                            donor_id = next;
                            break :new_id next;
                        };
                        break :blk .{ .donor = .{ .id = id, .unit = old } };
                    },
                    .seed => |old| blk: {
                        const id = seed_donor_id orelse new_id: {
                            const next: u32 = @intCast(s.donors.items.len);
                            try s.donors.append(a, try k.seed.?.reuse.cloneDonor(a));
                            seed_donor_id = next;
                            break :new_id next;
                        };
                        break :blk .{ .donor = .{ .id = id, .unit = old } };
                    },
                };
                try s.entries.put(a, x.key, .{ .record = x.record, .from = from });
            }
        }
        return k.finishLocal(a);
    }

    fn cloneSummary(a: A, summary: ?record.Summary) A.Error!?record.Summary {
        const s = summary orelse return null;
        return .{
            .callees = try a.dupe(T, s.callees),
            .local = s.local,
            .trusted = s.trusted,
            .previous = s.previous,
        };
    }

    /// Promotes shareable records, their donor graph (if any `.held` entries are promoted), and only the read lanes
    /// newly made entries depend on into arena `a`, so the caller can release the per-program arena `k.a` before the
    /// next target.
    pub fn publish(
        k: *const Kept,
        shared: *Shared,
        past: *reuse.Past,
        lanes: *ArrayList(*const reads.Reads),
        a: A,
        private_crate: ?u32,
    ) A.Error!void {
        assert(k.lanes != null);
        assert(k.checked.len == past.lanes.len);
        assert(lanes.items.len == past.lanes.len);
        const Staged = struct {
            key: T,
            found: record.Keeper.Found,
            has_summary: bool = false,
            summary: ?record.Summary = null,
        };
        const HeldEntry = struct { staged_index: usize, old_unit: u32 };
        const local_count = k.sides.len;
        const remapped = try k.a.alloc(?usize, local_count);
        @memset(remapped, null);
        var extra_lanes: ArrayList(*const reads.Reads) = .empty;
        var staged: ArrayList(Staged) = .empty;
        var held: ArrayList(HeldEntry) = .empty;
        var seed_held: ArrayList(HeldEntry) = .empty;
        var to_clone: ArrayList(usize) = .empty;
        for (k.used.items) |x| {
            if (x.key.isLocal()) continue;
            if (private_crate) |crate| {
                if (k.db.types.get(x.key).fn_def.def.crate == crate) continue;
            }
            if (shared.entries.get(x.key)) |old| {
                assert(old.from != .held);
                assert(old.from != .seed);
                continue;
            }
            switch (x.from) {
                .donor => continue,
                .held => |old| {
                    const staged_index = staged.items.len;
                    const has_settled = k.summaries.contains(x.key);
                    const settled: ?record.Summary = if (has_settled) k.summaries.get(x.key).? else null;
                    // Every published record clears `code.summary` so cross-target effect checking never mixes
                    // summaries from different builds; `decode_in_shelf` keeps slices zero-copy via a shallow wrapper.
                    var rec = x.record;
                    if (k.decode_in_shelf and
                        rec.result == .code and
                        rec.result.code != null and
                        rec.result.code.?.summary != null)
                    {
                        const shallow = try a.create(Record);
                        shallow.* = rec.*;
                        shallow.result.code.?.summary = null;
                        rec = shallow;
                    }
                    try staged.append(k.a, .{
                        .key = x.key,
                        .found = .{ .record = rec, .from = .{ .donor = .{ .id = 0, .unit = old } } },
                        .has_summary = has_settled,
                        .summary = settled,
                    });
                    if (!k.decode_in_shelf) try to_clone.append(k.a, staged_index);
                    try held.append(k.a, .{ .staged_index = staged_index, .old_unit = old });
                },
                .seed => |old| {
                    const staged_index = staged.items.len;
                    const has_settled = k.summaries.contains(x.key);
                    const settled: ?record.Summary = if (has_settled) k.summaries.get(x.key).? else null;
                    var rec = x.record;
                    if (k.seed_decode_in_shelf and
                        rec.result == .code and
                        rec.result.code != null and
                        rec.result.code.?.summary != null)
                    {
                        const shallow = try a.create(Record);
                        shallow.* = rec.*;
                        shallow.result.code.?.summary = null;
                        rec = shallow;
                    }
                    try staged.append(k.a, .{
                        .key = x.key,
                        .found = .{ .record = rec, .from = .{ .donor = .{ .id = 0, .unit = old } } },
                        .has_summary = has_settled,
                        .summary = settled,
                    });
                    if (!k.seed_decode_in_shelf) try to_clone.append(k.a, staged_index);
                    try seed_held.append(k.a, .{ .staged_index = staged_index, .old_unit = old });
                },
                .made => |m| {
                    const from: From = blk: {
                        if (m.lane < k.checked.len) break :blk .{ .made = m };
                        const side_index = m.lane - k.checked.len;
                        assert(side_index < local_count);
                        const lane_index = remapped[side_index] orelse new_lane: {
                            const cloned = try k.sides[side_index].reads.clone(a);
                            const index = past.lanes.len + extra_lanes.items.len;
                            try extra_lanes.append(k.a, cloned);
                            remapped[side_index] = index;
                            break :new_lane index;
                        };
                        break :blk .{ .made = .{ .lane = lane_index, .ref = m.ref } };
                    };
                    const staged_index = staged.items.len;
                    const has_settled = k.summaries.contains(x.key);
                    const settled: ?record.Summary = if (has_settled) k.summaries.get(x.key).? else null;
                    try staged.append(k.a, .{
                        .key = x.key,
                        .found = .{ .record = x.record, .from = from },
                        .has_summary = has_settled,
                        .summary = settled,
                    });
                    try to_clone.append(k.a, staged_index);
                },
            }
        }
        // Retain finished read lanes that recomputed dependency queries during held-row validation so deferred
        // `saveSharedFromShelf` observes updated edges even when those lanes produced no newly promoted `.made` rows.
        for (k.sides, 0..) |*s, side_index| {
            if (remapped[side_index] == null and s.reads.steps.items.len != 0) {
                try extra_lanes.append(k.a, try s.reads.clone(a));
            }
        }
        if (k.main.steps.items.len != 0) {
            try extra_lanes.append(k.a, try k.main.clone(a));
        }
        if (to_clone.items.len != 0) {
            if (to_clone.items.len <= 32 or k.team.size() <= 1) {
                for (to_clone.items) |idx| {
                    var rec_copy = staged.items[idx].found.record.*;
                    if (rec_copy.result == .code and rec_copy.result.code != null) {
                        rec_copy.result.code.?.summary = null;
                    }
                    const cloned = try rec_copy.clone(a);
                    staged.items[idx].found.record = cloned;
                }
            } else {
                var locked_a: LockedAllocator = .{ .child = a };
                const worker_arenas = try k.a.alloc(heap.ArenaAllocator, k.team.size());
                // Slabs stay owned by shelf arena `a` and are freed all at once when the shelf ends.
                for (worker_arenas) |*wa| wa.* = .init(locked_a.allocator());
                const CloneCtx = struct {
                    staged: []Staged,
                    indices: []const usize,
                    arenas: []heap.ArenaAllocator,
                    failed: std.atomic.Value(bool) = .init(false),

                    fn one(ctx: *@This(), lane: usize, i: usize) void {
                        const idx = ctx.indices[i];
                        var rec_copy = ctx.staged[idx].found.record.*;
                        if (rec_copy.result == .code and rec_copy.result.code != null) {
                            rec_copy.result.code.?.summary = null;
                        }
                        const cloned = rec_copy.clone(ctx.arenas[lane].allocator()) catch {
                            ctx.failed.store(true, .monotonic);
                            return;
                        };
                        ctx.staged[idx].found.record = cloned;
                    }
                };
                var clone_ctx: CloneCtx = .{
                    .staged = staged.items,
                    .indices = to_clone.items,
                    .arenas = worker_arenas,
                };
                k.team.each(to_clone.items.len, &clone_ctx, CloneCtx.one);
                if (clone_ctx.failed.load(.monotonic)) return error.OutOfMemory;
            }
        }
        var new_donor: ?reuse.Donor = null;
        if (held.items.len != 0) {
            const existing_id: ?u32 = if (k.borrowed_donor) blk: {
                for (shared.donors.items, 0..) |d, i| {
                    if (d.graph.units.ptr == k.reuse.old.units.ptr) break :blk @intCast(i);
                }
                break :blk null;
            } else null;
            if (existing_id) |id| {
                for (held.items) |h| {
                    staged.items[h.staged_index].found.from = .{ .donor = .{ .id = id, .unit = h.old_unit } };
                }
            } else {
                const id: u32 = @intCast(shared.donors.items.len);
                if (k.borrowed_donor) {
                    new_donor = .{ .graph = k.reuse.old, .places = k.reuse.places };
                    for (held.items) |h| {
                        staged.items[h.staged_index].found.from = .{ .donor = .{ .id = id, .unit = h.old_unit } };
                    }
                } else if (held.items.len * 2 >= k.reuse.old.units.len) {
                    new_donor = try k.reuse.cloneDonor(a);
                    for (held.items) |h| {
                        staged.items[h.staged_index].found.from = .{ .donor = .{ .id = id, .unit = h.old_unit } };
                    }
                } else {
                    const old_units = try k.a.alloc(u32, held.items.len);
                    for (held.items, old_units) |h, *u| u.* = h.old_unit;
                    new_donor = try k.reuse.cloneDonorSubset(a, k.backing, old_units);
                    for (held.items, 0..) |h, j| {
                        staged.items[h.staged_index].found.from = .{ .donor = .{ .id = id, .unit = @intCast(j) } };
                    }
                }
            }
        }
        var new_seed_donor: ?reuse.Donor = null;
        if (seed_held.items.len != 0) {
            const sd = k.seed.?;
            const existing_id: ?u32 = if (k.seed_mapped == null) blk: {
                for (shared.donors.items, 0..) |d, i| {
                    if (d.graph.units.ptr == sd.reuse.old.units.ptr) break :blk @intCast(i);
                }
                break :blk null;
            } else null;
            const id: u32 = existing_id orelse blk: {
                const next: u32 = @intCast(shared.donors.items.len + @as(usize, @intFromBool(new_donor != null)));
                new_seed_donor = if (k.seed_mapped == null)
                    .{ .graph = sd.reuse.old, .places = sd.reuse.places }
                else
                    try sd.reuse.cloneDonor(a);
                break :blk next;
            };
            for (seed_held.items) |h| {
                staged.items[h.staged_index].found.from = .{ .donor = .{ .id = id, .unit = h.old_unit } };
            }
        }
        try shared.entries.ensureUnusedCapacity(a, @intCast(staged.items.len));
        try shared.summaries.ensureUnusedCapacity(a, @intCast(staged.items.len));
        try lanes.ensureUnusedCapacity(a, extra_lanes.items.len);
        const extra_donors = @as(usize, @intFromBool(new_donor != null)) +
            @as(usize, @intFromBool(new_seed_donor != null));
        if (extra_donors != 0) try shared.donors.ensureUnusedCapacity(a, extra_donors);
        for (staged.items) |*entry| {
            if (entry.has_summary) entry.summary = try cloneSummary(a, entry.summary);
        }
        lanes.appendSliceAssumeCapacity(extra_lanes.items);
        past.lanes = lanes.items;
        if (new_donor) |d| shared.donors.appendAssumeCapacity(d);
        if (new_seed_donor) |d| shared.donors.appendAssumeCapacity(d);
        for (staged.items) |entry| {
            shared.entries.putAssumeCapacity(entry.key, entry.found);
            if (entry.has_summary) shared.summaries.putAssumeCapacity(entry.key, entry.summary);
        }
    }

    /// The parts of the next file, or null where the old one is as good: what it lacks costs less than to write it.
    /// After `finish`.
    pub fn save(k: *Kept, a: A) !?[]const S {
        return k.saveThin(a, null);
    }

    /// Whether this target rebuilt enough shareable library-prefix rows outside its loaded seed that a multi-target
    /// shelf will refresh `lib-*` at `finish`, so per-target overlays should omit all in-scope rows via `.scope`.
    pub fn wantsScopeThin(k: *const Kept, scratch: A, limit: usize) A.Error!bool {
        if (k.seed == null and !k.reuse.from_seed) return true;
        const seed_rows: *const IdMap(u128, u32) = if (k.seed) |sd| &sd.rows else &k.rows;
        const seed_lost: usize = if (k.seed) |sd| sd.lost else k.lost;
        const threshold = seed_lost + seed_rows.count() / 8;
        var raw_fresh: usize = 0;
        for (k.used.items) |x| {
            if (x.from == .seed or (k.reuse.from_seed and x.from == .held)) continue;
            if (x.key.isLocal()) continue;
            const def = k.db.types.get(x.key).fn_def.def;
            if (def.isMade() or def.crate >= limit) continue;
            if (!seed_rows.contains(x.name)) raw_fresh += 1;
        }
        if (raw_fresh <= threshold) return false;
        const scope: portable.CrateScope = .{ .limit = limit };
        var cache: IdMap(T, bool) = .empty;
        var shareable_fresh: usize = 0;
        for (k.used.items) |x| {
            if (x.from == .seed or (k.reuse.from_seed and x.from == .held)) continue;
            if (x.key.isLocal()) continue;
            const def = k.db.types.get(x.key).fn_def.def;
            if (def.isMade() or def.crate >= limit) continue;
            if (seed_rows.contains(x.name)) continue;
            if (!try portable.termInScopeCached(scratch, scratch, k.db.types, x.key, scope, &cache)) continue;
            shareable_fresh += 1;
            if (shareable_fresh > threshold) return true;
        }
        return false;
    }

    /// Saves this target's `instances-1` file, optionally as a thin overlay omitting rows covered by `thin`
    /// (backed by the shared `lib-*` seed).
    pub fn saveThin(k: *Kept, a: A, thin: ?Thin) !?[]const S {
        const lanes = k.lanes.?;
        var arena: heap.ArenaAllocator = .init(k.backing);
        defer arena.deinit();
        const scratch = arena.allocator();
        var row_arena: heap.ArenaAllocator = .init(k.backing);
        defer row_arena.deinit();
        const count = k.used.items.len;
        const omit = try scratch.alloc(bool, count);
        @memset(omit, false);
        var receipt_kind: u32 = thin_none;
        var receipt_key: ?reuse.Key = null;
        var scope_cache: IdMap(T, bool) = .empty;
        const base_donors: []const reuse.Donor = if (k.shared) |s| s.donors.items else &.{};
        if (thin) |mode| switch (mode) {
            .seed => {
                if (k.seed) |sd| {
                    receipt_kind = thin_seed_graph;
                    receipt_key = sd.graph_key;
                    for (k.used.items, omit) |x, *om| {
                        om.* = x.from == .seed or (x.from != .made and sd.rows.contains(x.name));
                    }
                } else if (k.reuse.from_seed) {
                    receipt_kind = thin_seed_graph;
                    receipt_key = k.graph_key.?;
                    for (k.used.items, omit) |x, *om| {
                        om.* = x.from == .held or (x.from != .made and k.rows.contains(x.name));
                    }
                }
            },
            .written => |wr| {
                receipt_kind = thin_seed_graph;
                receipt_key = wr.graph_key;
                for (k.used.items, omit) |x, *om| {
                    om.* = wr.names.contains(x.name);
                }
            },
            .scope => |sc| {
                receipt_kind = thin_scope_facts;
                receipt_key = if (k.program != null)
                    scopeFactsKey(k.db, &k.reuse.facts, sc.world_key, sc.limit)
                else
                    null;
                const shared_scope: portable.CrateScope = .{ .limit = sc.limit };
                const cand_list = try scratch.alloc(reuse.Reuse.Beside, count);
                const checked_cand = try scratch.alloc(bool, count);
                @memset(checked_cand, false);
                var any_cand = false;
                var buf: [64]Wanted = undefined;
                for (k.used.items, omit, checked_cand, cand_list) |*x, *om, *cc, *to| {
                    if (x.from == .seed or (k.reuse.from_seed and x.from == .held)) {
                        om.* = true;
                        continue;
                    }
                    if (x.key.isLocal()) continue;
                    const def = k.db.types.get(x.key).fn_def.def;
                    if (def.isMade() or def.crate >= sc.limit) continue;
                    _ = row_arena.reset(.{ .retain_with_limit = @import("../fast/arena.zig").scratch_kept });
                    const row_a = row_arena.allocator();
                    const summary = k.summaries.get(x.key).?;
                    if (!try k.canShareRow(scratch, row_a, x, summary, shared_scope, &scope_cache)) continue;
                    if (try k.buildWritten(x.key, x.record, summary, &buf, row_a, true) == null) continue;
                    cc.* = true;
                    any_cand = true;
                    to.* = .{ .name = x.name, .from = besideFrom(x.from, null) };
                }
                if (any_cand) {
                    _ = try k.reuse.filterSharedScope(cand_list, checked_cand, lanes, base_donors, sc.limit);
                    for (omit, checked_cand) |*om, passed| {
                        if (passed) om.* = true;
                    }
                }
            },
        };
        const write_thin = receipt_kind != thin_none;
        var made_own: usize = 0;
        var shared_count: usize = 0;
        var missing_from_own: usize = 0;
        var kept_candidates: usize = 0;
        var need_seed_donor = false;
        for (k.used.items, omit) |x, is_omitted| {
            switch (x.from) {
                .made => |m| {
                    if (m.lane < k.checked.len) {
                        shared_count += 1;
                        if (!is_omitted and !k.rows.contains(x.name)) missing_from_own += 1;
                    } else {
                        made_own += 1;
                        if (!is_omitted) missing_from_own += 1;
                    }
                },
                .donor => {
                    shared_count += 1;
                    if (!is_omitted and !k.rows.contains(x.name)) missing_from_own += 1;
                },
                .held => {},
                .seed => {
                    shared_count += 1;
                    if (!is_omitted) {
                        need_seed_donor = true;
                        if (!k.rows.contains(x.name)) missing_from_own += 1;
                    }
                },
            }
            if (!is_omitted) kept_candidates += 1;
        }
        if (@import("../accel/platform.zig").timing()) {
            std.debug.print("instances {d} made {d} shared {d} lost {d}\n", .{
                k.used.items.len,
                made_own,
                shared_count,
                k.lost,
            });
        }
        if (!k.reuse.from_seed and
            k.thin == write_thin and
            missing_from_own <= k.lost + k.rows.count() / 8 and
            (!write_thin or k.row_count <= kept_candidates + kept_candidates / 2 + 64) and
            k.file != null and
            (k.program == null or k.proof != null or k.lost != 0))
        {
            return null;
        }
        k.proof = null;
        var donors = base_donors;
        var seed_donor_id: ?u32 = null;
        if (need_seed_donor) {
            const sd = k.seed.?;
            const all_donors = try scratch.alloc(reuse.Donor, base_donors.len + 1);
            @memcpy(all_donors[0..base_donors.len], base_donors);
            all_donors[base_donors.len] = .{ .graph = sd.reuse.old, .places = sd.reuse.places };
            seed_donor_id = @intCast(base_donors.len);
            donors = all_donors;
        }
        const keep = try scratch.alloc(bool, kept_candidates + @as(usize, @intFromBool(k.program != null)));
        const list = try scratch.alloc(reuse.Reuse.Beside, keep.len);
        const sources = try scratch.alloc(SourceRow, kept_candidates);
        const own_scope: ?portable.CrateScope = if (k.scope.restricts(k.db.crates.unkept.len)) k.scope else null;
        var w: portable.Writer = .{
            .a = scratch,
            .ts = k.db.types,
            .text = k.db.symbols,
            .own = .{
                .offsets = k.db.offsets,
                .below = k.reuse.facts.below,
                .names = k.reuse.facts.names,
                .scope = own_scope,
            },
        };
        if (!k.reuse.from_seed and kept_candidates * 2 >= k.row_count) {
            if (k.file) |prev| try w.reserveFrom(prev);
        }
        var own_scope_cache: IdMap(T, bool) = .empty;
        var out_idx: usize = 0;
        var omitted_names: ArrayList(u128) = .empty;
        for (k.used.items, omit) |*x, is_omitted| {
            if (is_omitted) {
                if (k.program != null) try omitted_names.append(scratch, x.name);
                continue;
            }
            _ = row_arena.reset(.{ .retain_with_limit = @import("../fast/arena.zig").scratch_kept });
            const row_a = row_arena.allocator();
            const summary = k.summaries.get(x.key).?;
            sources[out_idx] = .{ .used = .{ .key = x.key, .record = x.record, .summary = summary } };
            const in_scope = if (own_scope) |sc|
                try k.canShareRow(scratch, row_a, x, summary, sc, &own_scope_cache)
            else
                true;
            keep[out_idx] = in_scope and try k.internUsed(&w, row_a, x.key, x.record, summary);
            list[out_idx] = .{ .name = x.name, .from = besideFrom(x.from, seed_donor_id) };
            out_idx += 1;
        }
        assert(out_idx == kept_candidates);
        if (omitted_names.items.len > 1) {
            mem.sort(u128, omitted_names.items, {}, struct {
                fn before(_: void, lhs: u128, rhs: u128) bool {
                    return lhs < rhs;
                }
            }.before);
        }
        if (k.program) |ref| {
            keep[kept_candidates] = true;
            list[kept_candidates] = .{
                .name = k.layoutKey(k.positions),
                .from = .{ .made = .{ .lane = lanes.len - 1, .ref = ref } },
            };
        }
        const graph = try k.reuse.saveBeside(a, list, keep, lanes, donors, k.workers, k.team, own_scope) orelse
            return null;
        var lost: u32 = 0;
        for (keep[0..kept_candidates]) |yes| lost += @intFromBool(!yes);
        const program = k.program != null and keep[kept_candidates];
        const saved_omitted: []const u128 = if (write_thin and program and lost == 0) omitted_names.items else &.{};
        const out_thin_kind: u32 = if (!write_thin)
            thin_none
        else if (saved_omitted.len == 0)
            thin_seed_graph
        else
            receipt_kind;
        if (program and lost == 0) {
            k.proof = if (saved_omitted.len == 0)
                graphKey(graph)
            else
                thinProof(out_thin_kind, graph, receipt_key.?, saved_omitted);
        }
        return try k.encodeParts(
            a,
            scratch,
            &w,
            k.reuse.key,
            sources,
            keep[0..kept_candidates],
            graph,
            lost,
            program,
            out_thin_kind,
            receipt_key,
            saved_omitted,
        );
    }

    fn summaryAndDataInScope(
        cache_a: A,
        work_a: A,
        ts: ty.Types,
        summary: ?record.Summary,
        data: []const record.Datum,
        scope: portable.CrateScope,
        cache: *IdMap(T, bool),
    ) A.Error!bool {
        if (summary) |s| {
            for (s.callees) |callee| {
                if (!try portable.termInScopeCached(cache_a, work_a, ts, callee, scope, cache)) return false;
            }
        }
        for (data) |datum| {
            for (datum.links) |link| {
                if (link.to == .function and
                    !try portable.termInScopeCached(cache_a, work_a, ts, link.to.function, scope, cache))
                {
                    return false;
                }
            }
        }
        return true;
    }

    /// Pre-checks that `x`'s key, needs, data, and summary reference only definitions permitted by `scope`
    /// so rejected rows never intern orphaned terms or symbols into `portable.Writer`.
    fn canShareRow(
        k: *const Kept,
        cache_a: A,
        work_a: A,
        x: *const Used,
        summary: ?record.Summary,
        scope: portable.CrateScope,
        cache: *IdMap(T, bool),
    ) A.Error!bool {
        const ts = k.db.types;
        if (!try portable.termInScopeCached(cache_a, work_a, ts, x.key, scope, cache)) return false;
        const code = &x.record.result.code.?;
        if (code.function.machine != null) return false;
        if (!try summaryAndDataInScope(cache_a, work_a, ts, summary, code.data, scope, cache)) return false;
        for (x.record.needs) |need| switch (need) {
            .function => |c| if (!try portable.termInScopeCached(cache_a, work_a, ts, c.key, scope, cache) or
                !try portable.termInScopeCached(cache_a, work_a, ts, c.signature.term, scope, cache)) return false,
            .demanded => |d| if (!try portable.termInScopeCached(cache_a, work_a, ts, d.callee.key, scope, cache) or
                !try portable.termInScopeCached(cache_a, work_a, ts, d.callee.signature.term, scope, cache))
                return false,
            .address => |addr| if (!try portable.termInScopeCached(cache_a, work_a, ts, addr.key, scope, cache))
                return false,
            .machine => |m| if (m.code.refs.len != 0 or m.code.fields.len != 0 or
                !try portable.termInScopeCached(cache_a, work_a, ts, m.signature.term, scope, cache)) return false,
            .table, .recast => |tbl| if (!try portable.termInScopeCached(
                cache_a,
                work_a,
                ts,
                tbl.source,
                scope,
                cache,
            ) or
                !try portable.termInScopeCached(cache_a, work_a, ts, tbl.interface, scope, cache)) return false,
            .virtual_site => |t| if (!try portable.termInScopeCached(cache_a, work_a, ts, t, scope, cache))
                return false,
            .static => |st| {
                if (!scope.allowsDef(st.def)) return false;
                if (st.form == .function and
                    !try portable.termInScopeCached(cache_a, work_a, ts, st.form.function, scope, cache))
                {
                    return false;
                }
            },
            .site => |s| if (!scope.allowsCrate(s.site.crate)) return false,
            .bounds, .routine, .personality, .@"resume", .end => {},
        };
        return true;
    }

    fn writtenInScope(
        cache_a: A,
        work_a: A,
        ts: ty.Types,
        row: *const Written,
        scope: portable.CrateScope,
        cache: *IdMap(T, bool),
    ) A.Error!bool {
        if (!try summaryAndDataInScope(cache_a, work_a, ts, row.summary, row.data, scope, cache)) return false;
        for (row.needs) |need| switch (need) {
            .function => |c| if (!try portable.termInScopeCached(cache_a, work_a, ts, c.key, scope, cache) or
                !try portable.termInScopeCached(cache_a, work_a, ts, c.signature.term, scope, cache)) return false,
            .demanded => |d| if (!try portable.termInScopeCached(cache_a, work_a, ts, d.callee.key, scope, cache) or
                !try portable.termInScopeCached(cache_a, work_a, ts, d.callee.signature.term, scope, cache))
                return false,
            .address => |addr| if (!try portable.termInScopeCached(cache_a, work_a, ts, addr.key, scope, cache))
                return false,
            .machine => |m| if (!try portable.termInScopeCached(cache_a, work_a, ts, m.signature.term, scope, cache))
                return false,
            .table, .recast => |tbl| if (!try portable.termInScopeCached(
                cache_a,
                work_a,
                ts,
                tbl.source,
                scope,
                cache,
            ) or
                !try portable.termInScopeCached(cache_a, work_a, ts, tbl.interface, scope, cache)) return false,
            .virtual_site => |t| if (!try portable.termInScopeCached(cache_a, work_a, ts, t, scope, cache))
                return false,
            .static => |st| {
                if (!scope.allowsDef(st.def)) return false;
                if (st.form == .function and
                    !try portable.termInScopeCached(cache_a, work_a, ts, st.form.function, scope, cache))
                {
                    return false;
                }
            },
            .site => |s| if (!scope.allowsCrate(s.site.crate)) return false,
            .own_site => |s| if (!scope.allowsDef(s.item)) return false,
            .bounds, .routine, .personality, .@"resume", .end => {},
        };
        return true;
    }

    fn sharedCandidates(
        k: *Kept,
        limit: usize,
        saved_lanes: usize,
        saved_donors: usize,
    ) A.Error!struct { total: usize, fresh: usize } {
        const has_seed = k.reuse.from_seed or k.seed != null;
        const seed_rows: *const IdMap(u128, u32) = if (k.seed) |sd| &sd.rows else &k.rows;
        var used_total: usize = 0;
        var fresh_count: usize = 0;
        var not_in_seed: usize = 0;
        for (k.used.items) |x| {
            if (x.key.isLocal()) continue;
            const def = k.db.types.get(x.key).fn_def.def;
            if (def.isMade() or def.crate >= limit) continue;
            used_total += 1;
            const in_seed = has_seed and seed_rows.contains(x.name);
            if (!in_seed) {
                not_in_seed += 1;
                switch (x.from) {
                    .made => |m| if (m.lane >= saved_lanes) {
                        fresh_count += 1;
                    },
                    .donor => |d| if (has_seed and d.id >= saved_donors) {
                        fresh_count += 1;
                    },
                    .held, .seed => {},
                }
            }
        }
        var extra_total: usize = 0;
        if (k.shared) |s| {
            var it = s.entries.iterator();
            while (it.next()) |e| {
                const key = e.key_ptr.*;
                if (key.isLocal() or k.summaries.contains(key)) continue;
                const found = e.value_ptr.*;
                if (found.record.result != .code or found.record.result.code == null) continue;
                const def = k.db.types.get(key).fn_def.def;
                if (def.isMade() or def.crate >= limit) continue;
                extra_total += 1;
                const in_seed = has_seed and switch (found.from) {
                    .donor => |d| seed_rows.contains(s.donors.items[d.id].unitName(d.unit)),
                    .made => blk: {
                        const name = try k.sides[0].name(key) orelse break :blk false;
                        break :blk seed_rows.contains(name);
                    },
                    .held, .seed => unreachable,
                };
                if (!in_seed) {
                    not_in_seed += 1;
                    switch (found.from) {
                        .made => |m| if (m.lane >= saved_lanes) {
                            fresh_count += 1;
                        },
                        .donor => |d| if (has_seed and d.id >= saved_donors) {
                            fresh_count += 1;
                        },
                        .held, .seed => unreachable,
                    }
                }
            }
        }
        const total = if (has_seed)
            @max(used_total + extra_total, seed_rows.count() + not_in_seed)
        else
            used_total + extra_total;
        return .{ .total = total, .fresh = fresh_count };
    }

    const SharedEmit = struct {
        w: *portable.Writer,
        scratch: A,
        row_arena: *heap.ArenaAllocator,
        seen: *IdMap(u128, void),
        scope_cache: *IdMap(T, bool),
        keep: *ArrayList(bool),
        eligible: *ArrayList(bool),
        list: *ArrayList(reuse.Reuse.Beside),
        sources: *ArrayList(SourceRow),
        any_written: bool = false,
    };

    fn emitSharedUsed(k: *Kept, emit: *SharedEmit, limit: usize, seed_donor: ?u32) !void {
        const scope: portable.CrateScope = .{ .limit = limit };
        for (k.used.items) |*x| {
            if (x.key.isLocal()) continue;
            const def = k.db.types.get(x.key).fn_def.def;
            if (def.isMade() or def.crate >= limit) continue;
            if ((try emit.seen.getOrPut(emit.scratch, x.name)).found_existing) continue;
            _ = emit.row_arena.reset(.{ .retain_with_limit = @import("../fast/arena.zig").scratch_kept });
            const row_a = emit.row_arena.allocator();
            const summary = k.summaries.get(x.key).?;
            if (!try k.canShareRow(emit.scratch, row_a, x, summary, scope, emit.scope_cache)) continue;
            const ok = try k.internUsed(emit.w, row_a, x.key, x.record, summary);
            if (ok) emit.any_written = true;
            try emit.keep.append(emit.scratch, ok);
            try emit.eligible.append(emit.scratch, true);
            try emit.list.append(emit.scratch, .{ .name = x.name, .from = besideFrom(x.from, seed_donor) });
            try emit.sources.append(emit.scratch, .{ .used = .{
                .key = x.key,
                .record = x.record,
                .summary = summary,
            } });
        }
    }

    fn emitSharedShelf(k: *Kept, emit: *SharedEmit, limit: usize) !void {
        const s = k.shared orelse return;
        const scope: portable.CrateScope = .{ .limit = limit };
        var keys: ArrayList(T) = .empty;
        var it = s.entries.iterator();
        while (it.next()) |e| {
            const key = e.key_ptr.*;
            if (key.isLocal() or k.summaries.contains(key)) continue;
            const found = e.value_ptr.*;
            if (found.record.result != .code or found.record.result.code == null) continue;
            const def = k.db.types.get(key).fn_def.def;
            if (def.isMade() or def.crate >= limit) continue;
            try keys.append(emit.scratch, key);
        }
        mem.sort(T, keys.items, {}, struct {
            fn before(_: void, x: T, y: T) bool {
                return @backingInt(x) < @backingInt(y);
            }
        }.before);
        for (keys.items) |key| {
            const found = s.entries.get(key).?;
            assert(found.from != .held);
            assert(found.from != .seed);
            if (found.from == .made) assert(found.from.made.lane < k.checked.len);
            const name = switch (found.from) {
                .donor => |d| s.donors.items[d.id].unitName(d.unit),
                .made => try k.sides[0].name(key) orelse continue,
                .held, .seed => unreachable,
            };
            if ((try emit.seen.getOrPut(emit.scratch, name)).found_existing) continue;
            _ = emit.row_arena.reset(.{ .retain_with_limit = @import("../fast/arena.zig").scratch_kept });
            const row_a = emit.row_arena.allocator();
            const entry: Used = .{ .name = name, .key = key, .record = found.record, .from = found.from };
            const summary = if (s.summaries.get(key)) |settled| settled else found.record.result.code.?.summary;
            if (!try k.canShareRow(emit.scratch, row_a, &entry, summary, scope, emit.scope_cache)) continue;
            const ok = try k.internUsed(emit.w, row_a, key, found.record, summary);
            if (ok) emit.any_written = true;
            try emit.keep.append(emit.scratch, ok);
            try emit.eligible.append(emit.scratch, true);
            try emit.list.append(emit.scratch, .{ .name = name, .from = besideFrom(found.from, null) });
            try emit.sources.append(emit.scratch, .{ .used = .{
                .key = key,
                .record = found.record,
                .summary = summary,
            } });
        }
    }

    fn emitSharedSeedCarry(k: *Kept, emit: *SharedEmit, limit: usize, seed_donor: ?u32) !void {
        const scope: portable.CrateScope = .{ .limit = limit };
        if (k.reuse.from_seed) {
            const file = k.file orelse return;
            for (0..k.row_count) |i| {
                const row_name = k.reuse.heldBeside(i) orelse continue;
                if ((try emit.seen.getOrPut(emit.scratch, row_name)).found_existing) continue;
                const row = file.find(@intCast(i), .instance) orelse continue;
                _ = emit.row_arena.reset(.{ .retain_with_limit = @import("../fast/arena.zig").scratch_kept });
                const row_a = emit.row_arena.allocator();
                const decoded = file.one(row_a, Written, row.rest) catch |err| switch (err) {
                    error.OutOfMemory => return error.OutOfMemory,
                    else => continue,
                };
                if (!try writtenInScope(emit.scratch, row_a, k.db.types, &decoded, scope, emit.scope_cache)) continue;
                var carried = decoded;
                carried.summary = null;
                emit.w.intern(Written, &carried);
                const ok = if (emit.w.failed) |err| blk: {
                    emit.w.failed = null;
                    if (err == error.OutOfMemory) return error.OutOfMemory;
                    break :blk false;
                } else true;
                if (ok) emit.any_written = true;
                try emit.keep.append(emit.scratch, ok);
                try emit.eligible.append(emit.scratch, true);
                try emit.list.append(emit.scratch, .{ .name = row_name, .from = .{ .held = @intCast(i) } });
                try emit.sources.append(emit.scratch, .{ .carried = @intCast(i) });
            }
            return;
        }
        const sd = k.seed orelse return;
        const file = sd.file orelse return;
        const donor_id = seed_donor.?;
        for (0..sd.row_count) |i| {
            const row_name = sd.reuse.old.names[sd.reuse.old.units[i].what / 4];
            if (sd.rows.get(row_name) != @as(?u32, @intCast(i))) continue;
            if ((try emit.seen.getOrPut(emit.scratch, row_name)).found_existing) continue;
            const row = file.find(@intCast(i), .instance) orelse continue;
            _ = emit.row_arena.reset(.{ .retain_with_limit = @import("../fast/arena.zig").scratch_kept });
            const row_a = emit.row_arena.allocator();
            const decoded = file.one(row_a, Written, row.rest) catch |err| switch (err) {
                error.OutOfMemory => return error.OutOfMemory,
                else => continue,
            };
            if (!try writtenInScope(emit.scratch, row_a, k.db.types, &decoded, scope, emit.scope_cache)) continue;
            var carried = decoded;
            carried.summary = null;
            emit.w.intern(Written, &carried);
            const ok = if (emit.w.failed) |err| blk: {
                emit.w.failed = null;
                if (err == error.OutOfMemory) return error.OutOfMemory;
                break :blk false;
            } else true;
            if (ok) emit.any_written = true;
            try emit.keep.append(emit.scratch, ok);
            try emit.eligible.append(emit.scratch, true);
            try emit.list.append(emit.scratch, .{
                .name = row_name,
                .from = .{ .donor = .{ .id = donor_id, .unit = @intCast(i) } },
            });
            try emit.sources.append(emit.scratch, .{ .carried_seed = @intCast(i) });
        }
    }

    /// Saves a shared library-prefix instances-1 file containing only instances whose key, data, needs, and reads
    /// stay strictly below crate `limit`. Unions with shelf-shared entries and untouched valid seed rows so sibling
    /// targets with disjoint library subsets never clobber one another. Must be called before `save` and `publish`.
    pub fn saveShared(
        k: *Kept,
        a: A,
        given: portable.Key,
        limit: usize,
        existing_units: ?usize,
    ) !?[]const S {
        const saved = try k.saveSharedWith(a, given, limit, existing_units, 0, 0, false, false) orelse return null;
        return saved.parts;
    }

    pub fn saveSharedWith(
        k: *Kept,
        a: A,
        given: portable.Key,
        limit: usize,
        existing_units: ?usize,
        saved_lanes: usize,
        saved_donors: usize,
        collect_names: bool,
        force_refresh: bool,
    ) !?SharedSaved {
        assert(limit > k.reuse.facts.crates);
        assert(limit < k.db.crates.unkept.len);
        const lanes = k.lanes.?;
        const counts = try k.sharedCandidates(limit, saved_lanes, saved_donors);
        if (counts.total == 0) return null;
        const has_seed = k.reuse.from_seed or k.seed != null;
        const seed_lost = if (k.seed) |sd| sd.lost else k.lost;
        if (existing_units) |existing| {
            const effective_fresh = if (!has_seed and counts.total > existing)
                @max(counts.fresh, counts.total - existing)
            else
                counts.fresh;
            if (effective_fresh == 0 or counts.total < existing) return null;
            const threshold = if (has_seed) seed_lost + existing / 8 else existing / 8;
            if (!force_refresh and effective_fresh <= threshold) return null;
        }
        const shared_key = passKey(given);
        const out_key = reuse.Reuse.worldKey(k.db, &k.reuse.facts, shared_key, limit);
        var arena: heap.ArenaAllocator = .init(k.backing);
        defer arena.deinit();
        const scratch = arena.allocator();
        var row_arena: heap.ArenaAllocator = .init(k.backing);
        defer row_arena.deinit();
        var keep: ArrayList(bool) = .empty;
        var eligible: ArrayList(bool) = .empty;
        var list: ArrayList(reuse.Reuse.Beside) = .empty;
        var sources: ArrayList(SourceRow) = .empty;
        var seen: IdMap(u128, void) = .empty;
        try keep.ensureTotalCapacity(scratch, counts.total);
        try eligible.ensureTotalCapacity(scratch, counts.total);
        try list.ensureTotalCapacity(scratch, counts.total);
        try sources.ensureTotalCapacity(scratch, counts.total);
        try seen.ensureTotalCapacity(scratch, @intCast(counts.total));
        var w: portable.Writer = .{
            .a = scratch,
            .ts = k.db.types,
            .text = k.db.symbols,
            .own = .{
                .offsets = k.db.offsets,
                .below = k.reuse.facts.below,
                .names = k.reuse.facts.names,
                .scope = .{ .limit = limit },
            },
        };
        if (k.seed) |sd| {
            if (sd.file) |prev| try w.reserveFrom(prev);
        } else if (k.file) |prev| {
            try w.reserveFrom(prev);
        }
        const base_donors: []const reuse.Donor = if (k.shared) |s| s.donors.items else &.{};
        var donors = base_donors;
        var seed_donor: ?u32 = null;
        if (k.seed) |sd| {
            const all_donors = try scratch.alloc(reuse.Donor, base_donors.len + 1);
            @memcpy(all_donors[0..base_donors.len], base_donors);
            all_donors[base_donors.len] = .{ .graph = sd.reuse.old, .places = sd.reuse.places };
            seed_donor = @intCast(base_donors.len);
            donors = all_donors;
        }
        var scope_cache: IdMap(T, bool) = .empty;
        var emit: SharedEmit = .{
            .w = &w,
            .scratch = scratch,
            .row_arena = &row_arena,
            .seen = &seen,
            .scope_cache = &scope_cache,
            .keep = &keep,
            .eligible = &eligible,
            .list = &list,
            .sources = &sources,
        };
        try k.emitSharedUsed(&emit, limit, seed_donor);
        try k.emitSharedShelf(&emit, limit);
        try k.emitSharedSeedCarry(&emit, limit, seed_donor);
        if (!emit.any_written) return null;
        const graph = try k.reuse.saveBesideShared(
            a,
            list.items,
            keep.items,
            lanes,
            donors,
            k.workers,
            k.team,
            shared_key,
            limit,
        ) orelse return null;
        var n: u32 = 0;
        for (keep.items) |yes| n += @intFromBool(yes);
        if (n == 0) return null;
        if (existing_units) |existing| {
            if (n < existing) return null;
            if (!has_seed and counts.fresh == 0 and n <= existing + existing / 8) return null;
        }
        var lost: u32 = 0;
        for (eligible.items, keep.items) |elig, yes| lost += @intFromBool(elig and !yes);
        // Shared library caches never carry a target program receipt.
        const parts = try k.encodeParts(
            a,
            scratch,
            &w,
            out_key,
            sources.items,
            keep.items,
            graph,
            lost,
            false,
            thin_none,
            null,
            &.{},
        );
        var out_names: IdMap(u128, void) = .empty;
        if (collect_names) {
            try out_names.ensureTotalCapacity(a, n);
            for (list.items, keep.items) |item, yes| {
                if (yes) out_names.putAssumeCapacity(item.name, {});
            }
        }
        return .{ .parts = parts, .units = n, .graph_key = graphKey(graph), .names = out_names };
    }

    /// Saves a shared library-prefix instances-1 file directly from accumulated multi-target `Shelf` state once
    /// all targets finish, avoiding redundant full rewrites of `lib-*` after every binary.
    pub fn saveSharedFromShelf(
        a: A,
        backing: A,
        db: *DB,
        facts: Facts,
        lookup: *const reuse.Lookup,
        shared: *Shared,
        lanes: []const *const reads.Reads,
        loaded: ?*const LoadedSeed,
        given: portable.Key,
        limit: usize,
        existing_units: ?usize,
        saved_lanes: usize,
        saved_donors: usize,
        force_refresh: bool,
        team: Team,
    ) !?SharedSaved {
        assert(limit > facts.crates);
        assert(limit < db.crates.unkept.len);
        var scratch_arena: heap.ArenaAllocator = .init(backing);
        defer scratch_arena.deinit();
        const scratch = scratch_arena.allocator();
        const lane_state = try initSides(scratch, scratch, backing, db, team.size());
        const scope: reuse.Scope = .{ .limit = limit };
        const r: reuse.Reuse = if (loaded) |l|
            reuse.Reuse.besideFromSeed(scratch, backing, db, facts, passKey(given), scope, &l.reuse)
        else
            reuse.Reuse.besideEmpty(scratch, backing, db, facts, lookup.buckets, passKey(given), scope);
        var k: Kept = .{
            .a = scratch,
            .locked = .{ .child = scratch },
            .seed_locked = .{ .child = scratch },
            .backing = backing,
            .db = db,
            .team = team,
            .reuse = r,
            .scope = scope,
            .checked = lanes,
            .lanes = lanes,
            .shared = shared,
            .sides = lane_state.sides,
            .workers = lane_state.workers,
            .main = freshReads(scratch, db),
            .file = if (loaded) |l| l.file else null,
            .rows = if (loaded) |l| l.rows else .empty,
            .row_count = if (loaded) |l| l.row_count else 0,
            .lost = if (loaded) |l| l.lost else 0,
        };
        defer {
            for (k.sides) |*s| {
                stored.release(&s.worker);
                s.arena.deinit();
            }
        }
        k.initSideWalks();
        return k.saveSharedWith(a, given, limit, existing_units, saved_lanes, saved_donors, false, force_refresh);
    }

    fn pad(len: usize) usize {
        return mem.alignForward(usize, len, 16) - len;
    }

    pub fn close(k: *Kept) void {
        for (k.sides) |*s| {
            stored.release(&s.worker);
            s.arena.deinit();
        }
        if (k.mapped) |m| {
            os_fast.releaseMapping(m);
            k.mapped = null;
        }
        if (k.seed_mapped) |m| {
            os_fast.releaseMapping(m);
            k.seed_mapped = null;
        }
    }
};

test "rust.reuse kept layout path hashing strips worktree prefix and preserves relative identity" {
    const t = std.testing;
    const Printed = @import("names/crate.zig").Printed;
    const hash = struct {
        fn run(printed: ?Printed, file: S) [32]u8 {
            var h = crypto.hash.sha2.Sha256.init(.{});
            Kept.hashPrinted(&h, printed, file);
            return h.finalResult();
        }
    }.run;
    const wt_a = hash(.{ .dir = "/tmp/wt-a", .as = "" }, "/tmp/wt-a/src/lib.rs");
    const wt_b = hash(.{ .dir = "/other/wt-b", .as = "" }, "/other/wt-b/src/lib.rs");
    const other_file = hash(.{ .dir = "/other/wt-b", .as = "" }, "/other/wt-b/src/main.rs");
    const prefixed = hash(.{ .dir = "/lib", .as = "/rustc/abc/library" }, "/lib/src/lib.rs");
    try t.expectEqual(wt_a, wt_b);
    try t.expect(!mem.eql(u8, &wt_a, &other_file));
    try t.expect(!mem.eql(u8, &wt_a, &prefixed));
}

test "rust.kept WantedOne zeroes unused operand slots and rejects out-of-range counts" {
    const t = std.testing;
    var raw: ssa.Machine.One = .{
        .code = @bitCast(@as(u32, 0x1234_5679)),
        .words = true,
        .swapped = true,
        .in = undefined,
        .count = 1,
        .out = .{ .offset = 16, .size = 16 },
    };
    raw.in[0] = .{ .offset = 0, .size = 16 };
    const w = WantedOne.from(raw);
    try t.expectEqual(@as(u32, 0), w.in[1].offset);
    try t.expectEqual(@as(u8, 0), w.in[1].size);
    try t.expectEqual(@as(u32, 0), w.in[2].offset);
    try t.expectEqual(@as(u8, 0), w.in[2].size);
    const back = w.to().?;
    try t.expectEqual(raw.code, back.code);
    try t.expectEqual(raw.words, back.words);
    try t.expectEqual(raw.swapped, back.swapped);
    try t.expectEqual(raw.count, back.count);
    try t.expectEqual(raw.in[0], back.in[0]);
    try t.expectEqual(raw.out, back.out);

    var bad_zero = w;
    bad_zero.count = 0;
    try t.expect(bad_zero.to() == null);
    var bad_hi = w;
    bad_hi.count = ssa.Encoded.most + 1;
    try t.expect(bad_hi.to() == null);
}
