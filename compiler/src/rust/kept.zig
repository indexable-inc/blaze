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

/// `Need`, where a place in the program's own crates is a node of its item, by `Facts.nodes`.
const Wanted = union(enum) {
    function: Need.Callee,
    demanded: @FieldType(Need, "demanded"),
    address: @FieldType(Need, "address"),
    bounds,
    machine: struct { code: S, alignment: u32, frame: u32, text: [2]u32, signature: ty.FnShape },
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
    locked: LockedAllocator,
    backing: A,
    db: *DB,
    team: Team,
    reuse: reuse.Reuse,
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
    /// True when `reuse.old` and `reuse.places` are borrowed from a shelf-owned `LoadedSeed` arena.
    borrowed_donor: bool = false,
    /// Optional read-only file mapping backing `reuse.old` and `file`, released in `close`.
    mapped: ?[]align(heap.page_size_min) const u8 = null,

    /// Global terms belong to this database. Only the completed program
    /// publishes, so workers of the next one need no lock.
    pub const Shared = struct {
        options: ?record.Options = null,
        entries: IdMap(T, record.Keeper.Found) = .empty,
        donors: ArrayList(reuse.Donor) = .empty,

        pub fn join(s: *Shared, k: *Kept, options: record.Options) void {
            if (s.options) |old| {
                if (!std.meta.eql(old, options)) {
                    s.entries.clearRetainingCapacity();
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
    };

    pub const SharedSaved = struct {
        parts: []const S,
        units: usize,
    };

    const From = record.From;
    const Used = struct { name: u128, key: T, record: *const Record, from: From };
    const Head = extern struct { magic: u64 = 0x33736e69_6f625a42, graph: u64, lost: u32, program: u32 = 0 };

    /// Fallback shared library-prefix instances-1 file used when the target's own file misses.
    pub const Seed = struct {
        key: portable.Key,
        bytes: []align(16) const u8,
        limit: usize,
    };

    const Parsed = struct {
        head: Head,
        graph: []align(16) const u8,
        body: []align(8) const u8,
    };

    pub const header_probe_size = start + reuse.head_size;
    pub const body_probe_size = @sizeOf(portable.Header);

    fn passKey(given: portable.Key) portable.Key {
        var key = given;
        const left_out = mem.readInt(u64, key[0..8], .little) ^ @import("../ir/passes.zig").key();
        mem.writeInt(u64, key[0..8], left_out, .little);
        return key;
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
        const graph: []align(16) const u8 = @alignCast(bytes[start..][0..@intCast(head.graph)]);
        const body: []align(8) const u8 = @alignCast(bytes[start + graph.len + pad(graph.len) ..]);
        return .{ .head = head, .graph = graph, .body = body };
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
        if (head.magic != (Head{ .graph = 0, .lost = 0 }).magic) return null;
        const graph_len = std.math.cast(usize, head.graph) orelse return null;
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
        /// Per-worker arena backed by `Kept.locked` (`Kept.a`) so parallel decoding never contends on `k.a`. Not
        /// deinited in `close`: decoded function names and constant bytes stay owned by `Kept.a` until the caller's
        /// arena ends.
        decode: heap.ArenaAllocator,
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
        var tmp_arena: heap.ArenaAllocator = .init(backing);
        defer tmp_arena.deinit();
        const lane_state = try initSides(tmp_arena.allocator(), a, backing, db, team.size());
        defer for (lane_state.sides) |*s| {
            @import("body/stored.zig").release(&s.worker);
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
        };
    }

    /// Opens a `Kept` backed by a pre-validated `LoadedSeed` on the same shelf without re-reading disk or re-running
    /// `redden` or `portable.Record.open`. `loaded` must outlive any `Shared` table this `Kept` publishes into.
    pub fn openWithLoadedSeed(
        a: A,
        backing: A,
        db: *DB,
        past: *const reuse.Past,
        given: portable.Key,
        loaded: *const LoadedSeed,
        team: Team,
    ) !*Kept {
        assert(db.indexed);
        assert(past.facts != null);
        const key = passKey(given);
        const k = try a.create(Kept);
        const lane_state = try initSides(a, a, backing, db, team.size());
        k.* = .{
            .a = a,
            .locked = .{ .child = a },
            .backing = backing,
            .db = db,
            .team = team,
            .reuse = reuse.Reuse.besideFromSeed(a, backing, db, past.facts.?, key, &loaded.reuse),
            .checked = past.lanes,
            .sides = lane_state.sides,
            .workers = lane_state.workers,
            .main = freshReads(a, db),
            .file = loaded.file,
            .rows = loaded.rows,
            .row_count = loaded.row_count,
            .lost = loaded.lost,
            .borrowed_donor = true,
        };
        k.initSideWalks();
        if (k.rows.count() != 0) {
            try k.used.ensureTotalCapacity(a, k.rows.count());
            try k.summaries.ensureTotalCapacity(a, @intCast(k.rows.count()));
        }
        return k;
    }

    fn initSideWalks(k: *Kept) void {
        const locked_a = k.locked.allocator();
        for (k.sides) |*s| {
            s.decode = .init(locked_a);
            s.walk = .{
                .a = s.arena.allocator(),
                .ts = .{ .global = k.db.types.global },
                .text = k.db.symbols,
                .names = .{ .facts = &k.reuse.facts },
            };
        }
    }

    /// Validates `bytes` once against `given` and opens `Kept` on match, returning null with zero allocations in `a`
    /// on miss.
    pub fn tryOpen(
        a: A,
        backing: A,
        db: *DB,
        past: ?*const reuse.Past,
        facts: Facts,
        lookup: ?*reuse.Lookup,
        given: portable.Key,
        bytes: []align(16) const u8,
        team: Team,
    ) !?*Kept {
        const f = parseFile(bytes) orelse return null;
        const key = passKey(given);
        const verified = reuse.Reuse.readMatching(db, &facts, key, f.graph, db.crates.unkept.len) orelse return null;
        return try finishOpen(a, backing, db, past, facts, lookup, key, verified, false, f, team);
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
        seed: Seed,
        team: Team,
    ) !?*Kept {
        const sf = parseFile(seed.bytes) orelse return null;
        const verified = reuse.Reuse.readMatching(
            db,
            &facts,
            passKey(seed.key),
            sf.graph,
            seed.limit,
        ) orelse return null;
        return try finishOpen(a, backing, db, past, facts, lookup, passKey(given), verified, true, sf, team);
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
        team: Team,
    ) !*Kept {
        return try finishOpen(a, backing, db, past, facts, lookup, passKey(given), null, false, null, team);
    }

    fn finishOpen(
        a: A,
        backing: A,
        db: *DB,
        past: ?*const reuse.Past,
        facts: Facts,
        lookup: ?*reuse.Lookup,
        key: portable.Key,
        verified: ?reuse.VerifiedGraph,
        from_seed: bool,
        active: ?Parsed,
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
                lane_state.workers,
                team,
            )
        else
            reuse.Reuse.besideEmpty(a, backing, db, facts, buckets, key);
        k.* = .{
            .a = a,
            .locked = .{ .child = a },
            .backing = backing,
            .db = db,
            .team = team,
            .reuse = r,
            .checked = if (past) |p| p.lanes else &.{},
            .sides = lane_state.sides,
            .workers = lane_state.workers,
            .main = main_reads,
            .file = null,
            .lost = if (active) |f| f.head.lost else 0,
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
        if (bytes.len != 0) {
            if (try tryOpen(a, backing, db, past, facts, null, given, bytes, team)) |k| return k;
        }
        if (seed) |s| {
            if (try tryOpenSeed(a, backing, db, past, facts, null, given, s, team)) |k| return k;
        }
        return try openEmpty(a, backing, db, past, facts, null, given, team);
    }

    fn loadActive(k: *Kept, a: A, f: Parsed, name_positions: *const IdMap(u128, u32)) !void {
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
                    k.proof = graphKey(f.graph);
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
                return x;
            }
        }
        const side = &k.sides[lane];
        const file = k.file orelse return null;
        const i = k.rows.get(try side.name(key) orelse return null) orelse return null;
        const row = file.find(i, .instance) orelse return null;
        const alloc = side.decode.allocator();
        const x = file.one(alloc, Written, row.rest) catch |err|
            return if (err == error.OutOfMemory) error.OutOfMemory else null;
        const needs = try alloc.alloc(Need, x.needs.len);
        for (x.needs, needs) |from, *to| to.* = switch (from) {
            .machine => |m| .{ .machine = .{
                .code = .{ .code = m.code, .alignment = m.alignment, .frame = m.frame, .text = m.text, .refs = &.{} },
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
            .result = .{ .code = .{
                .needs = needs,
                .function = f,
                .summary = x.summary,
                .sites = x.sites,
                .data = x.data,
                .calls = x.calls,
                .pure = x.pure,
                .passes = x.passes,
                .ways = x.ways,
                .effects = x.effects,
                .made = x.made,
            } },
        };
        return .{ .record = out, .from = .{ .held = i } };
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

    fn besideFrom(from: From) @FieldType(reuse.Reuse.Beside, "from") {
        return switch (from) {
            .held => |old| .{ .held = old },
            .made => |m| .{ .made = .{ .lane = m.lane, .ref = m.ref } },
            .donor => |d| .{ .donor = .{ .id = d.id, .unit = d.unit } },
        };
    }

    fn writeRow(w: *portable.Writer, row_a: A, item: u32, row: *const Written) !bool {
        var b = w.bytes(row_a);
        try b.one(Written, row);
        // It names an item that the compiler made up for this run.
        if (w.failed) |err| {
            w.failed = null;
            return if (err == error.OutOfMemory) error.OutOfMemory else false;
        }
        try w.row(item, .instance, &.{ "", b.bytes.items });
        return true;
    }

    fn write(k: *Kept, w: *portable.Writer, row_a: A, item: u32, x: *const Used, summary: ?record.Summary) !bool {
        const code = &x.record.result.code.?;
        const f = &code.function;
        if (f.machine != null) return false;
        if (w.own) |own| {
            if (own.limit != null) {
                _ = w.out(T, x.key);
                if (w.failed) |err| {
                    w.failed = null;
                    return if (err == error.OutOfMemory) error.OutOfMemory else false;
                }
            }
        }
        const side = &k.sides[0];
        const needs = try row_a.alloc(Wanted, x.record.needs.len);
        for (x.record.needs, needs) |from, *to| to.* = switch (from) {
            .machine => |m| blk: {
                if (m.code.refs.len != 0) return false;
                break :blk .{ .machine = .{
                    .code = m.code.code,
                    .alignment = m.code.alignment,
                    .frame = m.code.frame,
                    .text = m.code.text,
                    .signature = m.signature,
                } };
            },
            .site => |s| blk: {
                if (s.site.crate < k.reuse.facts.crates) {
                    break :blk .{ .site = .{ .site = s.site, .called = s.called } };
                }
                const item_of = k.reuse.facts.home(k.db.types.get(x.key).fn_def.def);
                const place = s.site.origin.place;
                // A place of a constant in another item, or a token that is not the node's own.
                if (item_of.crate != s.site.crate or place.node == .none) return false;
                if (k.db.crates.unkept[s.site.crate].ast(place.buffer).token(place.node) != s.site.origin.token) {
                    return false;
                }
                const node = for (try side.nodesOf(&k.reuse.facts, item_of), 0..) |p, i| {
                    if (std.meta.eql(p, place)) break i;
                } else return false;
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
        const row: Written = .{
            .summary = summary,
            .needs = needs,
            .deepest = x.record.deepest,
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
        return writeRow(w, row_a, item, &row);
    }

    fn graphKey(graph: S) reuse.Key {
        var key: reuse.Key = undefined;
        crypto.hash.sha2.Sha256.hash(graph, &key, .{});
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

    // Facts deliberately ignore numbering and places. A linked program cannot:
    // new definitions may add roots and caller locations carry line and column.
    fn layoutKey(k: *const Kept, positions: bool) u128 {
        const add = ssa.digest.add;
        var h = crypto.hash.sha2.Sha256.init(.{});
        const f = &k.reuse.facts;
        add(&h, .{ f.names, positions });
        for (k.db.crates.unkept[f.crates..]) |c| {
            add(&h, c.sources().len);
            for (c.sources(), 0..) |src, i| {
                const text = c.texts.getPtr(@fromBackingInt(@as(u32, @intCast(i)))) orelse continue;
                add(&h, i);
                hashPrinted(&h, c.options.printed, text.file);
                if (!positions) continue;
                add(&h, .{ text.lines, text.rest, text.len });
                if (src.tokens.starts) |starts| {
                    add(&h, starts.len());
                    for (0..starts.len()) |j| add(&h, starts.at(@intCast(j)));
                }
            }
        }
        return mem.readInt(u128, h.finalResult()[0..16], .little) & ~@as(u128, 1) | @intFromBool(positions);
    }

    /// The entry, adapters, effects and test grouping also read declarations
    /// outside the stored instances. Only an ordinary runtime body can be
    /// absent: constants and opaque return types can feed other definitions.
    pub fn watch(k: *Kept, owners: []const Def) void {
        const f = &k.reuse.facts;
        const r = &k.main;
        r.open();
        for (k.db.definitions[f.below..]) |d| {
            if (d == Def.none) continue;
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
        for (owners) |d| if (!d.isMade() and d.crate >= f.crates) r.fact(f.home(d), .body);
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
                };
                try s.entries.put(a, x.key, .{ .record = x.record, .from = from });
            }
        }
        return k.finishLocal(a);
    }

    /// Promotes shareable records, their donor graph (if any `.held` entries are promoted), and only the read lanes
    /// newly made entries depend on into `a`, so the caller can release the per-program arena `k.a` before the next
    /// target.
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
        const Staged = struct { key: T, found: record.Keeper.Found };
        const HeldEntry = struct { staged_index: usize, old_unit: u32 };
        const local_count = k.sides.len;
        const remapped = try k.a.alloc(?usize, local_count);
        @memset(remapped, null);
        var extra_lanes: ArrayList(*const reads.Reads) = .empty;
        var staged: ArrayList(Staged) = .empty;
        var held: ArrayList(HeldEntry) = .empty;
        for (k.used.items) |x| {
            if (x.key.isLocal()) continue;
            if (private_crate) |crate| {
                if (k.db.types.get(x.key).fn_def.def.crate == crate) continue;
            }
            if (shared.entries.get(x.key)) |old| {
                assert(old.from != .held);
                continue;
            }
            switch (x.from) {
                .donor => continue,
                .held => |old| {
                    const copied = try x.record.clone(a);
                    const staged_index = staged.items.len;
                    try staged.append(k.a, .{
                        .key = x.key,
                        .found = .{ .record = copied, .from = .{ .donor = .{ .id = 0, .unit = old } } },
                    });
                    try held.append(k.a, .{ .staged_index = staged_index, .old_unit = old });
                },
                .made => |m| {
                    const copied = try x.record.clone(a);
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
                    try staged.append(k.a, .{ .key = x.key, .found = .{ .record = copied, .from = from } });
                },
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
        try shared.entries.ensureUnusedCapacity(a, @intCast(staged.items.len));
        try lanes.ensureUnusedCapacity(a, extra_lanes.items.len);
        if (new_donor != null) try shared.donors.ensureUnusedCapacity(a, 1);
        lanes.appendSliceAssumeCapacity(extra_lanes.items);
        past.lanes = lanes.items;
        if (new_donor) |d| shared.donors.appendAssumeCapacity(d);
        for (staged.items) |entry| shared.entries.putAssumeCapacity(entry.key, entry.found);
    }

    /// The parts of the next file, or null where the old one is as good: what it lacks costs less than to write it.
    /// After `finish`.
    pub fn save(k: *Kept, a: A) !?[]const S {
        const lanes = k.lanes.?;
        var made_own: usize = 0;
        var shared_count: usize = 0;
        var missing_from_own: usize = 0;
        for (k.used.items) |x| {
            switch (x.from) {
                .made => |m| {
                    if (m.lane < k.checked.len) {
                        shared_count += 1;
                        if (!k.rows.contains(x.name)) missing_from_own += 1;
                    } else {
                        made_own += 1;
                        missing_from_own += 1;
                    }
                },
                .donor => {
                    shared_count += 1;
                    if (!k.rows.contains(x.name)) missing_from_own += 1;
                },
                .held => {},
            }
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
            missing_from_own <= k.lost + k.rows.count() / 8 and
            k.file != null and
            (k.program == null or k.proof != null or k.lost != 0))
        {
            return null;
        }
        k.proof = null;
        var arena: heap.ArenaAllocator = .init(k.backing);
        defer arena.deinit();
        var row_arena: heap.ArenaAllocator = .init(k.backing);
        defer row_arena.deinit();
        const count = k.used.items.len;
        const keep = try arena.allocator().alloc(bool, count + @as(usize, @intFromBool(k.program != null)));
        const list = try arena.allocator().alloc(reuse.Reuse.Beside, keep.len);
        var w: portable.Writer = .{
            .a = arena.allocator(),
            .ts = k.db.types,
            .text = k.db.symbols,
            .own = .{ .offsets = k.db.offsets, .below = k.reuse.facts.below, .names = k.reuse.facts.names },
        };
        for (k.used.items, keep[0..count], list[0..count], 0..) |*x, *yes, *to, i| {
            _ = row_arena.reset(.{ .retain_with_limit = @import("../fast/arena.zig").scratch_kept });
            yes.* = try k.write(&w, row_arena.allocator(), @intCast(i), x, k.summaries.get(x.key).?);
            to.* = .{ .name = x.name, .from = besideFrom(x.from) };
        }
        if (k.program) |ref| {
            keep[count] = true;
            list[count] = .{
                .name = k.layoutKey(k.positions),
                .from = .{ .made = .{ .lane = lanes.len - 1, .ref = ref } },
            };
        }
        const written = try arena.allocator().dupe(bool, keep[0..count]);
        const donors: []const reuse.Donor = if (k.shared) |s| s.donors.items else &.{};
        const graph = try k.reuse.saveBeside(a, list, keep, lanes, donors, k.workers, k.team) orelse return null;
        // A row goes by the number of its unit.
        var row: usize = 0;
        var n: u32 = 0;
        for (written, keep[0..count]) |had, yes| {
            if (had) {
                defer row += 1;
                if (!yes) continue;
                w.rows.items[n] = w.rows.items[row];
                w.rows.items[n].item = n;
                n += 1;
            }
        }
        assert(row == w.rows.items.len);
        w.rows.shrinkRetainingCapacity(n);
        try w.row(0, .names, &.{ "", mem.sliceAsBytes(w.own_names.items) });
        var lost: u32 = 0;
        for (keep[0..count]) |yes| lost += @intFromBool(!yes);
        const program = k.program != null and keep[count];
        if (program and lost == 0) k.proof = graphKey(graph);
        const head: Head = .{ .graph = graph.len, .lost = lost, .program = @intFromBool(program) };
        const front = try a.alloc(u8, start);
        @memset(front, 0);
        @memcpy(front[0..@sizeOf(Head)], mem.asBytes(&head));
        const file = try a.dupe(u8, try w.finish(k.reuse.key, try k.crates()));
        return try a.dupe(S, &.{ front, graph, zeros[0..pad(graph.len)], file });
    }

    fn defInLimit(d: Def, limit: usize) bool {
        return d == Def.none or (!d.isMade() and d.crate < limit);
    }

    fn summaryAndDataInLimit(
        a: A,
        ts: ty.Types,
        summary: ?record.Summary,
        data: []const record.Datum,
        limit: usize,
    ) A.Error!bool {
        if (summary) |s| {
            for (s.callees) |callee| if (!try portable.termInLimit(a, ts, callee, limit)) return false;
        }
        for (data) |datum| {
            for (datum.links) |link| {
                if (link.to == .function and !try portable.termInLimit(a, ts, link.to.function, limit)) return false;
            }
        }
        return true;
    }

    /// Pre-checks that `x`'s key, needs, data, and summary reference only definitions strictly below crate `limit`
    /// so rejected target-specific rows never intern orphaned terms or symbols into `portable.Writer`.
    fn canShareRow(k: *const Kept, a: A, x: *const Used, summary: ?record.Summary, limit: usize) A.Error!bool {
        const ts = k.db.types;
        if (!try portable.termInLimit(a, ts, x.key, limit)) return false;
        const code = &x.record.result.code.?;
        if (code.function.machine != null) return false;
        if (!try summaryAndDataInLimit(a, ts, summary, code.data, limit)) return false;
        for (x.record.needs) |need| switch (need) {
            .function => |c| if (!try portable.termInLimit(a, ts, c.key, limit) or
                !try portable.termInLimit(a, ts, c.signature.term, limit)) return false,
            .demanded => |d| if (!try portable.termInLimit(a, ts, d.callee.key, limit) or
                !try portable.termInLimit(a, ts, d.callee.signature.term, limit)) return false,
            .address => |addr| if (!try portable.termInLimit(a, ts, addr.key, limit)) return false,
            .machine => |m| if (m.code.refs.len != 0 or
                !try portable.termInLimit(a, ts, m.signature.term, limit)) return false,
            .table, .recast => |tbl| if (!try portable.termInLimit(a, ts, tbl.source, limit) or
                !try portable.termInLimit(a, ts, tbl.interface, limit)) return false,
            .virtual_site => |t| if (!try portable.termInLimit(a, ts, t, limit)) return false,
            .static => |st| {
                if (!defInLimit(st.def, limit)) return false;
                if (st.form == .function and !try portable.termInLimit(a, ts, st.form.function, limit)) return false;
            },
            .site => |s| if (s.site.crate >= limit) return false,
            .bounds, .routine, .personality, .@"resume", .end => {},
        };
        return true;
    }

    fn writtenInLimit(a: A, ts: ty.Types, row: *const Written, limit: usize) A.Error!bool {
        if (!try summaryAndDataInLimit(a, ts, row.summary, row.data, limit)) return false;
        for (row.needs) |need| switch (need) {
            .function => |c| if (!try portable.termInLimit(a, ts, c.key, limit) or
                !try portable.termInLimit(a, ts, c.signature.term, limit)) return false,
            .demanded => |d| if (!try portable.termInLimit(a, ts, d.callee.key, limit) or
                !try portable.termInLimit(a, ts, d.callee.signature.term, limit)) return false,
            .address => |addr| if (!try portable.termInLimit(a, ts, addr.key, limit)) return false,
            .machine => |m| if (!try portable.termInLimit(a, ts, m.signature.term, limit)) return false,
            .table, .recast => |tbl| if (!try portable.termInLimit(a, ts, tbl.source, limit) or
                !try portable.termInLimit(a, ts, tbl.interface, limit)) return false,
            .virtual_site => |t| if (!try portable.termInLimit(a, ts, t, limit)) return false,
            .static => |st| {
                if (!defInLimit(st.def, limit)) return false;
                if (st.form == .function and !try portable.termInLimit(a, ts, st.form.function, limit)) return false;
            },
            .site => |s| if (s.site.crate >= limit) return false,
            .own_site => |s| if (!defInLimit(s.item, limit)) return false,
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
        var used_total: usize = 0;
        var fresh_count: usize = 0;
        var not_in_seed: usize = 0;
        for (k.used.items) |x| {
            if (x.key.isLocal()) continue;
            const def = k.db.types.get(x.key).fn_def.def;
            if (def.isMade() or def.crate >= limit) continue;
            used_total += 1;
            const in_seed = k.reuse.from_seed and k.rows.contains(x.name);
            if (!in_seed) {
                not_in_seed += 1;
                switch (x.from) {
                    .made => |m| if (m.lane >= saved_lanes) {
                        fresh_count += 1;
                    },
                    .donor => |d| if (k.reuse.from_seed and d.id >= saved_donors) {
                        fresh_count += 1;
                    },
                    .held => {},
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
                const in_seed = k.reuse.from_seed and switch (found.from) {
                    .donor => |d| k.rows.contains(s.donors.items[d.id].unitName(d.unit)),
                    .made => blk: {
                        const name = try k.sides[0].name(key) orelse break :blk false;
                        break :blk k.rows.contains(name);
                    },
                    .held => unreachable,
                };
                if (!in_seed) {
                    not_in_seed += 1;
                    switch (found.from) {
                        .made => |m| if (m.lane >= saved_lanes) {
                            fresh_count += 1;
                        },
                        .donor => |d| if (k.reuse.from_seed and d.id >= saved_donors) {
                            fresh_count += 1;
                        },
                        .held => unreachable,
                    }
                }
            }
        }
        const total = if (k.reuse.from_seed)
            @max(used_total + extra_total, k.rows.count() + not_in_seed)
        else
            used_total + extra_total;
        return .{ .total = total, .fresh = fresh_count };
    }

    const SharedEmit = struct {
        w: *portable.Writer,
        scratch: A,
        row_arena: *heap.ArenaAllocator,
        seen: *IdMap(u128, void),
        keep: *ArrayList(bool),
        eligible: *ArrayList(bool),
        list: *ArrayList(reuse.Reuse.Beside),
        any_written: bool = false,
    };

    fn emitSharedUsed(k: *Kept, emit: *SharedEmit, limit: usize) !void {
        for (k.used.items) |*x| {
            if (x.key.isLocal()) continue;
            const def = k.db.types.get(x.key).fn_def.def;
            if (def.isMade() or def.crate >= limit) continue;
            if ((try emit.seen.getOrPut(emit.scratch, x.name)).found_existing) continue;
            _ = emit.row_arena.reset(.{ .retain_with_limit = @import("../fast/arena.zig").scratch_kept });
            const row_a = emit.row_arena.allocator();
            const summary = k.summaries.get(x.key).?;
            if (!try k.canShareRow(row_a, x, summary, limit)) continue;
            const item: u32 = @intCast(emit.list.items.len);
            const ok = try k.write(emit.w, row_a, item, x, summary);
            if (ok) emit.any_written = true;
            try emit.keep.append(emit.scratch, ok);
            try emit.eligible.append(emit.scratch, true);
            try emit.list.append(emit.scratch, .{ .name = x.name, .from = besideFrom(x.from) });
        }
    }

    fn emitSharedShelf(k: *Kept, emit: *SharedEmit, limit: usize) !void {
        const s = k.shared orelse return;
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
            if (found.from == .made) assert(found.from.made.lane < k.checked.len);
            const name = switch (found.from) {
                .donor => |d| s.donors.items[d.id].unitName(d.unit),
                .made => try k.sides[0].name(key) orelse continue,
                .held => unreachable,
            };
            if ((try emit.seen.getOrPut(emit.scratch, name)).found_existing) continue;
            _ = emit.row_arena.reset(.{ .retain_with_limit = @import("../fast/arena.zig").scratch_kept });
            const row_a = emit.row_arena.allocator();
            const entry: Used = .{ .name = name, .key = key, .record = found.record, .from = found.from };
            const summary = found.record.result.code.?.summary;
            if (!try k.canShareRow(row_a, &entry, summary, limit)) continue;
            const item: u32 = @intCast(emit.list.items.len);
            const ok = try k.write(emit.w, row_a, item, &entry, summary);
            if (ok) emit.any_written = true;
            try emit.keep.append(emit.scratch, ok);
            try emit.eligible.append(emit.scratch, true);
            try emit.list.append(emit.scratch, .{ .name = name, .from = besideFrom(found.from) });
        }
    }

    fn emitSharedSeedCarry(k: *Kept, emit: *SharedEmit, limit: usize) !void {
        if (!k.reuse.from_seed) return;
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
            if (!try writtenInLimit(row_a, k.db.types, &decoded, limit)) continue;
            const item: u32 = @intCast(emit.list.items.len);
            const ok = try writeRow(emit.w, row_a, item, &decoded);
            if (ok) emit.any_written = true;
            try emit.keep.append(emit.scratch, ok);
            try emit.eligible.append(emit.scratch, true);
            try emit.list.append(emit.scratch, .{ .name = row_name, .from = .{ .held = @intCast(i) } });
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
        const saved = try k.saveSharedWith(a, given, limit, existing_units, 0, 0) orelse return null;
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
    ) !?SharedSaved {
        assert(limit > k.reuse.facts.crates);
        assert(limit < k.db.crates.unkept.len);
        const lanes = k.lanes.?;
        const counts = try k.sharedCandidates(limit, saved_lanes, saved_donors);
        if (counts.total == 0) return null;
        if (existing_units) |existing| {
            if (counts.fresh == 0 or counts.total < existing) return null;
            const threshold = if (k.reuse.from_seed) k.lost + existing / 8 else existing / 8;
            if (counts.fresh <= threshold) return null;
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
        var seen: IdMap(u128, void) = .empty;
        try keep.ensureTotalCapacity(scratch, counts.total);
        try eligible.ensureTotalCapacity(scratch, counts.total);
        try list.ensureTotalCapacity(scratch, counts.total);
        try seen.ensureTotalCapacity(scratch, @intCast(counts.total));
        var w: portable.Writer = .{
            .a = scratch,
            .ts = k.db.types,
            .text = k.db.symbols,
            .own = .{
                .offsets = k.db.offsets,
                .below = k.reuse.facts.below,
                .names = k.reuse.facts.names,
                .limit = limit,
            },
        };
        var emit: SharedEmit = .{
            .w = &w,
            .scratch = scratch,
            .row_arena = &row_arena,
            .seen = &seen,
            .keep = &keep,
            .eligible = &eligible,
            .list = &list,
        };
        try k.emitSharedUsed(&emit, limit);
        try k.emitSharedShelf(&emit, limit);
        try k.emitSharedSeedCarry(&emit, limit);
        if (!emit.any_written) return null;
        const written = try scratch.dupe(bool, keep.items);
        const donors: []const reuse.Donor = if (k.shared) |s| s.donors.items else &.{};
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
        var row: usize = 0;
        var n: u32 = 0;
        for (written, keep.items) |had, yes| {
            if (had) {
                defer row += 1;
                if (!yes) continue;
                w.rows.items[n] = w.rows.items[row];
                w.rows.items[n].item = n;
                n += 1;
            }
        }
        assert(row == w.rows.items.len);
        if (n == 0) return null;
        if (existing_units) |existing| if (n < existing) return null;
        w.rows.shrinkRetainingCapacity(n);
        try w.row(0, .names, &.{ "", mem.sliceAsBytes(w.own_names.items) });
        var lost: u32 = 0;
        for (eligible.items, keep.items) |elig, yes| lost += @intFromBool(elig and !yes);
        // Shared library caches never carry a target program receipt.
        const head: Head = .{ .graph = graph.len, .lost = lost, .program = 0 };
        const front = try a.alloc(u8, start);
        @memset(front, 0);
        @memcpy(front[0..@sizeOf(Head)], mem.asBytes(&head));
        const file = try a.dupe(u8, try w.finish(out_key, try k.crates()));
        return .{
            .parts = try a.dupe(S, &.{ front, graph, zeros[0..pad(graph.len)], file }),
            .units = n,
        };
    }

    fn pad(len: usize) usize {
        return mem.alignForward(usize, len, 16) - len;
    }

    pub fn close(k: *Kept) void {
        for (k.sides) |*s| {
            @import("body/stored.zig").release(&s.worker);
            s.arena.deinit();
        }
        if (k.mapped) |m| {
            os_fast.releaseMapping(m);
            k.mapped = null;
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
