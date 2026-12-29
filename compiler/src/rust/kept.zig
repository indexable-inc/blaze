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

    /// Global terms belong to this database. Only the completed program
    /// publishes, so workers of the next one need no lock.
    pub const Shared = struct {
        options: ?record.Options = null,
        entries: IdMap(T, record.Keeper.Found) = .empty,

        pub fn join(s: *Shared, k: *Kept, options: record.Options) void {
            if (s.options) |old| if (!std.meta.eql(old, options)) s.entries.clearRetainingCapacity();
            s.options = options;
            k.shared = s;
        }
    };

    const From = record.From;
    const Used = struct { name: u128, key: T, record: *const Record, from: From };
    const Head = extern struct { magic: u64 = 0x33736e69_6f625a42, graph: u64, lost: u32, program: u32 = 0 };

    /// What one thread needs. Its worker asks what `reuse.zig` compares, and its reads are those of the thread's lane
    /// too.
    pub const Side = struct {
        reads: reads.Reads,
        worker: DB.Worker,
        walk: digest.Walk(digest.Quick, Names),
        arena: std.heap.ArenaAllocator,
        /// Per-worker arena backed by `Kept.locked` (`Kept.a`) so parallel decoding never contends on `k.a`. Not
        /// deinited in `close`: decoded function names and constant bytes stay owned by `Kept.a` until the caller's
        /// arena ends.
        decode: std.heap.ArenaAllocator,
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
        var key = given;
        const left_out = mem.readInt(u64, key[0..8], .little) ^ @import("../ir/passes.zig").key();
        mem.writeInt(u64, key[0..8], left_out, .little);
        const k = try a.create(Kept);
        k.main = fresh(a, db);
        // A check that found every verdict in its file asked nothing, not even for the index.
        if (!db.indexed) {
            var q = db.worker(db.a, 0);
            q.reads = &k.main;
            try q.buildIndex();
        }
        const sides = try a.alloc(Side, team.size());
        const workers = try a.alloc(*DB.Worker, sides.len);
        for (sides, workers, 0..) |*s, *w, i| {
            s.* = .{
                .reads = fresh(a, db),
                .worker = db.worker(db.a, @intCast(i)),
                .walk = undefined,
                .arena = .init(backing),
                .decode = undefined,
            };
            s.worker.reads = &s.reads;
            s.worker.query_scratch = backing;
            w.* = &s.worker;
        }
        const head: ?Head = if (bytes.len >= @sizeOf(Head)) mem.bytesToValue(Head, bytes[0..@sizeOf(Head)]) else null;
        const whole = if (head) |h|
            h.magic == (Head{ .graph = 0, .lost = 0 }).magic and
                bytes.len >= start and
                h.graph <= bytes.len - start and
                pad(@intCast(h.graph)) <= bytes.len - start - h.graph
        else
            false;
        const graph: []align(16) const u8 = if (whole) @alignCast(bytes[start..][0..@intCast(head.?.graph)]) else &.{};
        k.* = .{
            .a = a,
            .locked = .{ .child = a },
            .backing = backing,
            .db = db,
            .team = team,
            .reuse = try .beside(a, backing, db, if (past) |p| p.facts else null, key, graph, workers, team),
            .checked = if (past) |p| p.lanes else &.{},
            .sides = sides,
            .workers = workers,
            .main = k.main,
            .file = null,
            .lost = if (whole) head.?.lost else 0,
        };
        const locked_a = k.locked.allocator();
        for (sides) |*s| {
            s.decode = .init(locked_a);
            s.walk = .{
                .a = s.arena.allocator(),
                .ts = .{ .global = db.types.global },
                .text = db.symbols,
                .names = .{ .facts = &k.reuse.facts },
            };
        }
        if (whole and k.reuse.old.units.len != 0) {
            const n = k.reuse.old.units.len - @as(usize, @intFromBool(head.?.program == 1));
            try k.read(@alignCast(bytes[start + graph.len + pad(graph.len) ..]), n);
            if (k.rows.count() != 0) {
                try k.used.ensureTotalCapacity(a, k.rows.count());
                try k.summaries.ensureTotalCapacity(a, @intCast(k.rows.count()));
            }
            if (head.?.program == 1 and k.lost == 0 and k.file != null and k.rows.count() == n) {
                if (k.reuse.heldBeside(n)) |layout| {
                    if (layout == k.layoutKey(layout & 1 != 0)) {
                        k.proof = graphKey(graph);
                    }
                }
            }
        }
        // Whoever makes one again hears of what went wrong here.
        db.told.clearRetainingCapacity();
        for (sides) |*s| s.worker.faults.clearRetainingCapacity();
        return k;
    }

    const zeros: [16]u8 = @splat(0);
    const start = mem.alignForward(usize, @sizeOf(Head), 16);

    fn fresh(a: A, db: *const DB) reads.Reads {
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
    fn crates(k: *const Kept) ![]const portable.Key {
        const out = try k.a.alloc(portable.Key, k.reuse.facts.crates);
        for (out, 0..) |*to, i| {
            to.* = @splat(0);
            mem.writeInt(u32, to[0..4], @intCast(i), .little);
        }
        return out;
    }

    fn read(k: *Kept, bytes: []align(8) const u8, count: usize) !void {
        var numbers: std.AutoHashMapUnmanaged(portable.Key, u11) = .empty;
        for (try k.crates(), 0..) |x, i| try numbers.put(k.a, x, @intCast(i));
        const file = portable.Record.open(
            k.a,
            bytes,
            k.reuse.key,
            k.db.types,
            k.db.symbols,
            &numbers,
        ) catch |err| switch (err) {
            error.OutOfMemory, error.GapTermSpace => |e| return e,
            // A file that cannot be read has nothing.
            error.TornRecord, error.OutOfStep, error.OtherRecord, error.MissingCrate => return,
        };
        const names = file.find(0, .names) orelse return;
        if (names.rest.len % @sizeOf(u128) != 0) return;
        const own = try k.a.alloc(Def, names.rest.len / @sizeOf(u128));
        var at: IdMap(u128, u32) = .empty;
        defer at.deinit(k.backing);
        for (k.reuse.facts.names, 0..) |name, i| try at.put(k.backing, name, @intCast(i));
        for (own, 0..) |*d, i| {
            const name = mem.bytesToValue(u128, names.rest[i * @sizeOf(u128) ..][0..@sizeOf(u128)]);
            d.* = if (at.get(name)) |p| k.db.definitions[k.reuse.facts.below + p] else .none;
        }
        file.own = own;
        for (0..count) |i| if (k.reuse.heldBeside(i)) |name| try k.rows.put(k.a, name, @intCast(i));
        k.file = file;
    }

    /// The old instance of `key`, if it holds. Threads ask at once, each with its side.
    fn take(of: *anyopaque, lane: usize, key: T) A.Error!?record.Keeper.Found {
        const k: *const Kept = @ptrCast(@alignCast(of));
        const side = &k.sides[lane];
        const shared = if (k.shared) |s| s.entries.get(key) else null;
        if (shared) |x| if (x.from == .made) return x;
        const file = k.file orelse return null;
        const i = k.rows.get(try side.name(key) orelse return null) orelse return null;
        // A disk row is numbered in its own graph. Borrow only the decoded
        // code, retaining this program's own validated reads.
        if (shared) |x| return .{ .record = x.record, .from = .{ .held = i } };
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
            .made => try k.sides[0].name(key) orelse return,
        };
        try k.used.append(k.a, .{
            .name = name,
            .key = key,
            .record = r,
            .from = from,
        });
    }

    fn write(k: *Kept, w: *portable.Writer, item: u32, x: *const Used) !bool {
        const code = &x.record.result.code.?;
        const f = &code.function;
        if (f.machine != null) return false;
        const side = &k.sides[0];
        const needs = try w.a.alloc(Wanted, x.record.needs.len);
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
            .summary = k.summaries.get(x.key).?,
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
        var b = w.bytes(w.a);
        try b.one(Written, &row);
        // It names an item that the compiler made up for this run.
        if (w.failed) |err| {
            w.failed = null;
            return if (err == error.OutOfMemory) error.OutOfMemory else false;
        }
        try w.row(item, .instance, &.{ "", b.bytes.items });
        return true;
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
            for (k.used.items) |x| {
                if (!x.key.isLocal()) try s.entries.put(a, x.key, .{ .record = x.record, .from = x.from });
            }
        }
        return k.finishLocal(a);
    }

    /// Promotes shareable records and only the read lanes they depend on into `a`,
    /// so the caller can release the per-program arena `k.a` before the next target.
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
        const local_count = k.sides.len;
        const remapped = try k.a.alloc(?usize, local_count);
        @memset(remapped, null);
        var extra_lanes: ArrayList(*const reads.Reads) = .empty;
        var staged: ArrayList(Staged) = .empty;
        for (k.used.items) |x| {
            if (x.key.isLocal()) continue;
            if (private_crate) |crate| {
                if (k.db.types.get(x.key).fn_def.def.crate == crate) continue;
            }
            const existing = shared.entries.get(x.key);
            if (existing) |old| {
                if (old.from == .made or x.from == .held) continue;
            }
            const copied = if (existing) |old| old.record else try x.record.clone(a);
            const from: From = switch (x.from) {
                .held => |old| .{ .held = old },
                .made => |m| blk: {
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
                },
            };
            try staged.append(k.a, .{ .key = x.key, .found = .{ .record = copied, .from = from } });
        }
        try shared.entries.ensureUnusedCapacity(a, @intCast(staged.items.len));
        try lanes.ensureUnusedCapacity(a, extra_lanes.items.len);
        lanes.appendSliceAssumeCapacity(extra_lanes.items);
        past.lanes = lanes.items;
        for (staged.items) |entry| shared.entries.putAssumeCapacity(entry.key, entry.found);
    }

    /// The parts of the next file, or null where the old one is as good: what it lacks costs less than to write it.
    /// After `finish`.
    pub fn save(k: *Kept, a: A) !?[]const S {
        const lanes = k.lanes.?;
        var made: usize = 0;
        var shared: usize = 0;
        for (k.used.items) |x| {
            if (x.from == .made) {
                made += 1;
                shared += @intFromBool(x.from.made.lane < k.checked.len);
            }
        }
        if (@import("../accel/platform.zig").timing()) {
            std.debug.print("instances {d} made {d} shared {d} lost {d}\n", .{
                k.used.items.len,
                made - shared,
                shared,
                k.lost,
            });
        }
        if (made <= k.lost + k.rows.count() / 8 and
            k.file != null and
            (k.program == null or k.proof != null or k.lost != 0))
        {
            return null;
        }
        k.proof = null;
        var arena: std.heap.ArenaAllocator = .init(k.backing);
        defer arena.deinit();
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
            yes.* = try k.write(&w, @intCast(i), x);
            to.* = .{ .name = x.name, .from = switch (x.from) {
                .held => |old| .{ .held = old },
                .made => |m| .{ .made = .{ .lane = m.lane, .ref = m.ref } },
            } };
        }
        if (k.program) |ref| {
            keep[count] = true;
            list[count] = .{
                .name = k.layoutKey(k.positions),
                .from = .{ .made = .{ .lane = lanes.len - 1, .ref = ref } },
            };
        }
        const written = try arena.allocator().dupe(bool, keep[0..count]);
        const graph = try k.reuse.saveBeside(a, list, keep, lanes, k.workers, k.team) orelse return null;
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

    fn pad(len: usize) usize {
        return mem.alignForward(usize, len, 16) - len;
    }

    pub fn close(k: *Kept) void {
        for (k.sides) |*s| {
            @import("body/stored.zig").release(&s.worker);
            s.arena.deinit();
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
