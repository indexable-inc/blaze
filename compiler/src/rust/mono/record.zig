//! One instance, made once for every program that has the crates it names. A program names functions and data
//! by number, and each program counts its own, so a record holds what it needs by name. `Queue.adopt`
//! gives each need its number in the program, and `link` writes the numbers into a copy of the code.
//!
//! The layer of its name (`ty.Global.layers`) says who can have an instance: every program on that layer. A layer
//! is a database that programs lie on, of this process or from an image, or the `Common` of programs that have
//! some crates of their own in common. An impl of another crate has to name a type or trait of its own, so it
//! answers no question about these. What a program can still choose is who defines a foreign or weak declaration:
//! `Need.demanded` asks the program.
const std = @import("std");
const IdMap = @import("../map.zig").Map;
const ids = @import("../ids.zig");
const ty = @import("../types/ty.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const code = @import("../code/lower.zig");
const constants = code.constants;
const soft = @import("../code/soft.zig");
const mono = @import("mod.zig");
const adapters = @import("dispatch.zig");
const stored = @import("../body/stored.zig");
const cache = @import("../items/mod.zig").cache;
const DB = @import("../items/mod.zig").CrateDatabase;
const Lock = @import("../../fast/sync.zig").Lock;
const Budget = @import("../../fast/budget.zig").Budget;
const choice = @import("effects/chosen.zig");
const work = @import("../../fast/work_pool.zig");
const Row = @import("../effect.zig").Row;
const Reads = @import("../types/reads.zig").Reads;
const Cache = @import("../types/solve/root.zig").Cache;
const Panic = @import("../package/cfg.zig").Panic;
const A = std.mem.Allocator;
const S = []const u8;
const T = ty.Term;
const Queue = mono.Queue;
const End = code.unwind.End;
const ArrayList = std.ArrayList;
const mem = std.mem;
const meta = std.meta;

const Table = struct { source: T, interface: T };
/// As `Locations.at` takes them.
const Place = struct { site: constants.Site, called: bool };

/// What a body asked its queue for, in the order of the questions.
pub const Ask = union(enum) {
    function: T,
    address: T,
    bounds,
    /// By the item that the queue made up for it.
    machine: T,
    table: Table,
    recast: Table,
    routine: soft.Routine,
    static: ids.Def,
    personality,
    @"resume",
    end: End,
    site: Place,
};

pub const Asks = struct {
    a: A,
    list: std.AutoArrayHashMapUnmanaged(Ask, void) = .empty,
    /// The constants that code may address.
    roots: std.AutoArrayHashMapUnmanaged(constants.ImageId, void) = .empty,

    pub fn add(s: *Asks, ask: Ask) !void {
        try s.list.put(s.a, ask, {});
    }
};

/// A thing that a program has to have before it links the record.
pub const Need = union(enum) {
    /// An instance of this layer or a lower one. `key` is what `Dispatch.resolve` found.
    function: Callee,
    /// The program finds out what runs under this name. Code depends on the form alone.
    demanded: struct { callee: Callee, symbol: bool },
    address: struct { key: T, demanded: bool },
    bounds,
    machine: struct { code: ssa.Machine, signature: ty.FnShape },
    table: Table,
    recast: Table,
    virtual_site: T,
    routine: struct { name: soft.Routine, symbol: bool },
    static: struct { def: ids.Def, form: Form },
    personality,
    @"resume",
    end: End,
    site: Place,

    pub const Callee = struct { key: T, signature: ty.FnShape, location: bool };
    pub const Form = union(enum) { own, thread, external, function: T };
};

/// The memory of a constant.
pub const Datum = struct {
    bytes: S,
    alignment: u32,
    undef: @FieldType(constants.Image, "undef"),
    links: []const Link,

    pub const Link = struct { offset: u32, to: Target };
    pub const Target = union(enum) {
        datum: u32,
        function: T,
        table: struct { need: u32, before: u32 },
        /// A static or a caller location.
        need: u32,
    };
};

/// An operand that a program fills in: `aux` of a call or a function's address, else `lhs`.
pub const Site = struct { at: u32, to: union(enum) { need: u32, datum: u32, symbol: S } };

pub const Summary = struct {
    callees: []const T,
    local: Row,
    trusted: Row,
    previous: @import("effects/graph.zig").Previous,
};
pub const Summaries = IdMap(T, ?Summary);

pub const Code = struct {
    summary: ?Summary = null,
    needs: []const Need,
    function: ssa.Function,
    sites: []const Site,
    data: []const Datum,
    /// Needs that the body calls, and its own effects, for the program's effect check.
    calls: []const u32,
    pure: []const u32,
    /// What those calls pass, and what the function does for some of the values that it can get.
    passes: []const choice.Pass,
    ways: []const choice.Way,
    effects: Row,
    /// The language makes the body, so no declaration limits its effects.
    made: bool,
};

pub const Failure = struct {
    err: anyerror,
    step: ?mono.Step,
    text: ?S,
    flow_site: ?constants.Site,
    member: S,
    constant: ids.Def,
    fault: ?cache.Fault,
};

pub const Record = struct {
    needs: []const Need,
    /// The most goals that were open at once while this was made, at `recursion.default`. What the lane knew already
    /// is not in it, so two that are equal can differ here.
    deepest: usize = 0,
    result: union(enum) {
        /// Null where nobody keeps code.
        code: ?Code,
        failed: Failure,
        /// The answer is the program's: it makes this instance itself.
        private,
    },

    pub fn clone(r: *const Record, a: A) A.Error!*const Record {
        const own = try a.create(Record);
        own.* = try copy(a, r.*);
        return own;
    }
};

/// What changes the code of every instance.
pub const Options = struct {
    panic: Panic,
    target: ?ssa.convention.Target,
    code: bool,
    /// `DB.obligations` of the layer. The library's own bodies never have them.
    obligations: bool = false,
    /// Whether the program enables inherited overflow checks (`#[rustc_inherit_overflow_checks]`).
    overflow: bool = false,
    /// Whether the program enables preserved UB checks (`#![rustc_preserve_ub_checks]`).
    ub_checks: bool = false,
};

/// The layer below programs of one process, each with a database of its own. The crates in it keep their numbers as
/// long as it is used, and a program that gives a number to something else has it in its own layer.
pub const Common = struct {
    pub const Numbers = ty.Global.Numbers;
    /// Of every `Common` in the process, so that old ones count until their last program ends.
    budget: *Budget,
    /// Bytes above which programs keep new records to themselves. Terms cannot be refused, but `full` counts them.
    room: usize,
    words: ty.Shared,
    arena: std.heap.ArenaAllocator,
    store: Store = .{},
    /// Programs, and the owner while new programs get this one.
    users: usize = 1,

    /// `budget` counts what `a` gives.
    pub fn create(budget: *Budget, room: usize) !*Common {
        const a = budget.allocator();
        const c = try a.create(Common);
        errdefer a.destroy(c);
        c.* = .{ .budget = budget, .room = room, .words = undefined, .arena = .init(a) };
        try c.words.init(a);
        return c;
    }

    pub fn destroy(c: *Common) void {
        c.words.deinit();
        c.arena.deinit();
        c.budget.allocator().destroy(c);
    }

    /// Whether the next program should start with an empty one: half of the room is for those that run.
    pub fn full(c: *const Common) bool {
        return c.budget.used() > c.room / 2;
    }

    /// Null where `db` cannot share: a crate above the library has language items.
    fn open(db: *DB, options: Options) !?*Variant {
        const c: *Common = @ptrCast(@alignCast(db.common orelse return null));
        if (hasLangs(db, db.base orelse return null)) return null;
        return c.store.variant(null, c, c.arena.allocator(), options);
    }
};

/// A queue's access to the records of one layer.
pub const Source = struct {
    variant: *Variant,
    lane: ?*Lane = null,
    /// Hears what the answers of the lane are made from.
    reads: ?*Reads = null,

    /// By layer. There is none for that of the program itself.
    pub const All = [@typeInfo(@FieldType(ty.Global, "layers")).array.len]?Source;

    /// `options` are those of `db`. `clash`: two crates of the program have one identity, which `TypeId` refuses, so
    /// only the library is shared with a program that has one of them.
    pub fn all(db: *DB, options: Options, clash: bool) !All {
        var out: All = @splat(null);
        var below = db.base;
        while (below) |base| : (below = base.base) {
            const layer = base.types.global.own;
            if (clash and layer != 0) continue;
            var own = options;
            own.obligations = base.obligations;
            if (try Store.open(db, base, own)) |v| out[layer] = .{ .variant = v };
        }
        if (!clash) {
            if (try Common.open(db, options)) |v| {
                out[db.types.global.own - 1] = .{ .variant = v };
            }
        }
        return out;
    }

    pub fn find(s: *Source, queue: *Queue, key: T) !*const Record {
        if (s.variant.find(key)) |known| return known;
        const lane = try s.open(queue);
        // A lane of the library's own database opens a graph of that database, which no job here frees.
        defer if (s.variant.db == null) {
            queue.opened = lane.queue.opened;
        };
        return lane.make(key);
    }

    /// The lane of this source. `queue` is the program's, of which other threads may hold others.
    fn open(s: *Source, queue: *const Queue) !*Lane {
        if (s.lane) |lane| return lane;
        const lane = if (s.variant.db != null) try s.variant.borrow() else lane: {
            const lane = try queue.a.create(Lane);
            try lane.init(s.variant, queue.q.db, queue.q.query_scratch orelse queue.q.db.scratch, queue.a, s.reads);
            break :lane lane;
        };
        lane.queue.forms = queue.forms;
        s.lane = lane;
        return lane;
    }

    pub fn close(s: *Source) void {
        const lane = s.lane orelse return;
        if (s.variant.db != null) s.variant.giveBack(lane) else lane.deinit();
        s.lane = null;
    }
};

/// Where an instance of a program's own crates comes from: a lane of this build, a place among those of the last,
/// a validated donor graph borrowed from an earlier target on the same shelf, or a shared library-prefix seed.
pub const From = union(enum) {
    made: struct { lane: usize, ref: @import("../types/reads.zig").Ref },
    held: u32,
    donor: struct { id: u32, unit: u32 },
    seed: u32,
};

/// Who keeps the instances of a program's own crates from one build to the next: `rust/kept.zig`.
pub const Keeper = struct {
    summaries: *Summaries,
    allocator: A,
    of: *anyopaque,
    /// Lanes of the check and earlier programs precede this program's.
    first_lane: usize,
    /// Whether the program embeds caller positions from its own sources.
    positions: *bool,
    /// By thread, what hears all that its lane reads. `main` is for the program itself.
    lanes: []const *Reads,
    main: *Reads,
    /// One that holds. Threads ask at once.
    take: *const fn (*anyopaque, lane: usize, key: T) A.Error!?Found,
    /// The thread makes `key`, in the open frame.
    begin: *const fn (*anyopaque, lane: usize, key: T) void,
    /// The program links it.
    use: *const fn (*anyopaque, key: T, made: *const Record, from: From) A.Error!void,

    pub const Found = struct { record: *const Record, from: From };
};

/// Makes the instances that a program waits for on many threads, those of its own crates too, before the program
/// numbers them one by one. It asks nobody else for them: what fails here, or is the program's to answer, it makes
/// itself.
pub const Ahead = struct {
    pool: *work.WorkPool,
    queue: *Queue,
    /// The records of the program's own layer, which end with it.
    own: Variant,
    /// By thread.
    threads: []Source.All,
    made: IdMap(T, Made) = .empty,

    /// `from` is set where the program keeps what it makes.
    pub const Made = struct { record: *const Record, from: ?From = null };

    /// Fewer are made sooner than lanes are opened.
    const least = 8;

    /// Null where each reader of a graph is counted and may be the last. One thread does the same as many, because the
    /// records decide the order of the functions in the program.
    pub fn init(queue: *Queue, workers: ?*work.WorkPool) !?Ahead {
        const pool = workers orelse return null;
        const db = queue.q.db;
        if (db.passing) |p| if (p.until == .readers) return null;
        const threads = try queue.a.alloc(Source.All, pool.threadCount());
        for (threads) |*to| {
            for (to, queue.shared) |*own, shared| {
                own.* = if (shared) |s| .{ .variant = s.variant } else null;
            }
        }
        return .{
            .pool = pool,
            .queue = queue,
            .threads = threads,
            .own = .{
                .a = queue.a,
                .db = null,
                .options = .{
                    .panic = queue.panic,
                    .target = queue.out.target,
                    .code = true,
                    .obligations = db.obligations,
                    .overflow = queue.overflow,
                    .ub_checks = queue.ub_checks,
                },
            },
        };
    }

    pub fn close(h: *Ahead) void {
        for (h.threads) |*all| for (all) |*s| if (s.*) |*source| source.close();
    }

    /// Makes what the jobs from `first` on lack.
    pub fn make(h: *Ahead, first: usize) !void {
        const queue = h.queue;
        const own = queue.ts.global.own;
        for (h.threads, 0..) |*all, i| {
            // Any lower layer whose shared store is disabled (e.g., due to lang items or crate identity clashes)
            // falls back to this program's own variant and `Kept` cache instead of serializing on the main thread.
            for (0..own + 1) |layer| {
                if (all[layer] == null) {
                    all[layer] = .{ .variant = &h.own, .reads = if (queue.out.kept) |k| k.lanes[i] else null };
                }
            }
        }
        var keys: ArrayList(T) = .empty;
        defer keys.deinit(queue.scratch);
        for (queue.jobs.items[first..]) |job| {
            if (job.made != .source) continue;
            const s = h.threads[0][ty.layerOf(job.key)] orelse continue;
            if (s.variant.find(job.key) == null) try keys.append(queue.scratch, job.key);
        }
        // One that the program makes itself is not kept.
        if (keys.items.len < if (queue.out.kept == null) least else @as(usize, 1)) return;
        const found = try queue.scratch.alloc(?Made, keys.items.len);
        defer queue.scratch.free(found);
        @memset(found, null);
        const wave: Wave = .{ .ahead = h, .keys = keys.items, .found = found };
        h.pool.parallelForSteal(keys.items.len, &wave, Wave.one);
        for (keys.items, found) |key, record| if (record) |r| try h.made.put(queue.a, key, r);
    }

    const Wave = struct {
        ahead: *Ahead,
        keys: []const T,
        found: []?Made,

        fn one(w: *const Wave, i: usize, worker: *work.WorkerCtx) void {
            const key = w.keys[i];
            const source = &w.ahead.threads[worker.worker_id][ty.layerOf(key)].?;
            const queue = w.ahead.queue;
            const kept = if (source.variant == &w.ahead.own) queue.out.kept else null;
            // The program meets the same reason when it makes this one.
            if (kept) |k| {
                if (k.take(k.of, worker.worker_id, key) catch return) |x| {
                    w.found[i] = .{ .record = x.record, .from = x.from };
                    return;
                }
            }
            const lane = source.open(queue) catch return;
            const k = kept orelse {
                w.found[i] = .{ .record = lane.make(key) catch return };
                return;
            };
            const r = k.lanes[worker.worker_id];
            r.open();
            k.begin(k.of, worker.worker_id, key);
            const made = lane.make(key);
            const from = r.close();
            w.found[i] = .{
                .record = made catch return,
                .from = .{ .made = .{ .lane = k.first_lane + worker.worker_id, .ref = from } },
            };
        }
    };
};

/// Whether a crate above `base` has language items. It then answers for `base` too.
fn hasLangs(db: *const DB, base: *const DB) bool {
    for (db.crates.unkept[base.offsets.len..]) |crate| if (crate.langItems().len != 0) return true;
    return false;
}

/// All records of one layer.
pub const Store = struct {
    pub const unsaved = .{"lock"};
    lock: Lock = .{},
    variants: ArrayList(*Variant) = .empty,

    fn open(db: *const DB, base: *DB, options: Options) !?*Variant {
        if (hasLangs(db, base)) return null;
        base.lock.lock();
        const self: *Store = if (base.instances.store) |p| @ptrCast(@alignCast(p)) else blk: {
            errdefer base.lock.unlock();
            const new = try base.a.create(Store);
            new.* = .{};
            base.instances.store = new;
            break :blk new;
        };
        base.lock.unlock();
        return self.variant(base, null, base.a, options);
    }

    fn variant(self: *Store, db: ?*DB, common: ?*Common, a: A, options: Options) !*Variant {
        self.lock.lock();
        defer self.lock.unlock();
        for (self.variants.items) |v| if (meta.eql(v.options, options)) return v;
        const v = try a.create(Variant);
        v.* = .{ .a = a, .db = db, .common = common, .options = options };
        try self.variants.append(a, v);
        return v;
    }

    /// The records of `db` that this process made. No program above it runs.
    pub fn fresh(db: *const DB) usize {
        const self: *const Store = @ptrCast(@alignCast(db.instances.store orelse return 0));
        var n: usize = 0;
        for (self.variants.items) |v| n += v.fresh.load(.monotonic);
        return n;
    }

    /// No program above `db` runs any more.
    pub fn dismiss(db: *DB) void {
        const self: *Store = @ptrCast(@alignCast(db.instances.store orelse return));
        for (self.variants.items) |v| for (v.idle.items) |lane| lane.deinit();
        db.instances.store = null;
    }
};

pub const Variant = struct {
    pub const unsaved = .{ "common", "lock", "idle", "fresh" };
    /// Holds the records. Every thread allocates here.
    a: A,
    /// The database whose records these are, or null for those of `common` or of one program: see `Ahead`.
    db: ?*DB,
    common: ?*Common = null,
    options: Options,
    lock: Lock = .{},
    idle: ArrayList(*Lane) = .empty,
    /// The records that this process made.
    fresh: std.atomic.Value(u32) = .init(0),
    shards: [64]Shard = @splat(.{}),

    const Shard = struct {
        pub const unsaved = .{"lock"};
        lock: Lock = .{},
        made: IdMap(T, *const Record) = .empty,
    };

    fn shard(v: *Variant, key: T) *Shard {
        return &v.shards[std.hash.int(@backingInt(key)) % v.shards.len];
    }

    pub fn find(v: *Variant, key: T) ?*const Record {
        const s = v.shard(key);
        s.lock.lock();
        defer s.lock.unlock();
        return s.made.get(key);
    }

    /// Keeps a copy of `record`. Nobody waits for one that another makes: the first stays, and both are the same.
    /// Without room the copy is in `own_a`, the memory of the program.
    fn publish(v: *Variant, key: T, record: *const Record, own_a: A) !*const Record {
        const known = v.find(key) orelse new: {
            const kept = if (v.common) |c| c.budget.used() < c.room else true;
            const a = if (kept) v.a else own_a;
            const own = try a.create(Record);
            own.* = try copy(a, record.*);
            if (!kept) return own;
            const s = v.shard(key);
            s.lock.lock();
            defer s.lock.unlock();
            const slot = try s.made.getOrPut(v.a, key);
            if (!slot.found_existing) {
                slot.value_ptr.* = own;
                _ = v.fresh.fetchAdd(1, .monotonic);
                // The image of the layer lacks it.
                if (v.db) |db| _ = db.memo.bodies.fetchAdd(1, .monotonic);
            }
            break :new slot.value_ptr.*;
        };
        if (std.debug.runtime_safety) {
            std.debug.assert(known.result == .private or
                record.result == .private or
                (deep(known.needs, record.needs) and deep(known.result, record.result)));
        }
        return known;
    }

    fn borrow(v: *Variant) !*Lane {
        const db = v.db.?;
        {
            v.lock.lock();
            defer v.lock.unlock();
            if (v.idle.pop()) |lane| return lane;
        }
        const lane = try db.a.create(Lane);
        try lane.init(v, db, db.scratch, db.a, null);
        return lane;
    }

    fn giveBack(v: *Variant, lane: *Lane) void {
        v.lock.lock();
        defer v.lock.unlock();
        // Without room its records stay, and nobody uses it again.
        v.idle.append(v.a, lane) catch {};
    }
};

/// Makes records. It is a program without a root. For a layer with a database it has only the crates of that, and
/// serves many programs. For `Common` it runs on the database of the one program that made it.
pub const Lane = struct {
    variant: *Variant,
    /// The memory of the program whose lane this is, for records that nobody else gets.
    keep: A,
    arena: std.heap.ArenaAllocator,
    scratch: std.heap.ArenaAllocator,
    worker: DB.Worker,
    out: mono.Product,
    local: ty.Types.Local,
    queue: Queue,
    asks: Asks,

    fn init(l: *Lane, v: *Variant, db: *DB, backing: A, keep: A, hears: ?*Reads) !void {
        l.variant = v;
        l.keep = keep;
        // `keep` can be an arena, which would hold what these give back.
        l.arena = .init(backing);
        l.scratch = .init(backing);
        l.worker = db.worker(db.a, try db.memo.join());
        l.worker.query_scratch = backing;
        l.worker.reads = hears;
        l.worker.program_limit = @import("../recursion.zig").default;
        try l.start();
    }

    /// Bytes after which a lane forgets the instances it met. What it made is in the store.
    const most = 128 << 20;

    fn start(l: *Lane) !void {
        const v = l.variant;
        l.out = .{ .target = v.options.target };
        l.out.module.word = l.worker.types.global.word;
        const a = l.arena.allocator();
        try l.local.init(a);
        l.asks = .{ .a = a };
        l.queue = .{
            .layout = .{ .arena = a, .types = l.worker.types, .items = &l.worker },
            .a = a,
            .scratch = l.scratch.allocator(),
            .q = &l.worker,
            .out = &l.out,
            .c = try .init(&l.worker, .symbol),
            .tupled = try l.worker.symbol("rust-call"),
            .ts = .{ .global = l.worker.types.global, .local = &l.local },
            .pool = .{ .allocator = a, .module = &l.out.module, .traced = true },
            .panic = v.options.panic,
            .overflow = v.options.overflow,
            .ub_checks = v.options.ub_checks,
        };
        if (l.worker.reads != null) {
            for ([_]*Cache{ &l.queue.solve_cache, &l.queue.proof_cache }) |c| {
                c.sources = try .create(a, .small);
            }
        }
        l.queue.attach();
        // One that no assembler reads defines nothing. What it would have defined is then `demanded` in another form.
        try l.queue.assemblies(null, true);
        l.worker.faults.clearRetainingCapacity();
    }

    fn deinit(l: *Lane) void {
        stored.release(&l.worker);
        l.scratch.deinit();
        l.arena.deinit();
    }

    /// The record of `key`, an instance of the layer.
    pub fn make(l: *Lane, key: T) anyerror!*const Record {
        const queue = &l.queue;
        const q = &l.worker;
        _ = l.scratch.reset(.{ .retain_with_limit = @import("../../fast/arena.zig").scratch_kept });
        if (l.arena.queryCapacity() > if (l.variant.common) |c| @min(c.room, most) else most) {
            _ = l.arena.reset(.free_all);
            try l.start();
        }
        l.asks.list.clearRetainingCapacity();
        l.asks.roots.clearRetainingCapacity();
        q.faults.clearRetainingCapacity();
        q.deepest = 0;
        l.out.fault = null;
        l.out.flow_site = null;
        l.out.step = null;
        l.out.member = "";
        l.out.constant = ids.Def.none;
        queue.outside = false;
        queue.opened = null;
        var made: ?struct { id: u32, function: ssa.Function } = null;
        const failure: ?anyerror = blk: {
            queue.demand(key, 1) catch |err| break :blk err;
            const id = queue.ids.get(key).?.id;
            if (queue.jobs.items[id].key != key) {
                queue.outside = true;
                break :blk null;
            }
            queue.asks = &l.asks;
            defer queue.asks = null;
            queue.done(id);
            queue.prepare(id) catch |err| break :blk err;
            if (queue.outside) break :blk null;
            made = .{ .id = id, .function = queue.lower(id, l.scratch.allocator()) catch |err| break :blk err };
            if (queue.forms) |all| {
                all.note(
                    l.scratch.allocator(),
                    queue.ts,
                    &queue.records,
                    queue.workOf(id).body,
                    &made.?.function,
                ) catch |err| break :blk err;
            }
            break :blk null;
        };
        if (failure) |err| if (err == error.OutOfMemory) return error.OutOfMemory;
        var w: Writer = .{ .a = l.scratch.allocator(), .queue = queue };
        var record: Record = if (queue.outside) private else blk: {
            w.collect(&l.asks) catch |err| if (err == error.OutsideRecord) break :blk private else return err;
            if (failure) |err| break :blk .{ .needs = w.needs.items, .result = .{ .failed = .{
                .err = err,
                .step = l.out.step,
                .text = l.out.fault,
                .flow_site = l.out.flow_site,
                .member = l.out.member,
                .constant = l.out.constant,
                .fault = q.behind(err),
            } } };
            const done = made.?;
            if (!l.variant.options.code) break :blk .{ .needs = w.needs.items, .result = .{ .code = null } };
            const written = w.code(done.id, done.function) catch |err|
                if (err == error.OutsideRecord) break :blk private else return err;
            break :blk .{ .needs = w.needs.items, .result = .{ .code = written } };
        };
        record.deepest = q.deepest;
        // An impl for a type that is refused could be one for any type. So a program can fail because of a crate that
        // the next one lacks, and nothing in the record names it.
        const own = l.variant.db == null and
            (record.result == .failed or (l.variant.common != null and !reaches(l.queue.ts.global, record)));
        return l.variant.publish(key, if (own) &private else &record, l.keep);
    }

    const private: Record = .{ .needs = &.{}, .result = .private };
};

/// Turns the numbers of a lane into names.
const Writer = struct {
    a: A,
    queue: *Queue,
    needs: ArrayList(Need) = .empty,
    /// The need behind each number that the lane gave out.
    functions: IdMap(u32, u32) = .empty,
    foreign: IdMap(u32, u32) = .empty,
    keys: IdMap(T, void) = .empty,
    addresses: IdMap(T, void) = .empty,
    pure_constants: ArrayList(T) = .empty,
    tables: IdMap(u32, u32) = .empty,
    virtual_sites: IdMap(u32, u32) = .empty,
    /// Images that have a name of their own.
    named: IdMap(constants.ImageId, u32) = .empty,
    data: ArrayList(Datum) = .empty,
    known: IdMap(constants.ImageId, u32) = .empty,

    fn need(w: *Writer, n: Need) !u32 {
        try w.needs.append(w.a, n);
        return @intCast(w.needs.items.len - 1);
    }

    fn collect(w: *Writer, asks: *const Asks) !void {
        const queue = w.queue;
        for (asks.list.keys()) |ask| switch (ask) {
            .function => |key| _ = try w.function(key),
            .address => |key| try w.address(key),
            .bounds => {
                const at = try w.need(.bounds);
                try w.functions.put(w.a, queue.ids.get(try adapters.boundsKey(queue)).?.id, at);
            },
            .machine => |key| {
                const instance = queue.ids.get(key).?;
                const m = queue.howOf(queue.jobs.items[instance.id]).machine.?;
                // Its references are numbers of the lane.
                if (m.refs.len != 0) return error.OutsideRecord;
                try w.functions.put(
                    w.a,
                    instance.id,
                    try w.need(.{ .machine = .{ .code = m.*, .signature = instance.signature } }),
                );
            },
            .table => |t| try w.table(t),
            .recast => |t| _ = try w.need(.{ .recast = t }),
            .routine => |name| {
                const instance = queue.routines.get(name) orelse continue;
                const at = try w.need(.{ .routine = .{ .name = name, .symbol = instance.symbol() != null } });
                if (instance.symbol() == null) try w.functions.put(w.a, instance.id, at);
            },
            .static => |d| try w.static(d),
            .personality => _ = try w.need(.personality),
            .@"resume" => _ = try w.need(.@"resume"),
            .end => |end| {
                const at = try w.need(.{ .end = end });
                const key = queue.unwinding.ends.get(end) orelse continue;
                const instance = queue.ids.get(key).?;
                if (instance.symbol() != null) return error.OutsideRecord;
                try w.functions.put(w.a, instance.id, at);
            },
            .site => |site| {
                const image = queue.pool.locations.get(site.site) orelse continue;
                const slot = try w.named.getOrPut(w.a, image);
                if (!slot.found_existing) slot.value_ptr.* = try w.need(.{ .site = site });
            },
        };
        var seen: std.AutoArrayHashMapUnmanaged(constants.ImageId, void) = .empty;
        for (asks.roots.keys()) |id| try seen.put(w.a, id, {});
        var i: usize = 0;
        while (i < seen.count()) : (i += 1) {
            const id = seen.keys()[i];
            const image = queue.pool.image(id);
            if (image.function()) |key| {
                _ = try w.function(key);
                // A scalar pointer becomes an SSA address, with no datum to replay.
                try w.address(key);
                if (queue.pool.pure.contains(id)) try w.pure_constants.append(w.a, key);
            } else if (queue.pool.view(image)) |view| {
                try w.table(.{ .source = view.table.key.source, .interface = view.table.key.interface });
            } else if (queue.pool.owners.get(id)) |d| {
                if (!w.named.contains(id)) try w.static(d);
            } else for (image.pointers) |p| try seen.put(w.a, p.target, {});
        }
    }

    fn function(w: *Writer, key: T) !void {
        const queue = w.queue;
        if ((try w.keys.getOrPut(w.a, key)).found_existing) return;
        // An object finds these in its vtable.
        if (queue.dispatch.vtables.methods.contains(key)) {
            if (queue.dispatch.vtables.siteOf(key)) |site_id| {
                const slot = try w.virtual_sites.getOrPut(w.a, site_id);
                if (!slot.found_existing) slot.value_ptr.* = try w.need(.{ .virtual_site = key });
            }
            return;
        }
        // `prepare` failed at this one.
        const instance = queue.ids.get(key) orelse return;
        const chosen = try declared(queue, key);
        const plain = instance.symbol() == null and !chosen and queue.jobs.items[instance.id].made == .source;
        if (!plain) {
            const at = try w.need(.{ .demanded = .{
                .callee = .{ .key = key, .signature = instance.signature, .location = instance.location() },
                .symbol = instance.symbol() != null,
            } });
            return (if (instance.symbol() != null) &w.foreign else &w.functions).put(w.a, instance.id, at);
        }
        const own = queue.jobs.items[instance.id].key;
        if (own != key and (try w.keys.getOrPut(w.a, own)).found_existing) return;
        try w.functions.put(
            w.a,
            instance.id,
            try w.need(.{ .function = .{
                .key = own,
                .signature = instance.signature,
                .location = instance.location(),
            } }),
        );
    }

    fn address(w: *Writer, key: T) !void {
        const queue = w.queue;
        const instance = queue.ids.get(key) orelse return;
        if (instance.symbol() != null) return;
        const chosen = queue.dispatch.vtables.methods.contains(key) or
            try declared(queue, key) or
            queue.jobs.items[instance.id].made != .source;
        const own = if (chosen) key else queue.jobs.items[instance.id].key;
        if ((try w.addresses.getOrPut(w.a, own)).found_existing) return;
        const at = try w.need(.{ .address = .{ .key = own, .demanded = chosen } });
        const slot = try w.functions.getOrPut(w.a, instance.pointer() catch return);
        if (!slot.found_existing) slot.value_ptr.* = at;
    }

    fn table(w: *Writer, t: Table) !void {
        const found = w.queue.dispatch.vtables.tables.get(.{ .source = t.source, .interface = t.interface }) orelse
            return;
        const slot = try w.tables.getOrPut(w.a, found.offset - found.before);
        if (!slot.found_existing) slot.value_ptr.* = try w.need(.{ .table = t });
    }

    fn static(w: *Writer, d: ids.Def) !void {
        const pool = &w.queue.pool;
        const form: Need.Form = switch (pool.standing(d) orelse return) {
            .thread => {
                _ = try w.need(.{ .static = .{ .def = d, .form = .thread } });
                return;
            },
            .external => .external,
            .own => .own,
            .function => |key| form: {
                try w.function(key);
                try w.address(key);
                break :form .{ .function = key };
            },
        };
        const id = pool.statics.get(d).?;
        if (w.named.contains(id)) return;
        try w.named.put(w.a, id, try w.need(.{ .static = .{ .def = d, .form = form } }));
    }

    fn datum(w: *Writer, id: constants.ImageId) anyerror!u32 {
        if (w.known.get(id)) |at| return at;
        const image = w.queue.pool.image(id);
        // Memory that something may write to is one object, so it cannot be copied.
        if (image.writable or image.static or image.state == .missing) return error.OutsideRecord;
        const links = try w.a.alloc(Datum.Link, image.pointers.len);
        for (image.pointers, links) |p, *to| to.* = .{ .offset = p.offset, .to = try w.target(p.target) };
        const at: u32 = @intCast(w.data.items.len);
        try w.data.append(w.a, .{
            .bytes = image.bytes,
            .alignment = image.alignment,
            .undef = image.undef,
            .links = links,
        });
        try w.known.put(w.a, id, at);
        return at;
    }

    fn target(w: *Writer, id: constants.ImageId) !Datum.Target {
        const image = w.queue.pool.image(id);
        if (image.function()) |key| return .{ .function = key };
        if (w.queue.pool.view(image)) |view| {
            return .{ .table = .{
                .need = w.tables.get(view.table.offset - view.table.before) orelse return error.InvalidRecord,
                .before = view.before,
            } };
        }
        if (w.named.get(id)) |at| return .{ .need = at };
        return .{ .datum = try w.datum(id) };
    }

    fn targets(w: *Writer, indices: []const u32) ![]const u32 {
        const edges = try w.a.alloc(u32, indices.len);
        const jobs: u32 = @intCast(w.queue.jobs.items.len);
        for (indices, edges) |e, *to| {
            to.* = (if (e >= jobs) w.foreign.get(e - jobs) else w.functions.get(e)) orelse return error.InvalidRecord;
        }
        return edges;
    }

    fn code(w: *Writer, id: u32, made: ssa.Function) !Code {
        const queue = w.queue;
        var f = made;
        try mono.retain(w.a, &f);
        const symbols = queue.out.module.extern_syms.items;
        var sites: ArrayList(Site) = .empty;
        for (f.insts.items(.op), f.insts.items(.lhs), f.insts.items(.aux), 0..) |op, *lhs, *aux, i| {
            const operand = switch (op) {
                .call, .fn_ptr => aux,
                .load32 => if (aux.* != ssa.NONE) aux else continue,
                .str_ptr, .global_addr, .extern_addr, .thread_addr => lhs,
                else => continue,
            };
            const n = operand.*;
            operand.* = 0;
            try sites.append(w.a, .{ .at = @intCast(i), .to = switch (op) {
                .call, .fn_ptr => .{ .need = w.functions.get(n) orelse return error.InvalidRecord },
                .load32 => .{ .need = w.virtual_sites.get(n) orelse return error.InvalidRecord },
                .extern_addr => .{ .symbol = symbols[n] },
                .thread_addr => .{ .need = for (w.needs.items, 0..) |x, at| {
                    if (x == .static and
                        x.static.form == .thread and
                        queue.pool.threads.get(x.static.def).?.number == n)
                    {
                        break @intCast(at);
                    }
                } else return error.InvalidRecord },
                .str_ptr, .global_addr => if (op == .str_ptr and w.tables.contains(n))
                    .{ .need = w.tables.get(n).? }
                else switch (try w.target(queue.pool.homes.get(.{
                    .offset = n,
                    .global = @intFromBool(op == .global_addr),
                }) orelse return error.InvalidRecord)) {
                    .datum => |at| .{ .datum = at },
                    .need => |at| .{ .need = at },
                    .function, .table => return error.InvalidRecord,
                },
                else => unreachable,
            } });
        }
        const own = try @import("effects/mod.zig").own(queue, id, w.pure_constants.items);
        const ways = try w.a.dupe(choice.Way, own.function.ways);
        for (ways) |*way| {
            way.calls = try w.targets(way.calls);
            way.passes = try w.a.dupe(choice.Pass, way.passes);
        }
        return .{
            .needs = w.needs.items,
            .function = f,
            .sites = sites.items,
            .data = w.data.items,
            .calls = try w.targets(own.edges),
            .pure = try w.targets(own.pure),
            .passes = try w.a.dupe(choice.Pass, own.function.passes),
            .ways = ways,
            .effects = own.bits,
            .made = queue.made.contains(queue.jobs.items[id].key),
        };
    }
};

/// Whether a record of `Common` names what every program there has. By the orphan rules it does, unless the program's
/// own crate changes the answer, and then the record is the program's.
fn reaches(global: *const ty.Global, x: anytype) bool {
    const V = @TypeOf(x);
    if (V == T) return ty.layerOf(x) != global.own;
    if (V == ids.Def) return global.layerOfDef(x) != global.own;
    if (V == ssa.Function) return true;
    switch (@typeInfo(V)) {
        .pointer => |p| if (p.size == .slice) {
            if (p.child != u8) for (x) |y| if (!reaches(global, y)) return false;
            return true;
        } else return reaches(global, x.*),
        .optional => return if (x) |y| reaches(global, y) else true,
        .@"union" => switch (x) {
            inline else => |y| return reaches(global, y),
        },
        .@"struct" => |s| {
            if (s.layout != .@"packed") {
                inline for (comptime meta.fieldNames(V)) |name| if (!reaches(global, @field(x, name))) return false;
            }
            return true;
        },
        .array => {
            for (x) |y| if (!reaches(global, y)) return false;
            return true;
        },
        else => return true,
    }
}

/// Whether the program says what runs under this name: a foreign declaration, or a definition that gives way.
fn declared(queue: *Queue, key: T) !bool {
    const d = queue.ts.get(key).fn_def.def;
    if (d.isMade() or queue.q.kind(d) != .fn_ or queue.q.node(d) != .item_fn) return false;
    return queue.q.node(d).item_fn.body == .none or adapters.linkage(queue.q, d) != .external;
}

/// The code with the numbers of a program, one for each site.
pub fn link(a: A, c: *const Code, numbers: []const u32) !ssa.Function {
    var f = c.function;
    try mono.retain(a, &f);
    const ops = f.insts.items(.op);
    for (c.sites, numbers) |site, n| switch (ops[site.at]) {
        .call, .fn_ptr, .load32 => f.insts.items(.aux)[site.at] = n,
        else => f.insts.items(.lhs)[site.at] = n,
    };
    return f;
}

/// Equal in content, whatever memory holds it.
pub fn deep(x: anytype, y: @TypeOf(x)) bool {
    const V = @TypeOf(x);
    if (V == ssa.Function) {
        inline for (comptime meta.fieldNames(V)) |name| {
            if (comptime !mem.eql(u8, name, "insts") and
                !mem.eql(u8, name, "blocks") and
                !mem.eql(u8, name, "block_preds") and
                !mem.eql(u8, name, "phi_incomings") and
                !mem.eql(u8, name, "call_args"))
            {
                if (!deep(@field(x, name), @field(y, name))) return false;
            } else if (comptime !mem.eql(u8, name, "insts")) {
                if (!deep(@field(x, name).items, @field(y, name).items)) return false;
            }
        }
        const p = x.insts.slice();
        const q = y.insts.slice();
        inline for (.{ .op, .ty, .lhs, .rhs, .aux }) |field| {
            if (!mem.eql(@FieldType(ssa.Inst, @tagName(field)), p.items(field), q.items(field))) return false;
        }
        return true;
    }
    switch (@typeInfo(V)) {
        .pointer => |p| if (p.size == .slice) {
            if (x.len != y.len) return false;
            for (x, y) |m, n| if (!deep(m, n)) return false;
            return true;
        } else return x == y or deep(x.*, y.*),
        .optional => return if (x) |m| if (y) |n| deep(m, n) else false else y == null,
        .@"union" => {
            if (meta.activeTag(x) != meta.activeTag(y)) return false;
            switch (x) {
                inline else => |m, tag| return deep(m, @field(y, @tagName(tag))),
            }
        },
        .@"struct" => |s| {
            if (s.layout == .@"packed") return x == y;
            inline for (comptime meta.fieldNames(V)) |name| if (!deep(@field(x, name), @field(y, name))) return false;
            return true;
        },
        .array => {
            for (x, y) |m, n| if (!deep(m, n)) return false;
            return true;
        },
        .void => return true,
        else => return x == y,
    }
}

/// `x` with all that it points at in memory of `a`.
fn copy(a: A, x: anytype) A.Error!@TypeOf(x) {
    const V = @TypeOf(x);
    if (V == ssa.Function) {
        var f = x;
        try mono.retain(a, &f);
        f.name = try a.dupe(u8, f.name);
        f.machine = try copy(a, f.machine);
        return f;
    }
    switch (@typeInfo(V)) {
        .pointer => |p| {
            const own = if (p.size == .slice) try a.alloc(p.child, x.len) else try a.create(p.child);
            if (p.size == .slice) {
                for (x, own) |from, *to| to.* = try copy(a, from);
            } else own.* = try copy(a, x.*);
            return own;
        },
        .optional => return if (x) |v| try copy(a, v) else null,
        .@"union" => switch (x) {
            inline else => |v, tag| return @unionInit(V, @tagName(tag), try copy(a, v)),
        },
        .@"struct" => |s| {
            if (s.layout == .@"packed") return x;
            var own: V = x;
            inline for (comptime meta.fieldNames(V)) |name| {
                if (comptime @typeInfo(@FieldType(V, name)) != .error_set) {
                    @field(own, name) = try copy(a, @field(x, name));
                }
            }
            return own;
        },
        .array => {
            var own = x;
            for (&own) |*v| v.* = try copy(a, v.*);
            return own;
        },
        else => return x,
    }
}
