const std = @import("std");
const IdMap = @import("../map.zig").Map;
const ids = @import("../ids.zig");
const defs = @import("../names/defs.zig");
const tree = @import("../syntax/tree.zig");
const error_set = @import("error_set.zig");
const ty = @import("../types/ty.zig");
const Symbols = @import("../symbols.zig").Symbols;
pub const query = @import("../types/query.zig");
const idx = @import("index.zig");
const Def = ids.Def;
const State = @import("../state.zig").State;
const Lock = @import("../../fast/sync.zig").Lock;
const A = std.mem.Allocator;
const Error = query.Error;
pub const check = @import("check.zig");
const portable = @import("../types/portable.zig");
const Asked = @import("../types/asked.zig").Asked;
pub const cache = @import("../types/cache.zig");
const reads_mod = @import("../types/reads.zig");
const Reads = reads_mod.Reads;
const Keeps = reads_mod.Keeps;
const Memo = @import("../types/solve/root.zig").Cache;
const data = @import("data.zig");
const outlives = @import("outlives.zig");
const ArrayList = std.ArrayList;
const atomic = std.atomic;
const assert = std.debug.assert;

/// The database over real crates; small tests bring a crate of their own.
/// A definition's number leaves the crate this many.
pub const most_crates = @backingInt(ids.Crate.made);
pub const Fault = cache.Fault;
/// After the topics of the cache, for `Reads`: the type that a use gives a constant argument.
pub const expected_topic = cache.Table.width;
pub const CrateDatabase = Database(@import("../names/crate.zig").Crate);

pub fn Database(comptime Names: type) type {
    return struct {
        const DB = @This();
        const keeps: Keeps = .{
            // `index` keeps the shape of an impl's header, `instances` what code generation made, and no check asks for
            // that.
            .recorded = &.{ "memo", "expected", "index", "base" },
            // Bodies that earlier programs checked. `body/stored.zig` does not look there while reads are recorded.
            .unkept = &.{"records"},
            // From the names, before the first question.
            .nothing = &.{
                "a",           "scratch",      "shared", "idle",        "instances", "common",
                "told",        "replays",      "lock",   "crates",      "symbols",   "types",
                "definitions", "offsets",      "checks", "places",      "langs",     "teardowns",
                "reverse",     "indexed",      "above",  "obligations", "quotes",    "passing",
                "asked",       "session_body",
            },
        };
        comptime {
            keeps.names(DB);
        }
        a: A,
        /// Backs what workers for programs above use while they compute.
        scratch: A,
        /// What this program is built on: the library, or its dependencies, which lie on the library. It answers what
        /// is asked about its crates and those below.
        base: ?*DB = null,
        /// Of dependencies: programs above ask it, so it keeps with an answer all faults that were met, like the
        /// library.
        shared: bool = false,
        /// Workers that no program above uses now.
        idle: ArrayList(*Worker) = .empty,
        /// The records of instances that programs above share.
        instances: Instances = .{},
        /// The layer between `base` and this program, if one has no database: see `mono/record.zig`.
        common: ?*anyopaque = null,
        /// The library's faults that this program has reported. Under `lock`, as is `idle`.
        told: IdMap(Told, void) = .empty,
        /// Whoever reads an answer that was refused reports its faults, whoever asked for it first, as for the
        /// library's.
        replays: bool = false,
        lock: Lock = .{},
        /// By crate, the files with the bodies and graphs that earlier programs made: see `project/bodies.zig`.
        records: []const portable.Records = &.{},
        /// Of the stages above, for those files. Under `lock`.
        asked: Asked = .{},
        /// Null where every body and graph stays, as an image needs it.
        passing: ?Passing = null,
        crates: reads_mod.Crates(Names),
        symbols: *Symbols,
        types: ty.Types,
        /// By place. `none` where a crate has room for one that an edit adds, or an edit took one away.
        definitions: []Def,
        offsets: []usize,
        /// Of this database's own definitions, like `expected` and `checks`.
        memo: cache.Table,
        expected: []atomic.Value(u32),
        /// How often each body was checked, for tests.
        checks: if (@import("builtin").is_test) []atomic.Value(u32) else void,
        places: IdMap(struct { crate: u32, place: defs.Place }, Def) = .empty,
        langs: std.EnumArray(query.LangItem, ?Def) = .initFill(null),
        /// The traits with `#[blaze::drop_with]`. A program can hold a package twice, as the test build of one
        /// does whose tests use a package above it. Each copy ends its own values by its own trait.
        teardowns: ArrayList(Def) = .empty,
        reverse: IdMap(Def, query.LangItem) = .empty,
        index: idx.Index = .{},
        indexed: bool = false,
        /// Only the session driver sets this, before any graph query.
        session_body: Def = Def.none,
        above: ?*const Above,
        /// Off in a program without linear types, which then pays nothing for them.
        obligations: bool = false,
        /// Off in a program without `blaze_code_of`, which then keeps no closure's body for its instances.
        quotes: bool = false,

        /// Whoever maps an image sets `scratch` and `above`.
        pub const unsaved = .{ "base", "common", "idle", "told", "lock", "above", "records", "passing" };
        /// Memory for what goes before the database does. All threads use it.
        pub const Passing = struct {
            until: union(enum) {
                /// Each checked body until the last of its readers has left, and each graph that one instance has until
                /// that instance is made: see `Reader` in `body/stored.zig` and `Stored.passed` in `flow/stored.zig`.
                readers: Readers,
                /// Checked bodies and graphs until a file has them: see `Bodies.settle` in `project/bodies.zig`. Each
                /// crate has a file and memory of its own.
                file: []std.heap.ArenaAllocator,
            },

            /// What bytes wait for. A piece that waits keeps the memory around it, so each kind lies apart.
            pub const Wait = enum {
                /// The graph of the body.
                graph,
                /// The one instance of the graph.
                instance,
                /// The last instances of the program.
                end,
            };
            pub const Memory = struct {
                parts: std.EnumArray(Wait, @import("../../fast/passing.zig")),

                pub fn init(child: A) Memory {
                    return .{ .parts = .initFill(.init(child)) };
                }

                /// What no reader came for goes with it.
                pub fn deinit(m: *Memory) void {
                    for (&m.parts.values) |*part| part.deinit();
                }

                pub fn of(m: *Memory, wait: Wait) A {
                    return m.parts.getPtr(wait).allocator();
                }
            };
            pub const Readers = struct {
                memory: *Memory,
                /// By crate, whether `check.body` goes through its bodies.
                judged: []const bool,
                /// How many programs are still to be made of these graphs. `mono.fromDatabase` counts down.
                programs: u32,

                /// Frees bytes of any kind.
                pub fn free(r: Readers, bytes: []const u8) void {
                    r.memory.of(.graph).free(bytes);
                }
            };

            /// The memory for what belongs to `d`.
            pub fn of(p: Passing, d: Def, wait: Wait) A {
                return switch (p.until) {
                    .readers => |r| r.memory.of(wait),
                    .file => |crates_| crates_[d.crate].allocator(),
                };
            }

            /// Whether nobody reads a graph after the program that is made now.
            pub fn last(p: Passing) bool {
                return p.until == .readers and p.until.readers.programs == 1;
            }
        };
        /// `mono/record.zig` gives them their type.
        pub const Instances = struct {
            store: ?*anyopaque = null,

            /// `w.above` knows the type.
            pub fn imaged(self: *const Instances, w: anytype, at: usize) @TypeOf(w.*).Error!void {
                if (self.store) |x| w.point(at + @offsetOf(Instances, "store"), try w.above.instances(w, x));
            }
        };
        const Told = struct { def: u64, state: State, reason: ids.Symbol, from: u64 };

        /// `counts` are how many places each crate has.
        pub fn init(
            a: A,
            symbols: *Symbols,
            global: *ty.Global,
            crates: []const *const Names,
            counts: []const usize,
            lanes: u32,
            above: ?*const Above,
        ) !DB {
            return initWithBase(a, a, symbols, global, crates, counts, lanes, null, above);
        }

        /// With a base, `a` and `scratch` of the base serve threads of every program on it, until the last ends.
        pub fn initWithBase(
            a: A,
            scratch: A,
            symbols: *Symbols,
            global: *ty.Global,
            crates: []const *const Names,
            counts: []const usize,
            lanes: u32,
            base: ?*DB,
            above: ?*const Above,
        ) !DB {
            if (base) |b| {
                if (!b.indexed or
                    (if (b.base) |x| x.base != null or !b.shared else false) or
                    b.symbols != symbols or
                    b.offsets.len > crates.len or
                    !std.mem.eql(*const Names, b.crates.unkept, crates[0..b.offsets.len]))
                {
                    return error.InvalidLibraryIndex;
                }
            }
            const offsets = try a.alloc(usize, counts.len);
            var total: usize = 0;
            for (counts, 0..) |n, i| {
                offsets[i] = total;
                if (n > 1 << 21 or i >= most_crates) return error.TooManyDefinitions;
                total += n;
            }
            const own = total - if (base) |b| b.definitions.len else 0;
            const expected = try a.alloc(atomic.Value(u32), own);
            @memset(expected, .init(@backingInt(ty.Term.err)));
            const checks = if (@import("builtin").is_test) try a.alloc(atomic.Value(u32), own) else {};
            if (@import("builtin").is_test) @memset(checks, .init(0));
            var db: DB = .{
                .a = a,
                .scratch = scratch,
                .above = above,
                .expected = expected,
                .checks = checks,
                .crates = .{ .unkept = try a.dupe(*const Names, crates) },
                .symbols = symbols,
                .types = .{ .global = global },
                .definitions = try a.alloc(Def, total),
                .offsets = offsets,
                .memo = try .init(a, own, lanes),
            };
            if (base) |b| {
                db.base = b;
                db.index.base = &b.index;
                for (b.crates.unkept, 0..) |_, i| {
                    const end = if (i + 1 < b.offsets.len) b.offsets[i + 1] else b.definitions.len;
                    if (counts[i] != end - b.offsets[i]) return error.InvalidLibraryIndex;
                }
                @memcpy(db.definitions[0..b.definitions.len], b.definitions);
            }
            for (crates, counts, 0..) |cr, n, i| {
                if (@hasField(Names, "obligations") and cr.obligations) db.obligations = true;
                if (@hasField(Names, "quotes") and cr.quotes) db.quotes = true;
                if (base == null or i >= base.?.offsets.len) {
                    for (0..n) |j| {
                        if (j >= cr.count()) {
                            db.definitions[offsets[i] + j] = .none;
                            continue;
                        }
                        const d = try Def.init(@fromBackingInt(@as(u32, @intCast(i))), @intCast(j));
                        db.definitions[offsets[i] + j] = d;
                        const r = cr.row(d);
                        // The future of an `async fn` has the place of the function, which comes first.
                        if (r.kind != .constructor) {
                            _ = try db.places.getOrPutValue(a, .{ .crate = d.crate, .place = r.place }, d);
                        }
                    }
                }
                for (cr.langItems()) |entry| {
                    const lang_item = std.meta.stringToEnum(query.LangItem, symbols.get(entry.name)) orelse continue;
                    // A foreign declaration requires this hook. Only its provider defines it.
                    const parent = cr.column(entry.def, .parent);
                    if (parent != Def.none and cr.column(parent, .kind) == .foreign_mod) continue;
                    if (lang_item == .drop_with) {
                        try db.teardowns.append(a, entry.def);
                        try db.reverse.put(a, entry.def, lang_item);
                        continue;
                    }
                    if (db.langs.get(lang_item) != null) return error.DuplicateLanguageItem;
                    db.langs.set(lang_item, entry.def);
                    try db.reverse.put(a, entry.def, lang_item);
                }
            }
            return db;
        }

        /// How many places the crate has.
        pub fn room(db: *const DB, crate: u32) usize {
            const end = if (crate + 1 < db.offsets.len) db.offsets[crate + 1] else db.definitions.len;
            return end - db.offsets[crate];
        }

        pub fn worker(db: *DB, a: A, lane: u32) Worker {
            return .{ .db = db, .a = a, .types = db.types, .lane = lane, .current = @fromBackingInt(0) };
        }

        /// The database below that the crate of `d` belongs to, or this one.
        pub fn homeOf(db: *DB, d: Def) *DB {
            var at = db;
            while (at.base) |b| : (at = b) if (d.crate >= b.offsets.len) break;
            return at;
        }

        /// The file with the bodies of the crate of `d`, which is this database's own.
        pub fn recordOf(db: *const DB, d: Def, what: portable.Part) ?*portable.Record {
            return if (d.crate < db.records.len) db.records[d.crate][@backingInt(what)] else null;
        }

        pub fn hears(db: *const DB) bool {
            return db.base == null or db.shared or db.replays;
        }

        /// The place of a definition of this database's own among them.
        pub fn position(db: *const DB, d: Def) usize {
            return db.offsets[d.crate] + d.index - if (db.base) |b| b.definitions.len else 0;
        }

        /// Answers that need a checked body, given by the parts above. Null in tests of items alone.
        pub const Above = struct {
            checked: *const fn (*Worker, Def) Error!query.Stored,
            graph: *const fn (q: *Worker, d: Def, in_const: bool) Error!query.Stored,
            closures: *const fn (*Worker, Def) Error![]const @import("signature.zig").Closure,
            held: *const fn (*Worker, Def) Error![]const query.Held,
            opaques: *const fn (*Worker, Def) Error![]const Def,
            revealed: *const fn (*Worker, Def) Error!ty.Ty,
            /// The errors that the body of a function returns, where its signature leaves them out.
            errors: *const fn (*Worker, Def) Error!ty.Ty,
            /// The value of a constant that a type names, for arguments without regions and inference variables.
            described: *const fn (*Worker, Def, ty.Term) Error!ty.Ty,
            constant: *const fn (*Worker, Def, ty.Term) A.Error!query.Answer,
            /// The value of a trait's constant that an impl leaves to the trait. `args` can name parameters of the body
            /// that has `bounds`.
            left: *const fn (q: *Worker, d: Def, args: ty.Term, bounds: ty.Term) A.Error!query.Answer,
            /// The panic message, if any, of a literal conversion.
            literal: *const fn (*Worker, Def, ty.Term, ty.Term, @import("literal.zig").Input) anyerror!?ids.Symbol,
            /// Reports a constant or static without parameters that has no value.
            judge: *const fn (*Worker, Def) Error!void,
            /// Releases `instances` when no program above runs any more.
            dismiss: *const fn (*DB) void,
            keeps: *const fn (*Worker, Def) Error!query.Keeps,
        };

        pub const Worker = struct {
            const Q = @This();
            const keeps_worker: Keeps = .{
                // `Queue` in `mono/mod.zig` names those of `evaluator`.
                .recorded = &.{ "memo", "checker", "evaluator", "effect_limits", "lent", "holding" },
                .nothing = &.{
                    "db",            "a",          "types",            "lane",   "current",
                    "program_limit", "deepest",    "query_scratch",    "faults", "stack",
                    "expansion",     "projection", "evaluator_memory", "cycles", "reads",
                    "trail",         "heard",      "why",
                },
            };
            comptime {
                keeps_worker.names(Q);
            }
            db: *DB,
            a: A,
            types: ty.Types,
            lane: u32,
            current: ids.Crate,
            /// Set while this makes instances: the limit of the program's root. See `recursion.zig`.
            program_limit: ?usize = null,
            /// The most goals that were open at once, since who reads it cleared it.
            deepest: usize = 0,
            query_scratch: ?A = null,
            faults: ArrayList(cache.Fault) = .empty,
            stack: ArrayList(cache.Step) = .empty,
            expansion: ?struct { owner: Def, depth: usize, buffer: ids.Buffer } = null,
            projection: ?*const @import("paths.zig").Projection = null,
            /// Kept by `Above.constant` between constants.
            evaluator: ?*anyopaque = null,
            /// All that an evaluator which a type created keeps, and its scratch. `body/stored.zig` frees them with `checker`.
            evaluator_memory: ?*[2]std.heap.ArenaAllocator = null,
            /// Kept by `Above.checked` between bodies.
            checker: ?*anyopaque = null,
            /// Cycles met so far. A failure that met one is not final.
            cycles: u32 = 0,
            holding: @import("holding.zig").Holding = .{},
            /// Of modules, for `effects.zig`.
            effect_limits: IdMap(Def, @import("../effect.zig").Row) = .empty,
            memo: ?*Memo = null,
            /// What the running questions read of the program's own crates, for a check that keeps it.
            reads: ?*Reads = null,
            /// The worker of the library that this one's questions about it run on.
            lent: ?*Worker = null,
            /// In a database that hears: what the running questions met, new or reported before, in order.
            trail: ArrayList(cache.Fault) = .empty,
            /// Where the innermost question's part of `trail` starts.
            heard: usize = 0,
            /// The fault behind the last refusal, also one that was reported before: who reports it first is chance, so
            /// `faults` does not say what a failure comes from. Null when none is known. Read it with `behind`.
            why: ?cache.Fault = null,

            pub fn reader(q: *Q) A.Error!*Worker {
                if (q.lent) |w| return w;
                const base = q.db.base.?;
                {
                    base.lock.lock();
                    defer base.lock.unlock();
                    q.lent = base.idle.pop();
                }
                if (q.lent) |w| return w;
                const w = try base.a.create(Worker);
                w.* = base.worker(base.a, try base.memo.join());
                w.query_scratch = base.scratch;
                q.lent = w;
                return w;
            }

            /// Hands the library's worker to the next one that asks. `release` in `body/stored.zig` empties it before.
            pub fn giveBack(q: *Q) void {
                const w = q.lent orelse return;
                const base = q.db.base.?;
                assert(w.stack.items.len == 0);
                q.lent = null;
                base.lock.lock();
                defer base.lock.unlock();
                // Without room it is not used again.
                base.idle.append(base.a, w) catch {};
            }

            pub fn note(q: *Q, f: cache.Fault) A.Error!void {
                q.why = f;
                try q.faults.append(q.a, f);
                try q.hear(&.{f});
            }

            pub fn hear(q: *Q, list: []const cache.Fault) A.Error!void {
                if (!q.db.hears()) return;
                for (list) |f| if (!among(q.trail.items[q.heard..], f)) try q.trail.append(q.a, f);
            }

            /// Starts a question and returns the place of the one that asks it.
            pub fn begin(q: *Q) usize {
                if (q.stack.items.len == 0) q.trail.clearRetainingCapacity();
                defer q.heard = q.trail.items.len;
                return if (q.stack.items.len == 0) 0 else q.heard;
            }

            /// The faults that the innermost question met, each once.
            pub fn said(q: *Q) A.Error![]const cache.Fault {
                const list = q.trail.items[@min(q.heard, q.trail.items.len)..];
                if (list.len == 0) return &.{};
                var out: ArrayList(cache.Fault) = .empty;
                for (list) |f| if (!among(out.items, f)) try out.append(q.a, f);
                return out.items;
            }

            fn among(list: []const cache.Fault, f: cache.Fault) bool {
                for (list) |x| if (x.same(f)) return true;
                return false;
            }

            pub fn tell(q: *Q, list: []const cache.Fault) A.Error!void {
                if (list.len == 0) return;
                if (q.reads) |r| r.touch(.faulty);
                try q.hear(list);
                q.db.lock.lock();
                defer q.db.lock.unlock();
                for (list) |f| {
                    const key: Told = .{
                        .def = f.def.raw(),
                        .state = f.state,
                        .reason = f.reason,
                        .from = f.from.raw(),
                    };
                    if (!(try q.db.told.getOrPut(q.db.a, key)).found_existing) try q.faults.append(q.a, f);
                }
            }

            /// Like `tell`, for faults that made the library refuse an answer.
            pub fn refuse(q: *Q, list: []const cache.Fault) A.Error!void {
                try q.tell(list);
                q.why = if (list.len != 0) list[0] else null;
            }

            /// What the failure `err` comes from, if that is a refused question.
            pub fn behind(q: *const Q, err: anyerror) ?cache.Fault {
                return if (err == error.Reported or err == error.Cycle) q.why else null;
            }

            pub const Mark = struct { faults: usize, trail: usize };

            pub fn mark(q: *const Q) Mark {
                return .{ .faults = q.faults.items.len, .trail = q.trail.items.len };
            }

            /// The first fault since `m`. In a library also one that was reported before, because which
            /// program met it first is chance.
            pub fn since(q: *const Q, m: Mark) ?cache.Fault {
                if (q.stack.items.len != 0 and q.trail.items.len > m.trail) return q.trail.items[m.trail];
                return if (q.faults.items.len > m.faults) q.faults.items[m.faults] else null;
            }

            /// Drops the faults since `m`, whose failure the caller has dealt with.
            pub fn forget(q: *Q, m: Mark) void {
                q.why = null;
                q.faults.shrinkRetainingCapacity(m.faults);
                q.trail.shrinkRetainingCapacity(@min(m.trail, q.trail.items.len));
            }

            /// Drops the cycles that were met since `m`.
            fn uncycle(q: *Q, m: Mark) void {
                for ([_]*ArrayList(cache.Fault){ &q.faults, &q.trail }, [_]usize{ m.faults, m.trail }) |list, start| {
                    var n = @min(start, list.items.len);
                    for (list.items[n..]) |f| {
                        if (f.path.len == 0) {
                            list.items[n] = f;
                            n += 1;
                        }
                    }
                    list.shrinkRetainingCapacity(n);
                }
            }

            /// Answers about items stay true for every later item of this lane.
            pub fn memory(q: *Q) A.Error!*Memo {
                if (q.memo) |m| return m;
                const m = try q.a.create(Memo);
                m.* = .{ .sources = if (q.reads != null) try .create(q.a, .small) else null };
                q.memo = m;
                return m;
            }

            /// The program breaks a rule, or the compiler broke one of its own.
            pub fn fail(q: *Q, d: Def, reason: []const u8) Error {
                return q.report(d, .wrong, reason);
            }

            /// `reason` names a construct that this compiler does not support.
            pub fn gap(q: *Q, d: Def, reason: []const u8) Error {
                return q.report(d, .gap, reason);
            }

            /// As `fail`, at a node of the source of `d`.
            pub fn failAt(q: *Q, d: Def, n: tree.Index, reason: []const u8) Error {
                try q.note(.{ .def = d, .state = .wrong, .reason = try q.symbol(reason), .node = n });
                return error.Reported;
            }

            pub fn failed(q: *Q, d: Def, err: anyerror) Error {
                // Memory pressure is not a verdict that another query can reuse.
                if (err == error.OutOfMemory) return error.OutOfMemory;
                // Its own fault says why already.
                if (err == error.Reported) return error.Reported;
                return q.report(d, .of(err), @errorName(err));
            }

            pub fn report(q: *Q, d: Def, state: State, reason: []const u8) Error {
                return q.repeat(d, .{ .state = state, .reason = try q.symbol(reason) });
            }

            /// Reports for `d` what an answer kept.
            pub fn repeat(q: *Q, d: Def, kept: @import("../state.zig").Kept) Error {
                try q.note(.{ .def = d, .state = kept.state, .reason = kept.reason, .from = kept.from });
                return error.Reported;
            }

            /// Reports that the body of `d` has a fault, for an item that needs it.
            pub fn inBody(q: *Q, d: Def, state: State, reason: []const u8) Error {
                return q.repeat(d, .{ .state = state, .reason = try q.symbol(reason), .from = d });
            }

            pub fn generics(q: *Q, d: Def) Error!*const query.Generics {
                return try cache.ask(q, d, .generics, @import("generics.zig").generics);
            }

            pub fn identity(q: *Q, d: Def) Error!ty.List {
                return (try cache.ask(q, d, .identity, @import("generics.zig").identity)).*;
            }

            pub fn param(q: *Q, d: Def) Error!ty.Term {
                return (try cache.ask(q, d, .param, @import("generics.zig").param)).*;
            }

            pub fn predicates(q: *Q, d: Def) Error![]const ty.Pred {
                return (try cache.ask(q, d, .predicates, @import("bounds.zig").predicates)).all;
            }

            pub fn declaredPredicates(q: *Q, d: Def) Error![]const ty.Pred {
                if (q.kind(d) != .trait and q.kind(d) != .trait_alias) return q.predicates(d);
                return (try cache.ask(q, d, .declaredPredicates, @import("bounds.zig").declared)).*;
            }

            pub fn predicateOrigin(q: *Q, d: Def, pred: ty.Pred) Error!?Def {
                const set = try cache.ask(q, d, .predicates, @import("bounds.zig").predicates);
                for (set.all[set.all.len - set.origins.len ..], set.origins) |p, origin| if (p == pred) return origin;
                return null;
            }

            pub fn superPredicates(q: *Q, d: Def) Error![]const ty.Pred {
                return (try cache.ask(q, d, .superPredicates, @import("bounds.zig").superPredicates)).*;
            }

            pub fn itemBounds(q: *Q, d: Def) Error![]const ty.Pred {
                return (try cache.ask(q, d, .itemBounds, @import("bounds.zig").itemBounds)).*;
            }

            pub fn typeOf(q: *Q, d: Def) Error!ty.Ty {
                // Asking what type `x.m::<{ N }>()` gives its constant checks the body around it, which gives the type
                // and then needs the value, so it asks again before the first question has its answer.
                if (d.crate < q.db.offsets.len and
                    q.kind(d) == .anon_const and
                    q.column(d, .const_context) == .argument)
                {
                    if (q.expected(d)) |t| return t;
                }
                return (try cache.ask(q, d, .typeOf, @import("lower.zig").typeOf)).*;
            }

            /// Asks for the type of a constant argument before anything else about it. The body around the argument can
            /// be what gives the type, and that body needs the value too. So whoever asks for the value first, as a
            /// file of an earlier run does, would find a cycle where who asks for the body first finds none.
            pub fn typeFirst(q: *Q, d: Def) Error!void {
                if (d.isMade() or
                    q.kind(d) != .anon_const or
                    q.column(d, .const_context) != .argument or
                    q.expected(d) != null)
                {
                    return;
                }
                // What else is refused is in the answer, and is met there again.
                _ = q.typeOf(d) catch |err| if (err != error.Reported) return err;
            }

            pub fn explain(q: *Q, d: Def) void {
                cache.explain(q, d);
            }

            pub fn signature(q: *Q, d: Def) Error!query.Signature {
                if (!q.db.indexed and q.kind(d) == .closure) return q.fail(d, "closure requires impl index");
                return (try cache.ask(q, d, .signature, @import("signature.zig").signature)).*;
            }

            /// The signature of a function as its own body may ask for it: see `error_set.zig`.
            pub fn outline(q: *Q, d: Def) Error!query.Signature {
                if (try error_set.hole(q, d) == null) return q.signature(d);
                return (try cache.ask(q, d, .outline, @import("signature.zig").outline)).*;
            }

            /// The errors of a function that returns `Result<T, _>`.
            pub fn errorSet(q: *Q, d: Def) Error!ty.Ty {
                if (!q.db.indexed) return q.fail(d, "the errors of a body require the impl index");
                const before = q.mark();
                const answer_ = cache.ask(q, d, .errorSet, error_set.errorSet) catch |err| {
                    if (err != error.Cycle) return err;
                    const own = error_set.endless(q, d);
                    // That says it in words of its own.
                    if (own == error.Reported) q.uncycle(before);
                    return own;
                };
                return answer_.*;
            }

            pub fn closures(q: *Q, d: Def) Error![]const @import("signature.zig").Closure {
                if (!q.db.indexed) return q.fail(d, "closure requires impl index");
                return (try cache.ask(q, d, .closures, @import("signature.zig").closures)).*;
            }

            /// The opaque types that the expressions of a body name: all that `flow/endless.zig` asks about other
            /// bodies. An answer of its own, so that an edit that leaves it as it was does not reach who asked.
            pub fn opaques(q: *Q, d: Def) Error![]const Def {
                return (try cache.ask(q, d, .opaques, @import("signature.zig").opaques)).*;
            }

            /// `body/stored.zig` gives it its type.
            pub fn checked(q: *Q, d: Def) Error!*const anyopaque {
                return (try cache.ask(q, d, .checked, @import("signature.zig").checked)).body;
            }

            /// `flow/stored.zig` gives it its type.
            pub fn graph(q: *Q, d: Def) Error!*const anyopaque {
                return (try cache.ask(q, d, .graph, @import("signature.zig").graph)).body;
            }

            /// The graph of a function where a constant calls it.
            pub fn graphInConst(q: *Q, d: Def) Error!*const anyopaque {
                return (try cache.ask(q, d, .graphInConst, @import("signature.zig").graphInConst)).body;
            }

            pub fn callable(q: *Q, d: Def) Error!query.Callable {
                if (!q.db.indexed) return q.fail(d, "closure requires impl index");
                return (try cache.ask(q, d, .callable, @import("signature.zig").callable)).*;
            }

            pub fn coroutine(q: *Q, d: Def) Error!query.Coroutine {
                return (try cache.ask(q, d, .coroutine, @import("signature.zig").coroutine)).*;
            }

            pub fn held(q: *Q, d: Def) Error!ty.List {
                return @import("signature.zig").held(q, d);
            }

            pub fn suspended(q: *Q, d: Def) Error![]const query.Held {
                const sig = @import("signature.zig");
                return (try cache.ask(q, d, .suspended, sig.suspended)).*;
            }

            pub fn revealed(q: *Q, d: Def) Error!ty.Ty {
                return (try cache.ask(q, d, .revealed, @import("signature.zig").revealed)).*;
            }

            pub fn adt(q: *Q, d: Def) Error!*const query.Adt {
                return try cache.ask(q, d, .adt, data.adt);
            }

            /// The outlives bounds of type `d` that its fields imply and nobody wrote.
            pub fn inferredOutlives(q: *Q, d: Def) Error![]const ty.Pred {
                return (try cache.ask(q, d, .inferredOutlives, outlives.inferred)).*;
            }

            /// How long an implementor of trait `d` lasts, by it and by every trait above it.
            pub fn superOutlives(q: *Q, d: Def) Error![]const ty.Pred {
                return (try cache.ask(q, d, .superOutlives, outlives.above)).*;
            }

            /// See `formed` in `types/outlives.zig`.
            pub fn resultOutlives(q: *Q, d: Def) Error![]const @import("../types/outlives.zig").Bound {
                return (try cache.ask(q, d, .resultOutlives, outlives.result)).*;
            }

            pub fn unsizedTail(q: *Q, d: Def) Error!bool {
                return (try cache.ask(q, d, .unsizedTail, @import("tail.zig").unsizedTail)).*;
            }

            pub fn keeps(q: *Q, d: Def) Error!query.Keeps {
                return (try cache.ask(q, d, .keeps, readKeeps)).*;
            }

            fn readKeeps(q: *Q, d: Def) Error!query.Keeps {
                const above = q.db.above orelse return q.gap(d, "constant without its body");
                return above.keeps(q, d);
            }

            pub fn trait(q: *Q, d: Def) Error!*const query.Trait {
                return try cache.ask(q, d, .trait, data.trait);
            }

            /// Whether `dyn d` can exist.
            pub fn objectSafe(q: *Q, d: Def) Error!bool {
                return (try cache.ask(q, d, .objectSafe, @import("object.zig").compatible)).*;
            }

            /// The associated types that `dyn d` has to give values.
            pub fn valueless(q: *Q, d: Def) Error![]const ty.Term {
                return (try cache.ask(q, d, .valueless, @import("object.zig").valueless)).*;
            }

            pub fn impl(q: *Q, d: Def) Error!*const query.Impl {
                return try cache.ask(q, d, .impl, data.impl);
            }

            /// A search with no bucket to record. Only the crates below are fixed.
            pub inline fn crateSearch(q: *Q, d: Def) *const Names {
                if (q.reads) |r| {
                    if (q.db.base == null or d.crate >= q.db.base.?.offsets.len) {
                        r.touch(.faulty);
                    }
                }
                return q.db.crates.unkept[d.crate];
            }

            pub inline fn fact(q: *Q, d: Def, part: reads_mod.Part) *const Names {
                return q.db.crates.fact(q, d, part);
            }

            pub fn row(q: *Q, d: Def) defs.Row {
                return q.fact(d, .shell).row(d);
            }

            pub inline fn column(
                q: *Q,
                d: Def,
                comptime field: std.meta.FieldEnum(defs.Row),
            ) @FieldType(defs.Row, @tagName(field)) {
                return q.fact(d, .shell).column(d, field);
            }

            /// Notes that the answer in the making depends on this part of the source of `d`.
            pub inline fn read(q: *Q, d: Def, part: reads_mod.Part) void {
                if (q.reads) |r| r.fact(d, part);
            }

            /// Notes that a body is lowered.
            pub inline fn bodySource(q: *Q, d: Def) *const Names {
                q.read(d, .shell);
                return q.fact(d, .body);
            }

            // The kind, the parent and the name are part of what a definition is, so to know it is to know them.
            pub fn kind(q: *Q, d: Def) defs.Kind {
                return q.db.crates.identity(d, .kind);
            }

            pub fn parent(q: *Q, d: Def) ?Def {
                const p = q.db.crates.identity(d, .parent);
                return if (p == Def.none) null else p;
            }

            pub fn name(q: *Q, d: Def) ids.Symbol {
                return q.db.crates.identity(d, .name);
            }

            pub fn recipe(q: *Q, tr: Def, d: Def) ?@import("../names/attrs.zig").Given {
                if (comptime !@hasField(Names, "metadata") or !@hasField(Names, "options")) return null;
                const op = q.fact(tr, .shell).metadata.items[tr.index].given orelse return null;
                const c = q.fact(d, .shell);
                if (c.options.edition != .blaze2027) return null;
                for (c.metadata.items[d.index].no_given) |name_| if (name_ == q.name(tr)) return null;
                return op;
            }

            pub fn children(q: *Q, d: Def) []const Def {
                return q.fact(d, .children).children(d);
            }

            pub fn attrs(q: *Q, d: Def) []const defs.Place {
                return q.fact(d, .shell).attrs(d);
            }

            pub fn asked(q: *Q, d: Def) @import("../names/attrs.zig").AskedSet {
                return q.fact(d, .shell).askedOf(d);
            }

            pub fn links(q: *Q, from: Def, item: Def) bool {
                return if (comptime @hasDecl(Names, "links"))
                    q.db.crates.inReuseKey()[from.crate].links(item)
                else
                    true;
            }

            /// Whether the crate of `user` has `#![feature(..)]` for it.
            pub fn enables(q: *Q, user: Def, feature: []const u8) A.Error!bool {
                return q.fact(.{ .crate = user.crate, .index = 0 }, .shell).enables(try q.symbol(feature));
            }

            /// The receiving crate decides, even when a macro wrote the header.
            pub fn anonParams(q: *Q, user: Def) A.Error!bool {
                const c = q.db.crates.inReuseKey()[user.crate];
                const edition = if (comptime @hasField(Names, "options"))
                    c.options.edition
                else
                    c.source.tokens.edition;
                return edition == .blaze2027 or try q.enables(user, "blaze_anon_params");
            }

            pub fn impliedBounds(q: *Q, user: Def) A.Error!bool {
                return try q.anonParams(user) or try q.enables(user, "blaze_implied_bounds");
            }

            pub fn gated(q: *Q, from: Def, item: Def) bool {
                q.readStability(from, item);
                return q.db.crates.inReuseKey()[from.crate].gated(item);
            }

            pub fn newerAssociated(
                q: *Q,
                from: Def,
                item: Def,
                at: defs.Place,
            ) A.Error!?@import("../names/stability.zig").Newer {
                if (comptime !@hasField(Names, "options")) return null;
                const user = q.db.crates.inReuseKey()[from.crate];
                if (user.options.rust_version == null or from.crate == item.crate or item.isMade()) return null;
                q.readStability(from, item);
                const newer = @import("../names/stability.zig").associated(user, item, at) orelse return null;
                return if (try q.enables(item, "staged_api")) newer else null;
            }

            fn readStability(q: *Q, from: Def, item: Def) void {
                // Stability is inherited up to the first explicit attribute.
                if (q.reads != null and from.crate != item.crate) {
                    var at: ?Def = item;
                    while (at) |d| : (at = q.parent(d)) q.read(d, .shell);
                }
            }

            pub fn marks(q: *Q, d: Def) !std.EnumSet(@import("../effect.zig").Mark) {
                return @import("effects.zig").attributes(q, d);
            }

            pub fn src(q: *Q, d: Def, p: defs.Place) *const defs.Source {
                return &q.fact(d, .shell).sources()[@backingInt(p.buffer)];
            }

            // Child queries on the same definition start at its declaration.
            pub fn bufferOf(q: *Q, d: Def) ids.Buffer {
                q.read(d, .shell);
                if (q.expansion) |e| if (e.owner == d and e.depth == q.stack.items.len) return e.buffer;
                return q.column(d, .place).buffer;
            }

            pub fn macroType(q: *Q, d: Def, n: tree.Index, ctx: *@import("context.zig").Context) Error!ty.Ty {
                const out = q.fact(d, .shell).output(.{ .buffer = q.bufferOf(d), .node = n }) orelse
                    return q.fail(d, "unexpanded type macro");
                const saved = q.expansion;
                defer q.expansion = saved;
                q.expansion = .{ .owner = d, .depth = q.stack.items.len, .buffer = out.buffer };
                // A node of another tree can have the same number.
                const errors = ctx.errors;
                defer ctx.errors = errors;
                ctx.errors = .none;
                return @import("lower.zig").lower(q, d, ctx, out.node);
            }

            pub fn source(q: *Q, d: Def) *const defs.Source {
                return &q.fact(d, .shell).sources()[@backingInt(q.bufferOf(d))];
            }

            pub fn node(q: *Q, d: Def) tree.Node {
                return q.src(d, q.column(d, .place)).tree.get(q.column(d, .place).node);
            }

            pub fn codeParam(q: *Q, d: Def, i: usize) bool {
                if (d == Def.none) return false;
                return @import("../names/modes.zig").codeParam(q.fact(d, .shell), q.column(d, .place), i);
            }

            pub fn path(q: *Q, d: Def, n: tree.Index) ?defs.Partial {
                return q.fact(d, .shell).path(.{ .buffer = q.bufferOf(d), .node = n });
            }

            /// The ones of `list` that no `cfg` removes.
            pub fn active(q: *Q, d: Def, list: tree.List) A.Error![]const tree.Index {
                return defs.active(q.a, q.fact(d, .shell), q.bufferOf(d), q.source(d).tree.list(list));
            }

            pub fn find(q: *Q, d: Def, n: tree.Index) ?Def {
                return q.db.homeOf(d).places.get(.{
                    .crate = d.crate,
                    .place = .{ .buffer = q.bufferOf(d), .node = n },
                });
            }

            pub fn lang(q: *Q, comptime item: query.LangItem) ?Def {
                comptime assert(item != .drop_with); // There can be several: `teardowns`.
                return q.db.langs.get(item);
            }

            pub fn teardowns(q: *Q) []const Def {
                return q.db.teardowns.items;
            }

            pub fn langOf(q: *Q, d: Def) ?query.LangItem {
                return q.db.reverse.get(d);
            }

            pub fn text(q: *Q, sym: ids.Symbol) []const u8 {
                return q.db.symbols.get(sym);
            }

            pub fn symbol(q: *Q, bytes: []const u8) A.Error!ids.Symbol {
                return q.db.symbols.intern(bytes);
            }

            pub fn definesOpaque(q: *Q, d: Def) []const Def {
                return q.fact(d, .shell).definesOpaque(q.column(d, .place));
            }

            pub fn opaqueOwners(q: *Q, alias: Def) []const Def {
                return q.fact(alias, .shell).opaqueOwners(alias);
            }

            pub fn traitsInScope(q: *Q, p: defs.Place) []const Def {
                return q.db.crates.traitsInScope(q, p);
            }

            pub fn buildIndex(q: *Q) Error!void {
                return q.buildIndexOf(q.db.definitions[if (q.db.base) |b| b.definitions.len else 0..]);
            }

            /// The definitions of all crates that somebody is going to ask about, and of those below them.
            pub fn buildIndexOf(q: *Q, of: []const Def) Error!void {
                if (!q.db.indexed) {
                    try q.db.index.build(q, of);
                    q.db.indexed = true;
                }
                if (q.db.index.unplaced.items.len != 0) return error.Reported;
            }

            /// Indexes all crates again where a check left out those that a wrong name keeps it from asking. No other
            /// worker may be at work.
            pub fn buildWholeIndex(q: *Q) Error!void {
                for (q.db.crates.inReuseKey()[if (q.db.base) |b| b.offsets.len else 0..]) |c| {
                    if (c.faults().len != 0) {
                        q.db.indexed = false;
                        break;
                    }
                }
                return q.buildIndex();
            }

            /// The impls that the source of crate `home` can rely on; null for all. What is wrong with an impl of a
            /// crate above says nothing about the ones below it, so nobody gets to ask it anything.
            pub fn implsOf(q: *Q, home: ?ids.Crate, tr: Def, k: query.SelfKey) idx.ImplIterator {
                assert(q.db.indexed);
                q.sought(if (k == .any) .all(tr) else .keyed(tr, k));
                if (k != .any) q.sought(.keyed(tr, .any));
                var it = q.db.index.implsOf(tr, k);
                it.reads = q.reads;
                it.from = q.traitViewer(home, tr);
                return it;
            }

            /// Whether `d` stands after `other`, both impls of `tr`. Two buckets can hold them, and no bucket says how
            /// it stands to another, so this reads the one that has all.
            pub fn implFollows(q: *Q, tr: Def, d: Def, other: Def) bool {
                if (d.crate != other.crate) return d.crate > other.crate;
                q.sought(.all(tr));
                return q.db.crates.bucketOrder(d, other);
            }

            /// Notes a search of the index, which reads the bucket also when it is empty.
            inline fn sought(q: *Q, key: idx.Key) void {
                if (q.reads) |r| r.bucket(.{ key.owner, key.tag, key.payload, @backingInt(key.name) });
            }

            /// The impls that take any type.
            pub fn blanketImpls(q: *Q, home: ?ids.Crate, tr: Def) idx.ImplIterator {
                q.sought(.keyed(tr, .any));
                var it = q.db.index.blanketImpls(tr);
                it.reads = q.reads;
                it.from = q.traitViewer(home, tr);
                return it;
            }

            pub fn failedInherent(q: *Q, sym: ids.Symbol) []const Def {
                q.sought(.failed(sym));
                return q.db.index.failedInherent(sym);
            }

            /// A const trait keeps this method out of constants, whatever an impl does.
            pub fn keptFromConstants(q: *Q, d: Def) bool {
                return data.hasAttribute(q, d, .rustc_non_const_trait_method);
            }

            fn traitViewer(q: *Q, home: ?ids.Crate, tr: Def) ?idx.Viewer {
                if (comptime @hasDecl(Names, "seesForTrait")) {
                    const c = q.db.crates.inReuseKey()[@backingInt(home orelse return null)];
                    if (c.options.edition == .blaze2027 and tr != Def.none and !c.sees(tr.owner())) {
                        const One = struct {
                            fn sees(crate: *const anyopaque, other: ids.Crate) bool {
                                return @as(*const Names, @ptrCast(@alignCast(crate))).seesForTrait(other);
                            }
                        };
                        return .{ .crate = c, .sees = &One.sees };
                    }
                }
                return q.viewer(home);
            }

            fn viewer(q: *Q, home: ?ids.Crate) ?idx.Viewer {
                if (comptime !@hasDecl(Names, "sees")) return null;
                const One = struct {
                    fn sees(crate: *const anyopaque, other: ids.Crate) bool {
                        return @as(*const Names, @ptrCast(@alignCast(crate))).sees(other);
                    }
                };
                return .{ .crate = q.db.crates.inReuseKey()[@backingInt(home orelse return null)], .sees = &One.sees };
            }

            pub fn inherentImpls(q: *Q, k: query.SelfKey) []const Def {
                assert(q.db.indexed);
                q.sought(if (k == .any) .all(Def.none) else .keyed(Def.none, k));
                return q.db.index.inherentImpls(k);
            }

            pub fn inherentItems(q: *Q, k: query.SelfKey, sym: ids.Symbol) []const Def {
                assert(q.db.indexed);
                q.sought(.own(k, sym));
                return q.db.index.inherentItems(k, sym);
            }

            pub fn literal(q: *Q, adt_def: Def, form: @import("literal.zig").Kind) Error!?Def {
                return @import("literal.zig").lookup(q, adt_def, form);
            }

            pub fn traitsWithMember(q: *Q, sym: ids.Symbol) []const Def {
                assert(q.db.indexed);
                q.sought(.member(sym));
                return q.db.index.traitsWithMember(sym);
            }

            // A const argument gets its expected type at its use site after substitution.
            pub fn expectConst(q: *Q, d: Def, n: tree.Index, t: ty.Ty) Error!void {
                const target = q.find(d, n) orelse return;
                if (q.kind(target) != .anon_const) return;
                try q.expectOf(d, target, t);
            }

            /// `expectConst` for the constant `target`, found from `d`.
            pub fn expectOf(q: *Q, d: Def, target: Def, t: ty.Ty) Error!void {
                // The library fills its own when it answers what the constant's type is.
                if (q.db.base) |b| if (target.crate < b.offsets.len) return;
                const cell = &q.db.expected[q.db.position(target)];
                if (q.reads) |r| r.give(target, expected_topic);
                if (cell.cmpxchgStrong(@backingInt(ty.Term.err), @backingInt(t), .release, .monotonic)) |old| {
                    if (old != @backingInt(t)) return q.fail(d, "conflicting constant argument types");
                }
            }

            /// The type that the use of a constant argument gave it, once something looked at that use.
            fn expected(q: *Q, d: Def) ?ty.Ty {
                if (q.db.base) |b| if (d.crate < b.offsets.len) return null;
                const raw = q.db.expected[q.db.position(d)].load(.acquire);
                if (raw == @backingInt(ty.Term.err)) return null;
                if (q.reads) |r| r.step(d, expected_topic);
                return @fromBackingInt(raw);
            }

            pub fn anonymous(q: *Q, d: Def) Error!ty.Ty {
                switch (q.column(d, .const_context)) {
                    .array_length, .repeat_count => return .prim(.usize),
                    .condition => return .prim(.bool),
                    .inline_body => if (try @import("inline_const.zig").inlineConstant(q, d)) |result| return result,
                    .parameter => |parameter_def| {
                        const declared = try q.typeOf(parameter_def);
                        const flags = q.types.flags(declared);
                        if (!flags.has_param and !flags.has_region and !flags.has_alias) return declared;
                    },
                    .argument, .record_default => {},
                    .block => return q.fail(d, "a block is no constant"),
                }
                const owner = q.parent(d) orelse return q.fail(d, "anonymous constant owner");
                if (q.kind(owner) == .field or q.kind(owner) == .param_const) return q.typeOf(owner);
                if (q.kind(owner) == .variant) {
                    const adt_def = q.parent(owner) orelse return q.fail(d, "discriminant owner");
                    return .prim((try q.adt(adt_def)).repr.int orelse .isize);
                }
                // A closure answers only from the body that is asked below.
                if (q.kind(owner) != .closure) try q.answer(owner);
                if (q.expected(d) == null and q.db.indexed) {
                    // The same checked body supplies closure signatures and
                    // the types inferred for its anonymous constants.
                    var root = owner;
                    // The outermost constant is a body of its own if it is in a type of an item.
                    var outermost: ?Def = null;
                    while (q.kind(root) == .closure or q.kind(root) == .anon_const) {
                        if (q.kind(root) == .anon_const) outermost = root;
                        root = q.parent(root) orelse return q.fail(d, "anonymous constant enclosing body");
                    }
                    switch (q.kind(root)) {
                        .fn_, .assoc_fn, .const_, .assoc_const, .static, .global_asm => _ = try q.closures(root),
                        else => if (outermost) |body| {
                            _ = try q.closures(body);
                        },
                    }
                }
                const result = q.expected(d) orelse return q.fail(d, "anonymous constant expected type");
                if (q.column(d, .const_context) == .inline_body and
                    !try @import("inline_const.zig").closed(q, d, result))
                    return q.gap(d, "inline constant erased regions");
                return result;
            }

            fn spare(q: *Q, d: Def) bool {
                const p = q.parent(d) orelse return false;
                return q.kind(p) == .closure and std.meta.eql(q.column(d, .place), q.column(p, .place));
            }

            pub fn answer(q: *Q, d: Def) Error!void {
                switch (q.kind(d)) {
                    .module, .use, .extern_crate, .foreign_mod, .global_asm, .macro => return,
                    .param_lifetime, .param_impl, .param_type => {
                        _ = try q.generics(q.parent(d) orelse return q.fail(d, "parameter owner"));
                        return;
                    },
                    .anon_const => {
                        _ = try q.typeOf(d);
                        return;
                    },
                    else => {},
                }
                _ = try q.generics(d);
                _ = try q.predicates(d);
                switch (q.kind(d)) {
                    .trait, .trait_alias => {
                        _ = try q.trait(d);
                        _ = try q.superPredicates(d);
                        var seen: @import("../map.zig").Map(Def, bool) = .empty;
                        defer seen.deinit(q.a);
                        if (try @import("../types/solve/bounds.zig").cyclic(q.a, q.types, q, d, &seen)) {
                            return q.fail(d, "E0391");
                        }
                    },
                    .struct_, .enum_, .union_ => {
                        _ = try q.adt(d);
                        _ = try q.typeOf(d);
                    },
                    // An async closure has a second definition in its place, for the future of `call_once`. Few need
                    // it.
                    .closure => if (!try @import("signature.zig").made(
                        q,
                        if (q.spare(d)) q.parent(d).? else d,
                    )) {} else if (!q.spare(d)) {
                        _ = try q.signature(d);
                    } else if ((try q.callable(q.parent(d).?)).moved != null) {
                        _ = try q.signature(d);
                    },
                    .fn_, .assoc_fn => _ = try q.signature(d),
                    .constructor => {
                        if (q.types.tag(try q.typeOf(d)) == .fn_def) _ = try q.signature(d);
                    },
                    .impl => _ = try q.impl(d),
                    .assoc_type, .opaque_type => {
                        _ = try q.typeOf(d);
                        _ = try q.itemBounds(d);
                    },
                    .field,
                    .variant,
                    .param_const,
                    .type_alias,
                    .foreign_type,
                    .static,
                    .const_,
                    .assoc_const,
                    => _ = try q.typeOf(d),
                    else => unreachable,
                }
            }
        };
    };
}

test {
    _ = @import("tests.zig");
}
