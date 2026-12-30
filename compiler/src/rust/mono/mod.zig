//! Instance identity is the interned function item type. Queue order is SSA
//! function order, so recursive edges need no fixups.
const std = @import("std");
const reads = @import("../types/reads.zig");
const general = @import("../../fast/general.zig").general;
const IdMap = @import("../map.zig").Map;
const items = @import("../items/mod.zig");
const refusals = @import("refusals.zig");
const Reason = @import("../state.zig").Reason;
const ids = @import("../ids.zig");
const tys = @import("../types/ty.zig");
const types = @import("../types/mod.zig");
const cfg = @import("../flow/graph.zig");
const code = @import("../code/lower.zig");
const soft = @import("../code/soft.zig");
const hir = @import("../body/hir.zig");
const typed_tree = @import("../body/typed.zig");
// Neither this nor `held.zig` counts in the digest "code" of sources.zig, so all that is used of them is for
// `DB.Above` or `Queue.flow`, and the rest is imported by itself.
const flows = @import("../flow/mod.zig");
const graphs = @import("../flow/stored.zig");
const Family = graphs.Family;
const Stored = graphs.Stored;
const glue = @import("glue.zig");
const ends = @import("../code/dispatch.zig");
const layouts = @import("../layout/mod.zig");
const bodies = @import("../body/stored.zig");
const written = @import("../body/written.zig");
pub const Forms = @import("forms.zig").Forms;
const names = @import("../names/crate.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const work = @import("../../fast/work_pool.zig");
const Meter = @import("../../fast/meter.zig").Meter;
const DB = items.CrateDatabase;
const A = std.mem.Allocator;
const S = []const u8;
const way = @import("way.zig");
const Def = ids.Def;
const T = tys.Term;
const fold = types.fold;
const Body = cfg.Body;
const adapters = @import("dispatch.zig");
const instancing = @import("instance.zig");
const intrinsics = @import("intrinsics.zig");
const assembly = @import("assembly.zig");
const sections = @import("sections.zig");
const nonshared = @import("nonshared.zig");
const Sections = sections.Sections;
const calls = code.calls;
const unrolling = @import("expand.zig");
pub const record = @import("record.zig");
pub const loaded = @import("module.zig");
const digest = ssa.digest;
pub const footprint = @import("footprint.zig");
const recursion = @import("../recursion.zig");
pub const Archive = @import("natives.zig").Archive;
const callable = @import("callable.zig");
const ArrayList = std.ArrayList;
const fmt = std.fmt;
const heap = std.heap;
const math = std.math;
const mem = std.mem;
const virtual = @import("../code/virtual.zig");
/// How many constants, or types with constants in them, may wait for each other: rustc has no limit of its own here.
/// One takes the stack of eight steps of another stage at most.
const constants_deep = @import("../nesting.zig").limit / 8;
pub const unlinked = @import("linked.zig").unlinked;
pub const foreign_fixture = @embedFile("foreign.rs");
pub const start_fixture = @embedFile("start.rs");
pub const mutable_fixture = @embedFile("mutable.rs");
pub const closure_fixture = @embedFile("closure.rs");
pub const bounds_fixture = @embedFile("bounds.rs");
pub const virtual_fixture = @embedFile("virtual.rs");
pub const fixture = @embedFile("entry.rs");
pub const fixture_items = fixture[0..mem.indexOf(u8, fixture, "fn leaf").?];
pub const reduced = @embedFile("reduced.rs");
pub const iterator_fixture = @embedFile("iterator.rs");
pub const intrinsic_fixture = @embedFile("intrinsics.rs");

/// Explicit roots occupy the first function ids, in request order.
pub const Root = struct {
    name: S,
    signature: union(enum) {
        uniform: struct { scalar: tys.Prim, arity: ?usize = null },
        /// Inputs followed by the result, before physical ABI lowering.
        fixed: *[]const tys.Prim,
    },
};

/// A function item can cross sessions without carrying an address or a local Def.
/// Goes over the wire as `packages/session` declares it.
pub const FunctionRef = struct {
    digest: S,
    path: S,

    fn resolve(ref: FunctionRef, queue: *Queue) !Def {
        const root = queue.root orelse return error.InvalidRoot;
        const q = queue.q;
        var parts = mem.splitSequence(u8, ref.path, "::");
        if (!mem.eql(u8, parts.first(), root.options.name)) return error.InvalidRoot;
        var scope = root.table.root;
        while (parts.next()) |name| {
            const last = parts.peek() == null;
            const found = root.table.lookup(scope, if (last) .values else .types, try root.intern(name)) orelse
                return error.MissingRoot;
            if (found != .def or found.def.owner() != root.options.id or q.parent(found.def) != scope) {
                return error.InvalidRoot;
            }
            scope = found.def;
            if (!last and q.kind(scope) != .module) return error.InvalidRoot;
        }
        if (q.kind(scope) != .fn_) return error.InvalidRoot;
        if (try @import("../items/entry.zig").refusal(q, scope, root.options.id)) |why| {
            queue.out.fault = why;
            return error.InvalidMain;
        }
        const sig = queue.ts.get((try q.signature(scope)).sig).sig;
        if (queue.ts.items(sig.tys)[0].term() != T.unit) return error.InvalidRootType;
        if (!mem.eql(u8, ref.digest, &try @import("quote.zig").functionDigest(queue, scope))) {
            queue.out.fault = "The function changed. Compile again with a fresh reference.";
            return error.InvalidRoot;
        }
        return scope;
    }
};

/// Ask about one source instance in the root crate. Instruction numbers
/// in the answer index lines, before any loop or layout rewrites.
pub const OrderQuery = struct {
    function: ssa.FnId,
    file: S,
    left: u32,
    right: u32,
    lines: []const u32 = &.{},
    /// The instance as it was lowered, for `opt.explainOrder` to answer from. Null when the
    /// source has no such instance. This file must not reach the optimizer, or each edit of a
    /// pass would empty the caches.
    traced: ?ssa.Function = null,

    fn line(query: OrderQuery, root: *const names.Crate, origin: hir.Origin) !u32 {
        const spot = try root.find(origin.place, @backingInt(origin.token)) orelse return 0;
        return if (mem.eql(u8, query.file, spot.file)) spot.line() else 0;
    }

    fn ask(query: *OrderQuery, queue: *Queue) !void {
        query.traced = null;
        query.lines = &.{};
        const root = queue.root orelse return;
        const id = query.function;
        if (id >= queue.jobs.items.len or queue.out.cell != null) return;
        const job = queue.jobs.items[id];
        if (!queue.sourced(job.key)) return;
        const how = queue.howOf(job);
        if (how.foreign != null and queue.ids.get(job.key).?.signature.get(queue.ts).flags.variadic) return;
        const body = queue.workOf(id).body orelse return;
        if (body.owner.crate != @backingInt(root.options.id)) return;
        const a = queue.a;
        const statements = try a.alloc(u32, body.statements.len);
        defer a.free(statements);
        const terms = try a.alloc(u32, body.blocks.len);
        defer a.free(terms);
        // Stored graphs retain terminator origins but omit statement locations.
        @memset(statements, 0);
        if (body.statement_origins.len == statements.len) {
            for (statements, body.statement_origins) |*dest, origin| dest.* = try query.line(root, origin);
        }
        for (terms, body.blocks) |*dest, block| {
            dest.* = if (block.crate == null) try query.line(root, block.origin) else 0;
        }
        // Trace a separate lowering so that store packing and generated
        // code are identical with and without the diagnostic.
        var map: ssa.SsaBuilder.Lines = .{};
        defer map.deinit(a);
        var f = try code.lowerLocated(a, queue.ts, body, queue.options(id), .{
            .statements = statements,
            .terminators = terms,
            .out = &map,
        });
        errdefer f.deinit(a);
        query.lines = try map.dense.toOwnedSlice(a);
        query.traced = f;
    }
};

pub const Product = struct {
    function: ?FunctionRef = null,
    order: ?*OrderQuery = null,
    cell: ?*@import("cell.zig").Cell = null,
    roots: []const Root = &.{},
    /// Makes every instance that the library shares once more, and refuses the program at a difference.
    compare: bool = false,
    /// Has the instances of the program's own crates that the last build made, and takes those of this one.
    kept: ?record.Keeper = null,
    /// The C convention of the machine that runs the program. Null refuses every C function by name.
    target: ?ssa.convention.Target = ssa.convention.host,
    /// What the target declares, for a file compiled on its own.
    cfg: []const @import("../names/cfg.zig").Value = &.{},
    cfg_flags: []const S = &.{},
    /// The limit of its package, for a file compiled on its own.
    limit: @import("../effect.zig").PackageLimit = .{},
    /// What build scripts made for the program to link.
    archives: []const Archive = &.{},
    /// Dynamic libraries resolved by the linker step for this build.
    linked_dylibs: []const S = &.{},
    /// Set for code that a running program loads, in place of `entry`.
    loads: ?loaded.Module = null,
    entry: ssa.FnId = 0,
    /// The crate is a library, and what its host calls takes the place of `entry`: `module.exports`.
    library: bool = false,
    module: ssa.Module = .{},
    /// What each function of `module` was made from.
    owners: []const Def = &.{},
    /// For an inspection of a library the caller supplies its concrete roots.
    inspect_roots: ?[]const Def = null,
    /// Where the caller wants the identity of each concrete instantiation.
    arguments: ?*[]const ?u128 = null,
    /// Of a harness or a program it starts, for `footprint.zig`.
    test_child: bool = false,
    explain: ?*@import("../../ir/explain.zig").Explanation = null,
    spans: []const footprint.Span = &.{},
    threads: []const footprint.Span = &.{},
    /// Code of the program itself or of C runs before or after `main`.
    begins: bool = false,
    chain: u32 = 0,
    audit_caps: bool = false,
    /// Refuses a generic function with an effect that is neither its own nor of what it was given. For tests.
    audit_rows: bool = false,
    capabilities: []const u16 = &.{},
    effects: []const @import("../effect.zig").Row = &.{},
    fault: ?S = null,
    flow_site: ?code.constants.Site = null,
    /// The member of an `inline for` that causes the fault.
    member: S = "",
    /// The step that refused `fault`; null means code generation itself.
    step: ?Step = null,
    at: Def = Def.none,
    constant: Def = Def.none,
    bytes: u64 = 0,
};

/// A program has a million of these.
pub const Job = struct {
    key: T,
    depth: u32,
    /// The job that was prepared when this one was first asked for. Its own number for what the program starts with.
    parent: u32 = undefined,
    made: Own = .source,

    comptime {
        std.debug.assert(@sizeOf(Job) == 16);
    }
    /// `source` where the key alone says everything about the job. Else one more than a place in `Queue.mades`.
    pub const Own = enum(u32) { source, _ };

    /// What code the compiler makes for the job, if not that of a source body.
    pub const Made = struct {
        forward: ??T = null,
        bounds: ?ssa.FnId = null,
        shim: ?ssa.FnId = null,
        external: ?u32 = null,
        external_signature: ?tys.FnShape = null,
        machine: ?*const ssa.Machine = null,
        nonshared: ?*const nonshared.Entry = null,
        foreign: ?ssa.convention.Target = null,

        const source: Made = .{};
    };
    /// From `prepare` until the job is done: see `Queue.works`.
    pub const Work = struct {
        body: ?*const Body = null,
        frozen_inputs: u32 = 0,
        exclusive_inputs: u32 = 0,
        returns: []const @import("../code/abi.zig").Returns = &.{},
        assertions: ?*const adapters.Assertions = null,
        failure: ?anyerror = null,
        linked: ?*const Linked = null,
        /// Of its code, where `Coverage.digests` asks.
        digest: u64 = 0,
    };
};
/// A record of the library in this program.
const Linked = struct {
    code: ?*const record.Code,
    /// By need of the record.
    numbers: []const Number,
    /// By site of its code.
    sites: []const u32 = &.{},

    const Number = struct { number: u32 = 0, foreign: bool = false };
};
const Answer = @import("../types/query.zig").Answer;
const Item = @FieldType(@FieldType(cfg.Constant, "value"), "item");

const Constants = struct {
    queue: *Queue,
    depth: u32 = 0,

    pub fn visit(self: *Constants, t: T) anyerror!T {
        const q = self.queue;
        if (!q.ts.flags(t).has_unevaluated) return t;
        if (q.ts.tag(t) == .alias) {
            const a = q.ts.get(t).alias;
            if (a.kind == .projection and @import("../types/query.zig").describes(q.q, a.def)) return t;
        }
        if (self.depth >= constants_deep) return error.ConstantDepth;
        self.depth += 1;
        defer self.depth -= 1;
        const value = try fold.mapChildren(q.ts, t, self);
        if (q.ts.tag(value) != .ct_unevaluated) return value;
        const ct = q.ts.get(value).ct_unevaluated;
        const key: Item = .{ .def = ct.def, .args = try fold.forCode(q.ts, ct.args) };
        return q.structural(key);
    }
};

/// Replaces each `impl Trait` in return position by the type that the body of its function gives it.
const Reveal = struct {
    queue: *Queue,
    depth: u32 = 0,

    pub fn visit(self: *Reveal, t: T) anyerror!T {
        const s = self.queue;
        if (!s.ts.flags(t).has_alias) return t;
        // Two functions can hide each other's type.
        if (self.depth >= 128) return error.OpaqueReturnDepth;
        self.depth += 1;
        defer self.depth -= 1;
        const x = try fold.mapChildren(s.ts, t, self);
        if (s.ts.tag(x) != .alias) return x;
        const alias = s.ts.get(x).alias;
        if (alias.kind != .opaque_) return x;
        const query = @import("../types/query.zig");
        const owner = query.definer(s.q, alias.def) orelse return error.GapOpaqueDefinition;
        if (s.q.kind(owner) == .type_alias) {
            for (s.q.opaqueOwners(owner)) |d| _ = try s.checkedBody(d);
        } else switch (s.q.kind(owner)) {
            .fn_, .assoc_fn => {
                if (s.q.parent(owner)) |p| {
                    if (s.q.kind(p) == .trait) {
                        return @import("hidden.zig").find(s, owner, alias.def, try s.normalized(alias.args, T.no_args));
                    }
                }
                _ = try s.checkedBody(owner);
            },
            else => return error.GapOpaqueDefinition,
        }
        return self.visit(try fold.subst(s.ts, try bodies.reveal(s.q, alias.def), alias.args));
    }
};

/// What item queries ask of the parts above them.
pub const above: DB.Above = .{
    .checked = &bodies.compute,
    .graph = &graphs.compute,
    .revealed = &bodies.revealed,
    .errors = &bodies.errors,
    .closures = &bodies.closures,
    .opaques = &bodies.opaques,
    .held = &@import("../flow/held.zig").compute,
    .constant = &constantOf,
    .described = &described,
    .left = &leftOf,
    .literal = &@import("literal.zig").evaluate,
    .judge = &@import("judge.zig").judge,
    .keeps = &graphs.keeps,
    .dismiss = &record.Store.dismiss,
};

// Resolve the identity on the same worker that evaluated the block. Only the
// resulting interned type can be shared, never the evaluator’s reverse map.
fn described(q: *DB.Worker, d: Def, args: T) @import("../types/query.zig").Error!T {
    const queue = Queue.evaluator(q) catch return error.OutOfMemory;
    const value = switch (try queue.constant(d, args, null)) {
        .value => |v| v,
        .open => return q.gap(d, "type description depends on an open parameter"),
        .cycle => return q.fail(d, "cycle evaluating the type description"),
        .fault => |f| return q.repeat(d, f),
    };
    return @import("type_info.zig").describe(queue, d, value, "");
}

fn constantOf(q: *DB.Worker, d: Def, args: T) A.Error!Answer {
    return (Queue.evaluator(q) catch return error.OutOfMemory).constant(d, args, null);
}

fn leftOf(q: *DB.Worker, d: Def, args: T, bounds: T) A.Error!Answer {
    return (Queue.evaluator(q) catch return error.OutOfMemory).constant(d, args, bounds);
}

/// What a body is instantiated with: one argument for each generic of its owner. Only these two
/// functions make one, so whoever records an item without its arguments is named before anything is replaced.
pub const Key = struct {
    def: Def,
    args: T,

    pub fn closed(queue: *Queue, d: Def, args: T) !Key {
        const f = queue.ts.flags(args);
        if (f.has_err or f.has_infer or f.has_placeholder or f.has_param) return error.GapOpenInstance;
        return Key.complete(queue, d, args);
    }

    /// For a constant: one that uses none of the parameters in scope has a value while they are open,
    /// and `concrete` refuses the first use of one.
    pub fn complete(queue: *Queue, d: Def, args: T) !Key {
        if (queue.ts.items(args).len != (try queue.q.generics(d)).count()) {
            queue.out.fault = try fmt.allocPrint(queue.a, "InstanceArity {s}", .{try intrinsics.typeName(
                queue,
                try queue.ts.make(.{ .fn_def = .{ .def = d, .args = args } }),
            )});
            return error.InstanceArity;
        }
        return .{ .def = d, .args = args };
    }
};
const Question = struct { term: T, args: T };
/// Each question has one place, and the last one there stays.
const Lately = struct {
    const Of = struct { term: T, form: T };
    asked: [1 << 16]Question = @splat(.{ .term = .err, .args = .err }),
    answers: [1 << 16]T = undefined,
    closed: [1 << 16]Of = @splat(.{ .term = .err, .form = .err }),
    /// What `answers` and `closed` were made from.
    from: [1 << 16]reads.Ref = undefined,
    closed_from: [1 << 16]reads.Ref = undefined,

    fn at(key: anytype) u16 {
        return @truncate((@import("../map.zig").Context(@TypeOf(key)){}).hash(key));
    }
};
const Narrow = struct { key: Key, in_const: bool };
/// What the answers of a queue were made from. See `reads.zig`.
const Origins = struct {
    answers: reads.Origins(Item) = .{},
    /// Of `pool.items` and `pool.statics`.
    images: reads.Origins(Item) = .{},
    statics: reads.Origins(Def) = .{},
    /// Of `called`, by the address of the body.
    called: reads.Origins(usize) = .{},
    drops: reads.Origins(ends.Ended) = .{},
    narrow: reads.Origins(Narrow) = .{},
    /// Of `ids`.
    demanded: reads.Origins(T) = .{},
    made: reads.Origins(T) = .{},
    hidden: reads.Origins(T) = .{},
    quieted: reads.Origins(Def) = .{},
    /// Of `Bodies.fixed`, by the address of the questions.
    fixed: reads.Origins(usize) = .{},
};
const Pages = struct {
    /// Has room for all that were made.
    free: ArrayList([]u8) = .empty,
    made: usize = 0,

    fn take(self: *Pages, a: A) ![]u8 {
        if (self.free.pop()) |known| return known;
        try self.free.ensureTotalCapacity(a, self.made + 1);
        const new = try a.alloc(u8, 512 << 10);
        self.made += 1;
        return new;
    }
};

pub const Queue = struct {
    const keeps: reads.Keeps = .{
        .recorded = &.{
            "answers", "bodies",      "called",   "dispatch", "drops", "hidden",      "ids",
            "lately",  "layout",      "made",     "narrow",   "pool",  "proof_cache", "quieted",
            "records", "solve_cache", "validity",
        },
        // Each touches `faulty`: their answers depend on every crate or on the lines of the source.
        .unkept = &.{
            "assembled", "foreign",  "globals",    "jobs",      "locations", "mades", "routines",
            "sections",  "type_ids", "type_names", "unwinding",
        },
        // `known` decodes what is in `called`.
        .nothing = &.{
            "a",                    "ahead",         "arena",   "asks",      "bounds",     "c",     "called_upcasts",
            "compare",              "const_upcasts", "digests", "edges",     "evaluating", "forms", "known",
            "native_loader_import", "nested",        "open",    "opened",    "origins",    "out",   "outside",
            "overflow",             "pages",         "panic",   "preparing", "program",    "q",     "root",
            "scratch",              "shared",        "ts",      "tupled",    "ub_checks",  "works",
        },
    };
    comptime {
        keeps.names(Queue);
    }
    a: A,
    ts: tys.Types,
    q: *DB.Worker,
    scratch: A,
    out: *Product,
    c: calls.Foreign,
    /// `extern "rust-call"`. Its last parameter is one tuple here, so it is Rust's own convention.
    tupled: ids.Symbol,
    jobs: ArrayList(Job) = .empty,
    mades: ArrayList(*const Job.Made) = .empty,
    /// Of the jobs from `from` on. A program that is only measured has those of one batch.
    works: struct { from: usize = 0, list: ArrayList(*Job.Work) = .empty } = .{},
    preparing: ?u32 = null,
    /// The graph that the job being prepared made its instance of, here or in a lane.
    opened: ?*const Stored = null,
    /// Functions of other images that code calls or points to. They have no job.
    foreign: ArrayList(Def) = .empty,
    ids: calls.Instances = .empty,
    locations: @import("locations.zig").Locations = .{},
    dispatch: adapters.Dispatch = .{},
    /// The bodies that a call names and no item has: closures, and what the language supplies.
    made: IdMap(T, callable.Made) = .empty,
    /// What ends a value of each type that some body drops.
    drops: ends.Table = .empty,
    /// The graphs that hold for one list of arguments only. See `graph`.
    narrow: IdMap(Narrow, *const Family) = .empty,
    globals: assembly.Globals = .{},
    sections: Sections = .{},
    /// The crate is measured without the crates that use it, which may define what it declares.
    open: bool = false,
    assembled: assembly.Known = .empty,
    routines: soft.Routines = .{},
    pool: code.constants.Pool,
    /// For instances: it looks through opaque types.
    solve_cache: types.solve.Cache = .{},
    /// For the proof of a body as its source says it.
    proof_cache: types.solve.Cache = .{},
    /// What each `impl Trait` of a trait's method is. See `hidden.zig`.
    hidden: IdMap(T, T) = .empty,
    type_ids: IdMap(u128, T) = .empty,
    type_names: types.digest.Names = .{},
    records: code.records_api.Table = .empty,
    /// What `represent` answered lately. A program has more types than are worth a table: the instances with one list
    /// of arguments ask the same again and again, and others seldom.
    lately: ?*Lately = null,
    /// Whether no panic leaves a function, whatever its arguments.
    quieted: IdMap(Def, bool) = .empty,
    bodies: instancing.Bodies = .{},
    layout: layouts.Cache(*DB.Worker),
    validity: code.validity.Known = .{},

    panic: @import("../package/cfg.zig").Panic = .abort,
    /// Whether the program enables inherited overflow checks (`#[rustc_inherit_overflow_checks]`).
    overflow: bool = false,
    /// Whether the program enables preserved UB checks (`#![rustc_preserve_ub_checks]`).
    ub_checks: bool = false,
    /// What becomes of the unwind edges of the body being prepared. `end`: no panic may leave it, and
    /// its cleanups do not run then, as in rustc.
    edges: enum { none, kept, end } = .none,
    unwinding: code.unwind.Runtime = .{},
    program: ?*Program = null,
    evaluating: IdMap(Item, void) = .empty,
    /// How many constants and statics are being evaluated, each for the one before it. How many calls lead to the first
    /// one says nothing about that.
    nested: u32 = 0,
    /// Of the question that `constant` answers now.
    bounds: ?T = null,
    /// The instances that constants call, and what the evaluator knows about them. The same few functions serve
    /// the constants of all types, so a body is made and decoded once and not for each.
    called: code.evaluator.Bodies = .empty,
    known: ?code.evaluator.Known = null,
    /// Of evaluations that ended, for the next ones. One runs inside another, so there are as many as were ever open at
    /// once.
    pages: Pages = .{},
    /// Set when only types ask this queue. Nothing in scratch then outlives the outermost constant.
    arena: ?*heap.ArenaAllocator = null,
    answers: IdMap(Item, Answer) = .empty,
    /// Upcasts performed while evaluating each constant/promoted item, replayed to callers' `asks`.
    const_upcasts: IdMap(Item, []const virtual.Key) = .empty,
    /// Upcasts recorded while lowering each cached evaluator `const fn` body (keyed by body pointer).
    called_upcasts: std.AutoHashMapUnmanaged(usize, []const virtual.Key) = .empty,
    /// True when a linked native archive references a dynamic loader symbol (`dlopen`/`LoadLibrary*`).
    native_loader_import: bool = false,
    origins: Origins = .{},

    /// The instances that other programs have too.
    shared: record.Source.All = @splat(null),
    ahead: ?*const record.Ahead = null,
    /// Makes every shared instance here as well and refuses a difference.
    compare: bool = false,
    /// `Coverage.digests` while `measure` runs.
    digests: ?*Digests = null,
    /// Where `Coverage.forms` asks: what the instances made for it have, those that a lane makes too.
    forms: ?*Forms = null,
    /// In a lane: what the body being prepared asks for. Null while something else runs that a record names whole.
    asks: ?*record.Asks = null,
    /// In a lane: the instance depends on what only a program knows.
    outside: bool = false,
    /// The crate of the program. A lane has none, and lets each program that reads a record look up its symbols again.
    root: ?*const names.Crate = null,

    /// What asks a queue has its address, so it is where it stays by now.
    pub fn attach(self: *Queue) void {
        self.layout.normalizer = .{ .context = self, .run = Queue.normal, .frame = Queue.frame };
        self.solve_cache.reveal = .{ .context = self, .run = Queue.revealed };
        self.proof_cache.proved = &self.solve_cache;
        self.q.evaluator = self;
    }

    fn revealed(context: *anyopaque, t: T) anyerror!T {
        var reveal: Reveal = .{ .queue = @ptrCast(@alignCast(context)) };
        return reveal.visit(t);
    }

    /// The worker's one evaluator: code generation's queue, or one that the first constant in a type creates.
    pub fn evaluator(q: *DB.Worker) !*Queue {
        if (q.evaluator) |queue| return @ptrCast(@alignCast(queue));
        const backing = q.query_scratch orelse q.a;
        const memory = try backing.create([2]heap.ArenaAllocator);
        memory.* = .{ .init(backing), .init(backing) };
        errdefer {
            for (memory) |*arena| arena.deinit();
            backing.destroy(memory);
        }
        // An answer has only terms that all threads know and symbols, so nothing of this outlives the worker.
        const a = memory[0].allocator();
        const queue = try a.create(Queue);
        const out = try a.create(Product);
        out.* = .{};
        out.module.word = q.types.global.word;
        const local = try a.create(tys.Types.Local);
        try local.init(a);
        const arena = &memory[1];
        queue.* = .{
            .layout = .{ .arena = a, .types = q.types, .items = q },
            .a = a,
            .scratch = arena.allocator(),
            .arena = arena,
            .q = q,
            .out = out,
            .c = try .init(q, .symbol),
            .tupled = try q.symbol("rust-call"),
            .ts = .{ .global = q.types.global, .local = local },
            .pool = .{ .allocator = a, .module = &out.module },
        };
        if (q.reads != null) {
            for ([_]*types.solve.Cache{ &queue.solve_cache, &queue.proof_cache }) |cache| {
                cache.sources = try .create(a, .small);
            }
        }
        queue.attach();
        q.evaluator_memory = memory;
        return queue;
    }

    const Diagnostics = struct { fault: ?S, site: ?code.constants.Site, step: ?Step, at: Def, mark: DB.Worker.Mark };

    /// What was said so far, for `restore`. What fails from here on starts with nothing said.
    fn setAside(self: *Queue) Diagnostics {
        defer self.out.fault, self.out.flow_site, self.out.step, self.out.constant = .{ null, null, null, .none };
        return .{
            .fault = self.out.fault,
            .site = self.out.flow_site,
            .step = self.out.step,
            .at = self.out.constant,
            .mark = self.q.mark(),
        };
    }

    fn restore(self: *Queue, saved: Diagnostics) void {
        self.q.forget(saved.mark);
        self.out.fault = saved.fault;
        self.out.flow_site = saved.site;
        self.out.step = saved.step;
        self.out.constant = saved.at;
        if (self.evaluating.count() == 0) {
            if (self.arena) |arena| {
                _ = arena.reset(.{ .retain_with_limit = @import("../../fast/arena.zig").scratch_kept });
            }
        }
    }

    /// The value of a constant that a type names. `args` hold no regions and no inference variables.
    /// `bounds` are those of the body whose parameters `args` can name. Null where they are no body's.
    pub fn constant(self: *Queue, def: Def, args: T, bounds: ?T) A.Error!Answer {
        const key: Item = .{ .def = def, .args = args };
        const r = self.q.reads;
        // Only a value is the same for each body that asks.
        if (self.answers.get(key)) |known| {
            if (bounds == null or known == .value) {
                self.origins.answers.met(r, key);
                return known;
            }
        }
        const outer = self.bounds;
        self.bounds = bounds;
        defer self.bounds = outer;
        if (r) |x| x.open();
        var kept = false;
        // What is not kept leaves the origin of what is, for one who asked without bounds.
        defer if (kept) self.origins.answers.close(r, key) else if (r) |x| x.touch(x.close());
        const saved = self.setAside();
        const answer: Answer = if (self.structural(key)) |t| .{ .value = t } else |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            error.GapOpenInstance => .open,
            // Not remembered: whether there is a cycle depends on where it was entered.
            error.ConstantCycle, error.Cycle, error.BodyNeedsItself => cycle: {
                self.q.cycles += 1;
                break :cycle .cycle;
            },
            else => .{
                .fault = fault: {
                    const told = try self.failure(err).told(self.q, self.scratch, def);
                    break :fault .{ .state = told.state, .reason = try self.q.symbol(told.text) };
                },
            },
        };
        self.restore(saved);
        if (answer != .cycle and (bounds == null or answer == .value)) {
            try self.answers.put(self.a, key, answer);
            kept = true;
        }
        return answer;
    }

    /// Why a constant or static has no value: `at` is the one that failed first.
    pub const Failure = struct {
        err: anyerror,
        at: Def,
        words: ?[]const u8,
        query: ?items.Fault,

        /// What to say of `d`, which has no value for this reason. It names what failed if that is another item.
        pub fn told(f: Failure, q: *DB.Worker, a: A, d: Def) A.Error!Reason {
            const at = if (f.query != null and (f.at == d or f.at == Def.none)) f.query.?.def else f.at;
            const failed = withName(q, at);
            const text = if (f.query) |x| q.text(x.reason) else try refusals.words(a, f.err, f.words);
            return .{
                .state = if (f.query) |x| x.state else if (refusals.program(f.err) == null) .gap else .wrong,
                .text = if (failed == Def.none or failed == withName(q, d) or q.name(failed) == .empty)
                    text
                else
                    try typed_tree.Refusal.during(a, text, q.text(q.name(failed))),
            };
        }

        /// `d`, or the item around a constant that has no name.
        fn withName(q: *DB.Worker, d: Def) Def {
            var at = d;
            while (at != Def.none and q.kind(at) == .anon_const) at = q.parent(at) orelse Def.none;
            return at;
        }
    };

    /// Before `restore`, which forgets why a query failed, also one that another lane has reported.
    fn failure(self: *Queue, err: anyerror) Failure {
        return .{ .err = err, .at = self.out.constant, .words = self.out.fault, .query = self.q.behind(err) };
    }

    pub fn trial(self: *Queue, d: Def) A.Error!?Failure {
        const saved = self.setAside();
        const failed: ?Failure = if (if (self.q.kind(d) == .static)
            self.bind(d, 0)
        else
            self.evaluate(.{ .def = d, .args = T.no_args })) null else |err| self.failure(err);
        self.restore(saved);
        return failed;
    }

    fn structural(self: *Queue, key: Item) anyerror!T {
        try self.evaluate(key);
        const value = self.pool.items.get(key).?;
        const term = try code.evaluator.tree(self.scratch, self.ts, &self.pool, &self.records, value);
        // Code that names the term gets the image back.
        if (self.ts.tag(term) == .ct_tree) try self.pool.trees.put(self.a, term, value);
        return term;
    }

    pub fn typeId(self: *Queue, original: T) !u128 {
        const t = try fold.eraseFree(self.ts, original);
        // The digest includes names and the order of impls, which nothing records.
        if (self.q.reads) |r| r.touch(.faulty);
        const id = try types.digest.of(self.scratch, self.a, self.ts, self.q, &self.type_names, t);
        const entry = try self.type_ids.getOrPut(self.a, id);
        if (entry.found_existing and entry.value_ptr.* != t) return error.GapCrateIdentity;
        entry.value_ptr.* = t;
        return id;
    }

    // A codegen proof alone can use an impl for &'static T on any &T. Reflection has no
    // caller that can settle region constraints, even ones from a nested impl.
    fn reflects(self: *Queue, source: T, target: T) anyerror!bool {
        if (self.ts.tag(target) != .dynamic or try self.layout.metadata(source) != .none) return false;
        var table = types.infer.Table.codegen(self.scratch, self.ts);
        defer table.deinit();
        var solver = types.solve.Solver(*DB.Worker).init(self.q, &table, &self.proof_cache, T.no_args);
        return @import("../types/solve/bounds.zig").reflectable(&solver, source, target);
    }

    // Constant-only callees do not take runtime ids, and nested evaluations
    // must not see half-built graphs.
    const Program = struct {
        queue: *Queue,
        depth: u32,
        owner: Def,
        args: T,
        literal_message: ?*?ids.Symbol,

        fn represented(p: *Program, active: *code.evaluator.Frame, arg: cfg.Operand) anyerror!T {
            const slot = try active.slotOperand(arg);
            const shape = try active.shape(slot.t);
            if (shape.size != 16) return error.InvalidIntrinsic;
            const id = try active.mem.read(slot.address, 16, slot.by(shape.alignment));
            try active.consume(arg, slot);
            return p.queue.type_ids.get(id) orelse error.GapTypeInfo;
        }

        fn reflect(
            context: *anyopaque,
            active: *code.evaluator.Frame,
            op: @import("../code/intrinsics.zig").Reflection,
            dst: code.evaluator.Slot,
            args_: []const cfg.Operand,
        ) anyerror!void {
            const p: *Program = @ptrCast(@alignCast(context));
            const q = p.queue;
            const info = @import("type_info.zig");
            const arity: usize = switch (op) {
                .info,
                .size,
                .signed,
                .variants,
                .actual,
                .field_name,
                .offset,
                .element,
                .pointee,
                .generics,
                .function,
                .diagnostic_name,
                => 1,
                .vtable, .variant_name, .fields => 2,
                .field_id => 3,
            };
            if (args_.len != arity) return error.CallArity;
            if (q.q.reads) |r| r.touch(.faulty);
            const t = try p.represented(active, args_[0]);
            switch (op) {
                .variants, .fields, .variant_name, .field_id, .actual, .field_name, .offset => try info.member(
                    q,
                    active,
                    dst,
                    t,
                    op,
                    args_[1..],
                ),
                .element, .pointee => try info.indirect(q, active, dst, t, op == .element),
                .diagnostic_name => try info.diagnosticName(q, active, dst, t),
                .generics => try info.generics(q, active, dst, t),
                .function => try info.function(q, active, dst, t),
                .info => try info.write(q, active, dst, t),
                .size => try info.size(q, active, dst, t),
                .signed => {
                    if (dst.t != T.bool) return error.InvalidIntrinsic;
                    try active.write(dst, @intFromBool(info.signed(q.ts, t)));
                },
                .vtable => {
                    const target = try p.represented(active, args_[1]);
                    const payload = try info.option(active, dst, try q.reflects(t, target)) orelse return;
                    if ((try active.shape(payload.t)).size != active.mem.word) return error.GapTypeInfo;
                    try q.dispatch.vtable(q, t, target, p.depth);
                    const ptr = try active.vtables.metadata(active, t, target);
                    try active.mem.writePointer(payload.address, payload.by(active.mem.word), ptr);
                },
            }
        }

        fn tracked(context: *anyopaque, d: Def) anyerror!bool {
            const p: *Program = @ptrCast(@alignCast(context));
            return p.queue.dispatch.tracks(p.queue, d);
        }

        fn located(context: *anyopaque, site: code.constants.Site) anyerror!code.constants.ImageId {
            const p: *Program = @ptrCast(@alignCast(context));
            // A line is no part of what `facts.zig` compares.
            if (p.queue.q.reads) |r| r.touch(.faulty);
            try p.queue.locations.at(p.queue, site, true);
            return p.queue.pool.locations.get(site).?;
        }

        fn frozen(context: *anyopaque, t: T) anyerror!bool {
            const p: *Program = @ptrCast(@alignCast(context));
            return p.queue.frozen(t);
        }

        /// A body is made once and runs for many constants, so what it calls is a part of it.
        fn enters(context: *anyopaque, from: *const Body, to: *const Body) anyerror!void {
            const p: *Program = @ptrCast(@alignCast(context));
            const self = p.queue;
            if (self.called_upcasts.get(@intFromPtr(to))) |ups| {
                for (ups) |edge| {
                    if (self.asks) |a| {
                        try a.add(.{ .recast = .{ .source = edge.source, .interface = edge.interface } });
                    }
                    if (self.dispatch.const_upcast_depth != 0) try self.dispatch.const_upcast_log.append(self.a, edge);
                }
            }
            const r = self.q.reads orelse return;
            const called = &self.origins.called;
            const ref = called.of(@intFromPtr(to));
            r.touch(ref);
            // The outermost body runs once and has no origin.
            if (called.at.get(@intFromPtr(from))) |node| r.also(node, ref);
        }

        fn load(context: *anyopaque, key: T, caller_frame: *code.evaluator.Frame) anyerror!*const Body {
            const p: *Program = @ptrCast(@alignCast(context));
            const self = p.queue;
            const r = self.q.reads;
            if (r) |x| x.open();
            defer if (r) |x| x.touch(x.close());
            const up_start = self.dispatch.const_upcast_log.items.len;
            self.dispatch.const_upcast_depth += 1;
            defer {
                self.dispatch.const_upcast_depth -= 1;
                if (self.dispatch.const_upcast_depth == 0) self.dispatch.const_upcast_log.clearRetainingCapacity();
            }
            const target = try self.dispatch.resolve(self, key);
            const f = self.ts.get(target).fn_def;
            if (self.q.kind(f.def) != .fn_ and self.q.kind(f.def) != .assoc_fn) return error.GapConstantShim;
            const lang = self.q.langOf(f.def);
            if (p.literal_message) |message| {
                if (lang == .panic_fmt or lang == .begin_panic or lang == .panic_display) {
                    const text = try caller_frame.panicText(self.q.lang(.format_arguments)) orelse
                        return error.GapLiteralPanicMessage;
                    message.* = try self.q.symbol(text);
                    return error.ConstantPanics;
                }
            }
            if (lang == .panic_fmt or lang == .begin_panic) {
                const of = try self.ts.make(.{ .fn_def = .{ .def = p.owner, .args = p.args } });
                self.out.fault = try fmt.allocPrint(self.a, "ConstantPanics {s}", .{try intrinsics.typeName(self, of)});
                return error.ConstantPanics;
            }
            // What a drop calls is asked about one by one, with its own arguments.
            if (lang != .drop_glue and !try self.constCallable(target)) {
                self.out.fault = try fmt.allocPrint(self.a, "NonConstCall {s}", .{try intrinsics.typeName(
                    self,
                    target,
                )});
                return error.NonConstCall;
            }
            const made = try instancing.make(self, try self.named(target), f.args, p.depth);
            // A constant in it may have called it too.
            if (self.called.get(key)) |known| return known;
            const body = try runnable(self.a, &made);
            try self.called.put(self.a, key, body);
            try self.saveCalledUpcasts(@intFromPtr(body), up_start);
            self.origins.called.made(r, @intFromPtr(body));
            return body;
        }
    };

    /// What the evaluator reads of a body, without what `body` borrows from the generic one.
    fn runnable(a: A, body: *const Body) !*const Body {
        const out = try a.create(Body);
        out.* = .{
            .phase = body.phase,
            .owner = body.owner,
            .args = body.args,
            .spread = body.spread,
            .locals = try a.dupe(cfg.LocalInfo, body.locals),
            .blocks = try a.dupe(cfg.BlockInfo, body.blocks),
            .statements = try a.dupe(cfg.Statement, body.statements),
            .projections = try a.dupe(cfg.Projection, body.projections),
            .operands = try a.dupe(cfg.Operand, body.operands),
            .targets = try a.dupe(cfg.Target, body.targets),
            .statement_origins = &.{},
            .promoted = &.{},
            .asms = &.{},
            .annotations = &.{},
        };
        return out;
    }

    fn constCallable(self: *Queue, key: T) !bool {
        const f = self.ts.get(key).fn_def;
        var table = types.infer.Table.codegen(self.scratch, self.ts);
        defer table.deinit();
        var solver = types.solve.Solver(*DB.Worker).init(self.q, &table, &self.solve_cache, T.no_args);
        return (try types.solve.constItem(&solver, f.def, f.args, .const_, key)).status == .yes;
    }

    pub fn run(self: *Queue, generic: *const Stored, args: T, depth: u32) anyerror!code.constants.ImageId {
        return self.runWithMessage(generic, args, depth, null);
    }

    pub fn runWithMessage(
        self: *Queue,
        generic: *const Stored,
        args: T,
        depth: u32,
        message: ?*?ids.Symbol,
    ) anyerror!code.constants.ImageId {
        var program: Program = .{
            .queue = self,
            .depth = depth + 1,
            .owner = generic.head.owner,
            .args = args,
            .literal_message = message,
        };
        const previous = self.program;
        defer self.program = previous;
        self.program = &program;
        const outer = self.scratch;
        defer self.scratch = outer;
        // Only the image outlives an evaluation. Most need little, and pages used before cost nothing to touch again.
        const pages = try self.pages.take(self.a);
        defer self.pages.free.appendAssumeCapacity(pages);
        var first: heap.BufferFirstAllocator = .init(pages, self.q.query_scratch orelse self.a);
        var arena: heap.ArenaAllocator = .init(first.allocator());
        defer arena.deinit();
        self.scratch = arena.allocator();
        if (self.known == null) self.known = .{ .a = self.a };
        const g = try instancing.make(self, generic, args, depth);
        return code.evaluator.image(
            self.scratch,
            self.ts,
            &g,
            &self.called,
            code.evaluator.limit,
            .{
                .known = &self.known.?,
                .source = .{
                    .context = &program,
                    .load = Program.load,
                    .enters = Program.enters,
                    .tracked = Program.tracked,
                    .located = Program.located,
                    .frozen = Program.frozen,
                    .reflect = Program.reflect,
                },
                .pool = &self.pool,
                .stage = if (self.q.kind(program.owner) == .static) .static else .constant,
                .table = &self.records,
                .vtables = &self.dispatch.vtables,
                .intrinsics = &self.dispatch.intrinsics,
                .drops = &self.drops,
            },
            &self.pool,
        );
    }

    fn replayConstUpcasts(self: *Queue, asks: ?*record.Asks, key: Item) !void {
        const ups = self.const_upcasts.get(key) orelse return;
        for (ups) |edge| {
            if (asks) |a| try a.add(.{ .recast = .{ .source = edge.source, .interface = edge.interface } });
            if (self.dispatch.const_upcast_depth != 0) try self.dispatch.const_upcast_log.append(self.a, edge);
        }
    }

    fn saveCalledUpcasts(self: *Queue, body_ptr: usize, start: usize) !void {
        const raw = self.dispatch.const_upcast_log.items[start..];
        if (raw.len == 0) return;
        var deduped: ArrayList(virtual.Key) = .empty;
        for (raw) |edge| {
            for (deduped.items) |seen| {
                if (seen.source == edge.source and seen.interface == edge.interface) break;
            } else try deduped.append(self.a, edge);
        }
        try self.called_upcasts.put(self.a, body_ptr, try deduped.toOwnedSlice(self.a));
    }

    fn saveConstUpcasts(self: *Queue, asks: ?*record.Asks, key: Item, start: usize) !void {
        const raw = self.dispatch.const_upcast_log.items[start..];
        if (raw.len == 0) return;
        var deduped: ArrayList(virtual.Key) = .empty;
        for (raw) |edge| {
            for (deduped.items) |seen| {
                if (seen.source == edge.source and seen.interface == edge.interface) break;
            } else try deduped.append(self.a, edge);
        }
        const owned = try deduped.toOwnedSlice(self.a);
        try self.const_upcasts.put(self.a, key, owned);
        if (asks) |a| {
            for (owned) |edge| try a.add(.{ .recast = .{ .source = edge.source, .interface = edge.interface } });
        }
    }

    pub fn evaluate(self: *Queue, key: Item) anyerror!void {
        const r = self.q.reads;
        if (self.pool.items.contains(key)) {
            try self.replayConstUpcasts(self.asks, key);
            return self.origins.images.met(r, key);
        }
        if (r) |x| x.open();
        defer self.origins.images.close(r, key);
        const asks = self.mute();
        defer self.asks = asks;
        const up_start = self.dispatch.const_upcast_log.items.len;
        self.dispatch.const_upcast_depth += 1;
        defer {
            self.dispatch.const_upcast_depth -= 1;
            if (self.dispatch.const_upcast_depth == 0) self.dispatch.const_upcast_log.clearRetainingCapacity();
        }
        errdefer if (self.out.constant == Def.none) {
            self.out.constant = key.def;
        };
        try self.enter();
        defer self.nested -= 1;
        if ((try self.evaluating.getOrPut(self.a, key)).found_existing) return error.ConstantCycle;
        defer _ = self.evaluating.remove(key);
        const parent = self.q.parent(key.def);
        if (self.q.kind(key.def) == .assoc_const and parent != null and self.q.kind(parent.?) == .trait) {
            var infer = types.infer.Table.codegen(self.scratch, self.ts);
            defer infer.deinit();
            var solver = types.solve.Solver(*DB.Worker).init(self.q, &infer, &self.solve_cache, T.no_args);
            const item: Item = if (self.ts.flags(key.args).has_param) open: {
                solver.env = self.bounds orelse return error.GapOpenInstance;
                const from = solver.provider(key.def, key.args) catch |err|
                    return if (err == error.AmbiguousImpl or err == error.SolverOverflow)
                        error.GapOpenInstance
                    else
                        err;
                const found = from orelse return error.GapOpenInstance;
                break :open .{ .def = found.def, .args = try fold.forCode(self.ts, found.args) };
            } else closed: {
                const found = adapters.implementing(self, &solver, key.def, key.args) catch |err|
                    return if (err == error.NonConcreteInstance) error.GapOpenInstance else err;
                break :closed .{
                    .def = found.def,
                    .args = if (found.def == key.def) key.args else try self.concrete(found.args, T.no_args),
                };
            };
            // The trait's own default stays under this key.
            if (item.def != key.def) {
                try self.evaluate(item);
                const value = self.pool.items.get(item).?;
                try self.pool.item(key, value.t, value.image);
                try self.saveConstUpcasts(asks, key, up_start);
                return;
            }
        }
        const generic = &(try self.graph(try .complete(self, key.def, key.args))).body;
        const image = try self.run(generic, key.args, self.evaluating.count());
        const t = try self.represent(generic.head.locals[0].ty, key.args);
        try self.pool.item(key, t, try self.valid(image, t, .constant));
        try self.saveConstUpcasts(asks, key, up_start);
    }

    /// `image`, when it is a value of `t`.
    pub fn valid(
        self: *Queue,
        image: code.constants.ImageId,
        t: T,
        owner: code.validity.Owner,
    ) anyerror!code.constants.ImageId {
        const fault = try code.validity.check(
            self.scratch,
            &self.validity,
            &self.layout,
            &self.pool,
            image,
            t,
            owner,
        ) orelse return image;
        self.out.fault = try fmt.allocPrint(self.a, "InvalidValue {s}: {s}", .{
            try intrinsics.typeName(self, fault.t),
            fault.problem.text(),
        });
        return error.InvalidValue;
    }

    /// A temporary that outlives its body is a constant of that body.
    pub fn promote(self: *Queue, body: *const Stored, key: Item, depth: u32) anyerror!void {
        const r = self.q.reads;
        if (self.pool.items.contains(key)) {
            try self.replayConstUpcasts(self.asks, key);
            return self.origins.images.met(r, key);
        }
        if (r) |x| x.open();
        defer self.origins.images.close(r, key);
        const index = key.promoted.?;
        if (index >= body.promoted.len or key.def != body.head.owner) return error.InvalidPromotion;
        const asks = self.mute();
        defer self.asks = asks;
        const up_start = self.dispatch.const_upcast_log.items.len;
        self.dispatch.const_upcast_depth += 1;
        defer {
            self.dispatch.const_upcast_depth -= 1;
            if (self.dispatch.const_upcast_depth == 0) self.dispatch.const_upcast_log.clearRetainingCapacity();
        }
        const inner = body.promoted[index];
        const image = try self.run(inner, key.args, depth);
        try self.pool.item(key, try self.represent(inner.head.locals[0].ty, key.args), image);
        try self.saveConstUpcasts(asks, key, up_start);
    }

    /// Each level takes room on the stack.
    fn enter(self: *Queue) error{ConstantDepth}!void {
        if (self.nested >= constants_deep) return error.ConstantDepth;
        self.nested += 1;
    }

    pub fn mute(self: *Queue) ?*record.Asks {
        const asks = self.asks;
        self.asks = null;
        return asks;
    }

    pub fn bind(self: *Queue, d: Def, depth: u32) anyerror!void {
        if (self.asks) |asks| try asks.add(.{ .static = d });
        const held = self.mute();
        defer self.asks = held;
        const thread = has(self.q, d, .thread_local);
        if (thread and self.program != null) return error.ThreadLocalInConstant;
        const linkage = adapters.linkage(self.q, d);
        if (linkage != .extern_weak and has(self.q, d, .linkage)) return error.GapLinkage;
        const node = self.q.node(d);
        if (node != .item_static) return error.GapBodyOrigin;
        const mutable = node.item_static.flags.is_mut;
        const r = self.q.reads;
        if (self.pool.statics.contains(d) or self.pool.threads.contains(d)) return self.origins.statics.met(r, d);
        if (r) |x| x.open();
        defer if (r) |x| x.touch(x.close());
        // It may point at itself.
        self.origins.statics.made(r, d);
        if (node.item_static.value == .none) {
            const owner = self.q.parent(d) orelse return error.GapExternalSymbol;
            if (thread or self.q.kind(owner) != .foreign_mod or has(self.q, d, .link_ordinal)) {
                return error.GapForeignStatic;
            }
            errdefer self.outside = true;
            if (linkage == .extern_weak) return self.weakStatic(d, owner, depth);
            const link_name = try adapters.resolveLinkName(self, d);
            if (try Sections.bound(self, d.crate, link_name)) |home| {
                return self.pool.boundary(d, home);
            }
            if (try self.dispatch.static(self, d)) |own| {
                try self.bind(own, depth);
                return self.pool.statics.put(
                    self.pool.allocator,
                    d,
                    self.pool.statics.get(own) orelse return error.GapForeignStatic,
                );
            }
            if (try self.globals.demand(self, try adapters.linkName(self.q, d), depth)) |id| {
                return self.pool.statics.put(self.pool.allocator, d, try self.pool.code(self.jobs.items[id].key));
            }
            const name = try adapters.importName(self, owner, d);
            const t = try self.represent(try self.q.typeOf(d), T.no_args);
            const opaque_type = self.ts.tag(t) == .foreign;
            const shape = if (opaque_type) null else try self.layout.get(t);
            return self.pool.foreignStatic(
                d,
                try self.out.module.internExternSym(self.a, name),
                if (shape) |x| x.size else 0,
                if (shape) |x| x.alignment else 1,
            );
        }
        if (linkage == .extern_weak) return error.GapLinkage;
        errdefer if (self.out.constant == Def.none) {
            self.out.constant = d;
        };
        try self.enter();
        defer self.nested -= 1;
        const source = self.q.fact(d, .shell);
        if (source.metadata.items[d.index].link_section) |s| {
            if (thread) return error.GapLinkSection;
            try sections.check(source, self.q.text(s));
        }
        const body = &(try self.graph(try .closed(self, d, T.no_args))).body;
        const t = try self.represent(body.head.locals[0].ty, T.no_args);
        const writes: code.constants.Image.Writes = if (mutable) .all else if (try self.frozen(t)) .none else .own;
        if (thread) return self.pool.threadLocal(d, t, try self.initial(body, t, depth, mutable), writes);
        const shape = try self.layout.get(t);
        try self.pool.begin(d, shape.size, shape.alignment, writes);
        if (self.sections.reserved.get(d)) |room| try self.pool.rooms.put(self.a, self.pool.statics.get(d).?, room);
        try self.pool.end(d, self.initial(body, t, depth, mutable));
    }

    fn initial(self: *Queue, body: *const Stored, t: T, depth: u32, mutable: bool) anyerror!code.constants.ImageId {
        return self.valid(try self.run(body, T.no_args, depth + 1), t, if (mutable) .static_mut else .static);
    }

    /// The static is not the symbol but a word that holds its address, or zero where no library has it.
    fn weakStatic(self: *Queue, d: Def, owner: Def, depth: u32) !void {
        const shape = try self.layout.get(try self.represent(try self.q.typeOf(d), T.no_args));
        if (shape.size != self.ts.word()) return error.GapLinkage;
        const target = if (try self.dispatch.static(self, d)) |own| blk: {
            try self.bind(own, depth + 1);
            break :blk self.pool.statics.get(own) orelse return error.GapForeignStatic;
        } else blk: {
            if (try self.globals.demand(self, try adapters.linkName(self.q, d), depth)) |id| {
                break :blk try self.pool.code(self.jobs.items[id].key);
            }
            const name = try fmt.allocPrint(self.a, "{s}?", .{try adapters.importName(self, owner, d)});
            break :blk try self.pool.imported(try self.out.module.internExternSym(self.a, name), 0, 1);
        };
        const value = try self.pool.holding(
            @as([8]u8, @splat(0))[0..self.ts.word()],
            self.ts.word(),
            &.{.{ .offset = 0, .target = target }},
        );
        return self.pool.static(d, value, .none);
    }

    pub fn staticLayout(self: *Queue, d: Def) !Shape {
        const body = &(try self.graph(try .closed(self, d, T.no_args))).body;
        const shape = try self.layout.get(try self.represent(body.head.locals[0].ty, T.no_args));
        return .{ .size = shape.size, .alignment = shape.alignment };
    }

    /// Whether a shared reference to a value of `t` rules out writes to it.
    pub fn frozen(self: *Queue, t: T) !bool {
        if (self.ts.tag(t) == .prim) return true;
        const lang = self.q.lang(.freeze) orelse
            return if (self.q.lang(.unsafe_cell) == null) true else error.GapFreezeTrait;
        return self.hasAuto(lang, t);
    }

    /// What `t` borrows for itself alone, if it is a `&mut` or a struct that is nothing but one, as a cursor is.
    fn unique(self: *Queue, t: T) !?T {
        var at = t;
        while (self.ts.tag(at) == .adt) {
            const info = try self.q.adt(self.ts.get(at).adt.def);
            // The last two may outlive what they point to.
            if (info.kind != .struct_ or info.flags.manually_drop or info.flags.maybe_dangling) return null;
            const shape = self.records.get(at) orelse return null;
            if (shape.refused != null) return null;
            at = self.ts.bare(try @import("../code/abi.zig").wrapped(self.ts, &self.records, shape) orelse return null);
        }
        if (self.ts.tag(at) != .ref) return null;
        const ref = self.ts.get(at).ref;
        return if (ref.mutability == .mut) ref.ty else null;
    }

    /// Whether a mutable reference to a value of `t` is the only way to it. A value that must not move may hold
    /// addresses of itself.
    pub fn movable(self: *Queue, t: T) !bool {
        if (self.ts.tag(t) == .prim) return true;
        return self.hasAuto(self.q.lang(.unpin) orelse return false, t);
    }

    fn hasAuto(self: *Queue, lang: Def, t: T) !bool {
        var table = types.infer.Table.codegen(self.scratch, self.ts);
        defer table.deinit();
        var solver = types.solve.Solver(*DB.Worker).init(self.q, &table, &self.solve_cache, T.no_args);
        const goal = try self.ts.traitGoal(lang, try self.ts.list(&.{.of(.ty, t)}));
        return switch ((try solver.prove(goal)).status) {
            .yes => true,
            .no => false,
            else => error.GapFreezeTrait,
        };
    }

    fn normal(context: *anyopaque, t: T) anyerror!T {
        const self: *Queue = @ptrCast(@alignCast(context));
        return self.unrecorded(t, T.no_args);
    }

    /// As `represent`, without a record.
    pub fn unrecorded(self: *Queue, t: T, args: T) anyerror!T {
        return self.settled(try self.normalized(t, args));
    }

    fn frame(context: *anyopaque, t: T) anyerror!layouts.Frame {
        return callable.frame(@as(*Queue, @ptrCast(@alignCast(context))), t);
    }

    /// The type a value has in code. A function item keeps the name the program gives it, wherever it
    /// stands, so that one type has one form. `demand` finds what runs under that name.
    pub fn represent(self: *Queue, term: T, args: T) anyerror!T {
        const lately = self.lately orelse lately: {
            const made = try self.a.create(Lately);
            made.* = .{};
            self.lately = made;
            break :lately made;
        };
        const r = self.q.reads;
        if (!self.ts.flags(term).has_param) {
            const place = Lately.at(term);
            const kept = &lately.closed[place];
            if (kept.term == term and term != T.err) {
                if (r) |x| x.touch(lately.closed_from[place]);
                return kept.form;
            }
            if (r) |x| x.open();
            const made = self.form(term);
            const from = if (r) |x| x.close() else reads.Ref.faulty;
            // Whoever asked depends on it, also when it failed.
            if (r) |x| x.touch(from);
            const t = try made;
            kept.* = .{ .term = term, .form = t };
            lately.closed_from[place] = from;
            return t;
        }
        const key: Question = .{ .term = term, .args = args };
        const at = Lately.at(key);
        if (lately.asked[at].term == term and lately.asked[at].args == args) {
            if (r) |x| x.touch(lately.from[at]);
            return lately.answers[at];
        }
        // Many bodies and arguments come to one type, and only that type decides the rest.
        const closed = try fold.subst(self.ts, term, args);
        if (self.ts.flags(closed).has_param) return error.GapOpenInstance;
        const t = try self.represent(closed, T.no_args);
        lately.asked[at] = key;
        lately.answers[at] = t;
        // The answer above went to its place last.
        lately.from[at] = lately.closed_from[Lately.at(closed)];
        return t;
    }

    /// What code passes to and gets from a function whose written type is `sig`.
    pub fn fnShape(self: *Queue, sig: T, args: T) anyerror!tys.FnShape {
        var s = self.ts.get(sig).sig;
        s.tys = try self.represent(s.tys, args);
        if (self.rusts(s.abi)) s.abi = .empty;
        return .of(self.ts, s);
    }

    /// Whether code passes arguments as Rust's own convention does. `rust-call` does, as its last parameter is one
    /// tuple here. `rust-cold` and `rust-preserve-none` only ask LLVM to save fewer registers in the callee, or to
    /// place it far away. Only Rust calls them, and only blaze writes both sides, so its own convention keeps every
    /// promise that Rust makes of them. Their types stay apart until here.
    fn rusts(self: *const Queue, abi: ids.Symbol) bool {
        if (abi == .empty) return false;
        if (abi == self.tupled) return true;
        const name = self.q.text(abi);
        return mem.eql(u8, name, "rust-cold") or mem.eql(u8, name, "rust-preserve-none");
    }

    fn form(self: *Queue, closed: T) anyerror!T {
        return self.settled(try self.concrete(closed, T.no_args));
    }

    fn settled(self: *Queue, t: T) anyerror!T {
        const Walk = struct {
            queue: *Queue,

            pub fn visit(w: @This(), x: T) anyerror!T {
                return switch (w.queue.ts.get(x)) {
                    .sig => |sig| {
                        var s = sig;
                        s.tys = try w.visit(sig.tys);
                        if (w.queue.rusts(s.abi)) s.abi = .empty;
                        return w.queue.ts.make(.{ .sig = s });
                    },
                    .ref, .ptr, .slice, .array, .tuple, .list, .fn_ptr => fold.mapChildren(w.queue.ts, x, w),
                    else => x,
                };
            }
        };
        return Walk.visit(.{ .queue = self }, t);
    }

    /// The type that code uses for `term`, its layout recorded.
    pub fn concrete(self: *Queue, term: T, args: T) anyerror!T {
        const result = try self.normalized(term, args);
        try code.records_api.remember(&self.records, self.a, &self.layout, result);
        return result;
    }

    /// Records nothing. A layout asks this for a field's type, also for the field behind a pointer to the
    /// type that it is computing, whose own layout has no answer yet.
    pub fn normalized(self: *Queue, term: T, args: T) anyerror!T {
        const ts = self.ts;
        var result = if (args == T.no_args) term else try fold.subst(ts, term, args);
        const open = ts.flags(result);
        if (!(open.has_param or
            open.has_infer or
            open.has_placeholder or
            open.has_unevaluated or
            open.has_alias or
            open.has_region or
            open.has_err))
        {
            return result;
        }
        if (open.has_param or open.has_infer or open.has_placeholder) {
            result = try fold.forCode(ts, result);
            const left = ts.flags(result);
            if (left.has_param or left.has_infer or left.has_placeholder) return error.GapOpenInstance;
        }
        if (ts.flags(result).has_unevaluated) {
            var constants: Constants = .{ .queue = self };
            result = try constants.visit(result);
        }
        // A projection can name a hidden type, and its answer can hold another.
        var steps: u32 = 0;
        while (ts.flags(result).has_alias) : (steps += 1) {
            if (steps == 128) return error.OpaqueReturnDepth;
            // `<V as Tr<'static>>::A`: the lifetimes in `V` are erased, and an impl can ask for the same one in both.
            result = try fold.forCode(ts, result);
            const before = result;
            var reveal: Reveal = .{ .queue = self };
            result = try reveal.visit(result);
            if (!ts.flags(result).has_alias) break;
            var table = types.infer.Table.codegen(self.scratch, ts);
            defer table.deinit();
            var solver = types.solve.Solver(*DB.Worker).init(self.q, &table, &self.solve_cache, T.no_args);
            if ((try solver.normalize(&result)).status != .yes or result == before) {
                return adapters.missing(self, before, before, error.GapInstanceNormalization);
            }
        }
        result = try fold.forCode(ts, result);
        const f = ts.flags(result);
        if (f.has_err or f.has_infer or f.has_placeholder or f.has_param) return error.GapOpenInstance;
        if (f.has_alias) return adapters.missing(self, result, result, error.GapInstanceNormalization);
        return result;
    }

    pub fn howOf(self: *const Queue, job: Job) *const Job.Made {
        return if (job.made == .source) &Job.Made.source else self.mades.items[@backingInt(job.made) - 1];
    }

    /// For `Job.made`.
    pub fn ownOf(self: *Queue, made: Job.Made) !Job.Own {
        const kept = try self.a.create(Job.Made);
        kept.* = made;
        try self.mades.append(self.a, kept);
        return @fromBackingInt(math.cast(u32, self.mades.items.len) orelse return error.TooManyInstances);
    }

    /// Of a prepared job.
    pub fn workOf(self: *const Queue, i: usize) *Job.Work {
        return self.works.list.items[i - self.works.from];
    }

    /// The jobs before `i` are done.
    pub fn done(self: *Queue, i: usize) void {
        self.works.from = i;
        self.works.list.clearRetainingCapacity();
    }

    /// The one way into the queue. Jobs are prepared one after another, so whoever asks first is the same in each run.
    pub fn append(self: *Queue, job: Job) !void {
        const id = math.cast(u32, self.jobs.items.len) orelse return error.TooManyInstances;
        var added = job;
        added.parent = self.preparing orelse id;
        // Fewer jobs than the limit allows cannot name one function too often.
        const limit = recursion.of(self.q);
        if (job.depth > limit and try self.again(job.key, added.parent) > limit) return error.InstanceDepth;
        try self.jobs.append(self.a, added);
        self.out.chain = @max(self.out.chain, job.depth);
    }

    /// How many instances of the function of `key` lie between job `from` and the start of the program. As in rustc,
    /// four drops count as one, because a value has a drop for each type inside it.
    fn again(self: *Queue, key: T, from: u32) !usize {
        const def = self.ts.get(key).fn_def.def;
        var count: usize = 0;
        var at = from;
        while (at < self.jobs.items.len) {
            const job = self.jobs.items[at];
            if (self.ts.get(job.key).fn_def.def == def) count += 1;
            if (job.parent == at) break;
            at = job.parent;
        }
        return if (self.q.lang(.drop_glue) == def) count / 4 else count;
    }

    pub fn demand(self: *Queue, key: T, depth: u32) anyerror!void {
        if (self.asks) |asks| try asks.add(.{ .function = key });
        const asks = self.mute();
        defer self.asks = asks;
        const r = self.q.reads;
        if (self.ids.contains(key)) return self.origins.demanded.met(r, key);
        if (r) |x| x.open();
        defer if (r) |x| x.touch(x.close());
        self.origins.demanded.made(r, key);
        const target = try self.dispatch.resolve(self, key);
        // `resolve` registers an interface's methods when it first meets one of them.
        if (self.dispatch.vtables.methods.contains(key)) {
            _ = try self.dispatch.vtables.registerSite(self.a, key);
            return;
        }
        if (target != key) {
            try self.demand(target, depth);
            if (self.ids.get(target)) |instance| try self.ids.put(self.a, key, instance);
            return;
        }
        if (self.madeOf(key)) |cl| {
            const id = math.cast(u32, self.jobs.items.len) orelse return error.TooManyInstances;
            try self.ids.put(self.a, key, .{ .id = id, .signature = cl.signature });
            try self.append(.{ .key = key, .depth = depth });
            return;
        }
        const f = self.ts.get(key).fn_def;
        const q = self.q;
        if (q.kind(f.def) != .fn_ and q.kind(f.def) != .assoc_fn) return error.GapCallableShim;
        if (q.node(f.def) != .item_fn) return error.GapBodyOrigin;
        switch ((try self.dispatch.marksOf(self, f.def)).linkage) {
            .external => {},
            // A weak declaration is null where nothing defines it, which a call cannot say.
            .weak => if (q.node(f.def).item_fn.body == .none) return error.GapLinkage,
            .extern_weak, .other => return error.GapLinkage,
        }
        const forward = self.dispatch.forwards.get(key);
        const foreign = forward == null and q.node(f.def).item_fn.body == .none;
        const signature = try q.signature(f.def);
        const sig = try self.fnShape(signature.sig, f.args);
        const abi = sig.get(self.ts).abi;
        const foreign_abi = if (abi == .empty) null else self.follows(abi);
        // Of a convention that only the text knows, the text is all there is. Nothing but text can call it.
        const custom = forward == null and
            !foreign and
            mem.eql(u8, q.text(abi), "custom") and
            (try self.dispatch.marksOf(self, f.def)).naked;
        if (abi != .empty and foreign_abi == null and !custom) {
            if (!mem.eql(u8, q.text(abi), "llvm-intrinsic")) return error.GapAbi;
            self.out.fault = try fmt.allocPrint(self.a, "GapVendorIntrinsic {s}", .{try adapters.linkName(q, f.def)});
            return error.GapVendorIntrinsic;
        }
        var c_sig = sig;
        if (foreign) {
            if (q.parent(f.def)) |owner| {
                if (q.kind(owner) == .foreign_mod and foreign_abi != null and !has(q, owner, .link)) {
                    if (try self.globals.demand(self, try adapters.linkName(q, f.def), depth)) |id| {
                        return self.ids.put(self.a, key, .{ .id = id, .signature = sig });
                    }
                }
            }
        }
        if (!foreign and !f.def.isMade()) {
            if (adapters.exported(q, f.def)) |raw| if (!adapters.validSymbol(q.text(raw))) return error.GapForeignName;
        }
        const symbol = if (try self.dispatch.symbol(self, f.def)) |name| blk: {
            var s = sig.get(self.ts);
            s.abi = self.c.c();
            c_sig = try .of(self.ts, s);
            break :blk try self.out.module.internExternSym(self.a, name);
        } else if (foreign) blk: {
            const owner = q.parent(f.def) orelse return error.GapExternalSymbol;
            if (q.kind(owner) != .foreign_mod) return adapters.unwritten(self, f.def, f.args, error.GapMethodDispatch);
            // Rust's own convention: a crate that uses this one can still define it, a C library cannot.
            if (foreign_abi == null) {
                if (try self.globals.demand(self, try adapters.linkName(q, f.def), depth) != null) {
                    return error.GapForeignAbi;
                }
            }
            const gives = foreign_abi == null and
                self.out.loads != null and
                loaded.isGiven(adapters.normalize(self.out.target, try adapters.linkName(q, f.def)));
            if (foreign_abi == null and !self.open and !gives) {
                const raw = adapters.normalize(self.out.target, try adapters.linkName(q, f.def));
                const display = mem.cutPrefix(u8, raw, "\x01") orelse raw;
                self.out.fault = try fmt.allocPrint(self.a, "UndefinedRustSymbol {s}", .{display});
                return error.UndefinedRustSymbol;
            }
            if (has(q, f.def, .link_ordinal)) return error.GapForeignName;
            const name = try adapters.importName(self, owner, f.def);
            // No library has it: the program that opens the module writes its address.
            break :blk try self.out.module.internExternSym(
                self.a,
                if (gives) try fmt.allocPrint(self.a, "{s}?", .{name}) else name,
            );
        } else null;
        if (symbol != null and (foreign_abi != null or try self.dispatch.symbol(self, f.def) == null)) {
            const id = math.cast(u32, self.foreign.items.len) orelse return error.TooManyInstances;
            try self.foreign.append(self.a, f.def);
            return self.ids.put(self.a, key, .{ .id = id, .signature = sig, .how = try .foreign(symbol.?) });
        }
        const id = math.cast(u32, self.jobs.items.len) orelse return error.TooManyInstances;
        try self.ids.put(self.a, key, .{
            .id = id,
            .signature = sig,
            .how = .located(try self.dispatch.tracks(self, f.def)),
        });
        var job: Job = .{ .key = key, .depth = depth };
        if (symbol != null or foreign_abi != null or forward != null) {
            job.made = try self.ownOf(.{
                .external = symbol,
                .external_signature = c_sig,
                .foreign = foreign_abi,
                .forward = forward,
            });
        }
        try self.append(job);
        if (forward) |to| if (to) |provider| try self.demand(provider, depth + 1);
    }

    /// What a function or a pointer that names `abi` follows here, null where `abi` is Rust's own or has no code.
    pub fn follows(self: *const Queue, abi: ids.Symbol) ?ssa.convention.Target {
        return self.c.follows(abi, self.out.target orelse return null);
    }

    /// Something takes the function's address, so an instance with a location needs a shim.
    pub fn addressed(self: *Queue, key: T, depth: u32) anyerror!void {
        if (self.asks) |asks| try asks.add(.{ .address = key });
        const asks = self.mute();
        defer self.asks = asks;
        const chosen = try self.dispatch.resolve(self, key);
        // Of an object's method this program has only slots, so a pointer needs a function that asks the table.
        const target = if (self.dispatch.vtables.methods.contains(key)) try callable.indirect(self, key) else chosen;
        if (target != key) {
            if (target != chosen) try self.demand(target, depth);
            try self.addressed(target, depth);
            if (self.ids.get(target)) |instance| try self.ids.put(self.a, key, instance);
            return;
        }
        return self.pointed(key, depth);
    }

    /// `addressed` for a key that names its own code.
    fn pointed(self: *Queue, key: T, depth: u32) !void {
        const instance = self.ids.getPtr(key) orelse return;
        if (instance.how.kind != .located) return;
        const id = math.cast(u32, self.jobs.items.len) orelse return error.TooManyInstances;
        try self.append(.{ .key = key, .depth = depth, .made = try self.ownOf(.{ .shim = instance.id }) });
        instance.how = try .shimmed(id);
    }

    pub fn seed(self: *Queue, d: Def) !void {
        try self.demand(try self.ts.make(.{ .fn_def = .{ .def = d, .args = T.no_args } }), 1);
    }

    // A constant's body can fail inside another body: the innermost step is the cause.
    fn refused(self: *Queue, step: Step, err: anyerror) anyerror {
        if (self.out.step == null) self.out.step = step;
        return err;
    }

    pub fn madeOf(self: *const Queue, key: T) ?callable.Made {
        const found = self.made.get(key) orelse return null;
        self.origins.made.met(self.q.reads, key);
        return found;
    }

    /// The body that runs under the name `key`: one made for it, or its owner's, instantiated.
    pub fn named(self: *Queue, key: T) anyerror!*const Stored {
        if (self.madeOf(key)) |cl| return cl.body;
        const f = self.ts.get(key).fn_def;
        return &(try self.graph(try .closed(self, f.def, f.args))).body;
    }

    /// `reason` why the body of `d` is refused. A constant that calls `d` is not wrong itself, so it names `d`.
    /// `Failure.told` names the constants.
    fn inBody(self: *Queue, d: Def, reason: []const u8) A.Error![]const u8 {
        const called = self.nested != 0 and switch (self.q.kind(d)) {
            .fn_, .assoc_fn => true,
            else => false,
        };
        return if (called) typed_tree.Refusal.during(self.a, reason, self.q.text(self.q.name(d))) else reason;
    }

    fn flowFault(self: *Queue, d: Def, fault: @import("../flow/fault.zig").Fault) anyerror {
        self.out.fault = self.inBody(d, @tagName(fault.code)) catch |err| return err;
        self.out.flow_site = .{ .crate = d.crate, .origin = fault.origin };
        return self.refused(.flow, error.FlowFault);
    }

    /// The body of `d` as its source says it, with its types.
    pub fn checkedBody(self: *Queue, d: Def) anyerror!*const bodies.Checked.Kept {
        const q = self.q;
        const prior = q.faults.items.len;
        const found = bodies.checked(q, d) catch |err|
            return self.refused(.bodies, if (err == error.Cycle) error.BodyNeedsItself else err);
        switch (found.*) {
            .body => |*b| return b,
            .faults => |fs| {
                const f = fs[0];
                self.out.fault = try self.inBody(d, try f.reason(self.a));
                if (f.member) self.out.member = q.text(f.name);
                return self.refused(.bodies, if (f.code.state() == .gap) error.GapBody else error.BodyFault);
            },
            .refused => |r| {
                try r.recall(q, prior);
                return self.refused(.bodies, r.err);
            },
        }
    }

    /// Whether arithmetic in `d` is checked in this queue: always in constant evaluation, or when `d` inherits
    /// overflow checks and the program enables them.
    fn checkedGraph(self: *const Queue, d: Def) bool {
        return self.program != null or (self.overflow and written.inherits(self.q, d));
    }

    /// Answer for `core::intrinsics::{overflow_checks,ub_checks}` inside `owner`. Constants always enable checks so
    /// every crate sees one compile-time value; runtime honors crate options and inherited/preserved attributes.
    pub fn runtimeCheck(self: *const Queue, owner: Def, kind: @FieldType(cfg.Rvalue, "runtime_check")) bool {
        if (self.program != null) return true;
        return switch (kind) {
            .overflow => if (owner.isMade())
                self.overflow
            else
                written.overflows(self.q, owner) or (self.overflow and written.inherits(self.q, owner)),
            .ub => if (owner.isMade())
                self.ub_checks
            else
                self.q.db.crates.inReuseKey()[owner.crate].options.ub_checks or
                    (self.ub_checks and written.preservesUb(self.q, owner)),
            .contracts => false,
        };
    }

    /// The graph that runs for `key`, and those of the closures in it. One graph serves all arguments,
    /// and `instance.zig` answers what it asks about them. Two things need the arguments earlier: the
    /// members that an `inline for` visits, and whether a type owes something that only the body can pay.
    /// Every operation of a constant is checked, and of a function that runs in one. A closure in a
    /// constant is neither: it only runs in the program, and flow builds it without these checks.
    pub fn graph(self: *Queue, key: Key) anyerror!*const Family {
        const d = key.def;
        const q = self.q;
        const prev = q.current;
        defer q.current = prev;
        q.current = d.owner();
        const checked = try self.checkedBody(d);
        const checked_graph = self.checkedGraph(d);
        const whole: ?*const Family = if (checked.unrolled != 0) null else whole: {
            const prior = q.faults.items.len;
            const found = graphs.graph(q, d, checked_graph) catch |err|
                return self.refused(.flow, if (err == error.Cycle) error.BodyNeedsItself else err);
            break :whole switch (found.*) {
                .family => |*f| f,
                .fault => |fault| return self.flowFault(key.def, fault),
                .refused => |r| {
                    try r.recall(q, prior);
                    return self.refused(.flow, r.err);
                },
            };
        };
        if (whole) |f| if (!q.db.obligations or !try self.varies(d, checked)) return f;
        const slot: Narrow = .{ .key = key, .in_const = checked_graph };
        const r = q.reads;
        if (self.narrow.get(slot)) |known| {
            self.origins.narrow.met(r, slot);
            return known;
        }
        if (r) |x| x.open();
        defer self.origins.narrow.close(r, slot);
        const made = try self.a.create(Family);
        const body = try checked.open(self.scratch, .instances);
        made.* = if (whole == null) try self.unrolledGraph(key, &body) else made: {
            // The generic graph is the proof. What the arguments make a type owe is still checked.
            var typed = try self.visit(body.t, key.args);
            typed.args = key.args;
            break :made switch (try self.flow(key, &body.h, &typed, .instance)) {
                .family => |f| f,
                .fault => |fault| return self.flowFault(key.def, fault),
                .refused => unreachable,
            };
        };
        try self.narrow.put(self.a, slot, made);
        return made;
    }

    fn flow(self: *Queue, key: Key, h: *const hir.Body, t: *const typed_tree.Typed, part: flows.Part) !graphs.Graph {
        const d = key.def;
        const q = self.q;
        if (t.member_goals.len != 0) {
            var table = types.infer.Table.codegen(self.scratch, self.ts);
            defer table.deinit();
            var solver = types.solve.Solver(*DB.Worker).init(q, &table, &self.solve_cache, T.no_args);
            for (t.member_goals) |g| {
                const goal = try self.normalized(g.pred, T.no_args);
                switch ((try solver.prove(goal)).status) {
                    .yes => {},
                    .no => return .{ .fault = .{ .code = .bound, .origin = h.expr_origins[@backingInt(g.at)] } },
                    .ambiguous => return error.GapAmbiguousMemberBound,
                    .overflow => return error.GapMemberBoundOverflow,
                }
            }
        }
        const checks = self.checkedGraph(d) or (q.kind(d) != .fn_ and q.kind(d) != .assoc_fn);
        const output = try self.normalized(try graphs.declared(self.ts, q, d), key.args);
        var children: ArrayList(Body) = .empty;
        const result = flows.family(
            self.scratch,
            self.ts,
            q,
            if (part == .instance) &self.solve_cache else &self.proof_cache,
            h,
            t,
            output,
            q.db.crates.inReuseKey()[d.crate].options.edition,
            checks,
            &children,
            part,
        ) catch |err| return self.refused(.flow, err);
        return switch (result) {
            .fault => |f| .{ .fault = f },
            .body => |b| .{ .family = try graphs.keep(self.a, .stays, self.scratch, self.ts, q, b, children.items) },
        };
    }

    fn unrolledGraph(self: *Queue, key: Key, checked: *const bodies.Checked.Body) !Family {
        const base = (try self.q.generics(key.def)).count();
        const instance = try unrolling.arguments(self.scratch, self.ts, key.args, base, checked.h.unrolled);
        var typed = try self.visit(checked.t, instance);
        typed.args = instance;
        const all = try self.unrolled(&checked.h, &typed, base, math.maxInt(u32));
        const fault = switch (try self.flow(key, &all.h, &all.t, .unrolled)) {
            .family => |f| return f,
            .fault => |f| f,
            .refused => unreachable,
        };
        // A fault stays when copies are added, so its first copy is a binary search.
        var low: u32 = 0;
        var high = all.copies;
        while (low < high) {
            const most = low + (high - low) / 2;
            const some = try self.unrolled(&checked.h, &typed, base, most);
            const step = self.out.step;
            const same = if (self.flow(key, &some.h, &some.t, .unrolled)) |r|
                r == .fault and r.fault.code == fault.code
            else |_|
                false;
            self.out.step = step;
            if (same) high = most else low = most + 1;
        }
        self.out.member = self.q.text((try self.unrolled(&checked.h, &typed, base, low)).last);
        return self.flowFault(key.def, fault);
    }

    /// Whether the types of the body change on the way to an instance.
    fn varies(self: *Queue, d: Def, checked: *const bodies.Checked.Kept) !bool {
        return checked.projects or
            (try self.q.generics(d)).count() != 0 or
            self.ts.flags(try graphs.declared(self.ts, self.q, d)).has_alias;
    }

    /// At most `most` copies of the members of each loop, with the types that only a member decides.
    fn unrolled(self: *Queue, h: *const hir.Body, t: *const typed_tree.Typed, base: u32, most: u32) !unrolling.Body {
        var all = try unrolling.unroll(self, self.scratch, h, t, base, most);
        const args = all.t.args;
        all.t = try self.visit(all.t, args);
        all.t.args = args;
        return all;
    }

    /// What ends a value of the closed type `t`.
    pub fn ending(self: *Queue, t: T, end: glue.End) !ends.Glue {
        const key: ends.Ended = .{ .t = t, .end = end };
        const r = self.q.reads;
        if (self.drops.get(key)) |known| {
            self.origins.drops.met(r, key);
            return known;
        }
        if (r) |x| x.open();
        defer self.origins.drops.close(r, key);
        const owes = end == .shell or owes: {
            var table = types.infer.Table.codegen(self.scratch, self.ts);
            defer table.deinit();
            var solver = types.solve.Solver(*DB.Worker).init(self.q, &table, &self.solve_cache, T.no_args);
            break :owes try types.select.needsDrop(&solver, t);
        };
        const made: ends.Glue = if (owes) .{ .item = try glue.item(self.ts, self.q, t, end) } else .trivial;
        try self.drops.put(self.a, key, made);
        return made;
    }

    pub fn softFloat(self: *Queue, routine: soft.Routine, depth: u32) !void {
        if (self.asks) |asks| try asks.add(.{ .routine = routine });
        const asks = self.mute();
        defer self.asks = asks;
        if (self.routines.contains(routine)) return;
        const name = @tagName(routine);
        errdefer self.outside = true;
        if (try self.dispatch.routine(self, name)) |def| {
            const key = try self.ts.make(.{ .fn_def = .{ .def = def, .args = T.no_args } });
            try self.demand(key, depth + 1);
            const instance = self.ids.get(key) orelse return error.GapFloatRoutine;
            if (self.follows(instance.signature.get(self.ts).abi) != self.out.target) return error.GapFloatRoutine;
            self.routines.put(routine, instance);
        } else {
            // `core` comes before the crate that defines them. Its position in `foreign` is never read.
            self.routines.put(routine, .{
                .id = math.maxInt(ssa.FnId),
                .how = try .foreign(try self.out.module.internExternSym(self.a, name)),
                .signature = try routine.type(self.ts, self.c.c()),
            });
        }
    }

    /// The types of a checked body, for `args`. Drops are elaborated from them, so each names what it owns.
    fn visit(self: *Queue, v: anytype, args: T) anyerror!@TypeOf(v) {
        const V = @TypeOf(v);
        if (V == T) {
            const t = try fold.subst(self.ts, v, args);
            // In the template of a member loop a type still names the member. `unrolled` resolves its copies.
            const f = self.ts.flags(t);
            return if (f.has_alias and !f.has_param) self.normalized(t, T.no_args) else t;
        }
        var out = v;
        switch (@typeInfo(V)) {
            .@"struct" => inline for (comptime std.meta.fieldNames(V)) |field| {
                @field(out, field) = try self.visit(@field(v, field), args);
            },
            .@"union" => switch (v) {
                inline else => |payload, tag| out = @unionInit(V, @tagName(tag), try self.visit(payload, args)),
            },
            .pointer => {
                const copy = try self.scratch.alloc(std.meta.Elem(V), v.len);
                for (v, copy) |x, *dest| dest.* = try self.visit(x, args);
                return copy;
            },
            .optional => if (v) |x| return try self.visit(x, args),
            else => {},
        }
        return out;
    }

    /// Demands the functions that newly placed memory points at. A record names that memory, so the body that
    /// happened to place it does not ask for them.
    pub fn placed(self: *Queue, depth: u32) anyerror!void {
        const asks = self.mute();
        defer self.asks = asks;
        while (self.pool.wanted.pop()) |item| {
            try self.demand(item, depth);
            try self.addressed(item, depth);
        }
    }

    pub fn hold(self: *Queue, lit: @FieldType(@FieldType(cfg.Constant, "value"), "bytes")) !void {
        const image = self.pool.literals.get(lit) orelse try self.pool.literal(lit, self.q.text(lit.text));
        if (self.program == null and self.pool.image(image).state != .placed) try self.pool.place(image, false);
    }

    /// A `&'static str`, of type `t`, that no source spells.
    pub fn string(self: *Queue, text: []const u8, t: T) !cfg.Operand {
        const k: cfg.Constant = .{ .ty = t, .value = .{ .bytes = .{ .text = try self.q.symbol(text), .kind = .str } } };
        try self.hold(k.value.bytes);
        if (self.program == null) try self.pool.reach(self.ts, k);
        return .{ .constant = k };
    }

    fn options(self: *Queue, i: usize) calls.Options {
        return .{
            .assertions = self.workOf(i).assertions,
            .frozen_inputs = self.workOf(i).frozen_inputs,
            .exclusive_inputs = self.workOf(i).exclusive_inputs,
            .returns = self.workOf(i).returns,
            .instances = &self.ids,
            .vtables = &self.dispatch.vtables,
            .intrinsics = &self.dispatch.intrinsics,
            .records = &self.records,
            .drops = &self.drops,
            .pool = &self.pool,
            .c_abi = self.c,
            .routines = &self.routines,
            .unwinding = self.unwinding,
            .location = if (self.ids.get(self.jobs.items[i].key)) |instance| instance.location() else false,
            .export_c = self.howOf(self.jobs.items[i]).foreign,
            .target = self.out.target,
        };
    }

    /// Whether the key names an item of a crate, not code made here.
    fn sourced(self: *const Queue, key: T) bool {
        return !self.ts.get(key).fn_def.def.isMade();
    }

    pub fn lower(self: *Queue, i: usize, a: A) !ssa.Function {
        const job = self.jobs.items[i];
        const made = self.howOf(job);
        const mine = self.workOf(i);
        if (mine.linked) |l| return record.link(a, l.code.?, l.sites);
        if (made.machine) |m| {
            return assembly.lower(
                a,
                self.ts,
                m,
                if (self.sourced(job.key)) null else self.ids.get(job.key).?.signature,
            );
        }
        if (made.nonshared) |entry| return nonshared.lower(a, &self.out.module, entry);
        if (made.bounds) |target| return adapters.bounds(a, target, self.ids.get(job.key).?.location());
        var opts = self.options(i);
        if (self.out.cell) |cell| {
            if (mine.body) |body| {
                if (body.owner == cell.entry) {
                    const slots = try a.alloc(?u32, body.locals.len);
                    defer a.free(slots);
                    @memset(slots, null);
                    const n = @min(slots.len, cell.slots.len);
                    @memcpy(slots[0..n], cell.slots[0..n]);
                    opts.slots = slots;
                    return code.lowerWith(a, self.ts, body, opts);
                }
            }
        }
        if (made.forward) |to| {
            return adapters.forward(
                a,
                self.ts,
                self.ids.get(job.key).?.signature,
                if (to) |target| self.ids.get(target).? else null,
                opts,
            );
        }
        if (made.shim != null) {
            return calls.shim(
                a,
                self.ts,
                self.ids.get(job.key).?,
                adapters.definitionSite(self.q, self.ts.get(job.key).fn_def.def),
                opts,
            );
        }
        if (made.external) |symbol| return adapters.thunk(a, self.ts, made.external_signature.?, symbol, opts);
        if (made.foreign != null and self.ids.get(job.key).?.signature.get(self.ts).flags.variadic) {
            opts.variadic_definition = .parameter;
        }
        return code.lowerWith(a, self.ts, mine.body.?, opts);
    }

    /// Makes the code of a job and drops it.
    fn tryLower(self: *Queue, i: usize, a: A) !void {
        const f = try self.lower(i, a);
        if (self.digests) |all| self.workOf(i).digest = try all.of(a, &f);
        if (self.forms) |all| try all.note(a, self.ts, &self.records, self.workOf(i).body, &f);
    }

    fn seedConcrete(self: *Queue, d: Def) !void {
        const node = self.q.node(d);
        if (node != .item_fn) return error.GapBodyOrigin;
        if (node.item_fn.body == .none or (try self.q.generics(d)).count() != 0) return;
        try self.seed(d);
    }

    pub fn prepare(self: *Queue, i: usize) !void {
        self.preparing = @intCast(i);
        defer self.preparing = null;
        self.opened = null;
        // An instance has one job in a program, so nothing opens its graph after this. A lane's job is only a part of
        // it.
        defer if (self.asks == null) if (self.opened) |kept| kept.leave(self.q.db.passing);
        const fresh = try self.scratch.create(Job.Work);
        fresh.* = .{};
        std.debug.assert(i == self.works.from + self.works.list.items.len);
        try self.works.list.append(self.a, fresh);
        const job = self.jobs.items[i];
        const how = self.howOf(job);
        if (how.external == null and
            how.machine == null and
            how.nonshared == null and
            how.bounds == null and
            how.shim == null and
            how.forward == null)
        {
            const f = self.ts.get(job.key).fn_def;
            self.out.at = f.def;
            const source = self.q.fact(f.def, .shell);
            if (source.metadata.items[f.def.index].link_section) |s| {
                if (!try sections.plainCode(source, self.q.text(s))) return error.GapLinkSection;
            }
            if ((try self.dispatch.marksOf(self, f.def)).naked) {
                if (self.asks != null) self.outside = true;
                const machine = try assembly.naked(self, &(try self.named(job.key)).head, f.args, job.depth);
                var made = how.*;
                made.machine = machine;
                const own = try self.ownOf(made);
                self.jobs.items[i].made = own;
                return;
            }
            if (try self.adopt(i)) return if (self.compare) self.confirm(i);
            return self.instantiate(i);
        }
        if (how.shim != null) {
            try self.locations.at(self, adapters.definitionSite(self.q, self.ts.get(job.key).fn_def.def), false);
        }
        // Only the arguments pass through these, and their caller can be a record, which needs no layouts here.
        if (how.shim != null or how.forward != null or how.external != null) {
            for (self.ids.get(job.key).?.signature.items(self.ts)) |t| {
                try code.records_api.remember(&self.records, self.a, &self.layout, t.term());
            }
        }
    }

    fn fixedScalar(t: T) bool {
        if (t == T.unit) return true;
        const prim = tys.primOf(t) orelse return false;
        return prim != .usize and prim != .isize;
    }

    // Function items have no storage. A local function pointer is an opaque
    // table index, never a native address or part of the public signature.
    fn checkFixedLocals(ts: tys.Types, g: *const Body) !void {
        for (g.locals) |local| {
            if (fixedScalar(local.ty)) continue;
            if (ts.tag(local.ty) == .fn_def) continue;
            if (ts.tag(local.ty) != .fn_ptr) return error.InvalidRootType;
            const sig = ts.get(ts.get(local.ty).fn_ptr.sig).sig;
            if (sig.flags.variadic or sig.abi != .empty) return error.InvalidRootAbi;
            for (ts.items(sig.tys)) |arg| if (!fixedScalar(arg.term())) return error.InvalidRootType;
        }
        for (g.statements) |stmt| {
            if (stmt != .assign or stmt.assign.value != .cast) continue;
            const cast = stmt.assign.value.cast;
            if (cast.kind != .expose_address and cast.kind != .transmute) continue;
            const from = try cfg.operandType(ts, g.locals, g.projections, cast.value);
            if (ts.tag(from) == .fn_ptr or ts.tag(cast.ty) == .fn_ptr) return error.InvalidRootType;
        }
    }

    /// Makes the instance of job `i` in this queue.
    fn instantiate(self: *Queue, i: usize) !void {
        const job = self.jobs.items[i];
        // A record named it, so nothing here has resolved it.
        _ = try callable.find(self, job.key);
        const g = g: {
            const f = self.ts.get(job.key).fn_def;
            self.edges = if (self.panic == .abort) .none else if (try self.quiet(job.key)) .end else .kept;
            const stored = try self.named(job.key);
            self.opened = stored;
            break :g try instancing.make(self, stored, f.args, job.depth);
        };
        if (self.out.roots.len != 0 and self.out.roots[0].signature == .fixed) {
            try checkFixedLocals(self.ts, &g);
        }
        if (self.edges != .none) try self.landings(g, job.depth);
        const assertions = try adapters.assertions(self, g, job.depth);
        self.workOf(i).assertions = assertions;
        const body = try self.scratch.create(Body);
        body.* = g;
        self.workOf(i).body = body;
        // Record trait dependencies before parallel lowering. An ambiguous
        // Freeze goal gives the optimizer no permission to move loads.
        for (g.locals[1..][0..@min(g.args, ssa.MAX_PARAMS)], 0..) |arg, index| {
            if (try self.unique(arg.ty)) |target| {
                const alone = self.movable(target) catch |err| switch (err) {
                    error.GapFreezeTrait => false,
                    else => return err,
                };
                if (!alone) continue;
                // Behind a wrapper nothing else asks how large it is. Without an answer the promise has no size.
                code.records_api.remember(&self.records, self.a, &self.layout, target) catch |err|
                    if (err == error.OutOfMemory) return error.OutOfMemory;
                self.workOf(i).exclusive_inputs |= @as(u32, 1) << @intCast(index);
                continue;
            }
            if (self.ts.tag(arg.ty) != .ref) continue;
            const ref = self.ts.get(arg.ty).ref;
            const tag = self.ts.tag(ref.ty);
            if (tag != .adt and tag != .tuple) continue;
            const stable = self.frozen(ref.ty) catch |err| switch (err) {
                error.GapFreezeTrait => false,
                else => return err,
            };
            if (stable) self.workOf(i).frozen_inputs |= @as(u32, 1) << @intCast(index);
        }
        self.workOf(i).returns = try self.promised(&g);
        try self.locations.body(self, &g, self.options(i));
    }

    /// What the functions that `g` calls prove of their results. The instance rests on their bodies too, so this
    /// is asked while its reads are recorded.
    fn promised(self: *Queue, g: *const Body) ![]const @import("../code/abi.zig").Returns {
        var list: ArrayList(@import("../code/abi.zig").Returns) = .empty;
        for (g.blocks) |block| {
            if (block.terminator != .call or block.terminator.call.callee != .constant) continue;
            const t = block.terminator.call.callee.constant.ty;
            if (self.ts.tag(t) != .fn_def) continue;
            const bounds = try @import("../flow/contracts.zig").promised(self.q, self.ts.get(t).fn_def.def);
            if (bounds.len == 0) continue;
            for (list.items) |x| {
                if (x.callee == t) break;
            } else try list.append(self.scratch, .{ .callee = t, .bounds = bounds });
        }
        return list.items;
    }

    /// Links the record of job `i`. False: this program makes the instance.
    fn adopt(self: *Queue, i: usize) !bool {
        const job = self.jobs.items[i];
        if (job.made != .source) return false;
        const ahead = if (self.ahead) |h| h.made.get(job.key) else null;
        if (ahead) |known| if (self.out.kept) |k| if (known.from) |from| try k.use(k.of, job.key, known.record, from);
        const known = if (ahead) |x|
            x.record
        else
            try (if (self.shared[tys.layerOf(job.key)]) |*s| s else return false).find(self, job.key);
        if (known.result == .private) return false;
        // Records are made at the default limit. Below what a goal needed, or where one hit it, the answer can be
        // another.
        const limit = recursion.of(self.q);
        if (limit != recursion.default and known.deepest >= recursion.goals(@min(limit, recursion.default))) {
            return false;
        }
        const numbers = try self.a.alloc(Linked.Number, known.needs.len);
        for (known.needs, numbers) |need, *to| to.* = try self.provide(need, job.depth) orelse return false;
        const linked = try self.a.create(Linked);
        switch (known.result) {
            .private => unreachable,
            .failed => |f| {
                self.out.fault = f.text;
                self.out.flow_site = f.flow_site;
                self.out.step = f.step;
                self.out.member = f.member;
                self.out.constant = f.constant;
                if (f.fault) |fault| try self.q.note(fault);
                return f.err;
            },
            .code => |*made| {
                linked.* = .{ .numbers = numbers, .code = if (made.*) |*c| c else null };
                if (made.*) |*c| linked.sites = try self.sites(c, numbers);
            },
        }
        try self.placed(job.depth + 1);
        self.workOf(i).linked = linked;
        return true;
    }

    /// The instance of a key that has one. `self.ids.get(try f(self))` would copy the map's header before `f` runs, and
    /// read freed memory if `f` makes the map grow: here the map is read after its argument.
    fn instanceOf(self: *const Queue, key: T) calls.Instance {
        return self.ids.get(key).?;
    }

    /// The number of `need` here. Null where this program gives it another form than the record has.
    fn provide(self: *Queue, need: record.Need, depth: u32) !?Linked.Number {
        switch (need) {
            .function => |f| {
                if (self.ids.get(f.key)) |known| return .{ .number = known.id };
                const id = math.cast(u32, self.jobs.items.len) orelse return error.TooManyInstances;
                try self.ids.put(self.a, f.key, .{ .id = id, .signature = f.signature, .how = .located(f.location) });
                try self.append(.{ .key = f.key, .depth = depth + 1 });
                return .{ .number = id };
            },
            .demanded => |x| {
                try self.demand(x.callee.key, depth + 1);
                const instance = self.ids.get(x.callee.key) orelse return null;
                if (x.symbol != (instance.symbol() != null) or
                    instance.location() != x.callee.location or
                    instance.signature.term != x.callee.signature.term)
                {
                    return null;
                }
                return .{ .number = instance.id, .foreign = x.symbol };
            },
            .address => |x| {
                try if (x.demanded) self.addressed(x.key, depth + 1) else self.pointed(x.key, depth + 1);
                return .{ .number = try (self.ids.get(x.key) orelse return null).pointer() };
            },
            .bounds => return .{ .number = self.instanceOf(try adapters.boundsCheck(self, depth)).id },
            .machine => |m| return .{ .number = self.instanceOf(try assembly.function(
                self,
                m.code,
                m.signature,
                depth,
            )).id },
            .table => |t| {
                try self.dispatch.vtable(self, t.source, t.interface, depth);
                const found = self.dispatch.vtables.tables.get(.{ .source = t.source, .interface = t.interface }) orelse
                    return error.GapVtable;
                return .{ .number = found.offset - found.before };
            },
            .recast => |t| try self.dispatch.recast(self, t.source, t.interface),
            .virtual_site => |key| {
                _ = try self.dispatch.resolve(self, key);
                return .{ .number = try self.dispatch.vtables.registerSite(self.a, key) };
            },
            .routine => |r| {
                try self.softFloat(r.name, depth);
                const instance = self.routines.get(r.name).?;
                if (r.symbol != (instance.symbol() != null)) return null;
                return .{ .number = instance.id, .foreign = r.symbol };
            },
            .static => |s| {
                try self.bind(s.def, depth);
                return switch (self.pool.standing(s.def) orelse return error.GapStatic) {
                    .thread => |number| if (s.form == .thread) .{ .number = number } else null,
                    .external => |symbol| if (s.form == .external) .{ .number = symbol } else null,
                    // The need for its address has the number.
                    .function => |key| if (s.form == .function and s.form.function == key) .{} else null,
                    .own => |state| switch (state) {
                        .placed => |home| if (s.form == .own) .{ .number = home.offset } else null,
                        // The program finds out by itself what its value lacks.
                        .missing, .loose => null,
                    },
                };
            },
            .personality => try self.personality(depth),
            .@"resume" => try self.resumes(),
            .end => |end| {
                try self.terminates(end, depth);
                const instance = self.ids.get(self.unwinding.ends.get(end).?) orelse return null;
                return if (instance.symbol() != null) null else .{ .number = instance.id };
            },
            // One without code keeps no memory either.
            .site => |site| if (self.linksCode()) {
                try self.locations.at(self, site.site, site.called);
                return .{ .number = (try self.pool.image(self.pool.locations.get(site.site).?).placement()).offset };
            },
        }
        return .{};
    }

    /// Whether the records that this program links have code.
    fn linksCode(self: *const Queue) bool {
        for (self.shared) |s| if (s) |x| return x.variant.options.code;
        return self.ahead != null;
    }

    fn sites(self: *Queue, c: *const record.Code, numbers: []const Linked.Number) ![]const u32 {
        const images = try self.scratch.alloc(code.constants.ImageId, c.data.len);
        for (c.data, images) |d, *image| {
            const links = try self.scratch.alloc(code.constants.Image.Link, d.links.len);
            // What a datum points at comes before it.
            for (d.links, links) |from, *to| to.* = .{ .offset = from.offset, .target = switch (from.to) {
                .datum => |n| images[n],
                .function => |key| try self.pool.code(key),
                .table => |t| table: {
                    const key = c.needs[t.need].table;
                    const found = self.dispatch.vtables.tables.get(.{
                        .source = key.source,
                        .interface = key.interface,
                    }).?;
                    break :table try self.pool.vtable(.{ .table = found, .before = t.before });
                },
                .need => |n| switch (c.needs[n]) {
                    .static => |s| self.pool.statics.get(s.def) orelse return error.GapThreadLocal,
                    .site => |site| self.pool.locations.get(site.site).?,
                    else => return error.InvalidRecord,
                },
            } };
            image.* = try self.pool.holding(d.bytes, d.alignment, links);
            self.pool.images.items[@backingInt(image.*)].undef = d.undef;
            try self.pool.place(image.*, false);
        }
        const out = try self.a.alloc(u32, c.sites.len);
        for (c.sites, out) |site, *to| to.* = switch (site.to) {
            .need => |n| numbers[n].number,
            .datum => |n| (try self.pool.image(images[n]).placement()).offset,
            .symbol => |name| try self.out.module.internExternSym(self.a, name),
        };
        return out;
    }

    /// Makes the adopted instance `i` here as well. Its code must be the record's.
    fn confirm(self: *Queue, i: usize) !void {
        const linked = self.workOf(i).linked.?;
        const theirs = try record.link(self.scratch, linked.code orelse return error.RecordWithoutCode, linked.sites);
        self.workOf(i).linked = null;
        try self.instantiate(i);
        const ours = try self.lower(i, self.scratch);
        self.workOf(i).linked = linked;
        if (record.deep(theirs, ours)) return;
        self.out.fault = try fmt.allocPrint(
            self.a,
            "RecordDiffers {s}",
            .{self.q.text(self.q.name(self.ts.get(self.jobs.items[i].key).fn_def.def))},
        );
        return error.RecordDiffers;
    }

    /// Whether a call of this never unwinds: C's convention has no way to, and the library vouches for others.
    pub fn quiet(self: *Queue, callee: T) !bool {
        const sig = switch (self.ts.get(callee)) {
            .fn_ptr => |p| p.sig,
            .fn_def => |f| {
                if (f.def.isMade()) return false;
                const r = self.q.reads;
                if (self.quieted.get(f.def)) |known| {
                    self.origins.quieted.met(r, f.def);
                    return known;
                }
                if (r) |x| x.open();
                defer self.origins.quieted.close(r, f.def);
                const kind = self.q.kind(f.def);
                const held = (kind == .fn_ or kind == .assoc_fn) and
                    (has(self.q, f.def, .rustc_nounwind) or
                        self.c.holds(self.ts.get((try self.q.signature(f.def)).sig).sig.abi));
                try self.quieted.put(self.a, f.def, held);
                return held;
            },
            else => return false,
        };
        return self.c.holds(self.ts.get(sig).sig.abi);
    }

    /// Demands the function that tells the unwinder what a landing pad does. Every pad asks here first.
    pub fn personality(self: *Queue, depth: u32) !void {
        if (self.asks) |asks| try asks.add(.personality);
        const asks = self.mute();
        defer self.asks = asks;
        // Windows raises structured exceptions, for which nothing writes tables yet.
        if (self.out.target == .win64) return error.GapUnwindRuntime;
        if (self.out.module.personality != null) return;
        const d = self.q.lang(.eh_personality) orelse return;
        const key = try self.ts.make(.{ .fn_def = .{ .def = d, .args = T.no_args } });
        try self.demand(key, depth + 1);
        self.out.module.personality = self.ids.get(key).?.id;
    }

    /// Demands what the unwind edges of this body call.
    fn landings(self: *Queue, g: Body, depth: u32) !void {
        for (g.blocks) |block| {
            switch (code.unwind.edge(block.terminator)) {
                .cleanup, .terminate => try self.personality(depth),
                .resume_, .unreachable_ => {},
            }
            if (block.terminator == .unwind_resume) try self.resumes();
            if (code.unwind.edge(block.terminator) == .terminate) try self.terminates(.of(block), depth);
        }
    }

    fn resumes(self: *Queue) !void {
        if (self.asks) |asks| try asks.add(.@"resume");
        // The Itanium interface, which Mach-O and ELF systems share.
        if (self.unwinding.@"resume" == null) {
            self.unwinding.@"resume" = try self.out.module.internExternSym(self.a, "_Unwind_Resume");
        }
    }

    fn terminates(self: *Queue, end: code.unwind.End, depth: u32) !void {
        if (self.asks) |asks| try asks.add(.{ .end = end });
        const asks = self.mute();
        defer self.asks = asks;
        if (self.unwinding.ends.get(end) != null) return;
        const hook = switch (end) {
            .cannot_unwind => self.q.lang(.panic_cannot_unwind),
            .in_cleanup => self.q.lang(.panic_in_cleanup),
        } orelse return error.GapPanicRuntime;
        const key = try self.ts.make(.{ .fn_def = .{ .def = hook, .args = T.no_args } });
        try self.demand(key, depth + 1);
        self.unwinding.ends.set(end, key);
    }

    /// Whether `crate` is part of the program. A session holds the crates of many, and each can define the same symbol.
    pub fn holds(self: *const Queue, crate: *const names.Crate) bool {
        return (self.root orelse return true).sees(crate.options.id);
    }

    /// Reads the `global_asm!` blocks of every crate. In a lane a block that fails defines nothing.
    pub fn assemblies(self: *Queue, coverage: ?*Coverage, lane: bool) !void {
        for (self.q.db.crates.unkept) |crate| {
            if (self.holds(crate)) {
                for (crate.rows.items(.kind), 0..) |kind, i| {
                    if (kind != .global_asm) continue;
                    const d = try Def.init(crate.options.id, @intCast(i));
                    self.q.why = null;
                    self.out.step = null;
                    self.out.at = d;
                    self.globals.add(self, d) catch |err| {
                        if (err == error.OutOfMemory) return error.OutOfMemory;
                        if (coverage) |c| try c.failed(self, d, err) else if (!lane) return err;
                    };
                }
            }
        }
    }

    const Batch = struct {
        queue: *Queue,
        arenas: []heap.ArenaAllocator,
        out: A = undefined,
        ids: []const usize = &.{},
        /// Instructions of each of `ids` so far.
        prices: []u64 = &.{},

        fn emitOne(p: *const Batch, i: usize, worker: *work.WorkerCtx) void {
            if (p.queue.workOf(i).linked) |l| {
                p.queue.out.module.functions.items[i] = record.link(p.out, l.code.?, l.sites) catch |err| {
                    p.queue.workOf(i).failure = err;
                    return;
                };
                return;
            }
            const arena = &p.arenas[worker.worker_id];
            defer _ = arena.reset(.{ .retain_with_limit = @import("../../fast/arena.zig").scratch_kept });
            var f = p.queue.lower(i, arena.allocator()) catch |err| {
                p.queue.workOf(i).failure = err;
                return;
            };
            retain(p.out, &f) catch |err| {
                p.queue.workOf(i).failure = err;
                return;
            };
            p.queue.out.module.functions.items[i] = f;
        }

        fn lowerOne(self: *const Batch, n: usize, worker: *work.WorkerCtx) void {
            const i = self.ids[n];
            const arena = &self.arenas[worker.worker_id];
            const meter = Meter.start(.thread);
            defer self.prices[n] += meter.spent();
            defer _ = arena.reset(.{ .retain_with_limit = @import("../../fast/arena.zig").scratch_kept });
            self.queue.tryLower(i, arena.allocator()) catch |err| {
                self.queue.workOf(i).failure = err;
            };
        }
    };

    // Freeze the instance table while the batch lowers. Scratch usage is
    // bounded by a batch of graphs plus one SSA function per worker.
    fn seedAll(self: *Queue, root: *const names.Crate, coverage: *Coverage) !void {
        // What is seeded outlives the scratch of one batch.
        const scratch = self.scratch;
        defer self.scratch = scratch;
        self.scratch = self.a;
        for (root.rows.items(.kind), 0..) |kind, i| {
            if (kind != .fn_ and kind != .assoc_fn) continue;
            const d = try Def.init(root.options.id, @intCast(i));
            if (has(self.q, d, .rustc_comptime)) {
                if (!coverage.inlined) coverage.compile_time += 1;
                continue;
            }
            if (@import("../items/data.zig").inlined(self.q, d) != coverage.inlined) continue;
            self.q.why = null;
            self.out.step = null;
            self.seedConcrete(d) catch |err| try coverage.failed(self, d, err);
        }
    }

    /// Why code for job `i` met a type without a layout.
    fn refusal(self: *Queue, i: usize, a: A) A.Error!@FieldType(DB.Worker, "why") {
        // Only a job for a source body has one.
        const body = self.workOf(i).body orelse return null;
        var seen: IdMap(T, void) = .empty;
        for (body.locals) |local| {
            if (try code.records_api.refusal(&self.records, self.ts, local.ty, &seen, a)) |why| return why;
        }
        return null;
    }

    /// Like `finish`, but goes on after a failure and keeps no code. Of `root` it takes every function.
    pub fn measure(
        self: *Queue,
        backing: A,
        coverage: *Coverage,
        workers: ?*work.WorkPool,
        root: ?*const names.Crate,
    ) !void {
        var arena = heap.ArenaAllocator.init(backing);
        defer arena.deinit();
        self.scratch = arena.allocator();
        try self.sections.place(self, coverage);
        const lanes = if (workers) |pool| pool.threadCount() else 0;
        const arenas = try self.a.alloc(heap.ArenaAllocator, lanes);
        for (arenas) |*slot| slot.* = .init(backing);
        defer for (arenas) |*slot| slot.deinit();
        const ready = try self.a.alloc(usize, @max(1, lanes * 4));
        const prices = try self.a.alloc(u64, ready.len);
        var i: usize = 0;
        self.digests = coverage.digests;
        self.forms = coverage.forms;
        defer if (coverage.digests) |all| {
            all.data = digest.data(&self.out.module);
        };
        if (root) |crate| try self.seedAll(crate, coverage);
        var meter = Meter.start(.thread);
        while (true) {
            if (i == self.jobs.items.len) {
                if (root == null or coverage.inlined) break;
                coverage.inlined = true;
                try self.seedAll(root.?, coverage);
                continue;
            }
            _ = arena.reset(.{ .retain_with_limit = @import("../../fast/arena.zig").scratch_kept });
            self.done(i);
            var count: usize = 0;
            const limit = @min(i + ready.len, self.jobs.items.len);
            while (i < limit) : (i += 1) {
                self.q.why = null;
                self.out.step = null;
                const prepared = self.prepare(i);
                // One that is lowered next on this thread takes one reading, after that.
                prices[count] = if (ready.len == 1 and self.workOf(i).linked == null and !std.meta.isError(prepared))
                    0
                else
                    meter.lap();
                prepared catch |err| {
                    const d = self.ts.get(self.jobs.items[i].key).fn_def.def;
                    try coverage.spend(self.a, d, prices[count]);
                    try coverage.instance(self, i, d, err);
                    continue;
                };
                if (self.workOf(i).linked != null) {
                    const d = self.ts.get(self.jobs.items[i].key).fn_def.def;
                    try coverage.spend(self.a, d, prices[count]);
                    try coverage.done.append(self.a, d);
                    continue;
                }
                ready[count] = i;
                count += 1;
            }
            const batch: Batch = .{ .queue = self, .arenas = arenas, .ids = ready[0..count], .prices = prices };
            if (workers != null and count > 1) {
                workers.?.parallelFor(count, &batch, Batch.lowerOne);
                _ = meter.lap();
            } else if (count == 1) {
                defer prices[0] += meter.lap();
                self.tryLower(ready[0], self.scratch) catch |err| {
                    self.workOf(ready[0]).failure = err;
                };
            }
            self.out.step = null;
            for (batch.ids, prices[0..count]) |idx, price| {
                const job = self.jobs.items[idx];
                if (coverage.digests) |all| try all.code.append(all.a, self.workOf(idx).digest);
                try coverage.spend(self.a, self.ts.get(job.key).fn_def.def, price);
                if (self.workOf(idx).failure) |err| {
                    const d = self.ts.get(self.jobs.items[self.howOf(job).bounds orelse idx].key).fn_def.def;
                    self.q.why = if (err == error.Reported) try self.refusal(idx, arena.allocator()) else null;
                    try coverage.instance(self, idx, d, err);
                } else if (self.sourced(job.key)) try coverage.done.append(self.a, self.ts.get(job.key).fn_def.def);
            }
        }
    }

    pub fn libraryMethod(queue: *Queue, index: u32, comptime item: @import("../types/query.zig").LangItem) !bool {
        const q = queue.q;
        const method = q.lang(item) orelse return false;
        const owner = queue.out.owners[index];
        if (owner.isMade() or owner.crate != method.crate or q.kind(owner) != .assoc_fn) return false;
        // Lang items supplied by a program or any of its dependencies can have
        // unrelated semantics. Only the bottom standard library image is trusted.
        var library = q.db.base orelse return false;
        while (library.base) |below| library = below;
        if (library.langs.get(item) != method) return false;
        const parent = q.parent(owner) orelse return false;
        if (q.kind(parent) != .impl) return false;
        const impl = try q.impl(parent);
        const tr = impl.trait orelse return false;
        return tr.def == q.parent(method) and impl.provides(q, method) == owner;
    }

    pub fn finish(self: *Queue, workers: ?*work.WorkPool) !void {
        var timer = @import("../../accel/platform.zig").Timer.start();
        try self.sections.place(self, null);
        var i: usize = 0;
        var ahead = try record.Ahead.init(self, workers);
        defer self.ahead = null;
        defer if (ahead) |*h| h.close();
        self.ahead = if (ahead) |*h| h else null;
        while (i < self.jobs.items.len) {
            if (ahead) |*h| try h.make(i);
            const end = self.jobs.items.len;
            while (i < end) : (i += 1) try self.prepare(i);
        }
        timer.lap("mono discover");
        var held: []const ssa.DataPointer = &.{};
        if (self.out.archives.len != 0) {
            const Natives = @import("natives.zig").Natives;
            var natives: Natives = try .init(self);
            while (true) {
                try natives.settle(self);
                if (i == self.jobs.items.len) break;
                while (i < self.jobs.items.len) : (i += 1) try self.prepare(i);
            }
            held = try natives.place(self);
            if (self.out.explain) |log| try natives.describe(log);
            while (i < self.jobs.items.len) : (i += 1) try self.prepare(i);
        }
        try @import("effects/mod.zig").check(self);
        try @import("effects/callbacks.zig").check(self);
        // What the imports do is known by their names, so nobody has to ask these.
        try nonshared.define(self);
        while (i < self.jobs.items.len) : (i += 1) try self.prepare(i);
        timer.lap("mono effects");
        try self.pool.finish(&self.ids);
        if (self.out.kept) |k| {
            const below = if (self.q.db.base) |b| b.crates.unkept.len else 0;
            var callers = self.pool.locations.keyIterator();
            while (callers.next()) |site| {
                if (site.crate >= below) {
                    k.positions.* = true;
                    break;
                }
            }
        }
        if (self.root) |root| {
            if (root.harness != Def.none or self.out.test_child or self.out.explain != null) {
                self.out.spans, self.out.threads = try self.pool.spans(
                    self.a,
                    &self.dispatch.vtables,
                    self.out.explain != null,
                );
                self.out.begins = self.sections.natives.items.len != 0 or for (self.sections.starts) |s| {
                    for (root.options.libraries) |l| {
                        if (@backingInt(l.options.id) == s.def.crate) break;
                    } else break true;
                } else false;
            }
        }
        try self.out.module.mergeDataPointers(self.a, held);
        try self.out.module.mergeDataPointers(self.a, try self.pool.nativePointers(self.a));
        timer.lap("mono data");
        const n = self.jobs.items.len;
        try self.out.module.functions.resize(self.a, n);
        const owners = try self.a.alloc(Def, n);
        for (owners, self.jobs.items) |*d, job| d.* = self.ts.get(job.key).fn_def.def;
        self.out.owners = owners;
        if (self.out.arguments) |dest| {
            const values = try self.a.alloc(?u128, n);
            for (values, self.jobs.items) |*value, job| {
                const f = self.ts.get(job.key).fn_def;
                value.* = if (f.args == T.no_args or f.def.isMade())
                    null
                else
                    try types.digest.of(self.scratch, self.a, self.ts, self.q, &self.type_names, f.args);
            }
            dest.* = values;
        }
        if (workers != null and n >= 2) {
            const thread_count = workers.?.threadCount();
            const arenas = try self.a.alloc(heap.ArenaAllocator, thread_count);
            for (arenas) |*arena| arena.* = .init(general);
            defer for (arenas) |*arena| arena.deinit();
            var locked: @import("../../fast/sync.zig").LockedAllocator = .{ .child = self.a };
            const batch: Batch = .{ .queue = self, .arenas = arenas, .out = locked.allocator() };
            workers.?.parallelFor(n, &batch, Batch.emitOne);
            for (self.jobs.items, self.works.list.items) |job, mine| {
                self.out.at = self.ts.get(job.key).fn_def.def;
                if (mine.failure) |err| return err;
            }
        } else for (self.jobs.items, 0..) |job, j| {
            self.out.at = self.ts.get(job.key).fn_def.def;
            const lowered = try self.lower(j, self.a);
            self.out.module.functions.items[j] = lowered;
        }
        timer.lap("mono emit");
        try @import("devirt.zig").build(self);
        if (self.out.order) |query| try query.ask(self);
        for (self.out.module.functions.items, owners, 0..) |*f, d, index| {
            try @import("range_iteration.zig").lower(self, @intCast(index), f);
            if (d.isMade()) continue;
            const data = @import("../items/data.zig");
            if (f.attrs.inlining == .auto) f.attrs.inlining = switch (data.inlining(self.q, d)) {
                inline else => |asked| @field(@TypeOf(f.attrs.inlining), @tagName(asked)),
            };
            if (data.hasAttribute(self.q, d, .cold)) f.attrs.cold = true;
            if (d == self.dispatch.system_allocate) f.system_heap = .allocate;
            if (d == self.dispatch.system_release) f.system_heap = .release;
        }
        timer.report("mono slices");
        self.out.at = Def.none;
    }
};

pub fn retain(a: A, f: *ssa.Function) !void {
    inline for (.{ "insts", "blocks", "block_preds", "phi_incomings", "call_args" }) |name| {
        @field(f, name) = try @field(f, name).clone(a);
    }
}

pub const Step = enum { items, bodies, flow, code };

pub const Shape = struct { size: u64, alignment: u32 };

/// `of` gives the digest of a function. Its memory ends with the call.
pub const Digests = struct {
    a: A,
    of: *const fn (A, *const ssa.Function) A.Error!u64,
    code: ArrayList(u64) = .empty,
    data: u64 = 0,
};

pub const Coverage = struct {
    pub const Location = struct {
        def: Def,
        site: ?code.constants.Site,

        pub fn find(l: Location, crates: []const *const names.Crate) !?names.Spot {
            if (l.site) |s| {
                if (try crates[s.crate].find(s.origin.place, @backingInt(s.origin.token))) |at| return at;
            }
            if (l.def.isMade()) return null;
            const home = crates[l.def.crate];
            return home.find(home.row(l.def).place, null);
        }
    };

    /// `why`: the fault of the item that is the cause. `way`: which instance it is and who called it, if `ways` asks.
    pub const Failure = struct {
        def: Def,
        flow_site: ?code.constants.Site = null,
        step: Step,
        state: @import("../state.zig").State,
        reason: []const u8,
        why: ?Fault = null,
        way: Way = .{},
    };
    const Fault = @import("../types/cache.zig").Fault;
    const Way = way.Way;
    root: ids.Crate,
    /// Whether each failure of an instance says how the program gets there.
    ways: bool = false,
    /// Functions of `root` itself that wrap a vendor intrinsic or take scalable vectors. A library offers thousands of
    /// them, so one fails only the crate that reaches it from outside.
    offered: usize = 0,
    /// Set once all that is left starts at an `#[inline]` function of `root`. The code of one is made for a crate that
    /// calls it.
    inlined: bool = false,
    /// Instances that only `#[inline]` functions reach and that need a constant that panics. As in rustc, that
    /// refuses the program that calls one, and not the crate.
    panicking: usize = 0,
    /// Functions of `root` that only constant evaluation may call. No program holds code for one.
    compile_time: usize = 0,
    /// One entry per instance, so a generic function comes back.
    done: ArrayList(Def) = .empty,
    failures: ArrayList(Failure) = .empty,
    texts: std.StringHashMapUnmanaged([]const u8) = .empty,
    /// Gets the digest of each instance's code, in the order in which they are demanded, and then that of the data.
    digests: ?*Digests = null,
    /// Gets the forms of the instances that are made here. One that another crate made says nothing.
    forms: ?*Forms = null,
    /// What the instances of each function took, failed or not.
    spent: IdMap(Def, Spent) = .empty,

    pub const Spent = struct { instructions: u64 = 0, instances: u32 = 0 };

    fn spend(c: *Coverage, a: A, d: Def, instructions: u64) !void {
        const slot = try c.spent.getOrPutValue(a, d, .{});
        slot.value_ptr.instructions += instructions;
        slot.value_ptr.instances += 1;
    }

    /// `reason: blocked by STEP: ...`, the same pointer for the same text.
    pub fn text(c: *Coverage, a: A, f: Failure) ![]const u8 {
        // What a name's own row says needs no other.
        const s = if (f.step == .code or f.state == .blocked)
            f.reason
        else
            try fmt.allocPrint(a, "blocked by {t}: {s}", .{ f.step, f.reason });
        return c.shared(a, s);
    }

    pub fn shared(c: *Coverage, a: A, s: []const u8) ![]const u8 {
        const slot = try c.texts.getOrPut(a, s);
        if (!slot.found_existing) slot.value_ptr.* = s;
        return slot.value_ptr.*;
    }

    /// Job `i` failed with `err`, in the function `d`.
    fn instance(c: *Coverage, q: *Queue, i: usize, d: Def, err: anyerror) !void {
        const n = c.failures.items.len;
        try c.failed(q, d, err);
        if (c.ways) {
            for (c.failures.items[n..]) |*f| {
                f.way = try way.of(q, i);
            }
        }
    }

    pub fn failed(c: *Coverage, q: *Queue, d: Def, err: anyerror) !void {
        if (err == error.OutOfMemory) return error.OutOfMemory;
        defer q.out.flow_site = null;
        if (err == error.GapVendorIntrinsic or err == error.GapScalableVector) {
            // One cause, whatever the intrinsic or the vector.
            q.out.fault = null;
            if (d.owner() == c.root) {
                c.offered += 1;
                q.out.step = null;
                return;
            }
        }
        if (err == error.ConstantPanics and c.inlined) {
            c.panicking += 1;
            q.out.fault = null;
            q.out.step = null;
            q.out.constant = Def.none;
            return;
        }
        const why = q.q.behind(err);
        const reason = q.out.fault orelse if (why) |f| q.q.text(f.reason) else @errorName(err);
        const step = q.out.step orelse if (err == error.Reported or err == error.Cycle) Step.items else .code;
        try c.failures.append(q.a, .{
            .def = d,
            .flow_site = if (err == error.FlowFault) q.out.flow_site else null,
            .step = step,
            .state = if (q.out.fault != null) .of(err) else if (why) |f| f.state else .of(err),
            .reason = reason,
            .why = why,
        });
        q.out.fault = null;
        q.out.step = null;
        q.out.constant = Def.none;
    }
};

const has = @import("../items/data.zig").hasAttribute;

/// Collects every failure instead of stopping at the first. `entry` starts where the program does.
pub const Measurement = struct { backing: A, coverage: *Coverage, from: enum { crate, entry } = .crate };

pub fn fromDatabase(
    a: A,
    db: *DB,
    root: *const names.Crate,
    workers: ?*work.WorkPool,
    out: *Product,
    measurement: ?Measurement,
) !void {
    var q = db.worker(db.types.allocator(), 0);
    defer bodies.release(&q);
    if (db.passing) |p| if (p.until == .readers and p.until.readers.programs == 0) return error.GapPassedBody;
    defer if (db.passing) |*p| switch (p.until) {
        .readers => |*r| r.programs -= 1,
        .file => {},
    };
    q.current = root.options.id;
    q.program_limit = recursion.ofCrate(root);
    // A query reports its own reason and returns only that it did.
    errdefer if (out.fault == null and q.faults.items.len != 0) {
        out.fault = q.text(q.faults.items[q.faults.items.len - 1].reason);
    };
    if (!db.indexed) try q.buildIndex();
    if (measurement) |m| q.query_scratch = m.backing;
    const local = try a.create(tys.Types.Local);
    try local.init(a);
    var queue: Queue = .{
        .layout = .{ .arena = a, .types = q.types, .items = &q },
        .a = a,
        .scratch = a,
        .q = &q,
        .out = out,
        .c = try .init(root, .intern),
        .tupled = try root.intern("rust-call"),
        .ts = .{ .global = db.types.global, .local = local },
        .pool = .{ .allocator = a, .module = &out.module },
        .panic = try root.options.panics(),
        .overflow = root.options.edition.isBlaze() or root.options.overflow,
        .ub_checks = root.options.ub_checks,
        .root = root,
    };
    out.module.word = queue.ts.word();
    if (out.kept) |k| {
        q.reads = k.main;
        queue.solve_cache.sources = try .create(a, .wide);
        queue.proof_cache.sources = try .create(a, .small);
    }
    queue.attach();
    queue.solve_cache.wide = try .create(a);
    queue.compare = out.compare;
    queue.shared = try record.Source.all(
        db,
        .{
            .panic = queue.panic,
            .target = out.target,
            .code = measurement == null or out.compare,
            .obligations = db.obligations,
            .overflow = queue.overflow,
            .ub_checks = queue.ub_checks,
        },
        db.types.global.own > 1 and try queue.type_names.clash(a, a, db.crates.inReuseKey()),
    );
    defer for (&queue.shared) |*s| if (s.*) |*source| source.close();
    try queue.assemblies(if (measurement) |m| m.coverage else null, false);
    if (measurement) |m| {
        if (m.from == .crate) {
            // Nobody uses a program, so what it lacks stays missing.
            queue.open = !root.options.program;
            return queue.measure(m.backing, m.coverage, workers, root);
        }
    }
    if (out.loads) |*x| return loaded.make(&queue, x, workers);
    if (out.cell) |cell| return cell.make(&queue, workers);
    if (out.inspect_roots) |roots| {
        for (roots) |d| {
            if (!has(&q, d, .rustc_comptime)) try queue.seedConcrete(d);
        }
        if (queue.jobs.items.len != 0) try queue.finish(workers);
        return;
    }
    if (out.roots.len != 0) {
        for (out.roots, 0..) |request, i| {
            const path = [_]ids.Symbol{try root.intern(request.name)};
            const found = root.table.resolve(root.table.root, .values, &path, .scope) orelse return error.MissingRoot;
            if (found.unresolved != 0 or found.res != .def or q.kind(found.res.def) != .fn_) return error.InvalidRoot;
            const d = found.res.def;
            if ((try q.generics(d)).count() != 0) return error.GenericRoot;
            const sig = queue.ts.get((try q.signature(d)).sig).sig;
            const params = queue.ts.items(sig.tys);
            if (sig.flags.variadic or sig.flags.is_unsafe) return error.InvalidRootAbi;
            switch (request.signature) {
                .uniform => |expected| {
                    if (sig.abi != .empty) return error.InvalidRootAbi;
                    if (expected.arity) |n| if (params.len - 1 != n) return error.InvalidRootArity;
                    for (params) |t| if (t.term() != T.prim(expected.scalar)) return error.InvalidRootType;
                },
                .fixed => |types_out| {
                    if (sig.abi != .empty and !mem.eql(u8, q.text(sig.abi), "C")) return error.InvalidRootAbi;
                    const fixed = try a.alloc(tys.Prim, params.len);
                    for (params, fixed) |t, *to| to.* = tys.primOf(t.term()) orelse return error.InvalidRootType;
                    types_out.* = fixed;
                },
            }
            try queue.seed(d);
            if (queue.jobs.items.len != i + 1) return error.DuplicateRoot;
        }
        try queue.finish(workers);
        // Nothing here runs before the roots.
        if (queue.sections.begins()) return error.GapLinkSection;
        return;
    }
    if (out.library) return exports.make(&queue, root, workers, measurement);
    var wrap = false;
    {
        // `items/entry.zig` says why, where the crate was checked.
        const d = if (out.function) |ref|
            try ref.resolve(&queue)
        else if (root.harness != Def.none)
            root.harness
        else
            try @import("../items/entry.zig").find(&q, root) orelse return error.MissingMain;
        if ((try q.generics(d)).count() != 0) return error.GenericMain;
        const sig = queue.ts.get((try q.signature(d)).sig).sig;

        const params = queue.ts.items(sig.tys);
        if (sig.flags.variadic) return error.GapMainAbi;
        if (out.function == null and root.harness == Def.none and has(&q, root.table.root, .no_main)) {
            // The C runtime passes the arguments in any case.
            const plain = switch (params.len) {
                1 => true,
                3 => params[0].term() == T.i32 and queue.ts.tag(params[1].term()) == .ptr,
                else => false,
            };
            if (sig.abi == .empty or
                queue.follows(sig.abi) != queue.out.target or
                !mem.eql(
                    u8,
                    if (adapters.exported(&q, d)) |name| adapters.normalize(queue.out.target, q.text(name)) else "",
                    "main",
                ) or
                !plain or
                params[params.len - 1].term() != T.i32)
            {
                return error.GapMainAbi;
            }
            try queue.seed(d);
        } else {
            if (sig.abi != .empty or sig.flags.is_unsafe or params.len != 1) return error.InvalidMain;
            // A program that a test starts looks for the request of its harness first.
            const hook = (if (out.test_child) q.lang(.blaze_test_start) else null) orelse
                q.lang(.start) orelse
                return error.GapStartRuntime;
            const ty = queue.ts;
            const result = params[0].term();
            const generics = try q.generics(hook);
            if (generics.count() != 1 or generics.at(0).sort != .ty) return error.InvalidStart;
            const args = try ty.list(&.{.of(.ty, result)});
            const item = try ty.make(.{ .fn_def = .{ .def = hook, .args = args } });
            try queue.demand(item, 1);
            try queue.seed(d);
            const start_sig = queue.ids.get(item).?.signature.get(ty);
            const pointer = try ty.make(.{ .ptr = .{ .ty = T.prim(.u8), .mutability = .not } });
            const argv = try ty.make(.{ .ptr = .{ .ty = pointer, .mutability = .not } });
            const fp = try ty.make(.{ .fn_ptr = .{
                .regions = 0,
                .sig = try ty.make(.{ .sig = queue.ids.get(queue.jobs.items[1].key).?.signature.get(ty) }),
            } });
            const expected = try ty.list(&.{
                .of(.ty, fp),             .of(.ty, T.prim(.isize)), .of(.ty, argv), .of(.ty, T.prim(.u8)),
                .of(.ty, T.prim(.isize)),
            });
            if (start_sig.tys != expected or start_sig.abi != .empty or start_sig.flags.variadic) {
                return error.InvalidStart;
            }
            wrap = true;
        }
        for (root.rows.items(.kind), 0..) |kind, i| {
            if (kind != .fn_ and kind != .assoc_fn and kind != .static) continue;
            const exported = try Def.init(root.options.id, @intCast(i));
            const raw = adapters.exported(&q, exported) orelse continue;
            if (exported == d) continue;
            if (!adapters.validSymbol(q.text(raw))) return error.GapForeignName;
            if (kind == .static) return error.GapStaticExport;
            if ((try q.generics(exported)).count() != 0) return error.GapGenericExport;
            try queue.seed(exported);
        }
    }
    if (measurement) |m| return queue.measure(m.backing, m.coverage, workers, null);
    try queue.finish(workers);
    if (wrap or queue.sections.begins()) {
        var b = try ssa.SsaBuilder.init(a, "", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const shift = try b.constU64(32);
        // Darwin passes argc as a C int.
        const argc = try b.asr(try b.shl(try b.param(0), shift), shift);
        try queue.sections.enter(&queue, &b, argc, try b.param(1));
        if (!wrap) {
            // Rust or C, the program's `main` keeps the convention of the system.
            try b.ret(try b.callIndirect(try b.fnPtr(0), .u64, &.{ try b.param(0), try b.param(1) }));
            out.entry = try out.module.addFunction(a, try b.finish());
            return;
        }
        // The default Unix SIGPIPE mode is zero.
        try b.ret(try b.call(0, .u64, &.{ try b.fnPtr(1), argc, try b.param(1), try b.constU64(0) }));
        out.entry = try out.module.addFunction(a, try b.finish());
    }
}

const exports = @import("exports.zig");

test {
    _ = sections;
    _ = @import("vectors.zig");
    _ = @import("range_iteration.zig");
    _ = intrinsics;
    _ = callable;
    _ = @import("effects/mod.zig");
}

test "rust.mono evaluations inside each other share the pages of those that ended" {
    const t = std.testing;
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    var pages: Pages = .{};
    for (0..9) |_| {
        const outer = try pages.take(arena.allocator());
        for (0..9) |_| pages.free.appendAssumeCapacity(try pages.take(arena.allocator()));
        pages.free.appendAssumeCapacity(outer);
    }
    try t.expectEqual(2, pages.made);
    try t.expectEqual(2, pages.free.items.len);
}
