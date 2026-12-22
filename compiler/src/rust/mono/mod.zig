//! Instance identity is the interned function item type. Queue order is SSA
//! function order, so recursive edges need no fixups.
const std = @import("std");
const IdMap = @import("../map.zig").Map;
const items = @import("../items/mod.zig");
const ids = @import("../ids.zig");
const tys = @import("../types/ty.zig");
const types = @import("../types/mod.zig");
const cfg = @import("../flow/graph.zig");
const code = @import("../code/lower.zig");
const soft = @import("../code/soft.zig");
const hir = @import("../body/hir.zig");
const typed_tree = @import("../body/typed.zig");
const flows = @import("../flow/mod.zig");
const Family = flows.stored.Family;
const glue = @import("glue.zig");
const ends = @import("../code/dispatch.zig");
const layouts = @import("../layout/mod.zig");
const bodies = @import("../body/mod.zig");
const names = @import("../names/crate.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const work = @import("../../fast/work_pool.zig");
const Meter = @import("../../fast/meter.zig").Meter;
const DB = items.CrateDatabase;
const A = std.mem.Allocator;
const S = []const u8;
const Def = ids.Def;
const T = tys.Term;
const fold = types.fold;
const Body = cfg.Body;
const adapters = @import("dispatch.zig");
const intrinsics = @import("intrinsics.zig");
const assembly = @import("assembly.zig");
const sections = @import("sections.zig");
const Sections = sections.Sections;
const calls = code.calls;
const unrolling = @import("expand.zig");
const record = @import("record.zig");
const places = @import("../code/places.zig");
const slices = @import("../code/slices.zig");
const witness = @import("../types/witness.zig");
pub const native = @import("native.zig");
pub const unlinked = @import("linked.zig").unlinked;
pub const foreign_fixture = @embedFile("foreign.rs");
pub const start_fixture = @embedFile("start.rs");
pub const mutable_fixture = @embedFile("mutable.rs");
pub const closure_fixture = @embedFile("closure.rs");
pub const bounds_fixture = @embedFile("bounds.rs");
pub const virtual_fixture = @embedFile("virtual.rs");
pub const fixture = @embedFile("entry.rs");
pub const reduced = @embedFile("reduced.rs");
pub const iterator_fixture = @embedFile("iterator.rs");
pub const intrinsic_fixture = @embedFile("intrinsics.rs");

/// Explicit roots occupy the first function ids, in request order.
pub const Root = struct { name: S, scalar: tys.Prim, arity: ?usize = null };

pub const Product = struct {
    roots: []const Root = &.{},
    test_mode: bool = false,
    /// Makes every instance that the library shares once more, and refuses the program at a difference.
    compare: bool = false,
    /// The C convention of the machine that runs the program. Null refuses every C function by name.
    target: ?ssa.convention.Target = ssa.convention.host,
    /// What the target declares, for a file compiled on its own.
    cfg: []const @import("../names/cfg.zig").Value = &.{},
    entry: ssa.FnId = 0,
    module: ssa.Module = .{},
    /// What each function of `module` was made from.
    owners: []const Def = &.{},
    chain: u32 = 0,
    effects: []const @import("../effect.zig").Row = &.{},
    fault: ?S = null,
    /// The member of an `inline for` that causes the fault.
    member: S = "",
    /// The step that refused `fault`; null means code generation itself.
    step: ?Step = null,
    at: Def = Def.none,
    constant: Def = Def.none,
    bytes: u64 = 0,
};

pub const Job = struct {
    forward: ??T = null,
    bounds: ?ssa.FnId = null,
    shim: ?ssa.FnId = null,
    assertions: ?*const adapters.Assertions = null,
    external: ?u32 = null,
    machine: ?*const ssa.Machine = null,
    external_signature: T = .err,
    key: T,
    depth: u32,
    body: Body = undefined,
    foreign: ?ssa.convention.Target = null,
    failure: ?anyerror = null,
    linked: ?*const Linked = null,

    /// Whether the key alone says everything about the job.
    pub fn plain(job: *const Job) bool {
        return job.forward == null and job.bounds == null and job.shim == null and job.external == null and job.machine == null and job.foreign == null;
    }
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
        if (self.depth >= 128) return error.ConstantDepth;
        self.depth += 1;
        defer self.depth -= 1;
        const value = try fold.mapChildren(q.ts, t, self);
        if (q.ts.tag(value) != .ct_unevaluated) return value;
        const ct = q.ts.get(value).ct_unevaluated;
        const key: Item = .{ .def = ct.def, .args = try fold.eraseAll(q.ts, ct.args) };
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
                if (s.q.parent(owner)) |p| if (s.q.kind(p) == .trait) return @import("hidden.zig").find(s, owner, alias.def, try fold.eraseAll(s.ts, alias.args));
                _ = try s.checkedBody(owner);
            },
            else => return error.GapOpaqueDefinition,
        }
        return self.visit(try fold.subst(s.ts, try bodies.stored.reveal(s.q, alias.def), alias.args));
    }
};

/// What item queries ask of the parts above them.
pub const above: DB.Above = .{ .checked = &bodies.stored.compute, .graph = &flows.stored.compute, .revealed = &bodies.stored.revealed, .closures = &bodies.stored.closures, .held = &@import("../flow/held.zig").compute, .constant = &constantOf, .inert = &@import("../flow/build/promote.zig").inertConstant, .dismiss = &record.Store.dismiss };

fn constantOf(q: *DB.Worker, d: Def, args: T) A.Error!Answer {
    return (Queue.evaluator(q) catch return error.OutOfMemory).constant(d, args);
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
        if (queue.ts.items(args).len != (try queue.q.generics(d)).count()) return error.InstanceArity;
        return .{ .def = d, .args = args };
    }
};
const Question = struct { term: T, args: T };
const Narrow = struct { key: Key, in_const: bool };
pub const Queue = struct {
    a: A,
    ts: tys.Types,
    q: *DB.Worker,
    scratch: A,
    out: *Product,
    c: calls.Foreign,
    /// `extern "rust-call"`. Its last parameter is one tuple here, so it is Rust's own convention.
    tupled: ids.Symbol,
    jobs: std.ArrayList(Job) = .empty,
    /// Functions of other images that code calls or points to. They have no job.
    foreign: std.ArrayList(Def) = .empty,
    ids: calls.Instances = .empty,
    locations: @import("locations.zig").Locations = .{},
    dispatch: adapters.Dispatch = .{},
    /// The bodies that a call names and no item has: closures, and what the language supplies.
    made: IdMap(T, @import("callable.zig").Made) = .empty,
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
    type_names: types.digest.Names = .{},
    records: code.records_api.Table = .empty,
    /// What `represent` answered. The instances with one list of arguments ask the same again and again.
    represented: IdMap(Question, T) = .empty,
    layout: layouts.Cache(*DB.Worker),

    panic: @import("../package/cfg.zig").Panic = .abort,
    /// What becomes of the unwind edges of the body being prepared. `end`: no panic may leave it, and
    /// its cleanups do not run then, as in rustc.
    edges: enum { none, kept, end } = .none,
    unwinding: code.unwind.Runtime = .{},
    program: ?*Program = null,
    evaluating: IdMap(Item, void) = .empty,
    /// Set when only types ask this queue. Nothing in scratch then outlives the outermost constant.
    arena: ?*std.heap.ArenaAllocator = null,
    answers: IdMap(Item, Answer) = .empty,

    /// The library's instances, for a program above one.
    shared: ?*record.Variant = null,
    /// What makes those that are missing, until this program ends.
    lane: ?*record.Lane = null,
    /// Makes every shared instance here as well and refuses a difference.
    compare: bool = false,
    /// In a lane: what the body being prepared asks for. Null while something else runs that a record names whole.
    asks: ?*record.Asks = null,
    /// In a lane: the instance depends on what only a program knows.
    outside: bool = false,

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
        const a = q.a;
        const queue = try a.create(Queue);
        const out = try a.create(Product);
        out.* = .{};
        const local = try a.create(tys.Types.Local);
        try local.init(a);
        const arena = try a.create(std.heap.ArenaAllocator);
        arena.* = .init(q.query_scratch orelse a);
        queue.* = .{ .layout = .{ .arena = a, .types = q.types, .items = q }, .a = a, .scratch = arena.allocator(), .arena = arena, .q = q, .out = out, .c = try .init(q, .symbol), .tupled = try q.symbol("rust-call"), .ts = .{ .global = q.types.global, .local = local }, .pool = .{ .allocator = a, .module = &out.module } };
        queue.attach();
        q.evaluator_scratch = arena;
        return queue;
    }

    /// The value of a constant that a type names. `args` hold no regions and no inference variables.
    pub fn constant(self: *Queue, def: Def, args: T) A.Error!Answer {
        const key: Item = .{ .def = def, .args = args };
        if (self.answers.get(key)) |known| return known;
        const fault = self.out.fault;
        const step = self.out.step;
        const at = self.out.constant;
        const mark = self.q.mark();
        const answer: Answer = if (self.structural(key)) |t| .{ .value = t } else |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            error.GapOpenInstance => .open,
            // Not remembered: whether there is a cycle depends on where it was entered.
            error.ConstantCycle, error.Cycle, error.BodyNeedsItself => cycle: {
                self.q.cycles += 1;
                break :cycle .cycle;
            },
            else => .{ .fault = if (self.q.since(mark) orelse if (err == error.Reported) self.q.why else null) |f| .{ .state = f.state, .text = f.reason } else .{ .state = .of(err), .text = self.out.fault orelse @errorName(err) } },
        };
        self.q.forget(mark);
        self.out.fault = fault;
        self.out.step = step;
        self.out.constant = at;
        if (self.evaluating.count() == 0) if (self.arena) |arena| {
            _ = arena.reset(.{ .retain_with_limit = 1 << 20 });
        };
        if (answer != .cycle) try self.answers.put(self.a, key, answer);
        return answer;
    }

    fn structural(self: *Queue, key: Item) anyerror!T {
        try self.evaluate(key);
        const value = self.pool.items.get(key).?;
        const term = try code.evaluator.tree(self.scratch, self.ts, &self.pool, &self.records, value);
        // Code that names the term gets the image back.
        if (self.ts.tag(term) == .ct_tree) try self.pool.trees.put(self.a, term, value);
        return term;
    }

    // Constant-only callees do not take runtime ids, and nested evaluations
    // must not see half-built graphs.
    const Program = struct {
        queue: *Queue,
        bodies: code.evaluator.Bodies = .empty,
        depth: u32,

        fn load(context: *anyopaque, key: T) anyerror!*const Body {
            const p: *Program = @ptrCast(@alignCast(context));
            const self = p.queue;
            const target = try self.dispatch.resolve(self, key);
            const f = self.ts.get(target).fn_def;
            if (self.q.kind(f.def) != .fn_ and self.q.kind(f.def) != .assoc_fn) return error.GapConstantShim;
            // What a drop calls is asked about one by one, with its own arguments.
            if (self.q.langOf(f.def) != .drop_glue and !try self.constCallable(target)) return error.NonConstCall;
            const body = try self.scratch.create(Body);
            body.* = try self.specialize(try self.named(target), f.args, p.depth);
            try p.bodies.put(self.scratch, key, body);
            return body;
        }
    };

    fn constCallable(self: *Queue, key: T) !bool {
        const f = self.ts.get(key).fn_def;
        var table = types.infer.Table.codegen(self.a, self.ts);
        defer table.deinit();
        var solver = types.solve.Solver(*DB.Worker).init(self.q, &table, &self.solve_cache, T.no_args);
        return (try types.solve.constItem(&solver, f.def, f.args, .const_, key)).status == .yes;
    }

    pub fn run(self: *Queue, generic: Body, args: T, depth: u32) anyerror!code.constants.ImageId {
        var program: Program = .{ .queue = self, .depth = depth + 1 };
        const previous = self.program;
        defer self.program = previous;
        self.program = &program;
        const g = try self.specialize(generic, args, depth);
        return code.evaluator.image(self.scratch, self.ts, &g, &program.bodies, code.evaluator.limit, .{ .source = .{ .context = &program, .load = Program.load }, .pool = &self.pool, .table = &self.records, .vtables = &self.dispatch.vtables, .intrinsics = &self.dispatch.intrinsics, .drops = &self.drops }, &self.pool);
    }

    pub fn evaluate(self: *Queue, key: Item) anyerror!void {
        if (self.pool.items.contains(key)) return;
        const asks = self.mute();
        defer self.asks = asks;
        errdefer if (self.out.constant == Def.none) {
            self.out.constant = key.def;
        };
        if (self.evaluating.count() >= 64) return error.ConstantDepth;
        if ((try self.evaluating.getOrPut(self.a, key)).found_existing) return error.ConstantCycle;
        defer _ = self.evaluating.remove(key);
        const parent = self.q.parent(key.def);
        if (self.q.kind(key.def) == .assoc_const and parent != null and self.q.kind(parent.?) == .trait) {
            var infer = types.infer.Table.codegen(self.a, self.ts);
            defer infer.deinit();
            var solver = types.solve.Solver(*DB.Worker).init(self.q, &infer, &self.solve_cache, T.no_args);
            const found = types.select.resolveInstance(&solver, key.def, key.args) catch |err| return if (err == error.NonConcreteInstance) error.GapOpenInstance else err;
            // The trait's own default stays under this key.
            if (found.def != key.def) {
                const item: Item = .{ .def = found.def, .args = try self.concrete(found.args, T.no_args) };
                try self.evaluate(item);
                const value = self.pool.items.get(item).?;
                return self.pool.item(key, value.t, value.image);
            }
        }
        const generic = (try self.graph(try .complete(self, key.def, key.args))).body;
        const image = try self.run(generic, key.args, self.evaluating.count());
        try self.pool.item(key, try self.represent(generic.locals[0].ty, key.args), image);
    }

    /// A temporary that outlives its body is a constant of that body.
    fn promote(self: *Queue, body: Body, key: Item, depth: u32) anyerror!void {
        if (self.pool.items.contains(key)) return;
        const index = key.promoted.?;
        if (index >= body.promoted.len or key.def != body.owner) return error.InvalidPromotion;
        const asks = self.mute();
        defer self.asks = asks;
        const inner = body.promoted[index].*;
        const image = try self.run(inner, key.args, depth);
        try self.pool.item(key, try self.represent(inner.locals[0].ty, key.args), image);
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
        const thread = has(self.q, d, "thread_local");
        if (thread and self.program != null) return error.ThreadLocalInConstant;
        if (has(self.q, d, "linkage")) return error.GapLinkage;
        const node = self.q.node(d);
        if (node != .item_static) return error.GapBodyOrigin;
        const mutable = node.item_static.flags.is_mut;
        if (mutable and self.program != null) return error.MutableStaticInConstant;
        if (self.pool.statics.contains(d) or self.pool.threads.contains(d)) return;
        if (node.item_static.value == .none) {
            const owner = self.q.parent(d) orelse return error.GapExternalSymbol;
            if (thread or self.q.kind(owner) != .foreign_mod or has(self.q, d, "link_ordinal")) return error.GapForeignStatic;
            errdefer self.outside = true;
            if (try self.dispatch.static(self, d)) |own| {
                try self.bind(own, depth);
                return self.pool.statics.put(self.pool.allocator, d, self.pool.statics.get(own) orelse return error.GapForeignStatic);
            }
            if (try Sections.bound(self, adapters.symbolName(self.q, d))) |home| return self.pool.boundary(d, home);
            const name = try adapters.importName(self, owner, d);
            return self.pool.foreignStatic(d, try self.out.module.internExternSym(self.a, name));
        }
        errdefer if (self.out.constant == Def.none) {
            self.out.constant = d;
        };
        if (depth >= 128) return error.ConstantDepth;
        const section = self.q.db.crates[d.crate].metadata.items[d.index].link_section;
        if (section) |s| {
            if (thread) return error.GapLinkSection;
            try sections.check(self.out.target, self.q.text(s));
        }
        const body = (try self.graph(try .closed(self, d, T.no_args))).body;
        const t = try self.represent(body.locals[0].ty, T.no_args);
        const writable = mutable or !try self.frozen(t);
        if (thread) return self.pool.threadLocal(d, t, try self.run(body, T.no_args, depth + 1), writable);
        const shape = try self.layout.get(t);
        try self.pool.begin(d, shape.size, shape.alignment, writable);
        self.pool.images.items[@backingInt(self.pool.statics.get(d).?)].reserved = self.sections.reserved.get(d);
        try self.pool.end(d, self.run(body, T.no_args, depth + 1));
    }

    pub fn staticLayout(self: *Queue, d: Def) !struct { size: u64, alignment: u32 } {
        const body = (try self.graph(try .closed(self, d, T.no_args))).body;
        const shape = try self.layout.get(try self.represent(body.locals[0].ty, T.no_args));
        return .{ .size = shape.size, .alignment = shape.alignment };
    }

    /// Whether a shared reference to a value of `t` rules out writes to it.
    fn frozen(self: *Queue, t: T) !bool {
        if (self.ts.tag(t) == .prim) return true;
        const lang = self.q.lang(.freeze) orelse return if (self.q.lang(.unsafe_cell) == null) true else error.GapFreezeTrait;
        var table = types.infer.Table.codegen(self.a, self.ts);
        defer table.deinit();
        var solver = types.solve.Solver(*DB.Worker).init(self.q, &table, &self.solve_cache, T.no_args);
        const goal = try self.ts.make(.{ .is_trait = .{ .regions = 0, .polarity = .positive, .constness = .not, .trait = lang, .args = try self.ts.list(&.{.of(.ty, t)}) } });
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
        return self.settled(try witness.represent(self.ts, try self.normalized(t, args)));
    }

    fn frame(context: *anyopaque, t: T) anyerror!layouts.Frame {
        return @import("callable.zig").frame(@as(*Queue, @ptrCast(@alignCast(context))), t);
    }

    /// The type a value has in code. A function item keeps the name the program gives it, wherever it
    /// stands, so that one type has one form. `demand` finds what runs under that name.
    pub fn represent(self: *Queue, term: T, args: T) anyerror!T {
        const key: Question = .{ .term = term, .args = if (self.ts.flags(term).has_param) args else T.no_args };
        if (self.represented.get(key)) |known| return known;
        const t = try self.settled(try witness.represent(self.ts, try self.concrete(term, args)));
        try self.represented.put(self.a, key, t);
        return t;
    }

    /// Follows the parts `witness.represent` follows.
    fn settled(self: *Queue, t: T) anyerror!T {
        const Walk = struct {
            queue: *Queue,
            pub fn visit(w: @This(), x: T) anyerror!T {
                return switch (w.queue.ts.get(x)) {
                    .fn_def => w.queue.function(x),
                    .sig => |sig| {
                        var s = sig;
                        s.tys = try w.visit(sig.tys);
                        if (s.abi == w.queue.tupled) s.abi = .empty;
                        return w.queue.ts.make(.{ .sig = s });
                    },
                    .ref, .ptr, .slice, .array, .tuple, .list, .fn_ptr => fold.mapChildren(w.queue.ts, x, w),
                    else => x,
                };
            }
        };
        return Walk.visit(.{ .queue = self }, t);
    }

    /// A witness selects impls, so an item keeps it. An intrinsic works on the representation.
    fn function(self: *Queue, key: T) anyerror!T {
        if (!self.ts.flags(key).has_via or try self.dispatch.rule(self, .{ .constant = .{ .ty = key, .value = .zero_sized } }) == null) return key;
        const item = self.ts.get(key).fn_def;
        return self.ts.make(.{ .fn_def = .{ .def = item.def, .args = try witness.represent(self.ts, item.args) } });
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
        if (open.has_param or open.has_infer or open.has_placeholder) {
            result = try fold.eraseAll(ts, result);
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
            const before = result;
            var reveal: Reveal = .{ .queue = self };
            result = try reveal.visit(result);
            if (!ts.flags(result).has_alias) break;
            var table = types.infer.Table.codegen(self.a, ts);
            defer table.deinit();
            var solver = types.solve.Solver(*DB.Worker).init(self.q, &table, &self.solve_cache, T.no_args);
            if ((try solver.normalize(&result)).status != .yes or result == before) return adapters.missing(self, before, before, error.GapInstanceNormalization);
        }
        result = try fold.eraseAll(ts, result);
        const f = ts.flags(result);
        if (f.has_err or f.has_infer or f.has_placeholder or f.has_param) return error.GapOpenInstance;
        if (f.has_alias) return adapters.missing(self, result, result, error.GapInstanceNormalization);
        return result;
    }

    pub fn demand(self: *Queue, key: T, depth: u32) anyerror!void {
        if (self.asks) |asks| try asks.add(.{ .function = key });
        const asks = self.mute();
        defer self.asks = asks;
        if (self.ids.contains(key)) return;
        if (depth > 1024) return error.InstanceDepth;
        const target = try self.dispatch.resolve(self, key);
        // `resolve` registers an interface's methods when it first meets one of them.
        if (self.dispatch.vtables.methods.contains(key)) return;
        if (target != key) {
            try self.demand(target, depth);
            if (self.ids.get(target)) |instance| try self.ids.put(self.a, key, instance);
            return;
        }
        if (self.made.get(key)) |cl| {
            const id = std.math.cast(u32, self.jobs.items.len) orelse return error.TooManyInstances;
            try self.ids.put(self.a, key, .{ .id = id, .signature = cl.signature });
            try self.jobs.append(self.a, .{ .key = key, .depth = depth });
            self.out.chain = @max(self.out.chain, depth);
            return;
        }
        const f = self.ts.get(key).fn_def;
        const q = self.q;
        if (q.kind(f.def) != .fn_ and q.kind(f.def) != .assoc_fn) return error.GapCallableShim;
        if (q.node(f.def) != .item_fn) return error.GapBodyOrigin;
        switch (adapters.linkage(q, f.def)) {
            .external => {},
            // A weak declaration is null where nothing defines it, which a call cannot say.
            .weak => if (q.node(f.def).item_fn.body == .none) return error.GapLinkage,
            .other => return error.GapLinkage,
        }
        const forward = self.dispatch.forwards.get(key);
        const foreign = forward == null and q.node(f.def).item_fn.body == .none;
        const signature = try q.signature(f.def);
        const sig = try self.represent(signature.sig, f.args);
        const abi = self.ts.get(sig).sig.abi;
        const foreign_abi = if (abi == .empty) null else self.follows(abi);
        if (abi != .empty and foreign_abi == null) {
            if (!std.mem.eql(u8, q.text(abi), "llvm-intrinsic")) return error.GapAbi;
            self.out.fault = try std.fmt.allocPrint(self.a, "GapVendorIntrinsic {s}", .{try adapters.linkName(q, f.def)});
            return error.GapVendorIntrinsic;
        }
        var c_sig = sig;
        if (foreign) if (q.parent(f.def)) |owner| if (q.kind(owner) == .foreign_mod and foreign_abi != null and !has(q, owner, "link")) {
            if (try self.globals.demand(self, try adapters.linkName(q, f.def), depth)) |id| {
                return self.ids.put(self.a, key, .{ .id = id, .signature = sig });
            }
        };
        const symbol = if (try self.dispatch.symbol(self, f.def)) |name| blk: {
            var s = self.ts.get(sig).sig;
            s.abi = self.c.c();
            c_sig = try self.ts.make(.{ .sig = s });
            break :blk try self.out.module.internExternSym(self.a, name);
        } else if (foreign) blk: {
            const owner = q.parent(f.def) orelse return error.GapExternalSymbol;
            if (q.kind(owner) != .foreign_mod) return adapters.unwritten(self, f.def, f.args, error.GapMethodDispatch);
            // Rust's own convention: a crate that uses this one can still define it, a C library cannot.
            if (foreign_abi == null) if (try self.globals.demand(self, try adapters.linkName(q, f.def), depth) != null) return error.GapForeignAbi;
            if (foreign_abi == null and !self.open) {
                self.out.fault = try std.fmt.allocPrint(self.a, "UndefinedRustSymbol {s}", .{try adapters.linkName(q, f.def)});
                return error.UndefinedRustSymbol;
            }
            if (has(q, f.def, "link_ordinal")) return error.GapForeignName;
            break :blk try self.out.module.internExternSym(self.a, try adapters.importName(self, owner, f.def));
        } else null;
        if (symbol != null and (foreign_abi != null or try self.dispatch.symbol(self, f.def) == null)) {
            const id = std.math.cast(u32, self.foreign.items.len) orelse return error.TooManyInstances;
            try self.foreign.append(self.a, f.def);
            return self.ids.put(self.a, key, .{ .id = id, .symbol = symbol, .signature = sig });
        }
        const id = std.math.cast(u32, self.jobs.items.len) orelse return error.TooManyInstances;
        try self.ids.put(self.a, key, .{ .id = id, .signature = sig, .location = try adapters.tracked(q, f.def) });
        try self.jobs.append(self.a, .{ .external = symbol, .external_signature = c_sig, .key = key, .depth = depth, .foreign = foreign_abi, .forward = forward });
        if (forward) |to| if (to) |provider| try self.demand(provider, depth + 1);
        self.out.chain = @max(self.out.chain, depth);
    }

    /// What a function or a pointer that names `abi` follows here, null where `abi` is Rust's own or has no code.
    fn follows(self: *const Queue, abi: ids.Symbol) ?ssa.convention.Target {
        return self.c.follows(abi, self.out.target orelse return null);
    }

    /// Something takes the function's address, so it may need `Instance.address`.
    pub fn addressed(self: *Queue, key: T, depth: u32) anyerror!void {
        if (self.asks) |asks| try asks.add(.{ .address = key });
        const asks = self.mute();
        defer self.asks = asks;
        const target = try self.dispatch.resolve(self, key);
        if (target != key) {
            try self.addressed(target, depth);
            if (self.ids.get(target)) |instance| try self.ids.put(self.a, key, instance);
            return;
        }
        return self.pointed(key, depth);
    }

    /// `addressed` for a key that names its own code.
    fn pointed(self: *Queue, key: T, depth: u32) !void {
        const instance = self.ids.getPtr(key) orelse return;
        if (!instance.location or instance.address != null) return;
        const id = std.math.cast(u32, self.jobs.items.len) orelse return error.TooManyInstances;
        try self.jobs.append(self.a, .{ .key = key, .depth = depth, .shim = instance.id });
        instance.address = id;
    }

    fn seed(self: *Queue, d: Def) !void {
        try self.demand(try self.ts.make(.{ .fn_def = .{ .def = d, .args = T.no_args } }), 1);
    }

    // A constant's body can fail inside another body: the innermost step is the cause.
    fn refused(self: *Queue, step: Step, err: anyerror) anyerror {
        if (self.out.step == null) self.out.step = step;
        return err;
    }

    /// The body that runs under the name `key`: one made for it, or its owner's, instantiated.
    fn named(self: *Queue, key: T) anyerror!Body {
        if (self.made.get(key)) |cl| return cl.body;
        const f = self.ts.get(key).fn_def;
        return (try self.graph(try .closed(self, f.def, f.args))).body;
    }

    fn flowFault(self: *Queue, fault: flows.Fault) anyerror {
        self.out.fault = @tagName(fault.code);
        return self.refused(.flow, error.FlowFault);
    }

    /// The body of `d` as its source says it, with its types.
    pub fn checkedBody(self: *Queue, d: Def) anyerror!*const bodies.stored.Checked.Body {
        const q = self.q;
        const prior = q.faults.items.len;
        const found = bodies.stored.checked(q, d) catch |err| return self.refused(.bodies, if (err == error.Cycle) error.BodyNeedsItself else err);
        switch (found.*) {
            .body => |*b| return b,
            .fault => |f| {
                self.out.fault = if (f.left.len == 0) @tagName(f.code) else try std.mem.concat(self.a, u8, &.{ @tagName(f.code), " ", f.left });
                if (f.member) self.out.member = q.db.crates[d.crate].symbols.get(f.name);
                return self.refused(.bodies, if (f.code.state() == .gap) error.GapBody else error.BodyFault);
            },
            .refused => |r| {
                try r.recall(q, prior);
                return self.refused(.bodies, r.err);
            },
        }
    }

    /// The graph that runs for `key`, and those of the closures in it. One graph serves all arguments,
    /// and `specialize` answers what it asks about them. Two things need the arguments earlier: the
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
        const in_const = self.program != null;
        const whole: ?*const Family = if (checked.h.unrolled != 0) null else whole: {
            const prior = q.faults.items.len;
            const found = flows.stored.graph(q, d, in_const) catch |err| return self.refused(.flow, if (err == error.Cycle) error.BodyNeedsItself else err);
            break :whole switch (found.*) {
                .family => |*f| f,
                .fault => |fault| return self.flowFault(fault),
                .refused => |r| {
                    try r.recall(q, prior);
                    return self.refused(.flow, r.err);
                },
            };
        };
        if (whole) |f| if (!q.db.obligations or !try self.varies(d, &checked.t)) return f;
        const slot: Narrow = .{ .key = key, .in_const = in_const };
        if (self.narrow.get(slot)) |f| return f;
        const made = try self.a.create(Family);
        made.* = if (whole == null) try self.unrolledGraph(key, checked) else made: {
            // The generic graph is the proof. What the arguments make a type owe is still checked.
            var typed = try self.visit(checked.t, key.args, 0, null);
            typed.args = key.args;
            break :made switch (try self.flow(key, &checked.h, &typed, .instance)) {
                .family => |f| f,
                .fault => |fault| return self.flowFault(fault),
                .refused => unreachable,
            };
        };
        try self.narrow.put(self.a, slot, made);
        return made;
    }

    fn flow(self: *Queue, key: Key, h: *const hir.Body, t: *const typed_tree.Typed, part: flows.Part) !flows.stored.Graph {
        const d = key.def;
        const q = self.q;
        const checks = self.program != null or (q.kind(d) != .fn_ and q.kind(d) != .assoc_fn);
        const output = try self.normalized(try flows.stored.declared(self.ts, q, d), key.args);
        var children: std.ArrayList(Body) = .empty;
        const result = flows.family(self.scratch, self.ts, q, if (part == .instance) &self.solve_cache else &self.proof_cache, h, t, output, q.db.crates[d.crate].options.edition, checks, &children, part) catch |err| return self.refused(.flow, err);
        return switch (result) {
            .fault => |f| .{ .fault = f },
            .body => |b| .{ .family = try flows.stored.keep(self.a, b, children.items) },
        };
    }

    fn unrolledGraph(self: *Queue, key: Key, checked: *const bodies.stored.Checked.Body) !Family {
        const base = (try self.q.generics(key.def)).count();
        const instance = try unrolling.arguments(self.scratch, self.ts, key.args, base, checked.h.unrolled);
        var typed = try self.visit(checked.t, instance, 0, null);
        typed.args = instance;
        const all = try self.unrolled(&checked.h, &typed, base, std.math.maxInt(u32));
        const fault = switch (try self.flow(key, &all.h, &all.t, .whole)) {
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
            const same = if (self.flow(key, &some.h, &some.t, .whole)) |r| r == .fault and r.fault.code == fault.code else |_| false;
            self.out.step = step;
            if (same) high = most else low = most + 1;
        }
        self.out.member = self.q.db.crates[key.def.crate].symbols.get((try self.unrolled(&checked.h, &typed, base, low)).last);
        return self.flowFault(fault);
    }

    /// Whether the types of the body change on the way to an instance.
    fn varies(self: *Queue, d: Def, t: *const typed_tree.Typed) !bool {
        if ((try self.q.generics(d)).count() != 0 or self.ts.flags(try flows.stored.declared(self.ts, self.q, d)).has_alias) return true;
        inline for (.{ t.expr_ty, t.pat_ty, t.local_ty }) |column| for (column) |x| if (self.ts.flags(x).has_alias) return true;
        return false;
    }

    /// At most `most` copies of the members of each loop, with the types that only a member decides.
    fn unrolled(self: *Queue, h: *const hir.Body, t: *const typed_tree.Typed, base: u32, most: u32) !unrolling.Body {
        var all = try unrolling.unroll(self, self.scratch, h, t, base, most);
        const args = all.t.args;
        all.t = try self.visit(all.t, args, 0, null);
        all.t.args = args;
        return all;
    }

    /// What ends a value of the closed type `t`.
    fn ending(self: *Queue, t: T, end: glue.End) !ends.Glue {
        const key: ends.Ended = .{ .t = t, .end = end };
        if (self.drops.get(key)) |known| return known;
        const owes = end == .shell or owes: {
            var table = types.infer.Table.codegen(self.a, self.ts);
            defer table.deinit();
            var solver = types.solve.Solver(*DB.Worker).init(self.q, &table, &self.solve_cache, T.no_args);
            break :owes try types.select.needsDrop(&solver, t);
        };
        const made: ends.Glue = if (owes) .{ .item = try glue.item(self.ts, self.q, t, end) } else .trivial;
        try self.drops.put(self.a, key, made);
        return made;
    }

    const Drops = struct {
        queue: *Queue,
        body: *const Body,
        args: T,

        pub fn owes(s: Drops, d: @FieldType(cfg.Terminator, "drop")) !bool {
            const q = s.queue;
            const t = try q.represent(try cfg.placeType(q.ts, s.body.locals, s.body.projections, d.place), s.args);
            return try q.ending(t, if (d.shell) .shell else .whole) == .item;
        }
    };

    // Instantiation never writes into the columns of a stored graph.
    fn specialize(self: *Queue, generic: Body, args: T, depth: u32) anyerror!Body {
        const body = try flows.tidy.settle(self.scratch, generic, Drops{ .queue = self, .body = &generic, .args = args });
        var g = body;
        const live = try adapters.reachable(self.scratch, body, self.edges == .kept and self.program == null);
        defer self.scratch.free(live);
        const blocks = try self.scratch.dupe(cfg.BlockInfo, body.blocks);
        const statements = try self.scratch.dupe(cfg.Statement, body.statements);
        const operands = try self.scratch.dupe(cfg.Operand, body.operands);
        g.blocks = blocks;
        g.statements = statements;
        g.operands = operands;
        for (blocks, live) |*block, keep| {
            if (!keep) {
                block.* = .{ .origin = block.origin, .statements = .{}, .terminator = .unreachable_ };
                continue;
            }
            switch (block.terminator) {
                // The type alone says which function runs, so the value may come from anywhere: `twice(&g)()`.
                inline .call, .tail_call => |*c| if (c.callee != .constant) {
                    const written = try cfg.operandType(self.ts, body.locals, body.projections, c.callee);
                    const item = if (args == T.no_args) written else try self.represent(written, args);
                    if (self.ts.tag(item) == .fn_def) c.callee = .{ .constant = .{ .ty = item, .value = .zero_sized } };
                },
                else => {},
            }
            block.* = try self.visit(block.*, args, depth, body);
            if (block.terminator == .call and self.edges != .none) {
                const c = &block.terminator.call;
                if (c.unwind != .unreachable_ and try self.quiet(switch (c.callee) {
                    .constant => |k| k.ty,
                    .copy, .move => try self.represent(try cfg.operandType(self.ts, body.locals, body.projections, c.callee), args),
                })) c.unwind = .unreachable_;
            }
            if (block.terminator == .drop and self.program == null) {
                const d = block.terminator.drop;
                const t = try self.represent(try cfg.placeType(self.ts, body.locals, body.projections, d.place), args);
                try self.demand((try self.ending(t, if (d.shell) .shell else .whole)).item, depth + 1);
            }
            const range = block.statements;
            for (statements[range.start..][0..range.len]) |*stmt| {
                if (stmt.* == .assign and stmt.assign.value == .aggregate) try self.fields(body, operands, stmt.assign.value.aggregate.fields, args, depth);
                stmt.* = try self.visit(stmt.*, args, depth, body);
            }
            switch (block.terminator) {
                inline .call, .tail_call => |c, tag| {
                    // Only one of the two functions belongs to this mode. Visiting the other would demand it.
                    const rule = if (tag == .call) try self.dispatch.rule(self, c.callee) else null;
                    if (rule != null and rule.? == .select_eval) {
                        for ([_]usize{ 0, intrinsics.Rewrite.branch(self) }) |k| {
                            if (k >= c.args.len) return error.CallArity;
                            try self.fields(body, operands, .{ .start = c.args.start + @as(u32, @intCast(k)), .len = 1 }, args, depth);
                        }
                    } else try self.fields(body, operands, c.args, args, depth);
                },
                else => {},
            }
        }
        inline for (.{ "locals", "projections" }) |name| {
            const src = @field(body, name);
            const dest = try self.scratch.alloc(std.meta.Elem(@TypeOf(src)), src.len);
            for (src, dest) |v, *p| p.* = try self.visit(v, args, depth, body);
            @field(g, name) = dest;
        }
        for (g.blocks) |block| for (try code.range(cfg.Statement, g.statements, block.statements), block.statements.start..) |stmt, i| {
            if (stmt != .assign) continue;
            var r = stmt.assign.value;
            if (r == .cast and r.cast.kind == .closure_fn) {
                const key = try @import("callable.zig").pointed(self, try cfg.operandType(self.ts, g.locals, g.projections, r.cast.value), r.cast.ty);
                r.cast.kind = .reify_fn;
                r.cast.value = .{ .constant = .{ .ty = key, .value = .zero_sized } };
                statements[i].assign.value = r;
                if (self.program == null) try self.demand(key, depth + 1);
            }
            if (r == .cast and r.cast.kind == .reify_fn and self.program == null) {
                const item = try cfg.operandType(self.ts, g.locals, g.projections, r.cast.value);
                try self.addressed(item, depth + 1);
            }
            if (r == .cast and r.cast.kind == .ptr_to_ptr and slices.fat(self.ts, &self.records, r.cast.ty)) {
                const src = try cfg.operandType(self.ts, g.locals, g.projections, r.cast.value);
                const from = try code.records_api.tail(self.ts, &self.records, try places.pointee(self.ts, src));
                const to = try code.records_api.tail(self.ts, &self.records, try places.pointee(self.ts, r.cast.ty));
                if (self.ts.tag(from) == .dynamic and self.ts.tag(to) == .dynamic) try self.dispatch.recast(self, from, to);
            }
            if (r != .cast or r.cast.kind != .unsize) continue;
            const old = body.statements[i].assign.value.cast;
            const from = try cfg.operandType(self.ts, body.locals, body.projections, old.value);
            // The vtable would hold T's impl: a represented type no longer names its witness.
            const seen = try self.concrete(from, args);
            const plain = try witness.represent(self.ts, seen);
            if (self.ts.tag(r.cast.ty) == .adt) {
                if (seen != plain) return error.GapWitnessObject;
                continue;
            }
            const object = try places.pointee(self.ts, r.cast.ty);
            if (self.ts.tag(object) == .dynamic and seen != plain) return error.GapWitnessObject;
            try self.dispatch.vtable(self, try places.pointee(self.ts, plain), object, depth);
        };
        var rewrite: intrinsics.Rewrite = .{ .a = self.scratch, .ts = self.ts, .b = &g, .blocks = blocks, .depth = depth };
        try @import("coerce.zig").structs(self, &rewrite, depth);
        for (blocks, 0..) |*block, i| {
            if (block.terminator == .drop) try rewrite.drop(self, block);
            if (block.terminator != .call) continue;
            if (self.program == null) try assembly.call(self, &rewrite, i, args, depth);
            const rule = try self.dispatch.rule(self, block.terminator.call.callee) orelse continue;
            if (rule == .symbol) continue;
            if (try intrinsics.machine(self, rule, block.terminator.call.callee.constant.ty) == null) try rewrite.call(self, i, rule);
        }
        rewrite.finish();
        if (self.program == null) try self.softFloats(&g, depth);
        return g;
    }

    /// Code calls these routines without naming them. That is no edge for effects: arithmetic has none.
    fn softFloats(self: *Queue, g: *const Body, depth: u32) !void {
        const row = ssa.convention.of(self.out.target orelse return);
        var set: soft.Set = .empty;
        for (g.blocks) |block| for (try code.range(cfg.Statement, g.statements, block.statements)) |stmt| {
            if (stmt != .assign) continue;
            const operand = switch (stmt.assign.value) {
                .binary => |x| x.lhs,
                .cast => |x| x.value,
                else => continue,
            };
            try soft.needs(self.ts, row, try cfg.operandType(self.ts, g.locals, g.projections, operand), stmt.assign.value, &set);
        };
        var it = set.iterator();
        while (it.next()) |routine| {
            try self.softFloat(routine, depth);
        }
    }

    fn softFloat(self: *Queue, routine: soft.Routine, depth: u32) !void {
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
            if (self.follows(self.ts.get(instance.signature).sig.abi) != self.out.target) return error.GapFloatRoutine;
            self.routines.put(routine, instance);
        } else {
            // `core` comes before the crate that defines them. Its position in `foreign` is never read.
            self.routines.put(routine, .{
                .id = std.math.maxInt(ssa.FnId),
                .symbol = try self.out.module.internExternSym(self.a, name),
                .signature = try routine.type(self.ts, self.c.c()),
            });
        }
    }

    fn fields(self: *Queue, body: Body, dest: []cfg.Operand, r: cfg.Range, args: T, depth: u32) !void {
        for (try code.range(cfg.Operand, body.operands, r), 0..) |op, i| dest[r.start + i] = try self.visit(op, args, depth, body);
    }

    fn visit(self: *Queue, v: anytype, args: T, depth: u32, parent: ?Body) anyerror!@TypeOf(v) {
        const V = @TypeOf(v);
        if (V == T) {
            // Drops are elaborated from these types, so each names what it owns.
            if (parent == null) {
                const t = try fold.subst(self.ts, v, args);
                // In the template of a member loop a type still names the member. `unrolled` resolves its copies.
                const f = self.ts.flags(t);
                return if (f.has_alias and !f.has_param) self.normalized(t, T.no_args) else t;
            }
            // A list holds the arguments of an item, which keep their witnesses.
            return if (self.ts.tag(v) == .list) self.concrete(v, args) else self.represent(v, args);
        }
        if (V == cfg.Rvalue and v == .cast and v.cast.kind == .witness) return .{ .use = try self.visit(v.cast.value, args, depth, parent) };
        // A constant that panics is an error, so its evaluation never unwinds.
        if (V == cfg.Unwind) return if (self.program != null) .unreachable_ else switch (self.edges) {
            .none => .unreachable_,
            .kept => v,
            .end => if (v == .unreachable_) v else .terminate,
        };
        var out = v;
        switch (@typeInfo(V)) {
            .@"struct" => inline for (comptime std.meta.fieldNames(V)) |field| {
                @field(out, field) = try self.visit(@field(v, field), args, depth, parent);
            },
            .@"union" => switch (v) {
                inline else => |payload, tag| out = @unionInit(V, @tagName(tag), try self.visit(payload, args, depth, parent)),
            },
            .pointer => {
                const copy = try self.scratch.alloc(std.meta.Elem(V), v.len);
                for (v, copy) |x, *dest| dest.* = try self.visit(x, args, depth, parent);
                return copy;
            },
            .optional => if (v) |x| return try self.visit(x, args, depth, parent),
            else => {},
        }
        if (V == cfg.Rvalue and v == .thread_local) try self.bind(v.thread_local, depth);
        if (V == cfg.Constant) {
            if (self.ts.tag(out.ty) == .fn_def) {
                if (try self.dispatch.intrinsic(self, out.ty)) return out;
                if (self.program == null) try self.demand(out.ty, depth + 1);
            }
            switch (out.value) {
                .item => |key| {
                    if (key.promoted != null) {
                        errdefer self.out.constant = key.def;
                        out.value.item.args = args;
                        try self.promote(parent orelse return error.InvalidPromotion, out.value.item, depth);
                    } else try self.evaluate(key);
                },
                .static => |d| try self.bind(d, depth),
                .bytes => |lit| try self.hold(lit),
                // Whoever wrote the name of the instance has the memory of a constant in it.
                .term => |term| if (self.asks != null and self.ts.tag(term) == .ct_tree and !self.pool.trees.contains(term)) {
                    self.outside = true;
                },
                .zero_sized, .assembly => {},
            }
            // Functions lower in parallel and cannot add data.
            if (self.program == null) {
                if (self.asks) |asks| if (try code.constants.find(&self.pool, out)) |value| {
                    try asks.roots.put(asks.a, value.image, {});
                };
                try self.pool.reach(self.ts, out);
                try self.placed(depth + 1);
            }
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

    fn hold(self: *Queue, lit: @FieldType(@FieldType(cfg.Constant, "value"), "bytes")) !void {
        const image = self.pool.literals.get(lit) orelse try self.pool.literal(lit, self.q.text(lit.text));
        if (self.program == null and self.pool.image(image).home == null) try self.pool.place(image, false);
    }

    /// A `&'static str`, of type `t`, that no source spells.
    pub fn string(self: *Queue, text: []const u8, t: T) !cfg.Operand {
        const k: cfg.Constant = .{ .ty = t, .value = .{ .bytes = .{ .text = try self.q.symbol(text), .kind = .str } } };
        try self.hold(k.value.bytes);
        if (self.program == null) try self.pool.reach(self.ts, k);
        return .{ .constant = k };
    }

    fn options(self: *Queue, job: Job) calls.Options {
        return .{
            .assertions = job.assertions,
            .instances = &self.ids,
            .vtables = &self.dispatch.vtables,
            .intrinsics = &self.dispatch.intrinsics,
            .records = &self.records,
            .drops = &self.drops,
            .pool = &self.pool,
            .c_abi = self.c,
            .routines = &self.routines,
            .unwinding = self.unwinding,
            .location = if (self.ids.get(job.key)) |instance| instance.location else false,
            .export_c = job.foreign,
            .target = self.out.target,
        };
    }

    /// Whether the key names an item of a crate, not code made here.
    fn sourced(self: *const Queue, key: T) bool {
        return self.ts.get(key).fn_def.def.crate < self.q.db.crates.len;
    }

    pub fn lower(self: *Queue, i: usize, a: A) !ssa.Function {
        const job = self.jobs.items[i];
        if (job.linked) |l| return record.link(a, l.code.?, l.sites);
        if (job.machine) |m| return assembly.lower(a, self.ts, m, if (self.sourced(job.key)) null else self.ids.get(job.key).?.signature);
        if (job.bounds) |target| return adapters.bounds(a, target, self.ids.get(job.key).?.location);
        const opts = self.options(job);
        if (job.forward) |to| return adapters.forward(a, self.ts, self.ids.get(job.key).?.signature, if (to) |target| self.ids.get(target).? else null, opts);
        if (job.shim != null) return calls.shim(a, self.ts, self.ids.get(job.key).?, adapters.definitionSite(self.q, self.ts.get(job.key).fn_def.def), opts);
        return if (job.external) |symbol| try adapters.thunk(a, self.ts, job.external_signature, symbol, opts) else try code.lowerWith(a, self.ts, &job.body, opts);
    }

    fn seedConcrete(self: *Queue, d: Def) !void {
        const node = self.q.node(d);
        if (node != .item_fn) return error.GapBodyOrigin;
        if (node.item_fn.body == .none or (try self.q.generics(d)).count() != 0) return;
        try self.seed(d);
    }

    pub fn prepare(self: *Queue, i: usize) !void {
        const job = self.jobs.items[i];
        if (job.external == null and job.machine == null and job.bounds == null and job.shim == null and job.forward == null) {
            const f = self.ts.get(job.key).fn_def;
            self.out.at = f.def;
            if (self.q.db.crates[f.def.crate].metadata.items[f.def.index].link_section) |s| {
                if (!sections.plainCode(self.out.target orelse return error.GapLinkSection, self.q.text(s))) return error.GapLinkSection;
            }
            if (self.q.kind(f.def) != .closure and has(self.q, f.def, "naked")) {
                if (self.asks != null) self.outside = true;
                const machine = try assembly.naked(self, try self.named(job.key), f.args, job.depth);
                self.jobs.items[i].machine = machine;
                return;
            }
            if (try self.adopt(i)) return if (self.compare) self.confirm(i);
            return self.instantiate(i);
        }
        if (job.shim != null) try self.locations.at(self, adapters.definitionSite(self.q, self.ts.get(job.key).fn_def.def), false);
        // Only the arguments pass through these, and their caller can be a record, which needs no layouts here.
        if (job.shim != null or job.forward != null or job.external != null) {
            for (self.ts.items(self.ts.get(self.ids.get(job.key).?.signature).sig.tys)) |t| try code.records_api.remember(&self.records, self.a, &self.layout, t.term());
        }
    }

    /// Makes the instance of job `i` in this queue.
    fn instantiate(self: *Queue, i: usize) !void {
        const job = self.jobs.items[i];
        // A record named it, so nothing here has resolved it.
        _ = try @import("callable.zig").find(self, job.key);
        const g = g: {
            const f = self.ts.get(job.key).fn_def;
            self.edges = if (self.panic == .abort) .none else if (try self.quiet(job.key)) .end else .kept;
            break :g try self.specialize(try self.named(job.key), f.args, job.depth);
        };
        if (self.edges != .none) try self.landings(g, job.depth);
        const assertions = try adapters.assertions(self, g, job.depth);
        self.jobs.items[i].assertions = assertions;
        self.jobs.items[i].body = g;
        try self.locations.body(self, &g, self.options(self.jobs.items[i]));
    }

    /// Links the library's record of job `i`. False: this program makes the instance.
    fn adopt(self: *Queue, i: usize) !bool {
        const job = self.jobs.items[i];
        const shared = self.shared orelse return false;
        if (!job.plain() or @backingInt(job.key) & tys.own_bit != 0) return false;
        const known = shared.find(job.key) orelse made: {
            const lane = self.lane orelse try shared.borrow();
            self.lane = lane;
            break :made try lane.make(job.key);
        };
        if (known.result == .private) return false;
        const numbers = try self.a.alloc(Linked.Number, known.needs.len);
        for (known.needs, numbers) |need, *to| to.* = try self.provide(need, job.depth) orelse return false;
        const linked = try self.a.create(Linked);
        switch (known.result) {
            .private => unreachable,
            .failed => |f| {
                self.out.fault = f.text;
                self.out.step = f.step;
                self.out.member = f.member;
                self.out.constant = f.constant;
                if (f.fault) |fault| try self.q.faults.append(self.q.a, fault);
                return f.err;
            },
            .code => |*made| {
                linked.* = .{ .numbers = numbers, .code = if (made.*) |*c| c else null };
                if (made.*) |*c| linked.sites = try self.sites(c, numbers);
            },
        }
        try self.placed(job.depth + 1);
        self.jobs.items[i].linked = linked;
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
                if (depth >= 1024) return error.InstanceDepth;
                const id = std.math.cast(u32, self.jobs.items.len) orelse return error.TooManyInstances;
                try self.ids.put(self.a, f.key, .{ .id = id, .signature = f.signature, .location = f.location });
                try self.jobs.append(self.a, .{ .key = f.key, .depth = depth + 1 });
                self.out.chain = @max(self.out.chain, depth + 1);
                return .{ .number = id };
            },
            .demanded => |x| {
                try self.demand(x.callee.key, depth + 1);
                const instance = self.ids.get(x.callee.key) orelse return null;
                if (x.symbol != (instance.symbol != null) or instance.location != x.callee.location or instance.signature != x.callee.signature) return null;
                return .{ .number = instance.id, .foreign = x.symbol };
            },
            .address => |x| {
                try if (x.demanded) self.addressed(x.key, depth + 1) else self.pointed(x.key, depth + 1);
                return .{ .number = try (self.ids.get(x.key) orelse return null).pointer() };
            },
            .bounds => return .{ .number = self.instanceOf(try adapters.boundsCheck(self, depth)).id },
            .machine => |m| return .{ .number = self.instanceOf(try assembly.function(self, m.code, m.signature, depth)).id },
            .table => |t| {
                try self.dispatch.vtable(self, t.source, t.interface, depth);
                const found = self.dispatch.vtables.tables.get(.{ .source = t.source, .interface = t.interface }) orelse return error.GapVtable;
                return .{ .number = found.offset - found.before };
            },
            .routine => |r| {
                try self.softFloat(r.name, depth);
                const instance = self.routines.get(r.name).?;
                if (r.symbol != (instance.symbol != null)) return null;
                return .{ .number = instance.id, .foreign = r.symbol };
            },
            .static => |s| {
                try self.bind(s.def, depth);
                if (self.pool.threads.get(s.def)) |t| return if (s.form == .thread) .{ .number = t.number } else null;
                const image = self.pool.image(self.pool.statics.get(s.def).?);
                if (image.external) |symbol| return if (s.form == .external) .{ .number = symbol } else null;
                return if (s.form == .own) .{ .number = image.home.?.offset } else null;
            },
            .personality => try self.personality(depth),
            .@"resume" => try self.resumes(),
            .end => |end| {
                try self.terminates(end, depth);
                const instance = self.ids.get(self.unwinding.ends.get(end).?) orelse return null;
                return if (instance.symbol != null) null else .{ .number = instance.id };
            },
            .site => |site| if (self.shared.?.options.code) {
                try self.locations.at(self, site.site, site.called);
                return .{ .number = self.pool.image(self.pool.locations.get(site.site).?).home.?.offset };
            },
        }
        return .{};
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
                    const found = self.dispatch.vtables.tables.get(.{ .source = key.source, .interface = key.interface }).?;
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
            .datum => |n| self.pool.image(images[n]).home.?.offset,
            .symbol => |name| try self.out.module.internExternSym(self.a, name),
        };
        return out;
    }

    /// Makes the adopted instance `i` here as well. Its code must be the record's.
    fn confirm(self: *Queue, i: usize) !void {
        const linked = self.jobs.items[i].linked.?;
        const theirs = try record.link(self.scratch, linked.code orelse return error.RecordWithoutCode, linked.sites);
        self.jobs.items[i].linked = null;
        try self.instantiate(i);
        const ours = try self.lower(i, self.scratch);
        self.jobs.items[i].linked = linked;
        if (record.deep(theirs, ours)) return;
        self.out.fault = try std.fmt.allocPrint(self.a, "RecordDiffers {s}", .{self.q.text(self.q.name(self.ts.get(self.jobs.items[i].key).fn_def.def))});
        return error.RecordDiffers;
    }

    /// Whether a call of this never unwinds: C's convention has no way to, and the library vouches for others.
    fn quiet(self: *Queue, callee: T) !bool {
        const sig = switch (self.ts.get(callee)) {
            .fn_ptr => |p| p.sig,
            .fn_def => |f| blk: {
                if (f.def.crate >= self.q.db.crates.len) return false;
                const kind = self.q.kind(f.def);
                if (kind != .fn_ and kind != .assoc_fn) return false;
                if (has(self.q, f.def, "rustc_nounwind")) return true;
                break :blk (try self.q.signature(f.def)).sig;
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
        // Windows raises structured exceptions, which need funclets in place of pads.
        if (ssa.convention.host == .win64) return error.GapUnwindRuntime;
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
        if (self.unwinding.@"resume" == null) self.unwinding.@"resume" = try self.out.module.internExternSym(self.a, "_Unwind_Resume");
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

    /// Reads the `global_asm!` blocks of every crate. In a lane a block that fails defines nothing.
    pub fn assemblies(self: *Queue, coverage: ?*Coverage, lane: bool) !void {
        for (self.q.db.crates) |crate| for (crate.rows.items(.kind), 0..) |kind, i| {
            if (kind != .global_asm) continue;
            const d = try Def.init(crate.options.id, @intCast(i));
            const prior = self.q.faults.items.len;
            self.out.step = null;
            self.out.at = d;
            self.globals.add(self, d) catch |err| {
                if (err == error.OutOfMemory) return error.OutOfMemory;
                if (coverage) |c| try c.failed(self, prior, d, err) else if (!lane) return err;
            };
        };
    }

    const Batch = struct {
        queue: *Queue,
        arenas: []std.heap.ArenaAllocator,
        ids: []const usize = &.{},
        /// Instructions of each of `ids` so far.
        prices: []u64 = &.{},

        fn emitOne(p: *const Batch, i: usize, worker: *work.WorkerCtx) void {
            p.queue.out.module.functions.items[i] = p.queue.lower(i, p.arenas[worker.worker_id].allocator()) catch |err| {
                p.queue.jobs.items[i].failure = err;
                return;
            };
        }

        fn lowerOne(self: *const Batch, n: usize, worker: *work.WorkerCtx) void {
            const i = self.ids[n];
            const arena = &self.arenas[worker.worker_id];
            const meter = Meter.start(.thread);
            defer self.prices[n] += meter.spent();
            defer _ = arena.reset(.{ .retain_with_limit = 1 << 20 });
            _ = self.queue.lower(i, arena.allocator()) catch |err| {
                self.queue.jobs.items[i].failure = err;
            };
        }
    };

    // Freeze the instance table while the batch lowers. Scratch usage is
    // bounded by a batch of graphs plus one SSA function per worker.
    fn seedAll(self: *Queue, root: *const names.Crate, coverage: *Coverage) !void {
        for (root.rows.items(.kind), 0..) |kind, i| {
            if (kind != .fn_ and kind != .assoc_fn) continue;
            const d = try Def.init(root.options.id, @intCast(i));
            if (has(self.q, d, "rustc_comptime")) {
                coverage.compile_time += 1;
                continue;
            }
            const prior = self.q.faults.items.len;
            self.out.step = null;
            self.seedConcrete(d) catch |err| try coverage.failed(self, prior, d, err);
        }
    }

    /// Why code for `job` met a type without a layout.
    fn refusal(self: *Queue, job: Job, a: A) A.Error!@FieldType(DB.Worker, "why") {
        // Only a job for a source body has one.
        if (job.external != null or job.machine != null or job.bounds != null or job.shim != null or job.forward != null) return null;
        var seen: IdMap(T, void) = .empty;
        for (job.body.locals) |local| if (try code.records_api.refusal(&self.records, self.ts, local.ty, &seen, a)) |why| return why;
        return null;
    }

    /// Like `finish`, but goes on after a failure and keeps no code.
    fn measure(self: *Queue, backing: A, coverage: *Coverage, workers: ?*work.WorkPool) !void {
        var arena = std.heap.ArenaAllocator.init(backing);
        defer arena.deinit();
        self.scratch = arena.allocator();
        try self.sections.place(self, coverage);
        const lanes = if (workers) |pool| pool.threadCount() else 0;
        const arenas = try self.a.alloc(std.heap.ArenaAllocator, lanes);
        for (arenas) |*slot| slot.* = .init(backing);
        defer for (arenas) |*slot| slot.deinit();
        const ready = try self.a.alloc(usize, @max(1, lanes * 4));
        const prices = try self.a.alloc(u64, ready.len);
        var i: usize = 0;
        while (i < self.jobs.items.len) {
            _ = arena.reset(.{ .retain_with_limit = 1 << 20 });
            var count: usize = 0;
            const limit = @min(i + ready.len, self.jobs.items.len);
            while (i < limit) : (i += 1) {
                const prior = self.q.faults.items.len;
                self.out.step = null;
                const meter = Meter.start(.thread);
                const prepared = self.prepare(i);
                prices[count] = meter.spent();
                prepared catch |err| {
                    const d = self.ts.get(self.jobs.items[i].key).fn_def.def;
                    try coverage.spent.append(self.a, .{ .def = d, .instructions = prices[count] });
                    try coverage.failed(self, prior, d, err);
                    continue;
                };
                if (self.jobs.items[i].linked != null) {
                    const d = self.ts.get(self.jobs.items[i].key).fn_def.def;
                    try coverage.spent.append(self.a, .{ .def = d, .instructions = prices[count] });
                    try coverage.done.append(self.a, d);
                    continue;
                }
                ready[count] = i;
                count += 1;
            }
            const batch: Batch = .{ .queue = self, .arenas = arenas, .ids = ready[0..count], .prices = prices };
            if (workers != null and count > 1) {
                workers.?.parallelFor(count, &batch, Batch.lowerOne);
            } else if (count == 1) {
                const meter = Meter.start(.thread);
                defer prices[0] += meter.spent();
                _ = self.lower(ready[0], self.scratch) catch |err| {
                    self.jobs.items[ready[0]].failure = err;
                };
            }
            self.out.step = null;
            for (batch.ids, prices[0..count]) |idx, price| {
                const job = self.jobs.items[idx];
                try coverage.spent.append(self.a, .{ .def = self.ts.get(job.key).fn_def.def, .instructions = price });
                if (job.failure) |err| {
                    const d = self.ts.get(self.jobs.items[job.bounds orelse idx].key).fn_def.def;
                    self.q.why = if (err == error.Reported) try self.refusal(job, arena.allocator()) else null;
                    try coverage.failed(self, self.q.faults.items.len, d, err);
                } else if (self.sourced(job.key)) try coverage.done.append(self.a, self.ts.get(job.key).fn_def.def);
            }
        }
    }

    pub fn finish(self: *Queue, workers: ?*work.WorkPool) !void {
        try self.sections.place(self, null);
        var i: usize = 0;
        while (i < self.jobs.items.len) : (i += 1) try self.prepare(i);
        try @import("effects/mod.zig").check(self);
        try self.pool.finish(&self.ids);
        const n = self.jobs.items.len;
        try self.out.module.functions.resize(self.a, n);
        const owners = try self.a.alloc(Def, n);
        for (owners, self.jobs.items) |*d, job| d.* = self.ts.get(job.key).fn_def.def;
        self.out.owners = owners;
        if (workers != null and n >= 2) {
            const arenas = try self.a.alloc(std.heap.ArenaAllocator, workers.?.threadCount());
            for (arenas) |*arena| arena.* = .init(std.heap.smp_allocator);
            defer for (arenas) |*arena| arena.deinit();
            const batch: Batch = .{ .queue = self, .arenas = arenas };
            workers.?.parallelFor(n, &batch, Batch.emitOne);
            for (self.jobs.items, self.out.module.functions.items) |job, *func| {
                self.out.at = self.ts.get(job.key).fn_def.def;
                if (job.failure) |err| return err;
                try retain(self.a, func);
            }
        } else for (self.jobs.items, 0..) |job, j| {
            self.out.at = self.ts.get(job.key).fn_def.def;
            const lowered = try self.lower(j, self.a);
            self.out.module.functions.items[j] = lowered;
        }
        self.out.at = Def.none;
    }
};

pub fn retain(a: A, f: *ssa.Function) !void {
    inline for (.{ "insts", "blocks", "block_preds", "phi_incomings", "call_args" }) |name| {
        @field(f, name) = try @field(f, name).clone(a);
    }
}

pub const Step = enum { items, bodies, flow, code };

pub const Coverage = struct {
    /// `why`: the fault of the item that is the cause, now or before.
    pub const Failure = struct { def: Def, step: Step, state: @import("../state.zig").State, reason: []const u8, why: ?Fault = null };
    const Fault = @import("../types/cache.zig").Fault;
    root: ids.Crate,
    /// Functions of `root` itself that wrap a vendor intrinsic or take scalable vectors. A library offers thousands of them, so
    /// one fails only the crate that reaches it from outside.
    offered: usize = 0,
    /// Functions of `root` that only constant evaluation may call. No program holds code for one.
    compile_time: usize = 0,
    /// One entry per instance, so a generic function comes back.
    done: std.ArrayList(Def) = .empty,
    failures: std.ArrayList(Failure) = .empty,
    texts: std.StringHashMapUnmanaged([]const u8) = .empty,
    /// What each instance took, failed or not.
    spent: std.ArrayList(struct { def: Def, instructions: u64 }) = .empty,

    /// `reason: blocked by STEP: ...`, the same pointer for the same text.
    pub fn text(c: *Coverage, a: A, f: Failure) ![]const u8 {
        // What a name's own row says needs no other.
        const s = if (f.step == .code or f.state == .blocked) f.reason else try std.fmt.allocPrint(a, "blocked by {t}: {s}", .{ f.step, f.reason });
        return c.shared(a, s);
    }

    pub fn shared(c: *Coverage, a: A, s: []const u8) ![]const u8 {
        const slot = try c.texts.getOrPut(a, s);
        if (!slot.found_existing) slot.value_ptr.* = s;
        return slot.value_ptr.*;
    }

    pub fn failed(c: *Coverage, q: *Queue, prior: usize, d: Def, err: anyerror) !void {
        if (err == error.OutOfMemory) return error.OutOfMemory;
        if (err == error.GapVendorIntrinsic or err == error.GapScalableVector) {
            // One cause, whatever the intrinsic or the vector.
            q.out.fault = null;
            if (d.owner() == c.root) {
                c.offered += 1;
                q.out.step = null;
                return;
            }
        }
        const query = q.out.fault == null and q.q.faults.items.len > prior;
        const reason = q.out.fault orelse if (query) q.q.faults.items[prior].reason else @errorName(err);
        // Without a fault of its own, the query met something that was refused before.
        const refused = err == error.Reported or err == error.Cycle;
        const step = q.out.step orelse if (query or refused) Step.items else .code;
        try c.failures.append(q.a, .{ .def = d, .step = step, .state = if (query) q.q.faults.items[prior].state else .of(err), .reason = reason, .why = if (query) q.q.faults.items[prior] else if (refused) q.q.why else null });
        q.out.fault = null;
        q.out.step = null;
        q.out.constant = Def.none;
    }
};

const has = @import("../items/data.zig").hasAttribute;

/// Collects every failure instead of stopping at the first. `entry` starts where the program does.
pub const Measurement = struct { backing: A, coverage: *Coverage, from: enum { crate, entry } = .crate };

pub fn fromDatabase(a: A, db: *DB, root: *const names.Crate, workers: ?*work.WorkPool, out: *Product, measurement: ?Measurement) !void {
    var q = db.worker(db.types.allocator(), 0);
    defer bodies.stored.release(&q);
    q.current = root.options.id;
    // A query reports its own reason and returns only that it did.
    errdefer if (out.fault == null and q.faults.items.len != 0) {
        out.fault = q.faults.items[q.faults.items.len - 1].reason;
    };
    if (!db.indexed) try q.buildIndex();
    if (measurement) |m| q.query_scratch = m.backing;
    const local = try a.create(tys.Types.Local);
    try local.init(a);
    var queue: Queue = .{ .layout = .{ .arena = a, .types = q.types, .items = &q }, .a = a, .scratch = a, .q = &q, .out = out, .c = try .init(root, .intern), .tupled = try root.intern("rust-call"), .ts = .{ .global = db.types.global, .local = local }, .pool = .{ .allocator = a, .module = &out.module }, .panic = try root.options.cfg.panic() };
    queue.attach();
    queue.solve_cache.wide = try .create(a);
    queue.compare = out.compare;
    queue.shared = try record.Store.open(db, .{ .panic = queue.panic, .target = out.target, .code = measurement == null or out.compare });
    defer if (queue.lane) |lane| queue.shared.?.giveBack(lane);
    try queue.assemblies(if (measurement) |m| m.coverage else null, false);
    if (measurement) |m| if (m.from == .crate) {
        queue.open = true;
        try queue.seedAll(root, m.coverage);
        return queue.measure(m.backing, m.coverage, workers);
    };
    if (out.roots.len != 0) {
        if (out.test_mode) return error.ConflictingRoots;
        for (out.roots, 0..) |request, i| {
            const path = [_]ids.Symbol{try root.intern(request.name)};
            const found = root.table.resolve(root.table.root, .values, &path, false) orelse return error.MissingRoot;
            if (found.unresolved != 0 or found.res != .def or q.kind(found.res.def) != .fn_) return error.InvalidRoot;
            const d = found.res.def;
            if ((try q.generics(d)).count() != 0) return error.GenericRoot;
            const sig = queue.ts.get((try q.signature(d)).sig).sig;
            const params = queue.ts.items(sig.tys);
            if (sig.flags.variadic or sig.flags.is_unsafe or sig.abi != .empty) return error.InvalidRootAbi;
            if (request.arity) |n| if (params.len - 1 != n) return error.InvalidRootArity;
            for (params) |t| if (t.term() != T.prim(request.scalar)) return error.InvalidRootType;
            try queue.seed(d);
            if (queue.jobs.items.len != i + 1) return error.DuplicateRoot;
        }
        try queue.finish(workers);
        // Nothing here runs before the roots.
        if (queue.sections.starts.len != 0) return error.GapLinkSection;
        return;
    }
    if (out.test_mode) return native.tests(&queue, root, workers);
    var wrap = false;
    {
        // The entry point can be private. Export lookup hides it.
        const path = [_]ids.Symbol{try root.intern("main")};
        const found = root.table.resolve(root.table.root, .values, &path, false) orelse return error.MissingMain;
        if (found.unresolved != 0) return error.InvalidMain;
        const res = found.res;
        if (res != .def or q.kind(res.def) != .fn_) return error.InvalidMain;
        const d = res.def;
        if ((try q.generics(d)).count() != 0) return error.GenericMain;
        const sig = queue.ts.get((try q.signature(d)).sig).sig;

        const params = queue.ts.items(sig.tys);
        if (sig.flags.variadic) return error.GapMainAbi;
        if (has(&q, root.table.root, "no_main")) {
            // The C runtime passes the arguments in any case.
            const plain = switch (params.len) {
                1 => true,
                3 => params[0].term() == T.i32 and queue.ts.tag(params[1].term()) == .ptr,
                else => false,
            };
            if (sig.abi == .empty or queue.follows(sig.abi) != queue.out.target or !std.mem.eql(u8, if (adapters.exported(&q, d)) |name| q.text(name) else "", "main") or !plain or params[params.len - 1].term() != T.i32) return error.GapMainAbi;
            try queue.seed(d);
        } else {
            if (sig.abi != .empty or sig.flags.is_unsafe or params.len != 1) return error.InvalidMain;
            const hook = q.lang(.start) orelse return error.GapStartRuntime;
            const ty = queue.ts;
            const result = params[0].term();
            const generics = try q.generics(hook);
            if (generics.count() != 1 or generics.at(0).sort != .ty) return error.InvalidStart;
            const args = try ty.list(&.{.of(.ty, result)});
            const item = try ty.make(.{ .fn_def = .{ .def = hook, .args = args } });
            try queue.demand(item, 1);
            try queue.seed(d);
            const start_sig = ty.get(queue.ids.get(item).?.signature).sig;
            const pointer = try ty.make(.{ .ptr = .{ .ty = T.prim(.u8), .mutability = .not } });
            const argv = try ty.make(.{ .ptr = .{ .ty = pointer, .mutability = .not } });
            const fp = try ty.make(.{ .fn_ptr = .{ .regions = 0, .sig = queue.ids.get(queue.jobs.items[1].key).?.signature } });
            const expected = try ty.list(&.{ .of(.ty, fp), .of(.ty, T.prim(.isize)), .of(.ty, argv), .of(.ty, T.prim(.u8)), .of(.ty, T.prim(.isize)) });
            if (start_sig.tys != expected or start_sig.abi != .empty or start_sig.flags.variadic) return error.InvalidStart;
            wrap = true;
        }
        for (root.rows.items(.kind), 0..) |kind, i| {
            if (kind != .fn_ and kind != .assoc_fn and kind != .static) continue;
            const exported = try Def.init(root.options.id, @intCast(i));
            if (exported == d or adapters.exported(&q, exported) == null) continue;
            if (kind == .static) return error.GapStaticExport;
            if ((try q.generics(exported)).count() != 0) return error.GapGenericExport;
            try queue.seed(exported);
        }
    }
    if (measurement) |m| return queue.measure(m.backing, m.coverage, workers);
    try queue.finish(workers);
    if (wrap or queue.sections.starts.len != 0) {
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

test {
    _ = @import("sections.zig");
    _ = @import("vectors.zig");
    _ = @import("intrinsics.zig");
    _ = @import("callable.zig");
    _ = native;
    _ = @import("effects/mod.zig");
}
