//! Instance identity is the interned function item type. Queue order is SSA
//! function order, so recursive edges need no fixups.
const std = @import("std");
const rust = @import("../mod.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const work = @import("../../fast/work_pool.zig");
const Session = rust.session.Session;
const DB = rust.session.Database;
const A = std.mem.Allocator;
const S = []const u8;
const Def = rust.ids.Def;
const T = rust.ty.Term;
const fold = rust.types.fold;
const Body = rust.graph.Body;
const calls = rust.code.calls;
pub const cache = @import("cache.zig");
pub const runner = @import("runner.zig");
pub const foreign_fixture = @embedFile("foreign.rs");
pub const start_fixture = @embedFile("start.rs");
pub const bounds_fixture = @embedFile("bounds.rs");
pub const virtual_fixture = @embedFile("virtual.rs");
pub const fixture = @embedFile("entry.rs");
pub const reduced = @embedFile("reduced.rs");

pub const Product = struct {
    entry: ssa.FnId = 0,
    module: ssa.Module = .{},
    chain: u32 = 0,
    fault: ?S = null,
    at: Def = Def.none,
    constant: Def = Def.none,
    bytes: u64 = 0,
};

const Job = struct { bounds: ?ssa.FnId = null, assertions: ?*const @import("dispatch.zig").Assertions = null, external: ?u32 = null, key: T, depth: u32, body: Body = undefined, c: bool, failure: ?anyerror = null };
const Checked = struct { h: rust.hir.Body, t: rust.typed.Typed };
const Item = @FieldType(@FieldType(rust.graph.Constant, "value"), "item");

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
        const key: Item = .{ .def = ct.def, .args = try fold.erase(q.ts, ct.args) };
        try q.evaluate(key);
        const scalar = q.pool.items.get(key).?;
        if (q.ts.tag(scalar.t) != .prim) return error.GapStructuralConstant;
        const bits = scalar.bits;
        return q.ts.make(.{ .ct_int = .{ .ty = scalar.t, .w0 = @truncate(bits), .w1 = @truncate(bits >> 32), .w2 = @truncate(bits >> 64), .w3 = @truncate(bits >> 96) } });
    }
};

const Queue = struct {
    a: A,
    ts: rust.ty.Types,
    q: *DB.Worker,
    scratch: A,
    out: *Product,
    c: rust.ids.Symbol,
    jobs: std.ArrayList(Job) = .empty,
    ids: calls.Instances = .empty,
    promotions: @import("promotions.zig").Promotions = .{},
    dispatch: @import("dispatch.zig").Dispatch = .{},
    closures: @import("closures.zig").Family = .{},
    checked: std.AutoHashMapUnmanaged(Def, Checked) = .empty,
    pool: rust.code.constants.Pool,
    solve_cache: rust.types.solve.Cache = .{},
    records: rust.code.records_api.Table = .empty,
    layout: rust.layout.Cache(*DB.Worker),

    program: ?*Program = null,
    evaluating: std.AutoHashMapUnmanaged(Item, void) = .empty,

    // The evaluator needs a closed graph. Constant-only callees do not take
    // runtime ids, and nested evaluations must not see half-built graphs.
    const Program = struct {
        bodies: rust.code.evaluator.Bodies = .empty,
        keys: std.ArrayList(T) = .empty,
    };
    fn scalar(self: *Queue, generic: Body, args: T, depth: u32) anyerror!u128 {
        var program: Program = .{};
        const previous = self.program;
        defer self.program = previous;
        self.program = &program;
        const g = try self.specialize(generic, args, depth);
        var i: usize = 0;
        while (i < program.keys.items.len) : (i += 1) {
            const key = program.keys.items[i];
            const f = self.ts.get(key).fn_def;
            if (self.q.kind(f.def) != .fn_ and self.q.kind(f.def) != .assoc_fn) return error.GapConstantShim;
            if ((try self.q.signature(f.def)).constness != .const_) return error.NonConstCall;
            const body = try self.scratch.create(Body);
            body.* = try self.specialize(try self.graph(f.def, f.args), f.args, depth + 1);
            program.bodies.getPtr(key).?.* = body;
        }
        return rust.code.evaluator.program(self.scratch, self.ts, &g, &.{}, &program.bodies, 1000000, .{ .pool = &self.pool, .table = &self.records });
    }

    fn evaluate(self: *Queue, key: Item) anyerror!void {
        if (self.pool.items.contains(key)) return;
        errdefer if (self.out.constant == Def.none) {
            self.out.constant = key.def;
        };
        if (self.evaluating.count() >= 64) return error.ConstantDepth;
        if ((try self.evaluating.getOrPut(self.a, key)).found_existing) return error.ConstantCycle;
        defer _ = self.evaluating.remove(key);
        const generic = try self.graph(key.def, key.args);
        const bits = try self.scalar(generic, key.args, self.evaluating.count());
        try self.pool.scalar(key, try self.concrete(generic.locals[0].ty, key.args), bits);
    }

    pub fn concrete(self: *Queue, term: T, args: T) anyerror!T {
        const ts = self.ts;
        var result = if (args == T.no_args) term else try fold.subst(ts, term, args);
        if (ts.flags(result).has_unevaluated) {
            var constants: Constants = .{ .queue = self };
            result = try constants.visit(result);
        }
        if (ts.flags(result).has_alias) {
            var table = rust.types.infer.Table.init(self.a, ts);
            defer table.deinit();
            var solver = rust.types.solve.Solver(*DB.Worker).init(self.q, &table, &self.solve_cache, T.no_args);
            if ((try solver.normalize(&result)).status != .yes) return error.GapInstanceNormalization;
        }
        result = try fold.erase(ts, result);
        const f = ts.flags(result);
        if (f.has_err or f.has_infer or f.has_placeholder or f.has_param) return error.GapOpenInstance;
        if (f.has_alias) return error.GapInstanceNormalization;
        if (ts.tag(result) == .adt and !self.records.contains(result))
            try self.records.put(self.a, result, try rust.code.records_api.Record.query(&self.layout, result));
        return result;
    }

    pub fn demand(self: *Queue, key: T, depth: u32) !void {
        if (self.dispatch.vtables.methods.contains(key)) return;
        if (self.ids.contains(key)) return;
        if (depth > 1024) return error.InstanceDepth;
        if (self.closures.items.get(key)) |cl| {
            const id = std.math.cast(u32, self.jobs.items.len) orelse return error.TooManyInstances;
            try self.ids.put(self.a, key, .{ .id = id, .signature = cl.signature });
            try self.jobs.append(self.a, .{ .key = key, .depth = depth, .c = false });
            self.out.chain = @max(self.out.chain, depth);
            return;
        }
        const f = self.ts.get(key).fn_def;
        const q = self.q;
        if (q.kind(f.def) != .fn_ and q.kind(f.def) != .assoc_fn) return error.GapCallableShim;
        if (q.node(f.def) != .item_fn) return error.GapBodyOrigin;
        if (has(q, f.def, "linkage")) return error.GapLinkage;
        if (has(q, f.def, "export_name")) return error.GapExportName;
        const foreign = q.node(f.def).item_fn.body == .none;
        const signature = try q.signature(f.def);
        if (signature.is_async) return error.GapAsyncBody;
        const sig = try self.concrete(signature.sig, f.args);
        const abi = self.ts.get(sig).sig.abi;
        if (abi != .empty and abi != self.c) return error.GapAbi;
        const symbol = if (foreign) blk: {
            const owner = q.parent(f.def) orelse return error.GapExternalSymbol;
            if (q.kind(owner) != .foreign_mod) return error.GapMethodDispatch;
            if (abi != self.c) return error.GapForeignAbi;
            if (has(q, owner, "link")) return error.GapLinkedLibrary;
            if (has(q, f.def, "link_ordinal")) return error.GapForeignName;
            break :blk try self.out.module.internExternSym(self.a, try @import("foreign.zig").linkName(self.a, q, f.def));
        } else null;
        const id = std.math.cast(u32, self.jobs.items.len) orelse return error.TooManyInstances;
        try self.ids.put(self.a, key, .{ .id = id, .signature = sig });
        try self.jobs.append(self.a, .{ .external = symbol, .key = key, .depth = depth, .c = abi == self.c });
        self.out.chain = @max(self.out.chain, depth);
    }

    fn seed(self: *Queue, d: Def) !void {
        try self.demand(try self.ts.make(.{ .fn_def = .{ .def = d, .args = T.no_args } }), 1);
    }

    fn graph(self: *Queue, d: Def, args: T) anyerror!Body {
        if (self.closures.items.count() != 0) {
            const key = try self.ts.make(.{ .fn_def = .{ .def = d, .args = args } });
            if (self.closures.items.get(key)) |cl| return cl.body;
        }
        const home = self.q.db.crates[d.crate];
        const q = self.q;
        const prev = q.current;
        defer q.current = prev;
        q.current = d.owner();
        const answer = try self.checked.getOrPut(self.a, d);
        if (!answer.found_existing) {
            const h = try rust.body.lower(self.scratch, home, d, home.symbols);
            const t = try rust.body.checkCached(self.scratch, self.ts, q, &h, home.options.edition, &self.solve_cache);
            if (t.faults.len != 0) {
                self.out.fault = @tagName(t.faults[0].code);
                return error.BodyFault;
            }
            answer.value_ptr.* = .{ .h = h, .t = t };
        }
        const checked = answer.value_ptr;
        // Flow needs concrete ownership facts before it can elaborate drops.
        const typed = if (args == T.no_args) checked.t else try self.visit(checked.t, args, 0, null);
        const output = switch (q.kind(d)) {
            .fn_, .assoc_fn => blk: {
                const sig = try q.signature(d);
                const list = self.ts.items(self.ts.get(sig.sig).sig.tys);
                break :blk list[list.len - 1].term();
            },
            .const_, .assoc_const, .anon_const, .static => try q.typeOf(d),
            else => return error.GapGraphOwner,
        };
        var children: std.ArrayList(Body) = .empty;
        const result = try rust.flow.family(self.scratch, self.ts, q, &checked.h, &typed, try self.concrete(output, args), home.options.edition, self.program != null or (q.kind(d) != .fn_ and q.kind(d) != .assoc_fn), &children);
        if (result == .fault) {
            self.out.fault = @tagName(result.fault.code);
            return error.FlowFault;
        }
        if (children.items.len != 0) try self.closures.add(self.a, self.ts, &typed, children.items);
        return result.body;
    }

    // Instantiation never writes into the columns returned by flow.
    fn specialize(self: *Queue, body: Body, args: T, depth: u32) anyerror!Body {
        var g = body;
        const live = try @import("dispatch.zig").reachable(self.scratch, body);
        defer self.scratch.free(live);
        const blocks = try self.scratch.dupe(rust.graph.BlockInfo, body.blocks);
        const statements = try self.scratch.dupe(rust.graph.Statement, body.statements);
        const operands = try self.scratch.dupe(rust.graph.Operand, body.operands);
        g.blocks = blocks;
        g.statements = statements;
        g.operands = operands;
        for (blocks, live) |*block, keep| {
            if (!keep) {
                block.* = .{ .origin = block.origin, .statements = .{}, .terminator = .unreachable_ };
                continue;
            }
            block.* = try self.visit(block.*, args, depth, body);
            const range = block.statements;
            for (statements[range.start..][0..range.len]) |*stmt| {
                if (stmt.* == .assign and stmt.assign.value == .aggregate) try self.fields(body, operands, stmt.assign.value.aggregate.fields, args, depth);
                stmt.* = try self.visit(stmt.*, args, depth, body);
            }
            switch (block.terminator) {
                inline .call, .tail_call => |c| try self.fields(body, operands, c.args, args, depth),
                else => {},
            }
        }
        inline for (.{ "locals", "projections", "annotations" }) |name| {
            const src = @field(body, name);
            const dest = try self.scratch.alloc(std.meta.Elem(@TypeOf(src)), src.len);
            for (src, dest) |v, *p| p.* = try self.visit(v, args, depth, body);
            @field(g, name) = dest;
        }
        for (g.blocks) |block| for (try rust.code.range(rust.graph.Statement, g.statements, block.statements)) |stmt| {
            if (stmt != .assign) continue;
            const r = stmt.assign.value;
            if (r == .cast and r.cast.kind == .unsize) try self.dispatch.cast(self, g, r.cast, depth);
        };
        return g;
    }

    fn fields(self: *Queue, body: Body, dest: []rust.graph.Operand, r: rust.graph.Range, args: T, depth: u32) !void {
        for (try rust.code.range(rust.graph.Operand, body.operands, r), 0..) |op, i| dest[r.start + i] = try self.visit(op, args, depth, body);
    }

    fn visit(self: *Queue, v: anytype, args: T, depth: u32, parent: ?Body) anyerror!@TypeOf(v) {
        const V = @TypeOf(v);
        if (V == T) return if (parent == null) fold.subst(self.ts, v, args) else self.closures.physical(self.ts, try self.dispatch.resolve(self, try self.concrete(v, args)));
        if (V == rust.graph.Place and self.closures.items.count() != 0) return self.closures.place(self.ts, parent.?, v);
        if (V == rust.graph.Operand and v != .constant and self.closures.items.count() != 0) {
            const p = if (v == .move) v.move else v.copy;
            if (p.path.len == 0 and self.closures.envs.get(parent.?.locals[@backingInt(p.local)].ty) == T.unit)
                return .{ .constant = .{ .ty = T.unit, .value = .zero_sized } };
        }
        if (V == rust.graph.Rvalue and v == .aggregate and v.aggregate.kind == .closure) {
            const captures = try rust.code.range(rust.graph.Operand, parent.?.operands, v.aggregate.fields);
            return switch (captures.len) {
                0 => .{ .use = .{ .constant = .{ .ty = T.unit, .value = .zero_sized } } },
                1 => .{ .use = try self.visit(captures[0], args, depth, parent) },
                else => error.GapMultiCapture,
            };
        }
        // This tier and its oracle both use panic=abort.
        if (V == rust.graph.Unwind) return .unreachable_;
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
        if (V == rust.graph.Constant) {
            if (self.ts.tag(out.ty) == .fn_def) {
                if (self.program) |p| {
                    if (!(try p.bodies.getOrPut(self.scratch, out.ty)).found_existing) {
                        if (p.keys.items.len >= 65536) return error.ConstantInstanceLimit;
                        try p.keys.append(self.scratch, out.ty);
                    }
                } else try self.demand(out.ty, depth + 1);
            }
            switch (out.value) {
                .item => |key| {
                    if (key.promoted != null) {
                        errdefer self.out.constant = key.def;
                        out.value = .{ .static = try self.promotions.put(self, parent orelse return error.InvalidPromotion, out.ty, key, args) };
                    } else try self.evaluate(key);
                },
                .static => |d| if (!self.pool.statics.contains(d)) {
                    if (has(self.q, d, "thread_local")) return error.GapThreadLocal;
                    if (self.q.node(d).item_static.flags.is_mut) return error.GapMutableStatic;
                    if (depth >= 128) return error.ConstantDepth;
                    const g = try self.graph(d, T.no_args);
                    const bits = try self.scalar(g, T.no_args, depth + 1);
                    const int = try rust.code.Integer.of(self.ts, g.locals[0].ty);
                    const size: u32 = @max(1, int.bits / 8);
                    try self.pool.immutable(d, std.mem.asBytes(&bits)[0..size], size);
                },
                .bytes => |lit| if (!self.pool.literals.contains(lit)) try self.pool.literal(lit, self.q.text(lit.text)),
                .term, .zero_sized => {},
            }
        }
        return out;
    }

    fn emit(self: *Queue, i: usize, a: A) !void {
        self.out.module.functions.items[i] = try self.lower(i, a);
    }

    fn lower(self: *Queue, i: usize, a: A) !ssa.Function {
        const job = self.jobs.items[i];
        if (job.bounds) |target| return @import("dispatch.zig").bounds(a, target);
        const opts: calls.Options = .{
            .assertions = job.assertions,
            .instances = &self.ids,
            .vtables = &self.dispatch.vtables,
            .records = &self.records,
            .pool = &self.pool,
            .c_abi = self.c,
            .export_c = job.c,
            .target = if (@import("builtin").cpu.arch == .aarch64) (if (@import("builtin").os.tag == .macos) .apple_arm64 else .aapcs64) else if (@import("builtin").os.tag == .windows) .win64 else .sysv,
        };
        return if (job.external) |symbol| try @import("foreign.zig").thunk(a, self.ts, self.ids.get(job.key).?.signature, symbol, opts) else try rust.code.lowerWith(a, self.ts, &job.body, opts);
    }

    const Parallel = struct {
        queue: *Queue,
        arenas: []std.heap.ArenaAllocator,
        fn run(p: *const Parallel, i: usize, worker: *work.WorkerCtx) void {
            p.queue.emit(i, p.arenas[worker.worker_id].allocator()) catch |err| {
                p.queue.jobs.items[i].failure = err;
            };
        }
    };

    fn seedConcrete(self: *Queue, d: Def) !void {
        const node = self.q.node(d);
        if (node != .item_fn) return error.GapBodyOrigin;
        if (node.item_fn.body == .none or (try self.q.generics(d)).count() != 0) return;
        try self.seed(d);
    }

    fn prepare(self: *Queue, i: usize) !void {
        const job = self.jobs.items[i];
        if (job.external == null and job.bounds == null) {
            const f = self.ts.get(job.key).fn_def;
            self.out.at = f.def;
            const g = try self.specialize(try self.graph(f.def, f.args), f.args, job.depth);
            const assertions = try @import("dispatch.zig").assertions(self, g, job.depth);
            self.jobs.items[i].assertions = assertions;
            self.jobs.items[i].body = g;
        }
    }

    fn one(self: *Queue, i: usize) !void {
        try self.prepare(i);
        _ = try self.lower(i, self.scratch);
    }

    // Retain the instance table across roots, but release each SSA body after
    // scoring. A failed demand still has its own id and blocks the crate.
    fn measure(self: *Queue, root: *const rust.names.Crate, backing: A, coverage: *Coverage) !void {
        var arena = std.heap.ArenaAllocator.init(backing);
        defer arena.deinit();
        self.scratch = arena.allocator();
        self.q.query_scratch = backing;
        for (root.rows.items(.kind), 0..) |kind, i| {
            if (kind != .fn_ and kind != .assoc_fn) continue;
            const d = try Def.init(root.options.id, @intCast(i));
            const prior = self.q.faults.items.len;
            self.seedConcrete(d) catch |err| try coverage.failed(self, prior, d, err);
        }
        var i: usize = 0;
        while (i < self.jobs.items.len) : (i += 1) {
            self.checked.clearRetainingCapacity();
            _ = arena.reset(.{ .retain_with_limit = 1 << 20 });
            const d = self.ts.get(self.jobs.items[i].key).fn_def.def;
            const prior = self.q.faults.items.len;
            self.one(i) catch |err| {
                try coverage.failed(self, prior, d, err);
                continue;
            };
            coverage.done += 1;
        }
    }

    fn finish(self: *Queue, workers: ?*work.WorkPool) !void {
        var i: usize = 0;
        while (i < self.jobs.items.len) : (i += 1) try self.prepare(i);
        const n = self.jobs.items.len;
        try self.out.module.functions.resize(self.a, n);
        if (workers != null and n >= 2) {
            const arenas = try self.a.alloc(std.heap.ArenaAllocator, workers.?.threadCount());
            for (arenas) |*arena| arena.* = .init(std.heap.smp_allocator);
            defer for (arenas) |*arena| arena.deinit();
            const batch: Parallel = .{ .queue = self, .arenas = arenas };
            workers.?.parallelFor(n, &batch, Parallel.run);
            for (self.jobs.items, self.out.module.functions.items) |job, *func| {
                self.out.at = self.ts.get(job.key).fn_def.def;
                if (job.failure) |err| return err;
                try retain(self.a, func);
            }
        } else for (self.jobs.items, 0..) |job, j| {
            self.out.at = self.ts.get(job.key).fn_def.def;
            try self.emit(j, self.a);
        }
        self.out.at = Def.none;
    }
};

fn retain(a: A, f: *ssa.Function) !void {
    inline for (.{ "insts", "blocks", "block_preds", "phi_incomings", "call_args" }) |name| {
        @field(f, name) = try @field(f, name).clone(a);
    }
}

pub const Coverage = struct {
    done: usize = 0,
    failures: std.StringArrayHashMapUnmanaged(struct { count: usize, example: Def }) = .empty,
    fn failed(c: *Coverage, q: *Queue, prior: usize, d: Def, err: anyerror) !void {
        if (err == error.OutOfMemory) return error.OutOfMemory;
        const reason = q.out.fault orelse if (q.q.faults.items.len > prior) q.q.faults.items[prior].reason else @errorName(err);
        const slot = try c.failures.getOrPut(q.a, reason);
        if (!slot.found_existing) slot.value_ptr.* = .{ .count = 0, .example = d };
        slot.value_ptr.count += 1;
        q.out.fault = null;
        q.out.constant = Def.none;
    }
};

const has = @import("../items/data.zig").hasAttribute;

pub fn compile(a: A, crates: []const *const rust.names.Crate, root: *const rust.names.Crate, workers: ?*work.WorkPool, out: *Product) !void {
    for (crates) |c| {
        if (c.faults().len != 0) {
            out.fault = @tagName(c.faults()[0].code);
            return error.NameFault;
        }
        if (c.resolved != c.total) return error.UnresolvedNames;
        for (c.sources()) |src| if (src.from == .file) {
            const starts = src.tokens.starts orelse return error.MissingFileOffsets;
            out.bytes += starts[starts.len - 1];
        };
    }
    var session = try Session.init(a, crates);
    var db = try session.queries(1);
    return fromDatabase(a, &db, root, workers, out, null);
}

pub fn fromDatabase(a: A, db: *DB, root: *const rust.names.Crate, workers: ?*work.WorkPool, out: *Product, measurement: ?struct { backing: A, coverage: *Coverage }) !void {
    var q = db.worker(db.types.allocator(), 0);
    q.current = root.options.id;
    if (!db.indexed) try q.buildIndex();
    const local = try a.create(rust.ty.Types.Local);
    try local.init(a);
    var queue: Queue = .{ .layout = .{ .arena = a, .types = q.types, .items = &q }, .a = a, .scratch = a, .q = &q, .out = out, .c = try root.intern("C"), .ts = .{ .global = db.types.global, .local = local }, .pool = .{ .allocator = a, .module = &out.module } };
    if (measurement) |m| return queue.measure(root, m.backing, m.coverage);
    var wrap = false;
    {
        // The entry point can be private. Export lookup hides it.
        const path = [_]rust.ids.Symbol{try root.intern("main")};
        const found = root.table.resolve(root.table.root, .values, &path, false) orelse return error.MissingMain;
        if (found.unresolved != 0) return error.InvalidMain;
        const res = found.res;
        if (res != .def or q.kind(res.def) != .fn_) return error.InvalidMain;
        const d = res.def;
        if ((try q.generics(d)).count() != 0) return error.GenericMain;
        const sig = queue.ts.get((try q.signature(d)).sig).sig;

        const params = queue.ts.items(sig.tys);
        if (params.len != 1 or sig.flags.variadic) return error.GapMainAbi;
        if (has(&q, root.table.root, "no_main")) {
            if (sig.abi != queue.c or !has(&q, d, "no_mangle") or params[0].term() != T.i32) return error.GapMainAbi;
            try queue.seed(d);
        } else {
            if (sig.abi != .empty or sig.flags.is_unsafe) return error.InvalidMain;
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
            if (exported == d or !has(&q, exported, "no_mangle")) continue;
            if (kind == .static) return error.GapStaticExport;
            if ((try q.generics(exported)).count() != 0) return error.GapGenericExport;
            try queue.seed(exported);
        }
    }
    try queue.finish(workers);
    if (wrap) {
        var b = try ssa.SsaBuilder.init(a, "", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const shift = try b.constU64(32);
        const argc = try b.asr(try b.shl(try b.param(0), shift), shift);
        // Darwin passes argc as a C int. The default Unix SIGPIPE mode is zero.
        try b.ret(try b.call(0, .u64, &.{ try b.fnPtr(1), argc, try b.param(1), try b.constU64(0) }));
        out.entry = try out.module.addFunction(a, try b.finish());
    }
}

threadlocal var source: ?S = null;
fn read(_: A, file: S) !S {
    if (!std.mem.eql(u8, file, "entry.rs")) return error.GapAdditionalModule;
    return source orelse error.NoSource;
}

pub fn single(a: A, src: S, workers: ?*work.WorkPool, out: *Product) !void {
    source = src;
    defer source = null;
    var s = try Session.init(a, &.{});
    const c = try s.add(.{ .id = @fromBackingInt(0), .symbols = s.symbols, .edition = .rust2024, .name = "entry", .file = "entry.rs", .read = read });
    try compile(a, s.crates.items, c, workers, out);
}

test "rust.mono reachable function items share dense ids and ignore dead bodies" {
    _ = cache;
    _ = runner;
    _ = @import("score_test.zig");
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var out: Product = .{};
    errdefer std.debug.print("fault {?s}\n", .{out.fault});
    try single(arena.allocator(), fixture ++ "\nfn dead() -> i32 { false }", null, &out);
    try std.testing.expectEqual(2, out.module.functions.items.len);
    try std.testing.expectEqual(2, out.chain);
    out = .{};
    if (@import("builtin").os.tag == .macos and @import("builtin").cpu.arch == .aarch64) {
        try single(arena.allocator(), bounds_fixture, null, &out);
        try std.testing.expectEqual(5, out.module.functions.items.len);
        out = .{};
        try single(arena.allocator(), foreign_fixture, null, &out);
        try std.testing.expectEqual(1, out.module.extern_syms.items.len);
        out = .{};
    }
    try single(arena.allocator(), virtual_fixture, null, &out);
    try std.testing.expectEqual(1, out.module.vtable_entries.items.len);
    try std.testing.expectEqual(3, out.module.functions.items.len);
    out = .{};
    try single(arena.allocator(), start_fixture, null, &out);
    try std.testing.expectEqual(2, out.entry);
    out = .{};
    try single(arena.allocator(), reduced, null, &out);
    try std.testing.expectEqual(2, out.module.functions.items.len);
}

test "rust.mono recursion, repeated demands, scalar data and named failures" {
    const t = std.testing;
    const prefix = fixture[0..comptime std.mem.indexOf(u8, fixture, "fn leaf").?];
    const entry = fixture[comptime std.mem.indexOf(u8, fixture, "#[unsafe").?..];
    const cases = [_]struct { S, usize }{
        .{ "fn leaf()->i32 { leaf() }", 2 },
        .{ "fn leaf()->i32 { let f=|| 37; f() }", 3 },
        .{ "fn leaf()->i32 { let x=37; let f=move || x; f() }", 3 },
        .{ "fn leaf()->i32 { let x=37; let f=|| x; f() }", 3 },
        .{ "fn f()->i32{37} fn leaf()->i32 { let p:fn()->i32=f; p() }", 3 },
        .{ "trait Get { fn get(&self)->i32; } impl Get for i32 { fn get(&self)->i32{37} } fn leaf()->i32{ 3i32.get() }", 3 },
        .{ "#[lang=\"unsize\"] trait Widen<T:PointeeSized>:PointeeSized{} trait Get { fn get(&self)->i32; } impl Get for i32 { fn get(&self)->i32{37} } fn call(x:&dyn Get)->i32{x.get()} fn leaf()->i32{let n=3i32; call(&n)}", 4 },
        .{ "fn other()->i32{3} fn leaf()->i32{ if true {other()} else {other()} }", 3 },
        .{ "const N:usize=3; #[unsafe(no_mangle)] fn take(x:[u8;N])->i32{7} fn leaf()->i32{1}", 3 },
        .{ "const fn value()->i32{21} const fn nested()->i32{value()} const K:i32=nested(); fn leaf()->i32{ K }", 2 },
        .{ "fn length(_: &str)->i32{37} fn leaf()->i32{length(\"a\\nb\")}", 3 },
        .{ "const K:i32=42; fn leaf()->i32{ K }", 2 },
        .{ "static N:i32=9; fn leaf()->i32{ N }", 2 },
    };
    const lease = try work.acquirePool(t.io, 2);
    defer lease.release();
    for (cases) |case| {
        var arena = std.heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var out: Product = .{};
        errdefer std.debug.print("case {s} fault {?s}\n", .{ case[0], out.fault });
        try single(a, try std.mem.concat(a, u8, &.{ prefix, case[0], entry }), lease.pool, &out);
        try t.expectEqual(case[1], out.module.functions.items.len);
    }
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    var out: Product = .{};
    try t.expectError(error.GapStartRuntime, single(arena.allocator(), "fn main() {}", null, &out));
}
