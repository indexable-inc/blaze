//! What a call can do before it returns or panics, through everything that it calls. A graph of functions is built from the
//! flow graphs that code generation reads, with the caller's own type parameters where it has some, and settled once.
//! A callee that nobody can name gives "unknown", never "does not".
//!
//! Not counted: cleanup after a panic, the text that a panic prints, overflow checks (they are facts of the item that has
//! the operation), and what a constant does while the compiler evaluates it.
const std = @import("std");
const ids = @import("../../ids.zig");
const ty = @import("../../types/ty.zig");
const types = @import("../../types/mod.zig");
const g = @import("../../flow/graph.zig");
const flows = @import("../../flow/mod.zig");
const glue = @import("../glue.zig");
const intrinsics = @import("../intrinsics.zig");
const dispatch = @import("../dispatch.zig");
const mono = @import("mod.zig");
const flow = @import("flow.zig");
const settle = @import("graph.zig").settle;
const row = @import("../../effect.zig");
const symbols = @import("symbols.zig");
const Certain = @import("certain.zig").Certain;
const hasBody = @import("../../names/bodies.zig").hasBody;
const Database = @import("../../items/mod.zig").CrateDatabase;
const Map = @import("../../map.zig").Map;
const Origins = @import("../../types/reads.zig").Origins;
const Def = ids.Def;
const T = ty.Term;
const A = std.mem.Allocator;

/// A bit for each `symbols.Effect`.
pub const Row = @Int(.unsigned, std.enums.values(symbols.Effect).len);
pub const all = std.math.maxInt(Row);
/// `yes` can happen, and `perhaps` could.
pub const Rows = struct { yes: Row = 0, perhaps: Row = 0 };

pub fn bit(e: symbols.Effect) Row {
    return symbols.Set.initOne(e).bits.mask;
}

/// A function by its number in one `Effects`.
pub const Node = enum(u32) { _ };
pub const Called = struct { term: T, env: T };
/// What a function does by itself, and what it calls and ends.
pub const Function = struct { yes: Row, perhaps: Row, calls: []const Node };
/// What the body of one function does. `bits` are what `Rows` has no word for: loops, shared state and suspension.
const Own = struct { rows: Rows = .{}, bits: row.Row = 0 };
/// `world`: what it does to the outside, kept from run to run. `signature`: its row, over unwind edges too.
const Question = enum { world, signature };

/// What an earlier run said of a function, by a name that means the same in each run. `world/keep.zig` is one.
pub const Memo = struct {
    context: *anyopaque,
    /// Null for one that only this run can name.
    name: *const fn (*anyopaque, Called) A.Error!?u128,
    take: *const fn (*anyopaque, u128, *Effects) anyerror!?Function,
    called: *const fn (*anyopaque, u128) anyerror!Called,
    put: *const fn (*anyopaque, u128, @import("../../types/reads.zig").Ref, []const ?u128, Called, *const Function) anyerror!void,
};

const Solver = types.solve.Solver(*Database.Worker);
const Item = @FieldType(ty.Kind, "fn_def");

/// A function with its arguments. `env` has what is known of the type parameters in them.
const Key = struct { term: T, env: T };

pub const Signature = struct {
    bits: row.Row,
    unknown: bool,

    pub fn from(found: Rows, extra: row.Row) Signature {
        var bits = extra;
        for (std.enums.values(symbols.Effect)) |e| {
            if (found.yes & bit(e) == 0) continue;
            bits |= row.bit(switch (e) {
                .panics => .panic,
                .allocates => .alloc,
                .blocks => .block,
                .files, .network, .clock, .environment, .process, .random => .io,
                .abort => .diverge,
            });
        }

        return .{ .bits = bits, .unknown = found.perhaps != 0 };
    }
};

/// One root, including all of its callees, unwind paths and cycles.
pub fn signatureOf(backing: A, q: *Database.Worker, ts: ty.Types, cache: *types.solve.Cache, term: T, bounds: ?Def, filter: ?flow.Filter) anyerror!Signature {
    var arena: std.heap.ArenaAllocator = .init(backing);
    defer arena.deinit();
    var ask: Effects = .{
        .a = arena.allocator(),
        .q = q,
        .ts = ts,
        .cache = cache,
        .keep = null,
        .question = .signature,
        .filter = filter,
    };
    // A recursive call runs the entire closure, even when the root only asks about one expression.
    const root = if (filter != null)
        try ask.new(.{ .term = try types.fold.erase(ts, term), .env = .no_args }, null)
    else
        try ask.node(term, if (bounds) |d| try ask.given(d) else T.no_args);
    const found = (try ask.finish(backing))[@backingInt(root)];
    const bits = try ask.a.alloc(row.Row, ask.owns.items.len);
    for (bits, ask.owns.items) |*to, own| to.* = own.bits;
    const extra = try settle(row.Row, ask.a, ask.starts.items, ask.edges.items, bits, row.cycle);

    return .from(found, extra[@backingInt(root)]);
}

pub fn instanceRow(queue: anytype, def: Def, args: T) !row.Row {
    return closureRow(queue, def, args, null);
}

pub fn closureRow(queue: anytype, def: Def, args: T, filter: ?flow.Filter) !row.Row {
    const term = try queue.ts.make(.{ .fn_def = .{ .def = def, .args = args } });
    const sig = try signatureOf(queue.q.query_scratch orelse queue.a, queue.q, queue.ts, &queue.solve_cache, term, null, filter);
    return if (sig.unknown) row.all else sig.bits;
}

pub const Effects = struct {
    a: A,
    q: *Database.Worker,
    ts: ty.Types,
    cache: *types.solve.Cache,
    keep: ?Memo,
    /// World records do not cache what a signature adds.
    question: Question = .world,
    filter: ?flow.Filter = null,
    /// Of those that no other run can name, or all where nothing is kept.
    numbers: Map(Key, Node) = .empty,
    named: Map(u128, Node) = .empty,
    /// By number. Null for one that only an earlier run called so far.
    keys: std.ArrayList(?Key) = .empty,
    names: std.ArrayList(?u128) = .empty,
    /// Of those that `follow` has seen. The edges of number `i` go from `starts[i]` to `starts[i + 1]`.
    owns: std.ArrayList(Own) = .empty,
    starts: std.ArrayList(usize) = .empty,
    edges: std.ArrayList(u32) = .empty,
    /// Whether a function without arguments says no when no checks for debugging are on.
    asks: Map(Def, bool) = .empty,
    asks_from: Origins(Def) = .{},

    /// More functions than this below one crate are not followed.
    const limit = 200_000;

    /// The number of a function that a body with the parameters of `env` calls.
    pub fn node(e: *Effects, term: T, env: T) !Node {
        const t = try e.revealed(try types.fold.erase(e.ts, term));
        const key: Key = .{ .term = t, .env = if (e.ts.flags(t).has_param) env else T.no_args };
        if (e.keep) |k| if (try k.name(k.context, .{ .term = key.term, .env = key.env })) |name| {
            const n = try e.known(name);
            e.keys.items[@backingInt(n)] = key;
            return n;
        };
        const slot = try e.numbers.getOrPut(e.a, key);
        if (!slot.found_existing) slot.value_ptr.* = try e.new(key, null);
        return slot.value_ptr.*;
    }
    /// With what stands behind each `impl Trait` that a function gives back. One that nobody can say stays.
    fn revealed(e: *Effects, t: T) error{OutOfMemory}!T {
        if (!e.ts.flags(t).has_alias) return t;
        var x: Reveal = .{ .e = e };
        defer x.seen.deinit(e.a);
        return x.visit(t) catch |err| if (err == error.OutOfMemory) error.OutOfMemory else t;
    }
    const Reveal = struct {
        e: *Effects,
        depth: u32 = 0,
        /// Null while it is looked at. Without it a type that has the next one twice would double the work at each step.
        seen: Map(T, ?T) = .empty,

        pub fn visit(x: *Reveal, t: T) anyerror!T {
            if (!x.e.ts.flags(t).has_alias) return t;
            // Two functions can hide each other's type.
            if (x.seen.get(t)) |known_| return known_ orelse error.OpaqueReturnDepth;
            if (x.depth == 64) return error.OpaqueReturnDepth;
            try x.seen.put(x.e.a, t, null);
            x.depth += 1;
            defer x.depth -= 1;
            const found = try x.behind(t);
            try x.seen.put(x.e.a, t, found);
            return found;
        }
        fn behind(x: *Reveal, t: T) anyerror!T {
            const ts = x.e.ts;
            const seen = try types.fold.mapChildren(ts, t, x);
            if (ts.tag(seen) != .alias) return seen;
            const alias = ts.get(seen).alias;
            if (alias.kind != .opaque_) return seen;
            const q = x.e.q;
            const owner = @import("../../types/query.zig").definer(q, alias.def) orelse return seen;
            // The impl says what is behind the one of a trait's method.
            if (q.kind(owner) != .fn_ and (q.kind(owner) != .assoc_fn or q.kind(q.parent(owner) orelse return seen) == .trait)) return seen;
            const hidden = q.revealed(alias.def) catch |err| return if (err == error.OutOfMemory) error.OutOfMemory else seen;
            return x.visit(try types.fold.erase(ts, try types.fold.subst(ts, hidden, alias.args)));
        }
    };
    /// The number of a function that an earlier run called.
    pub fn known(e: *Effects, name: u128) !Node {
        const slot = try e.named.getOrPut(e.a, name);
        if (!slot.found_existing) slot.value_ptr.* = try e.new(null, name);
        return slot.value_ptr.*;
    }
    fn new(e: *Effects, key: ?Key, name: ?u128) !Node {
        try e.keys.append(e.a, key);
        try e.names.append(e.a, name);
        return @fromBackingInt(@as(u32, @intCast(e.keys.items.len - 1)));
    }

    /// How a `t` ends. A type parameter does not say what its destructor does.
    pub const Ending = union(enum) { nothing, unknown, node: Node };
    pub fn ending(e: *Effects, scratch: A, given_: T, env: T, end: glue.End) !Ending {
        const t = try e.revealed(try types.fold.erase(e.ts, given_));
        var table = types.infer.Table.codegen(scratch, e.ts);
        defer table.deinit();
        var solver = Solver.init(e.q, &table, e.cache, env);
        const owed = types.select.needsDrop(&solver, t) catch |err| return if (err == error.OutOfMemory) error.OutOfMemory else .unknown;
        return if (owed) .{ .node = try e.node(try glue.item(e.ts, e.q, t, end), env) } else .nothing;
    }

    /// What is known of the type parameters of `d`.
    pub fn given(e: *Effects, d: Def) !T {
        return @import("../../types/given.zig").of(e.a, e.ts, e.q, d, null);
    }

    /// `d` only asks whether checks are on, so what is behind its yes is not in every build.
    fn check(e: *Effects, scratch: A, d: Def) anyerror!bool {
        const q = e.q;
        if (d.isMade() or (q.kind(d) != .fn_ and q.kind(d) != .assoc_fn)) return false;
        const slot = try e.asks.getOrPut(e.a, d);
        if (slot.found_existing) {
            e.asks_from.met(e.q.reads, d);
            return slot.value_ptr.*;
        }
        // One that asks itself knows nothing.
        slot.value_ptr.* = false;
        if (e.q.reads) |r| r.open();
        e.asks_from.made(e.q.reads, d);
        defer e.asks_from.close(e.q.reads, d);
        q.read(d, .shell);
        if (try intrinsics.find(q, d)) |rule| {
            if (rule == .check) e.asks.getPtr(d).?.* = true;
            return rule == .check;
        }
        const parts = e.ts.items(e.ts.get((try q.signature(d)).sig).sig.tys);
        if (parts.len != 1 or parts[0].term() != T.bool or !hasBody(q.db.crates[d.crate], d, q.kind(d))) return false;
        const no = switch ((try flows.stored.graph(q, d, false)).*) {
            .family => |family| (try e.unchecked(scratch, &try family.body.body(scratch))).off[0],
            .fault, .refused => false,
        };
        e.asks.getPtr(d).?.* = no;
        return no;
    }

    const Unchecked = struct { blocks: []const u32, off: []const bool };

    /// What a run without checks can reach, and the locals that are false all through it.
    fn unchecked(e: *Effects, scratch: A, body: *const g.Body) anyerror!Unchecked {
        var off: ?[]const bool = null;
        while (true) {
            const blocks = try walk(scratch, body, off);
            const now = try e.never(scratch, body, blocks, off);
            if (off != null and std.mem.eql(bool, off.?, now)) return .{ .blocks = blocks, .off = now };
            off = now;
        }
    }

    /// The locals to which `blocks` give nothing but no. More with each round, as fewer blocks are left.
    fn never(e: *Effects, scratch: A, body: *const g.Body, blocks: []const u32, before: ?[]const bool) ![]const bool {
        const no = try scratch.alloc(bool, body.locals.len);
        for (no, body.locals, 0..) |*to, l, i| to.* = l.ty == T.bool and !(i != 0 and i <= body.args);
        for (blocks) |n| {
            const block = body.blocks[n];
            for (body.statements[block.statements.start..][0..block.statements.len]) |*s| switch (s.*) {
                .assign => |x| {
                    switch (x.value) {
                        inline .ref, .raw_ref => |y| no[@backingInt(y.place.local)] = false,
                        else => {},
                    }
                    const to = @backingInt(x.place.local);
                    no[to] = no[to] and (e.isNone(x.value, before) or try e.again(scratch, body, n, x.place.local, before));
                },
                .set_discriminant, .storage_live, .storage_dead, .assume, .copy_nonoverlapping, .fake_read, .ascribe, .mention => {},
            };
            switch (block.terminator) {
                .call => |x| {
                    const to = @backingInt(x.dest.local);
                    no[to] = no[to] and (try e.asked(scratch, x.callee) or if (x.target) |next| try e.again(scratch, body, @backingInt(next), x.dest.local, before) else false);
                },
                .yield => |x| no[@backingInt(x.resume_arg.local)] = false,
                else => {},
            }
        }
        return no;
    }

    fn isNone(e: *Effects, x: g.Rvalue, before: ?[]const bool) bool {
        return switch (x) {
            .runtime_check => true,
            .use => |y| e.isNo(y, before),
            else => false,
        };
    }

    fn asked(e: *Effects, scratch: A, callee: g.Operand) !bool {
        return if (direct(e.ts, callee)) |t| e.check(scratch, e.ts.get(t).fn_def.def) else false;
    }

    /// `a && check()`: block `n` ends with a look at `local`, and only a yes goes on to a block that does nothing but give
    /// it a no. So the answer is no whatever `a` said.
    fn again(e: *Effects, scratch: A, body: *const g.Body, n: u32, local: g.Local, before: ?[]const bool) !bool {
        const end = body.blocks[n].terminator;
        if (end != .switch_int) return false;
        const seen = switch (end.switch_int.value) {
            .constant => return false,
            .copy, .move => |x| x,
        };
        if (seen.local != local or seen.path.len != 0) return false;
        const to = for (body.targets[end.switch_int.targets.start..][0..end.switch_int.targets.len]) |x| {
            if (x.value == 1) break x.block;
        } else end.switch_int.otherwise orelse return false;
        const next = &body.blocks[@backingInt(to)];
        for (body.statements[next.statements.start..][0..next.statements.len]) |*s| switch (s.*) {
            .storage_live, .storage_dead => {},
            .assign => |x| return x.place.local == local and x.place.path.len == 0 and e.isNone(x.value, before),
            else => return false,
        };
        const call = switch (next.terminator) {
            .call => |x| x,
            else => return false,
        };
        return call.dest.local == local and call.dest.path.len == 0 and try e.asked(scratch, call.callee);
    }

    fn isNo(e: *Effects, x: g.Operand, off: ?[]const bool) bool {
        return switch (x) {
            .constant => |y| y.value == .term and e.ts.tag(y.value.term) == .ct_int and e.ts.get(y.value.term).ct_int.w0 == 0,
            .copy, .move => |y| y.path.len == 0 and off != null and off.?[@backingInt(y.local)],
        };
    }

    /// Lists what every function that has a number does by itself and calls.
    fn follow(e: *Effects, backing: A) !void {
        var arena: std.heap.ArenaAllocator = .init(backing);
        defer arena.deinit();
        if (e.starts.items.len == 0) try e.starts.append(e.a, 0);
        while (e.owns.items.len < e.keys.items.len) {
            const i = e.owns.items.len;
            _ = arena.reset(.retain_capacity);
            var own: Own = .{};
            const name = if (i < limit) e.names.items[i] else null;
            if (if (name) |x| try e.keep.?.take(e.keep.?.context, x, e) else null) |f| {
                own.rows = .{ .yes = f.yes, .perhaps = f.perhaps };
                for (f.calls) |n| try e.edges.append(e.a, @backingInt(n));
            } else if (i >= limit) own.rows.perhaps = all else {
                var table = types.infer.Table.codegen(arena.allocator(), e.ts);
                defer table.deinit();
                const key = e.keys.items[i] orelse blk: {
                    const x = try e.keep.?.called(e.keep.?.context, name.?);
                    break :blk Key{ .term = x.term, .env = x.env };
                };
                if (e.q.reads) |r| r.open();
                var one: One = .{ .e = e, .a = arena.allocator(), .solver = .init(e.q, &table, e.cache, key.env), .env = key.env, .own = &own };
                if (i == 0) one.filter = e.filter;
                const failed = one.named(key.term);
                const from: @import("../../types/reads.zig").Ref = if (e.q.reads) |r| r.close() else .none;
                // A signature consumes every reachable body directly, outside world records.
                if (e.question == .signature) if (e.q.reads) |r| r.touch(from);
                failed catch |err| switch (err) {
                    error.OutOfMemory => return error.OutOfMemory,
                    else => own.rows.perhaps = all,
                };
                if (name) |x| {
                    const calls: []const Node = @ptrCast(e.edges.items[e.starts.items[i]..]);
                    try e.keep.?.put(e.keep.?.context, x, from, e.names.items, .{ .term = key.term, .env = key.env }, &.{ .yes = own.rows.yes, .perhaps = own.rows.perhaps, .calls = calls });
                }
            }
            try e.owns.append(e.a, own);
            try e.starts.append(e.a, e.edges.items.len);
        }
    }

    /// Follows every function that has a number. By number.
    pub fn finish(e: *Effects, backing: A) ![]const Rows {
        try e.follow(backing);
        const out = try e.a.alloc(Rows, e.owns.items.len);
        const yes = try e.a.alloc(Row, out.len);
        const perhaps = try e.a.alloc(Row, out.len);
        for (e.owns.items, yes, perhaps) |own, *x, *y| {
            x.* = own.rows.yes;
            y.* = own.rows.perhaps;
        }
        const can = try settle(Row, e.a, e.starts.items, e.edges.items, yes, 0);
        const could = try settle(Row, e.a, e.starts.items, e.edges.items, perhaps, 0);
        for (out, can, could) |*to, x, y| to.* = .{ .yes = x, .perhaps = y & ~x };
        return out;
    }
};

/// One function while its callees are listed.
const One = struct {
    e: *Effects,
    a: A,
    solver: Solver,
    env: T,
    own: *Own,
    filter: ?flow.Filter = null,

    fn unknown(o: *One) void {
        o.own.rows.perhaps = all;
    }

    fn known(o: *One, symbol: []const u8) void {
        const x = symbols.of(symbol) orelse return o.unknown();
        o.own.rows.yes |= x.yes.bits.mask;
        o.own.rows.perhaps |= x.perhaps.bits.mask;
    }

    fn edge(o: *One, def: Def, args: T) !void {
        try o.e.edges.append(o.e.a, @backingInt(try o.e.node(try o.e.ts.make(.{ .fn_def = .{ .def = def, .args = args } }), o.env)));
    }

    fn named(o: *One, t: T) anyerror!void {
        return o.function(o.e.ts.get(try o.instance(t, T.no_args)).fn_def);
    }

    fn ended(o: *One, t: T, how: glue.End) !void {
        switch (try o.e.ending(o.a, t, o.env, how)) {
            .nothing => {},
            .unknown => o.unknown(),
            .node => |n| try o.e.edges.append(o.e.a, @backingInt(n)),
        }
    }

    /// An explicit row bounds a call across a boundary with no visible implementation.
    fn written(o: *One, d: Def, foreign: bool) !bool {
        if (o.e.question == .world) return false;
        const q = o.e.q;
        const range = q.node(d).item_fn.effects;
        if (range.start == range.end) return false;
        o.own.bits |= (try mono.declaration(q, d, foreign)).allowed;
        return true;
    }

    fn function(o: *One, f: Item) anyerror!void {
        const q = o.e.q;
        if (f.def.isMade()) return o.unknown();
        q.read(f.def, .shell);
        switch (q.kind(f.def)) {
            // It puts its arguments into a value.
            .constructor => return,
            .closure => return o.closure(f.def, f.args),
            .fn_, .assoc_fn => {},
            else => return o.unknown(),
        }
        if (q.langOf(f.def) == .drop_glue) return o.end(f.args);
        if (try intrinsics.find(q, f.def)) |rule| return o.intrinsic(rule, f.def, f.args);
        const said = (try mono.declaration(q, f.def, false)).seeds;
        if (said != 0) {
            // What a panic does on its way and how an allocator works are not the caller's business.
            if (said & row.bit(.panic) != 0) o.own.rows.yes |= bit(.panics);
            if (said & row.bit(.alloc) != 0) o.own.rows.yes |= bit(.allocates);
            return;
        }
        const parent = q.parent(f.def) orelse return o.unknown();
        switch (q.kind(parent)) {
            .foreign_mod => {
                if (try o.written(f.def, true)) return;
                return o.known(try dispatch.linkName(q, f.def));
            },
            .trait => {
                const from = try o.solver.provider(f.def, f.args) orelse {
                    if (o.e.ts.tag(o.e.ts.items(f.args)[0].term()) == .dynamic) {
                        if (try o.written(f.def, false)) return;
                        return o.unknown();
                    }
                    return o.language(parent, f);
                };
                if (from.def != f.def) return o.edge(from.def, from.args);
            },
            else => {},
        }
        if (!hasBody(q.db.crates[f.def.crate], f.def, q.kind(f.def))) return o.unknown();
        switch ((try flows.stored.graph(q, f.def, false)).*) {
            .family => |family| try o.scan(&try family.body.body(o.a), f.args),
            .fault, .refused => o.unknown(),
        }
    }

    /// A method that the language gives a type, unless a bound or an object hides which one it is.
    fn language(o: *One, tr: Def, f: Item) !void {
        const ts = o.e.ts;
        const q = o.e.q;
        const args = ts.items(f.args);
        const lang = q.langOf(tr) orelse return o.unknown();
        const self = args[0].term();
        switch (lang) {
            .clone => {
                const copy = q.lang(.copy) orelse return o.unknown();
                if ((try o.solver.prove(try o.solver.traitGoal(copy, try ts.list(args[0..1])))).status == .yes) return;
                if (ts.tag(self) != .tuple) return o.unknown();
                for (ts.items(ts.get(self).tuple.elems)) |x| try o.edge(f.def, try ts.list(&.{x}));
            },
            .@"fn", .fn_mut, .fn_once => switch (ts.get(self)) {
                .fn_def => |x| try o.edge(x.def, x.args),
                .closure => |x| {
                    try o.edge(x.def, x.args);
                    // This call has the closure, and one that only borrows it leaves it to be ended here.
                    if (lang == .fn_once and (try q.callable(x.def)).kind != .fn_once)
                        try o.ended(self, .whole);
                },
                else => o.unknown(),
            },
            else => o.unknown(),
        }
    }

    fn closure(o: *One, d: Def, args: T) !void {
        const q = o.e.q;
        var owner = q.parent(d) orelse return o.unknown();
        while (q.kind(owner) == .closure) owner = q.parent(owner) orelse return o.unknown();
        const family = switch ((try flows.stored.graph(q, owner, false)).*) {
            .family => |x| x,
            .fault, .refused => return o.unknown(),
        };
        var found: ?*const flows.stored.Stored = null;
        for (family.children) |*child| if (child.head.owner == d and child.head.frame == null) {
            // The copies of an `inline for` share it.
            if (found != null) return o.unknown();
            found = child;
        };
        const body = found orelse return o.unknown();
        try o.scan(&try body.body(o.a), try @import("../../types/query.zig").front(q, o.e.ts, owner, args));
    }

    /// The end of a value: its destructor, then those of its parts.
    fn end(o: *One, args: T) !void {
        const ts = o.e.ts;
        const given = ts.items(args);
        const self = try ts.make(.{ .ref = .{ .ty = given[0].term(), .mutability = .mut, .region = .re_erased } });
        const item = o.e.q.lang(.drop_glue).?;
        const origin = dispatch.definitionSite(o.e.q, item).origin;
        const body: g.Body = .{
            .phase = .lowered,
            .owner = item,
            .args = 1,
            .locals = &.{ .{ .ty = .unit, .mutable = true, .origin = origin }, .{ .ty = self, .mutable = true, .origin = origin } },
            .blocks = &.{
                .{ .origin = origin, .statements = .{}, .terminator = .{ .drop = .{ .place = .{ .local = @fromBackingInt(1), .path = .{ .start = 0, .len = 1 } }, .target = @fromBackingInt(1), .unwind = .resume_ } } },
                .{ .origin = origin, .statements = .{}, .terminator = .return_ },
            },
            .statements = &.{},
            .statement_origins = &.{},
            .projections = &.{.deref},
            .operands = &.{},
            .targets = &.{},
            .promoted = &.{},
            .asms = &.{},
            .annotations = &.{},
        };
        try o.scan(&try glue.expand(o.a, ts, &o.solver, &body, if (given.len == 2) .shell else .whole), T.no_args);
    }

    const Calls = struct {
        one: *One,
        args: T,

        pub fn seed(c: Calls, effect: row.Effect) void {
            c.one.own.bits |= row.bit(effect);
        }

        pub fn call(c: Calls, op: g.Operand) !void {
            const o = c.one;
            const callee = direct(o.e.ts, op) orelse return o.unknown();
            try o.e.edges.append(o.e.a, @backingInt(try o.e.node(try o.instance(callee, c.args), o.env)));
        }

        /// Nobody can name what a pointer calls, but the type of a pure one says that it does nothing.
        pub fn invoke(c: Calls, body: *const g.Body, op: g.Operand) !void {
            const all_types = c.ts();
            const t = try g.operandType(all_types, body.locals, body.projections, op);
            if (all_types.tag(t) == .fn_ptr and all_types.field(all_types.field(t, .fn_ptr, .sig), .sig, .flags).pure) return;
            try c.call(op);
        }

        pub fn ts(c: Calls) ty.Types {
            return c.one.e.ts;
        }
        pub fn isNonNull(c: Calls, d: Def) bool {
            return c.one.e.q.langOf(d) == .non_null;
        }
        /// A type of the body with what the caller put into it. Null where nobody can say.
        pub fn whole(c: Calls, t: T) error{OutOfMemory}!?T {
            return c.one.instance(t, c.args) catch |err| if (err == error.OutOfMemory) error.OutOfMemory else null;
        }

        /// The build holds a function to the type it becomes. To become a pointer has no effect.
        pub fn reify(_: Calls, _: *const g.Body, _: @FieldType(g.Rvalue, "cast")) !void {}

        pub fn drop(c: Calls, body: *const g.Body, x: @FieldType(g.Terminator, "drop")) !void {
            const o = c.one;
            const t = try o.instance(try g.placeType(o.e.ts, body.locals, body.projections, x.place), c.args);
            try o.ended(t, if (x.shell) .shell else .whole);
        }
    };

    /// Lists what `body` calls and ends for `args`.
    fn scan(o: *One, body: *const g.Body, args: T) !void {
        const calls: Calls = .{ .one = o, .args = args };
        if (o.e.question == .signature) return flow.scanFiltered(o.a, body, calls, o.filter);
        const ts = o.e.ts;
        const certain: Certain = .{ .q = o.e.q, .ts = ts, .body = body };
        for ((try o.e.unchecked(o.a, body)).blocks) |n| switch (body.blocks[n].terminator) {
            inline .call, .tail_call => |x| try calls.invoke(body, x.callee),
            .drop => |x| try calls.drop(body, x),
            .assert => |x| switch (x.message) {
                .bounds, .div_by_zero, .rem_by_zero, .resumed => if (!try certain.holds(n, x)) {
                    o.own.rows.yes |= bit(.panics);
                },
                // Only some builds have them.
                .overflow, .overflow_neg, .misaligned, .null_pointer, .invalid_enum => {},
            },
            .goto, .switch_int, .return_, .unwind_resume, .unwind_terminate, .unreachable_, .canceled, .yield, .false_edge, .false_unwind => {},
        };
    }

    fn instance(o: *One, t: T, args: T) !T {
        var out = if (args == T.no_args) t else try types.fold.substErase(o.e.ts, t, args);
        // What an associated type is can hide one again.
        for (0..16) |_| {
            if (!o.e.ts.flags(out).has_alias) return out;
            var next = try o.e.revealed(out);
            if (o.e.ts.flags(next).has_alias and (try o.solver.normalize(&next)).status != .yes) return error.UnknownCallee;
            if (next == out) return out;
            out = next;
        }
        return error.UnknownCallee;
    }

    fn callableEdge(o: *One, t: T) !void {
        const kind = o.e.ts.get(t);
        if (kind == .fn_def) return o.edge(kind.fn_def.def, kind.fn_def.args);
        if (kind == .closure) return o.edge(kind.closure.def, kind.closure.args);
        o.unknown();
    }

    fn intrinsic(o: *One, rule: intrinsics.Rule, def: Def, args: T) !void {
        switch (rule) {
            .code_run => {
                // Even calls eliminated by the library count toward the caller's contract.
                o.own.rows.yes |= bit(.panics);
                const ts = o.e.ts;
                const given = ts.items(args);
                if ((given.len != 4 and given.len != 5) or given[0].sort != .ty or given[1].sort != .ty) return o.unknown();
                try o.callableEdge(given[0].term());
                const words_item = try programItem(o.e.q, ts, def, .assoc_type, "Words") orelse return o.unknown();
                const projection = try ts.make(.{ .alias = .{ .kind = .projection, .def = words_item, .args = try ts.list(&.{given[1]}) } });
                const words = ts.get(try o.instance(projection, T.no_args));
                if (words != .tuple) return o.unknown();
                for (ts.items(words.tuple.elems)) |word| try o.callableEdge(word.term());
            },
            .bits, .vector, .binary, .unchecked, .checked, .fact, .value_fact, .field_offset, .table_fact, .check, .read, .write, .transmute, .use, .skip, .box_write, .mask, .type_id, .reflection, .type_name, .code_of, .float_to_int, .int_to_int, .discriminant, .metadata, .raw_ptr, .element, .copy, .swap, .assume, .unreachable_, .caller_location, .vendor, .distance, .raw_equal, .three_way, .va_arg => {},
            .barrier, .volatile_load, .volatile_store, .unaligned_volatile_load, .unaligned_volatile_store, .transfer, .atomic => {
                o.own.bits |= row.bit(.state);
            },
            .valid => o.own.rows.yes |= bit(.panics),
            .abort => o.own.rows.yes |= bit(.abort),
            // Only a constant asks the evaluator for memory; a program that runs never does.
            .heap => {},
            // What the C library computes is a number.
            .float => {},
            // It calls a pointer.
            .catch_panic => o.unknown(),
            // Its arguments, a function for the compiler, and the one that a program calls.
            .select_eval => {
                const given = o.e.ts.items(args);
                if (given.len < 3 or o.e.ts.tag(given[2].term()) != .fn_def) return o.unknown();
                const f = o.e.ts.get(given[2].term()).fn_def;
                try o.edge(f.def, f.args);
            },
            .symbol => |name| o.known(name),
        }
    }
};

/// An item of the trait that `def`, a `blaze_code_run`, asks of its second type parameter.
pub fn programItem(q: anytype, ts: ty.Types, def: Def, kind: @import("../../names/defs.zig").Kind, name: []const u8) !?Def {
    const params = ts.items(try q.identity(def));
    if (params.len < 2) return null;
    for (try q.predicates(def)) |pred| {
        const p = ts.get(pred);
        if (p != .is_trait or ts.items(p.is_trait.args)[0].term() != params[1].term()) continue;
        for (q.children(p.is_trait.trait)) |item| if (q.kind(item) == kind and std.mem.eql(u8, q.text(q.name(item)), name)) return item;
    }
    return null;
}

/// The type of a function that a call names. Null for a pointer or assembly.
pub fn direct(ts: ty.Types, callee: g.Operand) ?T {
    if (callee != .constant or callee.constant.value == .assembly or ts.tag(callee.constant.ty) != .fn_def) return null;
    return callee.constant.ty;
}

/// The blocks that a run without a panic can reach, when the locals in `off` are false. A block comes before those that only it leads to.
pub fn walk(a: A, body: *const g.Body, off: ?[]const bool) ![]const u32 {
    const n = body.blocks.len;
    const seen = try a.alloc(bool, n);
    @memset(seen, false);
    const Step = struct { block: u32, next: u32 = 0 };
    var stack: std.ArrayList(Step) = .empty;
    var order: std.ArrayList(u32) = .empty;
    try stack.append(a, .{ .block = 0 });
    seen[0] = true;
    while (stack.items.len != 0) {
        const top = &stack.items[stack.items.len - 1];
        const to = successor(body, top.block, top.next, off) orelse {
            try order.append(a, top.block);
            _ = stack.pop();
            continue;
        };
        top.next += 1;
        if (seen[to] or body.blocks[to].cleanup) continue;
        seen[to] = true;
        try stack.append(a, .{ .block = to });
    }
    std.mem.reverse(u32, order.items);
    return order.items;
}

fn successor(body: *const g.Body, block: u32, i: u32, off: ?[]const bool) ?u32 {
    const to: ?g.Block = switch (body.blocks[block].terminator) {
        .goto => |x| if (i == 0) x else null,
        // The last target comes first, so that the reversed order has them as written.
        .switch_int => |x| if (known(x.value, off)) (if (i == 0) branch(body, x.targets, x.otherwise) else null) else if (i == 0 and x.otherwise != null) x.otherwise else blk: {
            const k = i - @intFromBool(x.otherwise != null);
            break :blk if (k < x.targets.len) body.targets[x.targets.start + x.targets.len - 1 - k].block else null;
        },
        .drop => |x| if (i == 0) x.target else null,
        .call => |x| if (i == 0) x.target else null,
        .assert => |x| if (i == 0) x.target else null,
        .yield => |x| if (i == 0) x.resume_at else null,
        .false_edge => |x| if (i == 0) x.real else null,
        .false_unwind => |x| if (i == 0) x.real else null,
        .return_, .unwind_resume, .unwind_terminate, .unreachable_, .canceled, .tail_call => null,
    };
    return if (to) |x| @backingInt(x) else null;
}

fn known(x: g.Operand, off: ?[]const bool) bool {
    const no_locals = off orelse return false;
    return switch (x) {
        .copy, .move => |y| y.path.len == 0 and no_locals[@backingInt(y.local)],
        .constant => false,
    };
}

fn branch(body: *const g.Body, targets: g.Range, otherwise: ?g.Block) ?g.Block {
    for (body.targets[targets.start..][0..targets.len]) |x| if (x.value == 0) return x.block;
    return otherwise;
}
