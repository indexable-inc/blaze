//! What a call can do before it returns or panics, through everything that it calls. A graph of functions is built from
//! the flow graphs that code generation reads, with the caller's own type parameters where it has some, and settled
//! once. A callee that nobody can name gives "unknown", never "does not".
//!
//! Not counted: cleanup after a panic, the text that a panic prints, overflow checks of Rust's editions (they are
//! facts of the item that has the operation), and what a constant does while the compiler evaluates it.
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
pub const allocator = mono.allocator;
const editions = @import("../../body/written.zig");
const flow = @import("../../flow/effects.zig");
const settle = @import("graph.zig").settle;
const row = @import("../../effect.zig");
const symbols = @import("symbols.zig");
const Certain = @import("certain.zig").Certain;
const choice = @import("chosen.zig");
const Choice = choice.Chosen;
const hasBody = @import("../../names/bodies.zig").hasBody;
const Database = @import("../../items/mod.zig").CrateDatabase;
const Map = @import("../../map.zig").Map;
const Origins = reads.Origins;
const Def = ids.Def;
const T = ty.Term;
const A = std.mem.Allocator;
const reads = @import("../../types/reads.zig");
const query = @import("../../types/query.zig");
const ArrayList = std.ArrayList;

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
pub const Function = struct { yes: Row, perhaps: Row, calls: []const Node, target: Def = Def.none };
/// What the body of one function does. `bits` are what `Rows` has no word for: loops, shared state and suspension.
pub const Own = struct {
    rows: Rows = .{},
    target: Def = Def.none,
    bits: row.Row = 0,
    /// What a caller does not hear of, because the source vouches for it.
    trusted: row.Row = 0,
    /// The caller chose what runs here, so it is no effect of the generic function that asks.
    given: bool = false,
    /// Not all that it calls is known, so it can also call what it was given.
    lost: bool = false,
    /// Its number in `Effects.program`, which then says all of it.
    vertex: ?u32 = null,

    /// All of it as one row.
    pub fn whole(own: Own) row.Row {
        const said: Signature = .from(own.rows, own.bits);
        return if (said.unknown) row.all else said.bits;
    }
};
/// `world`: what it does to the outside, kept from run to run. `signature`: its row, over unwind edges too.
/// `contract`: the same as `effects/mod.zig` counts it, for what a definition promises: see `own.zig`.
/// Only `world` counts what a value of a type parameter does as unknown. The others leave it to the caller.
const Question = enum { world, signature, contract };
/// The functions that a program already has. `contract` follows only those whose types name a parameter.
pub const Program = struct {
    context: *anyopaque,
    by_value: *const choice.Graph,
    find: *const fn (*anyopaque, T) A.Error!?u32,
};

/// What an earlier run said of a function, by a name that means the same in each run. `world/keep.zig` is one.
pub const Memo = struct {
    context: *anyopaque,
    /// Null for one that only this run can name.
    name: *const fn (*anyopaque, Called) A.Error!?u128,
    take: *const fn (*anyopaque, u128, *Effects) anyerror!?Function,
    called: *const fn (*anyopaque, u128) anyerror!Called,
    put: *const fn (*anyopaque, u128, reads.Ref, []const ?u128, Called, *const Function) anyerror!void,
};

const Solver = types.solve.Solver(*Database.Worker);
const Item = @FieldType(ty.Kind, "fn_def");

/// A function with its arguments. `env` has what is known of the type parameters in them.
/// Only a contract asks what a call chose.
const Key = struct { term: T, env: T, chosen: Choice = .none };

pub const Signature = struct {
    bits: row.Row,
    unknown: bool,
    /// Direct, implicit calls only. A callee contributes its effects, never its bindings.
    exits: []const Exit = &.{},

    pub const Exit = struct {
        name: ids.Symbol,
        value: T,
        /// Null for abandon. An infallible end has error type !.
        failure: ?T,
    };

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
pub fn signatureOf(
    backing: A,
    q: *Database.Worker,
    ts: ty.Types,
    cache: *types.solve.Cache,
    term: T,
    bounds: ?Def,
    filter: ?flow.Filter,
) anyerror!Signature {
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
        .describe = bounds,
    };
    // A recursive call runs the entire closure, even when the root only asks about one expression.
    const root = if (filter != null)
        try ask.new(.{ .term = try types.fold.erase(ts, term), .env = .no_args }, null)
    else if (bounds) |d|
        try ask.definition(d)
    else
        try ask.node(term, T.no_args);
    const found = (try ask.finish(backing))[@backingInt(root)];
    const bits = try ask.a.alloc(row.Row, ask.owns.items.len);
    for (bits, ask.owns.items) |*to, own| to.* = own.bits;
    const extra = try settle(row.Row, ask.a, ask.starts.items, ask.edges.items, bits, row.cycle);

    var sig = Signature.from(found, extra[@backingInt(root)]);
    if (ask.exits.items.len != 0) sig.exits = try backing.dupe(Signature.Exit, ask.exits.items);
    return sig;
}

pub fn instanceRow(queue: anytype, def: Def, args: T) !row.Row {
    return closureRow(queue, def, args, null);
}

pub fn closureRow(queue: anytype, def: Def, args: T, filter: ?flow.Filter) !row.Row {
    const term = try queue.ts.make(.{ .fn_def = .{ .def = def, .args = args } });
    const sig = try signatureOf(
        queue.q.query_scratch orelse queue.a,
        queue.q,
        queue.ts,
        &queue.solve_cache,
        term,
        null,
        filter,
    );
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
    describe: ?Def = null,
    exits: ArrayList(Signature.Exit) = .empty,
    seen_exits: Map(struct { local: g.Local, method: T }, void) = .empty,
    program: ?Program = null,
    /// Edges of which an instance has only one: the impls that a specialized trait can have there.
    choices: ArrayList(struct { first: usize, end: usize }) = .empty,
    /// Bodies that traits give, asked about themselves.
    bodies: Map(Node, void) = .empty,
    filter: ?flow.Filter = null,
    /// What a block of assembly in a definition is for. Null where nobody asked for code.
    target: ?@import("../../../ir/ssa/mod.zig").convention.Target = null,
    /// Of those that no other run can name, or all where nothing is kept.
    numbers: Map(Key, Node) = .empty,
    named: Map(u128, Node) = .empty,
    /// By number. Null for one that only an earlier run called so far.
    keys: ArrayList(?Key) = .empty,
    names: ArrayList(?u128) = .empty,
    /// Of those that `follow` has seen. The edges of number `i` go from `starts[i]` to `starts[i + 1]`.
    owns: ArrayList(Own) = .empty,
    starts: ArrayList(usize) = .empty,
    edges: ArrayList(u32) = .empty,
    /// Whether a function without arguments says no when no checks for debugging are on.
    asks: Map(Def, bool) = .empty,
    asks_from: Origins(Def) = .{},

    /// More functions than this below one crate are not followed.
    const limit = 200_000;

    /// The number of a function that a body with the parameters of `env` calls.
    pub fn node(e: *Effects, term: T, env: T) !Node {
        return e.nodeFor(term, env, .none);
    }

    fn nodeFor(e: *Effects, term: T, env: T, chosen: Choice) !Node {
        const t = try e.revealed(try types.fold.erase(e.ts, term));
        const key: Key = .{
            .term = t,
            .env = if (e.ts.flags(t).has_param) env else T.no_args,
            .chosen = if (e.numbers.count() < choice.pairs_max) chosen else .none,
        };
        if (e.keep) |k| {
            if (try k.name(k.context, .{ .term = key.term, .env = key.env })) |name| {
                const n = try e.known(name);
                e.keys.items[@backingInt(n)] = key;
                return n;
            }
        }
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
        /// Null while it is looked at. Without it a type that has the next one twice would double the work at each
        /// step.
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
            const owner = query.definer(q, alias.def) orelse return seen;
            // The impl says what is behind the one of a trait's method.
            if (q.kind(owner) != .fn_ and
                (q.kind(owner) != .assoc_fn or q.kind(q.parent(owner) orelse return seen) == .trait))
            {
                return seen;
            }
            const hidden = q.revealed(alias.def) catch |err|
                return if (err == error.OutOfMemory) error.OutOfMemory else seen;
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

    /// The definition `d` with its parameters open. The body that a trait gives a method is a function of its own here:
    /// a call of that method runs what the type has, which only the caller knows.
    pub fn definition(e: *Effects, d: Def) !Node {
        const term = try e.q.typeOf(d);
        const env = try e.given(d);
        const parent = e.q.parent(d) orelse return e.node(term, env);
        if (e.q.kind(parent) != .trait) return e.node(term, env);
        const own = try e.new(.{ .term = try types.fold.erase(e.ts, term), .env = env }, null);
        try e.bodies.put(e.a, own, {});
        return own;
    }

    /// How a `t` ends. A type parameter does not say what its destructor does.
    pub const Ending = union(enum) { nothing, unknown, node: Node };

    pub fn ending(e: *Effects, scratch: A, given_: T, env: T, end: glue.End) !Ending {
        const t = try e.revealed(try types.fold.erase(e.ts, given_));
        var table = types.infer.Table.codegen(scratch, e.ts);
        defer table.deinit();
        var solver = Solver.init(e.q, &table, e.cache, env);
        const owed = glue.owes(&solver, t, e.form()) catch |err|
            return if (err == error.OutOfMemory) error.OutOfMemory else .unknown;
        return if (owed) .{ .node = try e.node(try glue.item(e.ts, e.q, t, end), env) } else .nothing;
    }

    fn form(e: *const Effects) glue.Form {
        return switch (e.question) {
            .world => .closed,
            .signature, .contract => .open,
        };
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
        if (parts.len != 1 or parts[0].term() != T.bool or !hasBody(q.bodySource(d), d, q.kind(d))) return false;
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
                    no[to] = no[to] and
                        (e.isNone(x.value, before) or try e.again(scratch, body, n, x.place.local, before));
                },
                .set_discriminant,
                .storage_live,
                .storage_dead,
                .assume,
                .copy_nonoverlapping,
                .fake_read,
                .ascribe,
                .mention,
                => {},
            };
            switch (block.terminator) {
                .call => |x| {
                    const to = @backingInt(x.dest.local);
                    no[to] = no[to] and
                        (try e.asked(scratch, x.callee) or
                            if (x.target) |next|
                                try e.again(scratch, body, @backingInt(next), x.dest.local, before)
                            else
                                false);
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

    /// `a && check()`: block `n` ends with a look at `local`, and only a yes goes on to a block that does nothing but
    /// give it a no. So the answer is no whatever `a` said.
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
            .constant => |y| y.value == .term and
                e.ts.tag(y.value.term) == .ct_int and
                e.ts.get(y.value.term).ct_int.w0 == 0,
            .copy, .move => |y| y.path.len == 0 and off != null and off.?[@backingInt(y.local)],
        };
    }

    /// Lists what every function that has a number does by itself and calls.
    pub fn follow(e: *Effects, backing: A) !void {
        var arena: std.heap.ArenaAllocator = .init(backing);
        defer arena.deinit();
        if (e.starts.items.len == 0) try e.starts.append(e.a, 0);
        while (e.owns.items.len < e.keys.items.len) {
            const i = e.owns.items.len;
            _ = arena.reset(.{ .retain_with_limit = @import("../../../fast/arena.zig").scratch_kept });
            var own: Own = .{};
            const name = if (i < limit) e.names.items[i] else null;
            if (if (name) |x| try e.keep.?.take(e.keep.?.context, x, e) else null) |f| {
                own.target = f.target;
                own.rows = .{ .yes = f.yes, .perhaps = f.perhaps };
                for (f.calls) |n| try e.edges.append(e.a, @backingInt(n));
            } else if (i >= limit) {
                own.rows.perhaps = all;
                own.lost = true;
            } else if (try e.placed(i)) |vertex| {
                own.vertex = vertex;
            } else {
                var table = types.infer.Table.codegen(arena.allocator(), e.ts);
                defer table.deinit();
                const key = e.keys.items[i] orelse blk: {
                    const x = try e.keep.?.called(e.keep.?.context, name.?);
                    break :blk Key{ .term = x.term, .env = x.env };
                };
                if (e.q.reads) |r| r.open();
                var one: One = .{
                    .e = e,
                    .a = arena.allocator(),
                    .solver = .init(e.q, &table, e.cache, key.env),
                    .env = key.env,
                    .own = &own,
                    .passed = key.chosen,
                };
                if (i == 0) one.filter = e.filter;
                const failed = one.named(key.term);
                const from: reads.Ref = if (e.q.reads) |r| r.close() else .none;
                // A signature consumes every reachable body directly, outside world records.
                if (e.question != .world) if (e.q.reads) |r| r.touch(from);
                failed catch |err| switch (err) {
                    error.OutOfMemory => return error.OutOfMemory,
                    else => {
                        own.rows.perhaps = all;
                        own.lost = true;
                    },
                };
                if (name) |x| {
                    const calls: []const Node = @ptrCast(e.edges.items[e.starts.items[i]..]);
                    try e.keep.?.put(
                        e.keep.?.context,
                        x,
                        from,
                        e.names.items,
                        .{ .term = key.term, .env = key.env },
                        &.{ .yes = own.rows.yes, .perhaps = own.rows.perhaps, .calls = calls, .target = own.target },
                    );
                }
            }
            try e.owns.append(e.a, own);
            try e.starts.append(e.a, e.edges.items.len);
        }
    }

    fn placed(e: *Effects, i: usize) !?u32 {
        const p = e.program orelse return null;
        const key = e.keys.items[i].?;
        if (key.env != T.no_args) return null;
        return p.by_value.find(try p.find(p.context, key.term) orelse return null, key.chosen);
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
    /// What the call of it chose.
    passed: Choice = .none,
    filter: ?flow.Filter = null,
    /// Those whose bodies were read.
    constants: Map(struct { def: Def, args: T, promoted: ?u32 }, void) = .empty,

    const most_constants = 64;

    fn unknown(o: *One) void {
        o.own.rows.perhaps = all;
    }

    /// It calls a pointer or an object. Whoever made that has what it can do, which `world` does not look for.
    fn pointed(o: *One) void {
        if (o.e.question == .world) o.unknown() else o.own.bits |= row.bit(.given);
    }

    /// Nobody here can say what it calls.
    fn lose(o: *One) void {
        o.own.lost = true;
        o.unknown();
    }

    /// Whether a call of `f` asks an object, though an impl for all types would fit it too.
    fn objects(o: *One, f: Item) !bool {
        const args = o.e.ts.items(f.args);
        if (args.len == 0 or args[0].sort != .ty or o.e.ts.tag(args[0].term()) != .dynamic) return false;
        for ((try types.select.vtable(&o.solver, o.a, args[0].term())).methods) |m| if (m.def == f.def) return true;
        return false;
    }

    /// Whether only the caller of the generic function knows which type `t` is.
    fn theirs(o: *One, t: T) !bool {
        const ts = o.e.ts;
        if (o.e.question == .world or !ts.flags(t).has_param) return false;
        if (ts.tag(t) == .param) return true;
        if (ts.tag(t) != .alias) return false;
        const alias = ts.get(t).alias;
        return switch (alias.kind) {
            // One that an impl here defines has a value. A bound hides it.
            .projection => {
                var value = t;
                return (try o.solver.normalize(&value)).status == .yes and value == t;
            },
            .opaque_ => {
                const owner = query.definer(o.e.q, alias.def) orelse return false;
                const parent = o.e.q.parent(owner) orelse return false;
                return o.e.q.kind(parent) == .trait and try o.theirs(ts.items(alias.args)[0].term());
            },
            .inherent, .free => false,
        };
    }

    /// Whether the caller chooses the impl of `tr` that `args` begin with. What a pointer calls has no name for it
    /// either.
    fn chosen(o: *One, tr: Def, args: T) !bool {
        const ts = o.e.ts;
        const own = try query.front(o.e.q, ts, tr, args);
        if (o.e.question == .world or !ts.flags(own).has_param) return false;
        const self = ts.items(own)[0].term();
        if (ts.tag(self) == .fn_ptr or ts.tag(self) == .dynamic) return false;
        return try o.theirs(self) or try o.solver.bounded(tr, own);
    }

    /// What a method that the caller chose can do with the types that this function chose for it: end a value, and call
    /// all that its bounds name. In `items.each(|x| read(x))` the closure is code of this function, whoever `items` is.
    fn handed(o: *One, f: Item) !void {
        const generics = try o.e.q.generics(f.def);
        const args = o.e.ts.items(f.args);
        var some = false;
        for (generics.own, generics.start..) |p, i| {
            if (p.sort == .ty and !try o.theirs(args[i].term())) {
                some = true;
                try o.ended(args[i].term(), .whole);
            }
        }
        var seen: Promises = .empty;
        if (some) try o.promised(try o.e.q.predicates(f.def), f.args, &seen);
    }

    /// Bounds whose methods an unknown function can call.
    const Promises = Map(struct { trait: Def, args: T }, void);
    const most_promises = 64;

    fn promised(o: *One, bounds: []const T, args: T, seen: *Promises) anyerror!void {
        const ts = o.e.ts;
        for (bounds) |p| {
            if (ts.tag(p) == .is_trait) {
                const bound = ts.get(p).is_trait;
                if (bound.polarity == .positive) try o.promise(bound.trait, try o.instance(bound.args, args), seen);
            }
        }
    }

    fn promise(o: *One, tr: Def, args: T, seen: *Promises) anyerror!void {
        const ts = o.e.ts;
        const q = o.e.q;
        for (ts.items(args)) |arg| {
            if (arg.sort == .ty and !try o.theirs(arg.term())) break;
        } else return;
        if ((try seen.getOrPut(o.a, .{ .trait = tr, .args = args })).found_existing) return;
        if (seen.count() > most_promises) return o.lose();
        // Those above it.
        try o.promised(try q.predicates(tr), args, seen);
        for (q.children(tr)) |m| {
            const kind = q.kind(m);
            if (kind == .assoc_fn) {
                const all_args, const open = try o.anyOf(m, args);
                if (try o.impossible(m, all_args)) continue;
                var env = o.env;
                if (open) {
                    var known_here: ArrayList(ty.Arg) = .empty;
                    try known_here.appendSlice(o.a, ts.items(o.env));
                    for (try q.predicates(m)) |p| {
                        try known_here.append(o.a, .of(.ty, try types.fold.substErase(ts, p, all_args)));
                    }
                    env = try ts.list(known_here.items);
                }
                const item = try ts.make(.{ .fn_def = .{ .def = m, .args = all_args } });
                try o.e.edges.append(o.e.a, @backingInt(try o.e.node(item, env)));
            } else if (kind == .assoc_type) {
                const all_args, const open = try o.anyOf(m, args);
                if (open) return o.lose();
                const value = try o.instance(
                    try ts.make(.{ .alias = .{ .kind = .projection, .def = m, .args = all_args } }),
                    T.no_args,
                );
                try o.ended(value, .whole);
                try o.promised(try q.itemBounds(m), all_args, seen);
            }
        }
    }

    /// `args` of a trait, then parameters for what its item `m` adds, which nobody else has. And whether it adds a type
    /// or a value.
    fn anyOf(o: *One, m: Def, args: T) !struct { T, bool } {
        const ts = o.e.ts;
        const own = (try o.e.q.generics(m)).own;
        if (own.len == 0) return .{ args, false };
        var list: ArrayList(ty.Arg) = .empty;
        try list.appendSlice(o.a, ts.items(args));
        var open = false;
        for (own) |p| {
            const index: u32 = @intCast(fresh + list.items.len);
            open = open or p.sort != .region;
            try list.append(o.a, .of(p.sort, switch (p.sort) {
                .region => .re_erased,
                .ty => try ts.make(.{ .param = .{ .index = index, .name = p.name } }),
                .const_ => try ts.make(.{ .ct_param = .{ .index = index, .name = p.name } }),
            }));
        }
        return .{ try ts.list(list.items), open };
    }

    /// Past every parameter that a definition has.
    const fresh = 1 << 20;

    /// Whether `m` asks for what the types do not have, as `max` does of items without an order.
    fn impossible(o: *One, m: Def, args: T) !bool {
        const ts = o.e.ts;
        for (try o.e.q.predicates(m)) |p| {
            if (ts.tag(p) == .is_trait) {
                const bound = ts.get(p).is_trait;
                const of = try types.fold.substErase(ts, bound.args, args);
                const self = ts.items(of)[0].term();
                if (ts.tag(self) == .param) continue;
                if ((try o.solver.prove(try o.solver.traitGoal(bound.trait, of))).status == .no) return true;
            }
        }
        return false;
    }

    fn known(o: *One, symbol: []const u8) void {
        const x = symbols.of(symbol) orelse return o.unknown();
        o.own.rows.yes |= x.yes.bits.mask;
        o.own.rows.perhaps |= x.perhaps.bits.mask;
    }

    fn edge(o: *One, def: Def, args: T) !void {
        return o.forward(def, args, .none);
    }

    fn forward(o: *One, def: Def, args: T, choice_: Choice) !void {
        try o.e.edges.append(
            o.e.a,
            @backingInt(try o.e.nodeFor(try o.e.ts.make(.{ .fn_def = .{ .def = def, .args = args } }), o.env, choice_)),
        );
    }

    fn named(o: *One, t: T) anyerror!void {
        return o.function(o.e.ts.get(try o.instance(t, T.no_args)).fn_def);
    }

    fn ended(o: *One, t: T, how: glue.End) !void {
        switch (try o.e.ending(o.a, t, o.env, how)) {
            .nothing => {},
            .unknown => o.lose(),
            .node => |n| try o.e.edges.append(o.e.a, @backingInt(n)),
        }
    }

    /// An explicit row bounds a call across a boundary with no visible implementation.
    fn written(o: *One, d: Def, foreign: bool) !bool {
        if (o.e.question != .signature) return false;
        const q = o.e.q;
        const range = q.node(d).item_fn.effects;
        if (range.start == range.end) return false;
        o.own.bits |= (try mono.declaration(q, d, foreign)).allowed;
        return true;
    }

    fn function(o: *One, f: Item) anyerror!void {
        const q = o.e.q;
        if (f.def.isMade()) return o.lose();
        q.read(f.def, .shell);
        switch (q.kind(f.def)) {
            // It puts its arguments into a value.
            .constructor => return,
            .closure => return o.nested(f.def, f.args, null),
            .fn_, .assoc_fn => {},
            else => return o.lose(),
        }
        if (q.parent(f.def)) |parent| {
            if (q.kind(parent) != .trait) o.own.target = f.def;
        }
        if (q.langOf(f.def) == .drop_glue) return o.end(f.args);
        // Even a driver that switches stacks without a syscall can wait.
        if (q.langOf(f.def) == .wait_future) {
            o.own.bits |= row.bit(.block);
            o.own.rows.yes |= bit(.blocks);
        }
        if (try intrinsics.find(q, f.def)) |rule| return o.intrinsic(rule, f.def, f.args);
        const said = try mono.declaration(q, f.def, false);
        if (o.e.question == .contract) {
            // The program can define another one in its place.
            if (q.kind(f.def) == .fn_ and dispatch.linkage(q, f.def) != .external) return o.lose();
            o.own.bits |= said.seeds;
            o.own.trusted = said.trusted;
            if (said.seeds != 0) return;
        } else if (said.trusted | row.cycle == row.all) {
            // Only a promise about everything is taken here: these readers have no mask per effect.
            return;
        } else if (said.seeds != 0) {
            // What a panic does on its way and how an allocator works are not the caller's business.
            if (said.seeds & row.bit(.panic) != 0) o.own.rows.yes |= bit(.panics);
            if (said.seeds & row.bit(.alloc) != 0) o.own.rows.yes |= bit(.allocates);
            return;
        }
        const parent = q.parent(f.def) orelse return o.lose();
        switch (q.kind(parent)) {
            .foreign_mod => {
                if (o.e.question == .contract) {
                    o.own.bits |= (try mono.declaration(q, f.def, true)).allowed;
                    o.own.trusted = 0;
                    return;
                }
                if (try o.written(f.def, true)) return;
                return o.known(dispatch.normalizeFor(
                    dispatch.crateUnderscored(q, f.def),
                    try dispatch.linkName(q, f.def),
                ));
            },
            .trait => given: {
                if (o.e.question != .world and try o.objects(f)) {
                    if (try o.written(f.def, false)) return;
                    return o.pointed();
                }
                const found = o.solver.provider(f.def, f.args) catch |err| {
                    if (err != error.AmbiguousImpl or o.e.question == .world) return err;
                    // A specialized impl can fit too, once the caller has chosen the types.
                    var several: ArrayList(types.solve.Instance) = .empty;
                    const by_trait = try o.solver.providers(f.def, f.args, &several) orelse return err;
                    const first = o.e.edges.items.len;
                    for (several.items) |x| try o.forward(x.def, x.args, o.passed);
                    try o.e.choices.append(o.e.a, .{ .first = first, .end = o.e.edges.items.len });
                    if (by_trait) break :given;
                    return;
                };
                const from = found orelse {
                    if (o.e.ts.tag(o.e.ts.items(f.args)[0].term()) == .dynamic) {
                        if (try o.written(f.def, false)) return;
                        return o.unknown();
                    }
                    if (o.e.bodies.contains(@fromBackingInt(@intCast(o.e.owns.items.len)))) break :given;
                    if (try o.chosen(parent, f.args)) {
                        o.own.given = true;
                        return o.handed(f);
                    }
                    return o.language(parent, f);
                };
                o.own.target = from.def;
                if (from.def != f.def) return o.forward(from.def, from.args, o.passed);
            },
            else => {},
        }
        if (!hasBody(q.bodySource(f.def), f.def, q.kind(f.def))) return o.lose();
        switch ((try flows.stored.graph(q, f.def, false)).*) {
            .family => |family| try o.scan(&try family.body.body(o.a), f.args),
            .fault, .refused => o.lose(),
        }
    }

    /// A method that the language gives a type, unless a bound or an object hides which one it is.
    fn language(o: *One, tr: Def, f: Item) !void {
        const ts = o.e.ts;
        const q = o.e.q;
        const args = ts.items(f.args);
        const lang = q.langOf(tr) orelse return o.lose();
        const self = args[0].term();
        switch (lang) {
            .clone => {
                const copy = q.lang(.copy) orelse return o.lose();
                if ((try o.solver.prove(try o.solver.traitGoal(copy, try ts.list(args[0..1])))).status == .yes) return;
                if (ts.tag(self) != .tuple) return o.lose();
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
                .fn_ptr => o.pointed(),
                else => o.lose(),
            },
            // A loop that took the walk in place left no instance of this in the program.
            .iterator, .future_trait => switch (ts.get(self)) {
                .coroutine => |x| try o.nested(x.def, x.args, .resume_),
                else => o.lose(),
            },
            else => o.lose(),
        }
    }

    /// A closure, or a function of a coroutine: `entry` says which. Both come with the graph of the function that has
    /// them.
    fn nested(o: *One, d: Def, args: T, entry: ?@FieldType(g.Frame, "entry")) !void {
        const q = o.e.q;
        var owner = d;
        while (q.kind(owner) == .closure) owner = q.parent(owner) orelse return o.lose();
        const family = switch ((try flows.stored.graph(q, owner, false)).*) {
            .family => |x| x,
            .fault, .refused => return o.lose(),
        };
        var found: ?*const flows.stored.Stored = null;
        for (family.children) |*child| {
            const is: @TypeOf(entry) = if (child.head.frame) |frame| frame.entry else null;
            if (child.head.owner != d or is != entry) continue;
            // The copies of an `inline for` share it.
            if (found != null) return o.lose();
            found = child;
        }
        const body = found orelse return o.lose();
        try o.scan(&try body.body(o.a), try query.front(q, o.e.ts, owner, args));
    }

    /// The end of a value: its destructor, then those of its parts.
    fn end(o: *One, args: T) !void {
        const ts = o.e.ts;
        const given = ts.items(args);
        if (try o.theirs(given[0].term())) {
            o.own.given = true;
            return;
        }
        // The table of the object says how it ends.
        if (ts.tag(given[0].term()) == .dynamic) return o.pointed();
        if (ts.tag(given[0].term()) == .coroutine) {
            const c = ts.get(given[0].term()).coroutine;
            return o.nested(c.def, c.args, .drop);
        }
        const self = try ts.make(.{ .ref = .{ .ty = given[0].term(), .mutability = .mut, .region = .re_erased } });
        const item = o.e.q.lang(.drop_glue).?;
        const origin = dispatch.definitionSite(o.e.q, item).origin;
        const body: g.Body = .{
            .phase = .lowered,
            .owner = item,
            .args = 1,
            .locals = &.{
                .{ .ty = .unit, .mutable = true, .origin = origin },
                .{ .ty = self, .mutable = true, .origin = origin },
            },
            .blocks = &.{
                .{
                    .origin = origin,
                    .statements = .{},
                    .terminator = .{ .drop = .{
                        .place = .{ .local = @fromBackingInt(1), .path = .{ .start = 0, .len = 1 } },
                        .target = @fromBackingInt(1),
                        .unwind = .resume_,
                    } },
                },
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
        try o.scan(
            &try glue.expandAs(o.a, ts, &o.solver, &body, if (given.len == 2) .shell else .whole, o.e.form()),
            T.no_args,
        );
    }

    const Calls = struct {
        one: *One,
        args: T,
        values: ?*choice.Body = null,

        pub fn seed(c: Calls, effect: row.Effect) void {
            c.one.own.bits |= row.bit(effect);
        }

        pub fn call(c: Calls, op: g.Operand) !void {
            return c.callWith(op, .none);
        }

        fn callWith(c: Calls, op: g.Operand, choice_: Choice) !void {
            const o = c.one;
            const callee = direct(o.e.ts, op) orelse return o.pointed();
            try o.e.edges.append(o.e.a, @backingInt(try o.e.nodeFor(try o.instance(callee, c.args), o.env, choice_)));
        }

        /// The program has a function for the block in each instance. A definition has only the text.
        fn assembly(c: Calls, x: *const g.Asm) !void {
            const o = c.one;
            const target = o.e.target orelse return o.unknown();
            const machine = try @import("../assembly.zig").open(o.a, o.e.q, o.e.ts, target, x) orelse
                return o.unknown();
            switch (mono.does(target, &machine)) {
                .nothing, .unchecked => {},
                .state => o.own.bits |= row.bit(.state),
                .storage => o.own.bits |= row.bit(.state) | row.bit(.alloc),
                .unknown => o.unknown(),
            }
        }

        /// Nobody can name what a pointer calls, but the type of a pure one says that it does nothing.
        pub fn invoke(c: Calls, body: *const g.Body, invocation: anytype) !void {
            const op = invocation.callee;
            const all_types = c.ts();
            if (op == .constant and op.constant.value == .assembly)
                return c.assembly(&body.asms[op.constant.value.assembly]);
            const t = try g.operandType(all_types, body.locals, body.projections, op);
            if (comptime @hasField(@TypeOf(invocation), "dest")) {
                if (c.one.e.describe == body.owner and
                    @backingInt(invocation.dest.local) >= body.owing and
                    all_types.tag(t) == .fn_def)
                    try c.describeExit(body, invocation.args, t);
            }
            if (all_types.tag(t) == .fn_ptr and all_types.field(all_types.field(t, .fn_ptr, .sig), .sig, .flags).pure) {
                return;
            }
            var choice_: Choice = .none;
            if (c.one.e.question == .contract) {
                var passes: ArrayList(choice.Pass) = .empty;
                try c.values.?.passes(c.one.e.q, invocation.args, 0, &passes);
                for (passes.items) |p| choice_.at[p.to] = c.one.passed.with(p).at[p.to];
            }
            // The type alone says which function runs, so the value may come from anywhere.
            if (c.one.e.question != .world and all_types.tag(t) == .fn_def)
                return c.callWith(.{ .constant = .{ .ty = t, .value = .zero_sized } }, choice_);
            try c.callWith(op, choice_);
        }

        /// Only drop elaboration writes these destinations. An explicit end
        /// writes an ordinary local and discharges the obligation itself.
        fn describeExit(c: Calls, body: *const g.Body, args: g.Range, method: T) !void {
            const e = c.one.e;
            const f = e.ts.get(method).fn_def;
            const lang = e.q.langOf(f.def) orelse return;
            if ((lang != .end_fn and lang != .abandon) or args.len == 0) return;
            const receiver = body.operands[args.start];
            if (receiver != .move) return;
            const local = receiver.move.local;
            if ((try e.seen_exits.getOrPut(e.a, .{ .local = local, .method = method })).found_existing) return;
            const value = e.ts.items(f.args)[0].term();
            const failure = if (lang == .end_fn) blk: {
                const assoc = e.q.lang(.end_error) orelse return error.UnknownCallee;
                const projection = try e.ts.make(.{ .alias = .{ .kind = .projection, .def = assoc, .args = f.args } });
                break :blk try c.one.instance(projection, c.args);
            } else null;
            try e.exits.append(e.a, .{
                .name = body.locals[@backingInt(local)].name,
                .value = value,
                .failure = failure,
            });
        }

        /// What the failed assertion calls. A signature says only that it panics.
        pub fn asserted(c: Calls, _: usize, message: @FieldType(@FieldType(g.Terminator, "assert"), "message")) !void {
            if (c.one.e.question == .contract) try c.one.edge(try dispatch.failed(c.one.e.q, message), T.no_args);
        }

        /// To evaluate a constant asks for signatures, so a signature takes every way.
        pub fn holds(_: Calls, _: *const g.Body, _: usize, _: @FieldType(g.Terminator, "assert")) !bool {
            return false;
        }

        pub fn taken(c: Calls, _: *const g.Body, n: usize, x: @FieldType(g.Terminator, "switch_int")) !?g.Block {
            if (c.one.e.question != .contract) return null;
            var asked: u8 = 0;
            return c.values.?.taken(c.one.e.q, n, x, c.one.passed, &asked);
        }

        pub fn ts(c: Calls) ty.Types {
            return c.one.e.ts;
        }

        /// Code moves the parts of a wrapped pointer one by one, and casts some.
        pub fn rebuilds(c: Calls, t: T) !bool {
            if (c.one.e.question != .contract) return false;
            const made = try c.whole(t) orelse return true;
            return c.ts().tag(made) != .ref and c.ts().tag(made) != .ptr;
        }

        pub fn isNonNull(c: Calls, d: Def) bool {
            return c.one.e.q.langOf(d) == .non_null;
        }

        pub fn isWrapper(c: Calls, d: Def) bool {
            const lang = c.one.e.q.langOf(d);
            return lang == .maybe_uninit or lang == .manually_drop;
        }

        pub fn showsField(c: Calls, d: Def) error{OutOfMemory}!bool {
            return mono.singleView(c.one.e.q, d);
        }

        pub fn isCell(c: Calls, d: Def) bool {
            return c.one.e.q.langOf(d) == .unsafe_cell;
        }

        pub fn unwritten(c: Calls, d: Def) error{OutOfMemory}!?T {
            return mono.unwrittenStatic(c.one.e.q, d);
        }

        pub fn scratch(c: Calls) A {
            return c.one.a;
        }

        /// Adds the types of the fields of a struct, union or enum. False where nobody can say.
        pub fn fields(c: Calls, t: T, out: *ArrayList(T)) error{OutOfMemory}!bool {
            const x = c.ts().get(t).adt;
            const q = c.one.e.q;
            for ((q.adt(x.def) catch |err| return refused(err)).variants) |v| {
                for (v.fields) |field| {
                    const declared = q.typeOf(field) catch |err| return refused(err);
                    try out.append(c.one.a, c.one.instance(declared, x.args) catch |err| return refused(err));
                }
            }
            return true;
        }

        fn refused(err: anyerror) error{OutOfMemory}!bool {
            return if (err == error.OutOfMemory) error.OutOfMemory else false;
        }

        /// A type of the body with what the caller put into it. Null where nobody can say.
        pub fn whole(c: Calls, t: T) error{OutOfMemory}!?T {
            return c.one.instance(t, c.args) catch |err| if (err == error.OutOfMemory) error.OutOfMemory else null;
        }

        /// To make a pointer or an object counts as all that a call through it can do.
        pub fn cast(c: Calls, body: *const g.Body, x: @FieldType(g.Rvalue, "cast")) !void {
            const o = c.one;
            const all_types = c.ts();
            const from = try c.whole(try g.operandType(all_types, body.locals, body.projections, x.value)) orelse
                return o.unknown();
            const to = try c.whole(x.ty) orelse return o.unknown();
            switch (x.kind) {
                .reify_fn, .closure_fn => try o.callableEdge(from),
                .unsize => try o.object(from, to),
                .transmute => if (flow.conjures(all_types, from, to)) o.unknown(),
                else => {},
            }
        }

        /// Nobody evaluates it here. One that can hold a function holds those that its body makes, or may hold any.
        pub fn constant(c: Calls, k: g.Constant) !void {
            const o = c.one;
            if (k.value == .bytes or k.value == .assembly or c.ts().tag(k.ty) == .fn_def) return;
            const t = try c.whole(k.ty) orelse return o.unknown();
            var seen: Map(T, void) = .empty;
            if (!try o.holds(t, &seen)) return;
            if (k.value != .item or !try o.evaluated(k.value.item, c.args)) o.unknown();
        }

        pub fn drop(c: Calls, body: *const g.Body, x: @FieldType(g.Terminator, "drop")) !void {
            const o = c.one;
            const t = try o.instance(try g.placeType(o.e.ts, body.locals, body.projections, x.place), c.args);
            try o.ended(t, if (x.shell) .shell else .whole);
        }
    };

    /// Lists what `body` calls and ends for `args`.
    fn scan(o: *One, body: *const g.Body, args: T) !void {
        var values: choice.Body = .{ .a = o.a, .ts = o.e.ts, .body = body };
        const calls: Calls = .{ .one = o, .args = args, .values = &values };
        if (o.e.question != .world) return flow.scanFiltered(o.a, body, calls, o.filter);
        const ts = o.e.ts;
        const certain: Certain = .{ .q = o.e.q, .ts = ts, .body = body };
        for ((try o.e.unchecked(o.a, body)).blocks) |n| switch (body.blocks[n].terminator) {
            inline .call, .tail_call => |x| try calls.invoke(body, x),
            .drop => |x| try calls.drop(body, x),
            .assert => |x| switch (x.message) {
                .bounds, .div_by_zero, .rem_by_zero, .resumed => if (!try certain.holds(n, x)) {
                    o.own.rows.yes |= bit(.panics);
                },
                // Only some builds have them in Rust's editions.
                .overflow, .overflow_neg => if (!body.owner.isMade() and
                    editions.stops(o.e.q, body.owner) and
                    !try certain.holds(n, x))
                {
                    o.own.rows.yes |= bit(.panics);
                },
                // Only some builds have them.
                .misaligned, .null_pointer, .invalid_enum => {},
            },
            .goto,
            .switch_int,
            .return_,
            .unwind_resume,
            .unwind_terminate,
            .unreachable_,
            .canceled,
            .yield,
            .false_edge,
            .false_unwind,
            => {},
        };
    }

    /// Counts what the body of a constant does and makes as this function's own. False if nobody can say which body.
    fn evaluated(o: *One, item: @FieldType(@FieldType(g.Constant, "value"), "item"), args: T) anyerror!bool {
        const q = o.e.q;
        var def = item.def;
        var own = try o.instance(item.args, args);
        if (q.kind(def) == .closure) return false;
        // A promoted one belongs to the body that names it, which is chosen already.
        if (item.promoted == null) {
            if (q.parent(def)) |parent| {
                if (q.kind(parent) == .trait) {
                    const from = o.solver.provider(def, own) catch |err|
                        return if (err == error.OutOfMemory) err else false;
                    const found = from orelse return false;
                    def = found.def;
                    own = found.args;
                }
            }
        }
        const slot = try o.constants.getOrPut(o.a, .{ .def = def, .args = own, .promoted = item.promoted });
        if (slot.found_existing) return true;
        if (o.constants.count() > most_constants) return false;
        const family = switch ((try flows.stored.graph(q, def, false)).*) {
            .family => |family| family,
            .fault, .refused => return false,
        };
        const kept = if (item.promoted) |n| blk: {
            if (n >= family.body.promoted.len) return false;
            break :blk family.body.promoted[n];
        } else &family.body;
        const body = try kept.body(o.a);
        var values: choice.Body = .{ .a = o.a, .ts = o.e.ts, .body = &body };
        try flow.scanFiltered(o.a, &body, Calls{ .one = o, .args = own, .values = &values }, null);
        return true;
    }

    fn instance(o: *One, t: T, args: T) !T {
        var out = if (args == T.no_args) t else try types.fold.substErase(o.e.ts, t, args);
        // What an associated type is can hide one again.
        for (0..16) |_| {
            if (!o.e.ts.flags(out).has_alias) return out;
            var next = try o.e.revealed(out);
            if (o.e.ts.flags(next).has_alias and (try o.solver.normalize(&next)).status != .yes) {
                return error.UnknownCallee;
            }
            if (next == out) return out;
            out = next;
        }
        return error.UnknownCallee;
    }

    /// What the table of the object has: the methods for the type behind it, and its end.
    fn object(o: *One, from: T, to: T) !void {
        const ts = o.e.ts;
        const ends = behind(ts, from, to) orelse return;
        for ((try types.select.vtable(&o.solver, o.a, ends.object)).methods) |m| {
            const args = try o.a.dupe(ty.Arg, ts.items(m.args));
            args[0] = .of(.ty, ends.value);
            try o.edge(m.def, try ts.list(args));
        }
        try o.ended(ends.value, .whole);
    }

    /// Whether a value of type `t` or what it points at can hold a function without a name. One that a type parameter
    /// brings is the caller's.
    fn holds(o: *One, t: T, seen: *Map(T, void)) anyerror!bool {
        const ts = o.e.ts;
        const q = o.e.q;
        if ((try seen.getOrPut(o.a, t)).found_existing) return false;
        if (seen.count() > 512) return true;
        switch (ts.get(t)) {
            .fn_ptr => |x| return !ts.field(x.sig, .sig, .flags).pure,
            .dynamic, .coroutine => return true,
            inline .ref, .ptr => |x| return o.holds(x.ty, seen),
            inline .array, .slice => |x| return o.holds(x.elem, seen),
            .pattern => |x| return o.holds(x.ty, seen),
            .tuple => |x| for (ts.items(x.elems)) |e| {
                if (try o.holds(e.term(), seen)) return true;
            },
            .adt => |x| for ((try q.adt(x.def)).variants) |v| for (v.fields) |field| {
                const inner = o.instance(try q.typeOf(field), x.args) catch |err|
                    return if (err == error.OutOfMemory) err else true;
                if (try o.holds(inner, seen)) return true;
            },
            inline .closure, .coroutine_closure => |x| for (ts.items(try types.fold.substErase(
                ts,
                (try q.callable(x.def)).captures,
                x.args,
            ))) |field| {
                if (try o.holds(field.term(), seen)) return true;
            },
            else => {},
        }
        return false;
    }

    const Inhabited = enum { yes, given, no };

    /// Whether `t` has a value, or whether the choice of the caller decides it. What nobody can say counts as no.
    fn inhabited(o: *One, t: T, depth: usize) anyerror!Inhabited {
        const ts = o.e.ts;
        const q = o.e.q;
        if (depth == 32) return .no;
        switch (ts.get(t)) {
            .prim => |p| return if (p == .never) .no else .yes,
            .ref, .ptr, .fn_ptr, .fn_def, .slice, .dynamic, .arbitrary_int, .pattern => return .yes,
            .array => |x| return o.inhabited(x.elem, depth + 1),
            .tuple => |x| {
                var every: Inhabited = .yes;
                for (ts.items(x.elems)) |e| {
                    every = @fromBackingInt(@max(
                        @backingInt(every),
                        @backingInt(try o.inhabited(e.term(), depth + 1)),
                    ));
                }
                return every;
            },
            .adt => |x| {
                if ((try q.adt(x.def)).kind == .union_) return .yes;
                var some: Inhabited = .no;
                for ((try q.adt(x.def)).variants) |v| {
                    var every: Inhabited = .yes;
                    for (v.fields) |field| {
                        const inner = o.instance(try q.typeOf(field), x.args) catch |err|
                            if (err == error.OutOfMemory) return err else return .no;
                        every = @fromBackingInt(@max(
                            @backingInt(every),
                            @backingInt(try o.inhabited(inner, depth + 1)),
                        ));
                    }
                    some = @fromBackingInt(@min(@backingInt(some), @backingInt(every)));
                }
                return some;
            },
            .param, .alias => return if (try o.theirs(t)) .given else .no,
            else => return .no,
        }
    }

    fn callableEdge(o: *One, t: T) !void {
        const kind = o.e.ts.get(t);
        if (kind == .fn_ptr) return o.pointed();
        if (kind == .fn_def) return o.edge(kind.fn_def.def, kind.fn_def.args);
        if (kind == .closure) return o.edge(kind.closure.def, kind.closure.args);
        if (try o.theirs(t)) {
            o.own.given = true;
            return;
        }
        o.lose();
    }

    fn intrinsic(o: *One, rule: intrinsics.Rule, def: Def, args: T) !void {
        switch (rule) {
            .code_run => {
                // Even calls eliminated by the library count toward the caller's contract.
                o.own.rows.yes |= bit(.panics);
                const ts = o.e.ts;
                const given = ts.items(args);
                if ((given.len != 4 and given.len != 5) or given[0].sort != .ty or given[1].sort != .ty) {
                    return o.lose();
                }
                try o.callableEdge(given[0].term());
                const words_item = try programItem(o.e.q, ts, def, .assoc_type, "Words") orelse return o.lose();
                const projection = try ts.make(.{ .alias = .{
                    .kind = .projection,
                    .def = words_item,
                    .args = try ts.list(&.{given[1]}),
                } });
                const words = try o.instance(projection, T.no_args);
                if (ts.tag(words) != .tuple) return o.callableEdge(words);
                for (ts.items(ts.get(words).tuple.elems)) |word| try o.callableEdge(word.term());
            },
            .bits,
            .binary,
            .unchecked,
            .checked,
            .fact,
            .value_fact,
            .field_offset,
            .table_fact,
            .check,
            .read,
            .write,
            .use,
            .skip,
            .reflection,
            .type_name,
            .code_of,
            .code_digest,
            .module_type,
            .float_to_int,
            .int_to_int,
            .discriminant,
            .element,
            .swap,
            .assume,
            .unreachable_,
            .caller_location,
            .distance,
            .pointer_equal,
            .raw_equal,
            .square_root,
            .va_arg,
            => {},
            // The code of a program has a cast or a copy in place of each, and `flow.zig` counts those.
            .vector, .vendor, .box_write, .mask, .type_id, .metadata, .copy, .three_way => if (o.e.question ==
                .contract)
            {
                o.own.bits |= row.bit(.state);
            },
            .transmute, .raw_ptr => if (o.e.question == .contract) {
                const ts = o.e.ts;
                const given = ts.items(args);
                const from, const to, const same = if (rule == .transmute)
                    .{ given[0].term(), given[1].term(), true }
                else
                    .{ given[1].term(), given[0].term(), given[2].term() == T.unit };
                if (rule == .raw_ptr and given[2].term() == T.usize) return;
                const calls: Calls = .{ .one = o, .args = T.no_args };
                if (!same or !try flow.shows(calls, from, to)) o.own.bits |= row.bit(.state);
            },
            .barrier, .volatile_load, .volatile_store, .unaligned_volatile_load, .unaligned_volatile_store, .atomic => {
                o.own.bits |= row.bit(.state);
            },
            // An append asks for no more than `.copy` does.
            .transfer => |x| if (!x.room or o.e.question == .contract) {
                o.own.bits |= row.bit(.state);
            },
            .valid => |need| switch (if (need == .inhabited)
                try o.inhabited(o.e.ts.items(args)[0].term(), 0)
            else
                .no) {
                .yes => {},
                .given => o.own.given = true,
                .no => o.own.rows.yes |= bit(.panics),
            },
            .abort => o.own.rows.yes |= bit(.abort),
            // Only a constant asks the evaluator for memory; a program that runs never does.
            .heap => {},
            // What the C library computes is a number.
            .float => {},
            .catch_panic => o.pointed(),
            // Its arguments, a function for the compiler, and the one that a program calls.
            .select_eval => {
                const given = o.e.ts.items(args);
                if (given.len < 3) return o.lose();
                try o.callableEdge(given[2].term());
            },
            .symbol => |name| if (o.e.question == .contract) {
                o.own.bits |= (try mono.declaration(o.e.q, def, true)).allowed;
            } else o.known(name),
        }
    }
};

/// The type that `from` shows and the object that `to` has in its place. Null where no object is new.
pub fn behind(ts: ty.Types, from: T, to: T) ?struct { value: T, object: T } {
    if (from == to) return null;
    if (ts.tag(to) == .dynamic) return if (ts.tag(from) == .dynamic) null else .{ .value = from, .object = to };
    const a, const b = switch (ts.get(to)) {
        inline .ref, .ptr => |y| return switch (ts.get(from)) {
            inline .ref, .ptr => |x| behind(ts, x.ty, y.ty),
            else => null,
        },
        .adt => |y| if (ts.tag(from) == .adt) .{ ts.get(from).adt.args, y.args } else return null,
        .tuple => |y| if (ts.tag(from) == .tuple) .{ ts.get(from).tuple.elems, y.elems } else return null,
        else => return null,
    };
    for (ts.items(a), ts.items(b)) |x, y| if (x.sort == .ty) if (behind(ts, x.term(), y.term())) |found| return found;
    return null;
}

/// An item of the trait that `def`, a `blaze_code_run`, asks of its second type parameter.
pub fn programItem(
    q: anytype,
    ts: ty.Types,
    def: Def,
    kind: @import("../../names/defs.zig").Kind,
    name: []const u8,
) !?Def {
    const params = ts.items(try q.identity(def));
    if (params.len < 2) return null;
    for (try q.predicates(def)) |pred| {
        const p = ts.get(pred);
        if (p != .is_trait or ts.items(p.is_trait.args)[0].term() != params[1].term()) continue;
        for (q.children(p.is_trait.trait)) |item| {
            if (q.kind(item) == kind and std.mem.eql(u8, q.text(q.name(item)), name)) return item;
        }
    }
    return null;
}

/// The type of a function that a call names. Null for a pointer or assembly.
pub fn direct(ts: ty.Types, callee: g.Operand) ?T {
    if (callee != .constant or callee.constant.value == .assembly or ts.tag(callee.constant.ty) != .fn_def) return null;
    return callee.constant.ty;
}

/// The blocks that a run without a panic can reach, when the locals in `off` are false. A block comes before those that
/// only it leads to.
pub fn walk(a: A, body: *const g.Body, off: ?[]const bool) ![]const u32 {
    const n = body.blocks.len;
    const seen = try a.alloc(bool, n);
    @memset(seen, false);
    const Step = struct { block: u32, next: u32 = 0 };
    var stack: ArrayList(Step) = .empty;
    var order: ArrayList(u32) = .empty;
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
        .switch_int => |x| if (known(x.value, off))
            (if (i == 0) branch(body, x.targets, x.otherwise) else null)
        else if (i == 0 and x.otherwise != null)
            x.otherwise
        else blk: {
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
