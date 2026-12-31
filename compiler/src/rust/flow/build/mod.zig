const std = @import("std");
const nesting = @import("../../nesting.zig");
const IdMap = @import("../../map.zig").Map;
const g = @import("../graph.zig");
const hir = @import("../../body/hir.zig");
const numbers = @import("../../types/numbers.zig");
const Clause = @import("../range/prove.zig").Clause;
const typed = @import("../../body/typed.zig");
const ty = @import("../../types/ty.zig");
const ids = @import("../../ids.zig");
const pattern = @import("pattern.zig");
const math = @import("math.zig");
const O = hir.Origin;
const T = ty.Ty;
const E = hir.Expr;
const P = g.Place;
const A = std.mem.Allocator;
const List = std.ArrayList;
const mem = std.mem;
const Label = struct { of: E, exit: g.Block, head: ?g.Block, dest: P, mark: usize };
const unit: g.Operand = .{ .constant = .{ .ty = .unit, .value = .zero_sized } };
const nominal = @import("facts.zig");
const Facts = nominal.Facts;
const adjust = @import("adjust.zig");
const closures = @import("closure.zig");
const teardown = @import("../teardown.zig");
/// A jump that ends on its way what is live above `mark`. `from` gets its terminator in `unify`.
const Exit = struct {
    from: g.Block,
    to: g.Terminator,
    mark: usize,
    top: u32 = undefined,
    origin: O,
    written: ?g.Local,
};
/// A live local above those that end after it. Exits with one target share the way down from where they
/// meet: with a way for each, a literal of n fields that each may return takes n * n statements.
const Node = struct {
    local: g.Local,
    below: u32,
    depth: usize,
    cleanup: ?g.Block,
    drops: bool,
    parts: ?[]const teardown.Part,
    /// What `unify` knows for the target that it is at.
    target: u32 = std.math.maxInt(u32),
    shared: bool = false,
    entry: ?g.Block = null,
};
const Builder = struct {
    env: ?*closures.Environment = null,
    context: ?g.Local = null,
    facts: Facts,
    promotions: @import("promote.zig").Promotions = .{},
    /// The body makes a constant: no storage in it ends and nothing in it is dropped.
    forever: bool = false,
    annotations: adjust.Annotations = .{},
    /// The temporaries that live as long as the bindings of a `let`, made before its value.
    extended: IdMap(E, g.Local) = .empty,
    /// The same for what the adjustments of such a value make.
    coerced: IdMap(E, g.Local) = .empty,
    /// The same for the arguments that a formatted text keeps.
    arrays: IdMap(E, g.Local) = .empty,
    /// Set while a promoted constant is built.
    claims: ?*List(g.Claim) = null,
    cleanup: List(?g.Block) = .empty,
    end_calls: List(g.EndCall) = .empty,
    teardowns: IdMap(g.Local, []teardown.Part) = .empty,
    /// A binding whose whole value is that of another one, such as `alloc` in `with alloc = scratch`. Neither can
    /// change.
    renamed: IdMap(g.Local, g.Local) = .empty,
    /// The temporaries that a call, a new value or a `let` took as they are. After that nothing is left in them to end.
    given_away: IdMap(g.Local, void) = .empty,
    /// While an expression is lowered again: the locals that it still has from the first time.
    again: ?struct { at: u32, end: u32 } = null,
    resume_block: ?g.Block = null,
    /// How many locals on top of `active` are values that an operation waits to take while it makes its other
    /// operands. They end before every temporary of the statement, so a new one goes below them.
    waiting: usize = 0,
    /// The last expression that was a scope of temporaries by itself. Its operands end in one order with them.
    root: ?E = null,
    /// Where an exit goes while conditions on the result are open. An error goes `past` those that speak of the value.
    post: ?struct { target: g.Block, past: ?g.Block = null, mark: usize } = null,
    in_condition: bool = false,
    /// The operation being made is `root`.
    rooted: bool = false,
    /// The temporaries whose value is still being made: no list of what is live ends them.
    unmade: IdMap(g.Local, void) = .empty,
    /// The one of them that was just written, while the locals of its making end. A panic there ends it first, since
    /// it can borrow from what its making left. rustc leaks it.
    written: ?g.Local = null,

    a: A,
    h: *const hir.Body,
    t: *const typed.Typed,
    ts: ty.Types,
    overflow: bool,
    /// The bindings of this body. A closure has few of all that the body around it has.
    map: IdMap(hir.Local, g.Local) = .empty,
    /// `.look` leaves a value that a binding moves where it is, and `.take` binds only those.
    binding: enum { all, look, take } = .all,
    looks: @import("../../map.zig").Map(hir.Local, P) = .empty,
    /// The alternative of a `|` that a guard runs for.
    chosen: @import("../../map.zig").Map(hir.Pat, hir.Pat) = .empty,
    /// The loops and blocks around the current place that a jump can name, the inner ones last.
    labels: List(Label) = .empty,
    locals: List(g.LocalInfo) = .empty,
    cell: ?E = null,
    session: List(g.SessionLocal) = .empty,
    blocks: List(g.BlockInfo) = .empty,
    statements: List(g.Statement) = .empty,
    origins: List(O) = .empty,
    projections: List(g.Projection) = .empty,
    /// The enum value behind the token of each arm of a loop over a borrowed enum.
    members: std.AutoHashMapUnmanaged(T, P) = .empty,
    operands: List(g.Operand) = .empty,
    targets: List(g.Target) = .empty,
    asms: List(g.Asm) = .empty,
    active: List(g.Local) = .empty,
    /// Block tails being lowered whose temporaries outlive locals with a destructor: where the tail begins.
    tails: List(usize) = .empty,
    /// Jumps out of such a tail. Which temporaries outlive the locals is known only at its end.
    waits: List(struct { live: []g.Local, exit: Exit }) = .empty,
    exits: List(Exit) = .empty,
    nodes: List(Node) = .empty,
    /// The nodes of the last exit, from the bottom.
    trail: List(u32) = .empty,
    /// The operands made in such a tail. What takes them ends them, so they never outlive the locals.
    passed: IdMap(g.Local, void) = .empty,
    current: g.Block = .entry,
    first: u32 = 0,
    depth: u32 = 0,
    region: u32 = 0,

    fn label(s: *const Builder, e: E) ?Label {
        var i = s.labels.items.len;
        while (i != 0) {
            i -= 1;
            if (s.labels.items[i].of == e) return s.labels.items[i];
        }
        return null;
    }

    pub fn block(s: *Builder) !g.Block {
        const id = std.math.cast(u32, s.blocks.items.len) orelse return error.TooManyBlocks;
        try s.blocks.append(s.a, undefined);
        return @fromBackingInt(id);
    }

    pub fn start(s: *Builder, b: g.Block) void {
        s.current = b;
        s.first = @intCast(s.statements.items.len);
    }

    pub fn finish(s: *Builder, term: g.Terminator, o: O) void {
        s.blocks.items[@backingInt(s.current)] = .{
            .statements = .{ .start = s.first, .len = @intCast(s.statements.items.len - s.first) },
            .terminator = term,
            .origin = o,
        };
    }

    pub fn branch(s: *Builder, value: g.Operand, t: T, bits: u128, yes: g.Block, no: g.Block, o: O) !void {
        const i = std.math.cast(u32, s.targets.items.len) orelse return error.TooManyTargets;
        try s.targets.append(s.a, .{ .value = bits, .block = yes });
        s.finish(
            .{ .switch_int = .{ .value = value, .ty = t, .targets = .{ .start = i, .len = 1 }, .otherwise = no } },
            o,
        );
    }

    pub fn assertion(s: *Builder, cond: g.Operand, expected: bool, msg: g.Terminator.Assert, o: O) !void {
        const next = try s.block();
        s.finish(
            .{ .assert = .{
                .cond = cond,
                .expected = expected,
                .message = msg,
                .target = next,
                .unwind = s.unwind(s.active.items.len),
            } },
            o,
        );
        s.start(next);
    }

    fn bounds(s: *Builder, check: @FieldType(g.Terminator.Assert, "bounds"), o: O) !void {
        const valid = try s.temp(.bool, o);
        try s.assign(valid, .{ .binary = .{ .op = .lt, .lhs = check.index, .rhs = check.len } }, o);
        try s.assertion(.{ .copy = valid }, true, .{ .bounds = check }, o);
    }

    fn measured(s: *Builder, pat: ?hir.Pat, limit: E, input: bool) anyerror!void {
        const mark = s.active.items.len;
        const o = s.h.expr_origins[@backingInt(limit)];
        const local_id = if (pat) |p|
            s.map.get(s.h.pats[@backingInt(p)].bind.local) orelse return error.GapDestructuringBinding
        else
            g.Local.ret;
        if (s.locals.items[@backingInt(local_id)].ty != T.usize or s.result(limit) != T.usize) {
            return error.GapIndexType;
        }
        const len = try s.operand(limit);
        try s.bounds(
            .{ .index = .{ .copy = .of(local_id) }, .len = len, .site = if (input) .input else .obligation },
            o,
        );
        try s.end(mark, o);
    }

    pub fn temp(s: *Builder, t: T, o: O) !P {
        const l = try s.local(t, true, .empty, o);
        try s.live(l, o);
        return .of(l);
    }

    /// A temporary for one value, which `settle` completes.
    pub fn unsettled(s: *Builder, t: T, o: O) !P {
        const l = try s.local(t, true, .empty, o);
        if (!s.forever) try s.unmade.put(s.a, l, {});
        try s.live(l, o);
        return .of(l);
    }

    pub fn assign(s: *Builder, dest: P, value: g.Rvalue, o: O) !void {
        try s.emit(.{ .assign = .{ .place = dest, .value = value } }, o);
    }

    pub fn project(s: *Builder, p: P, step: g.Projection) !P {
        const old = s.projections.items.len;
        const count = std.math.add(u32, p.path.len, 1) catch return error.TooManyProjections;
        const extend = p.path.len != 0 and old - p.path.len == p.path.start;
        const at = if (extend) p.path.start else old;
        if (at > std.math.maxInt(u32) - count) return error.TooManyProjections;
        try s.projections.ensureUnusedCapacity(s.a, if (extend) 1 else count);
        if (!extend) s.projections.appendSliceAssumeCapacity(s.projections.items[p.path.start..][0..p.path.len]);
        s.projections.appendAssumeCapacity(step);
        return .{ .local = p.local, .path = .{ .start = @intCast(at), .len = count } };
    }

    /// Puts the length of the slice at `p` in `to`. It is beside the pointer that reaches `p`, also where the slice
    /// is the last field of what that points to.
    pub fn length(s: *Builder, to: P, p: P, o: O) !void {
        const steps = s.projections.items[p.path.start..][0..p.path.len];
        var n = steps.len;
        while (n != 0) {
            n -= 1;
            switch (steps[n]) {
                .field => {},
                .deref => {
                    try s.emit(.{ .fake_read = .{ .cause = .measured, .place = p } }, o);
                    return s.assign(
                        to,
                        .{ .unary = .{
                            .op = .ptr_metadata,
                            .value = .{ .copy = .{
                                .local = p.local,
                                .path = .{ .start = p.path.start, .len = @intCast(n) },
                            } },
                        } },
                        o,
                    );
                },
                .index, .constant_index, .subslice, .downcast => return error.InvalidUnsizedPlace,
            }
        }
        return error.GapUnsizedLocal;
    }

    pub fn integer(s: *Builder, t: T, bits: u128) !g.Operand {
        return @import("../literal.zig").scalar(s.ts, t, .{ .number = bits });
    }

    pub fn emit(s: *Builder, stmt: g.Statement, o: O) !void {
        if (s.statements.items.len >= std.math.maxInt(u32)) return error.TooManyStatements;
        try s.statements.append(s.a, stmt);
        try s.origins.append(s.a, o);
    }

    pub fn drops(s: *Builder, l: g.Local) bool {
        return !s.unmade.contains(l) and s.owns(l);
    }

    fn anyDrops(s: *Builder, locals: []const g.Local) bool {
        for (locals) |l| if (s.drops(l)) return true;
        return false;
    }

    fn owns(s: *Builder, l: g.Local) bool {
        return s.teardowns.contains(l) or
            s.facts.behavior.count() != 0 and s.facts.behavior.get(s.locals.items[@backingInt(l)].ty) == .drop;
    }

    pub fn unwind(s: *Builder, n: usize) g.Unwind {
        return if (n == 0) .resume_ else after(s.cleanupOf(s.active.items[n - 1]));
    }

    fn after(cleanup: ?g.Block) g.Unwind {
        return if (cleanup) |b| .{ .cleanup = b } else .resume_;
    }

    fn cleanupOf(s: *const Builder, l: g.Local) ?g.Block {
        return if (@backingInt(l) < s.cleanup.items.len) s.cleanup.items[@backingInt(l)] else null;
    }

    pub fn activate(s: *Builder, l: g.Local, o: O) !void {
        const at = s.active.items.len - s.waiting;
        try s.chain(l, at, o);
        try s.active.insert(s.a, at, l);
        if (s.waiting != 0 and s.drops(l)) try s.rechain(at + 1, o);
    }

    fn rechain(s: *Builder, from: usize, o: O) !void {
        for (from..s.active.items.len) |n| try s.chain(s.active.items[n], n, o);
    }

    /// What an unwind ends when `l` stands on the first `below` live locals.
    fn chain(s: *Builder, l: g.Local, below: usize, o: O) !void {
        if (s.facts.behavior.count() != 0) {
            var whole = [_]teardown.Part{.{ .place = .of(l) }};
            var parts = try teardown.parts(s, l);
            if (parts.len != 0) try s.teardowns.put(s.a, l, parts) else {
                _ = s.teardowns.remove(l);
                parts = &whole;
            }
            const prior = s.unwind(below);
            var top: ?g.Block = if (prior == .cleanup) prior.cleanup else null;
            if (s.drops(l)) top = try s.rescue(parts, top, o);
            if (s.cleanup.items.len <= @backingInt(l)) try s.cleanup.resize(s.a, @as(usize, @backingInt(l)) + 1);
            s.cleanup.items[@backingInt(l)] = top;
        }
    }

    pub const Scope = struct { waiting: usize, base: usize };

    /// What follows ends its own locals from the top of `active`, so what waits below counts as one of them.
    pub fn open(s: *Builder) Scope {
        defer s.waiting = 0;
        return .{ .waiting = s.waiting, .base = s.active.items.len };
    }

    /// What the scope left belongs to the statement.
    pub fn close(s: *Builder, x: Scope, o: O) !void {
        s.waiting = x.waiting;
        const left = s.active.items[x.base..];
        if (x.waiting == 0 or left.len == 0) return;
        const drop = s.anyDrops(left);
        const at = x.base - x.waiting;
        mem.rotate(g.Local, s.active.items[at..], x.waiting);
        if (drop) try s.rechain(at, o);
    }

    /// The operation took what waited for it.
    pub fn release(s: *Builder, waiting: usize, o: O) !void {
        while (s.waiting > waiting) : (s.waiting -= 1) try s.emit(.{ .storage_dead = s.active.pop().? }, o);
    }

    /// Ends `parts` on the way of an unwind to `next`.
    fn rescue(s: *Builder, parts: []teardown.Part, next: ?g.Block, o: O) !g.Block {
        var top = next orelse s.resume_block orelse resumes: {
            const b = try s.block();
            s.blocks.items[@backingInt(b)] = .{
                .origin = o,
                .statements = .{},
                .terminator = .unwind_resume,
                .cleanup = true,
            };
            s.resume_block = b;
            break :resumes b;
        };
        var i = parts.len;
        while (i > 0) {
            i -= 1;
            const b = try s.block();
            s.blocks.items[@backingInt(b)] = .{
                .origin = o,
                .statements = .{},
                .terminator = .{ .drop = .{
                    .place = parts[i].place,
                    .target = top,
                    .unwind = .terminate,
                    .with = parts[i].with,
                } },
                .cleanup = true,
            };
            parts[i].cleanup = b;
            top = b;
        }
        return top;
    }

    fn destroy(s: *Builder, l: g.Local, remaining: usize, o: O) !void {
        if (s.drops(l)) try s.destroyParts(l, s.teardowns.get(l), s.unwind(remaining), o);
    }

    fn destroyParts(s: *Builder, whose: g.Local, some: ?[]const teardown.Part, last: g.Unwind, o: O) !void {
        const parts = some orelse &[_]teardown.Part{.{ .place = .of(whose) }};
        for (parts, 1..) |part, i| {
            const next = try s.block();
            var failed: g.Unwind = if (i < parts.len) .{ .cleanup = parts[i].cleanup } else last;
            if (s.written) |l| {
                if (s.owns(l)) {
                    var whole = [_]teardown.Part{.{ .place = .of(l) }};
                    const next_end: ?g.Block = if (failed == .cleanup) failed.cleanup else null;
                    const first = try s.rescue(s.teardowns.get(l) orelse &whole, next_end, o);
                    failed = .{ .cleanup = first };
                }
            }
            s.finish(.{ .drop = .{ .place = part.place, .target = next, .unwind = failed, .with = part.with } }, o);
            s.start(next);
        }
    }

    pub fn live(s: *Builder, l: g.Local, o: O) !void {
        if (s.forever) return;
        _ = s.given_away.remove(l);
        try s.emit(.{ .storage_live = l }, o);
        try s.activate(l, o);
    }

    /// The value of a temporary is complete. It ends before the temporaries that its making left,
    /// which it can borrow from.
    pub fn settle(s: *Builder, l: g.Local, o: O) !void {
        if (try s.complete(l)) try s.activate(l, o);
    }

    /// Takes `l` out of `active` when it must get another place there.
    fn complete(s: *Builder, l: g.Local) !bool {
        _ = s.unmade.remove(l);
        s.written = null;
        const list = s.active.items;
        if (s.forever or list.len == 0 or !s.drops(l)) return false;
        const at = mem.findScalarLast(g.Local, list, l) orelse return false;
        mem.copyForwards(g.Local, list[at..], list[at + 1 ..]);
        s.active.items.len -= 1;
        return true;
    }

    pub fn deaths(s: *Builder, mark: usize, o: O) !void {
        var i = s.active.items.len;
        while (i > mark) {
            i -= 1;
            if (!s.given_away.contains(s.active.items[i])) try s.destroy(s.active.items[i], i, o);
            try s.emit(.{ .storage_dead = s.active.items[i] }, o);
        }
    }

    /// Jumps to `to`, and ends on the way what is live above `mark`.
    fn leave(s: *Builder, mark: usize, to: g.Terminator, o: O) !void {
        const pending = for (s.tails.items) |tail| {
            if (mark < tail and s.active.items.len > tail) break true;
        } else false;
        if (!pending and s.active.items.len == mark) return s.finish(to, o);
        var exit: Exit = .{ .from = s.current, .to = to, .mark = mark, .origin = o, .written = s.written };
        s.finish(.unreachable_, o);
        if (pending) return s.waits.append(s.a, .{ .live = try s.a.dupe(g.Local, s.active.items), .exit = exit });
        exit.top = try s.nodeOf();
        try s.exits.append(s.a, exit);
    }

    /// The node of what is live now.
    fn nodeOf(s: *Builder) !u32 {
        const live_now = s.active.items;
        var n: usize = 0;
        while (n < live_now.len and n < s.trail.items.len) : (n += 1) {
            const node = s.nodes.items[s.trail.items[n]];
            if (node.local != live_now[n] or node.cleanup != s.cleanupOf(live_now[n])) break;
        }
        s.trail.items.len = n;
        for (live_now[n..], n + 1..) |l, depth| {
            const id = std.math.cast(u32, s.nodes.items.len) orelse return error.TooManyExits;
            try s.nodes.append(s.a, .{
                .local = l,
                .below = s.trail.getLastOrNull() orelse undefined,
                .depth = depth,
                .cleanup = s.cleanupOf(l),
                .drops = s.drops(l),
                .parts = s.teardowns.get(l),
            });
            try s.trail.append(s.a, id);
        }
        return s.trail.getLast();
    }

    /// Places the jumps whose order waited for the end of a tail.
    fn settleWaits(s: *Builder) !void {
        s.active.items.len = 0;
        s.waiting = 0;
        for (s.waits.items) |x| {
            const n = mem.findDiff(g.Local, s.active.items, x.live) orelse x.live.len;
            s.active.items.len = n;
            for (x.live[n..]) |l| try s.activate(l, x.exit.origin);
            var exit = x.exit;
            exit.top = try s.nodeOf();
            try s.exits.append(s.a, exit);
        }
    }

    fn unify(s: *Builder) !void {
        try s.settleWaits();
        const key = struct {
            fn of(x: Exit) u128 {
                const to: u64 = switch (x.to) {
                    .goto => |b| @backingInt(b),
                    .return_ => 1 << 32,
                    .canceled => 1 << 33,
                    // Each tail call is its own way out.
                    .tail_call => 1 << 34 | @as(u64, @backingInt(x.from)),
                    else => unreachable,
                };
                // Only a temporary is written there, and local 0 is what the body returns.
                return @as(u128, to) << 32 | if (x.written) |l| @backingInt(l) else 0;
            }

            fn less(_: void, x: Exit, y: Exit) bool {
                return of(x) < of(y);
            }
        };
        mem.sort(Exit, s.exits.items, {}, key.less);
        var i: usize = 0;
        var target: u32 = 0;
        while (i < s.exits.items.len) : (target += 1) {
            const begin = i;
            while (i < s.exits.items.len and key.of(s.exits.items[i]) == key.of(s.exits.items[begin])) i += 1;
            const same = s.exits.items[begin..i];
            for (same) |x| {
                var at = x.top;
                for (x.mark..s.nodes.items[x.top].depth) |_| {
                    const node = &s.nodes.items[at];
                    if (node.target == target) {
                        node.shared = true;
                        break;
                    }
                    node.target = target;
                    node.shared = false;
                    node.entry = null;
                    at = node.below;
                }
            }
            s.written = same[0].written;
            for (same) |x| try s.descend(x);
        }
    }

    fn descend(s: *Builder, x: Exit) !void {
        var from = x.from;
        var at = x.top;
        for (x.mark..s.nodes.items[x.top].depth) |_| {
            const node = &s.nodes.items[at];
            if (node.entry) |b| {
                s.blocks.items[@backingInt(from)].terminator = .{ .goto = b };
                return;
            }
            if (node.shared or at == x.top) {
                const b = try s.block();
                s.blocks.items[@backingInt(from)].terminator = .{ .goto = b };
                node.entry = b;
                s.start(b);
            }
            if (node.drops) {
                try s.destroyParts(
                    node.local,
                    node.parts,
                    after(if (node.depth > 1) s.nodes.items[node.below].cleanup else null),
                    x.origin,
                );
            }
            try s.emit(.{ .storage_dead = node.local }, x.origin);
            s.finish(x.to, x.origin);
            from = s.current;
            at = node.below;
        }
    }

    /// What an operation takes. Only an unwind or a jump before that ends it.
    pub fn taken(s: *Builder, l: g.Local) !void {
        if (s.tails.items.len != 0) try s.passed.put(s.a, l, {});
    }

    /// The temporaries that live on, the locals, then the operands: the end takes them from the back.
    fn arrange(s: *Builder, list: []g.Local, locals: usize) !usize {
        const old = try s.a.dupe(g.Local, list);
        var n: usize = 0;
        for (old[locals..]) |l| {
            if (!s.passed.contains(l)) {
                list[n] = l;
                n += 1;
            }
        }
        const kept = n;
        @memcpy(list[n..][0..locals], old[0..locals]);
        n += locals;
        for (old[locals..]) |l| {
            if (s.passed.contains(l)) {
                list[n] = l;
                n += 1;
            }
        }
        return kept;
    }

    /// Ends the locals of a block, `mark..tail`, below the temporaries of its
    /// tail, which live on. An unwind or a jump out of the tail also ends the locals first.
    fn outlive(s: *Builder, mark: usize, tail: usize, jumps: usize, o: O) !void {
        const all = try s.a.dupe(g.Local, s.active.items[mark..]);
        const locals = all[0 .. tail - mark];
        const temps = all[locals.len..];
        const entries = try s.a.alloc(?g.Block, temps.len);
        for (temps, entries) |l, *entry| entry.* = if (s.drops(l)) s.cleanup.items[@backingInt(l)] else null;
        for (s.waits.items[jumps..]) |x| {
            if (x.exit.mark >= tail) continue;
            var kept: usize = 0;
            while (kept < temps.len and tail + kept < x.live.len and x.live[tail + kept] == temps[kept]) kept += 1;
            _ = try s.arrange(x.live[mark .. tail + kept], locals.len);
        }
        const ordered = s.anyDrops(locals);
        s.active.items.len = mark;
        const kept = mark + try s.arrange(all, tail - mark);
        for (all) |l| try s.activate(l, o);
        if (ordered) {
            for (entries) |entry| {
                if (entry) |b| {
                    // The flags skip what the unwind did not reach.
                    s.blocks.items[@backingInt(b)].terminator = .{ .goto = s.unwind(s.active.items.len).cleanup };
                }
            }
        }
        try s.end(kept, o);
    }

    pub fn end(s: *Builder, mark: usize, o: O) !void {
        std.debug.assert(s.waiting == 0);
        try s.deaths(mark, o);
        s.active.items.len = mark;
    }

    /// Ends the temporaries of a `let`, from `mark` to `bindings`. The bindings outlive them, also where the end of one
    /// unwinds.
    pub fn endBelow(s: *Builder, bindings: usize, mark: usize, o: O) !void {
        const kept = s.active.items.len - bindings;
        const drop = s.anyDrops(s.active.items[mark..bindings]);
        mem.rotate(g.Local, s.active.items[mark..], bindings - mark);
        try s.endReordered(mark, mark + kept, drop, o);
    }

    /// Once survivors are below the temporaries, unwind must follow the same order.
    pub fn endReordered(s: *Builder, mark: usize, survivors: usize, drop: bool, o: O) !void {
        if (drop) try s.rechain(mark, o);
        try s.end(survivors, o);
    }

    /// Those for captures are made once, where the body first looks at them.
    pub fn passStands(s: *Builder) void {
        const env = s.env orelse return;
        const r = if (s.again) |*r| r else return;
        while (r.at < r.end) : (r.at += 1) {
            for (env.stand.values()) |own| {
                if (own == @as(g.Local, @fromBackingInt(r.at))) break;
            } else return;
        }
    }

    pub fn local(s: *Builder, t: T, mut: bool, name: ids.Symbol, o: O) !g.Local {
        _ = try s.copyable(t, 0);
        if (s.again) |*r| {
            s.passStands();
            const had = if (r.at < r.end) s.locals.items[r.at] else return error.LoweringDiffers;
            if (had.ty != t or had.mutable != mut or had.name != name) return error.LoweringDiffers;
            defer r.at += 1;
            return @fromBackingInt(r.at);
        }
        const id = std.math.cast(u32, s.locals.items.len) orelse return error.TooManyLocals;
        try s.locals.append(s.a, .{ .ty = t, .mutable = mut, .name = name, .origin = o });
        return @fromBackingInt(id);
    }

    pub fn place(s: *Builder, e: E) anyerror!P {
        if (s.depth >= nesting.limit) return error.GapPlaceDepth;
        s.depth += 1;
        defer s.depth -= 1;
        return adjust.place(s, e, adjust.stepsOf(s.t, e));
    }

    /// Where a binding is: in its own local, still inside the matched value
    /// while a guard looks at it, or captured by the closure being built.
    pub fn bound(s: *Builder, l: hir.Local) !P {
        if (s.looks.get(l)) |p| return p;
        if (s.map.get(l)) |own| return .of(own);
        if (s.env) |env| return env.lookup(s, l);
        return error.UnboundLocal;
    }

    pub fn rawPlace(s: *Builder, e: E) anyerror!P {
        const i = @backingInt(e);
        const o = s.h.expr_origins[i];
        const r = s.t.resolution[i];
        switch (s.h.exprs[i]) {
            .local => |l| return s.bound(l),
            .path => {
                if (r != .local) return adjust.address(s, e);
                return s.bound(r.local);
            },
            .unary => |u| {
                if (r == .item and u.op == .deref) return nominal.projectedPlace(s, i, &.{u.value});
                if (u.op != .deref or r != .builtin) return error.GapDerefPlace;
                const tag = s.ts.tag(s.result(u.value));
                if (tag != .ref and tag != .ptr and tag != .adt) return error.GapDerefType;
                return s.project(try s.place(u.value), .deref);
            },
            .field => |f| {
                // Metadata is a constant per copy, never a projection into the token.
                const base = s.t.expr_ty[@backingInt(f.value)];
                const key = if (s.ts.tag(base) == .ref) s.ts.field(base, .ref, .ty) else base;
                if (r == .builtin and s.h.unrolled != 0 and s.ts.tag(key) == .param) {
                    const t = s.t.expr_ty[i];
                    if (t == base) return s.place(f.value);
                    // The payload is a part of the value that the loop looks at, not of the loop's token.
                    if (s.ts.tag(t) == .ref and s.ts.field(t, .ref, .ty) == base)
                        return s.memberBorrow(s.members.get(base) orelse return error.GapMemberPayloadUse, t, o);
                    const p = try s.temp(t, o);
                    try s.assign(p, .{ .use = try s.memberConstant(t, key, f.name) }, o);
                    return p;
                }
                if (r != .field) return error.GapUnresolvedField;
                return s.project(try s.place(f.value), .{ .field = .{ .index = r.field, .ty = s.t.expr_ty[i] } });
            },
            .downcast => |x| return s.project(
                try s.project(try s.place(x.value), .{ .field = .{ .index = 0, .ty = s.t.expr_ty[i] } }),
                .{ .downcast = x.variant },
            ),
            .index => |x| {
                if (r == .item) return nominal.projectedPlace(s, i, &.{ x.value, x.index });
                if (r != .builtin) return error.GapOverloadedIndex;
                const base = s.ts.get(s.result(x.value));
                if (base != .array and base != .slice) return error.GapNonArrayIndex;
                if (s.result(x.index) != T.usize) return error.GapIndexType;
                const root = try s.place(x.value);
                const fakes = try @import("fake.zig").indexed(s, root, x.index, o);
                const index = try s.temp(.usize, o);
                try s.into(x.index, index);
                try fakes.release(s, .index, o);
                const len: g.Operand = if (base == .array)
                    .{ .constant = .{ .ty = .usize, .value = .{ .term = base.array.len } } }
                else blk: {
                    const size = try s.temp(.usize, o);
                    try s.length(size, root, o);
                    break :blk .{ .copy = size };
                };
                try s.bounds(.{ .index = .{ .copy = index }, .len = len }, o);
                return s.project(root, .{ .index = index.local });
            },
            .lit,
            .binary,
            .assign,
            .assign_op,
            .assign_pat,
            .borrow,
            .cast,
            .call,
            .method,
            .if_,
            .let_,
            .match,
            .loop,
            .block,
            .const_block,
            .break_,
            .continue_,
            .return_,
            .become_,
            .yield_,
            .suspend_,
            .closure,
            .tuple,
            .array,
            .repeat,
            .struct_,
            .offset_of,
            .format,
            .asm_,
            .use_temp,
            .pin_mut,
            .task_context,
            .zero_sized,
            .err,
            => return error.GapTemporaryPlace,
            // A field of a type parameter, whichever it is: two of them can be the same one.
            .member => |x| {
                const base = try s.place(x.value);
                const t = s.t.expr_ty[i];
                if (s.ts.tag(try g.placeType(s.ts, s.locals.items, s.projections.items, base)) == .param) {
                    return s.project(base, .{ .field = .{ .index = 0, .ty = t } });
                }
                // Other code can name a field of a known type, and it may be this one.
                const part = try s.ts.make(.{ .ref = .{ .region = .re_erased, .ty = t, .mutability = .not } });
                return s.project(try s.memberBorrow(base, part, o), .deref);
            },
            .inline_for => return error.GapMemberLoop,
        }
    }

    /// A borrow `t` of a member of `whole`, which holds all of `whole`.
    fn memberBorrow(s: *Builder, whole: P, t: T, o: O) !P {
        const of = try g.placeType(s.ts, s.locals.items, s.projections.items, whole);
        const all = try s.temp(try s.ts.make(.{ .ref = .{ .region = .re_erased, .ty = of, .mutability = .not } }), o);
        s.region += 1;
        try s.assign(all, .{ .ref = .{ .kind = .shared, .region = @fromBackingInt(s.region), .place = whole } }, o);
        const p = try s.temp(t, o);
        try s.assign(p, .{ .cast = .{ .kind = .member, .value = .{ .copy = all }, .ty = t } }, o);
        return p;
    }

    // The loop's own parameter supplies a symbolic value only for generic flow.
    // Instances build a fresh graph after replacing every member.
    fn memberConstant(s: *Builder, t: T, key: T, name: ids.Symbol) !g.Operand {
        if (s.ts.tag(key) != .param) return error.GapMemberLoop;
        const k = try s.ts.make(.{ .ct_param = .{ .index = s.ts.field(key, .param, .index), .name = name } });
        return .{ .constant = .{ .ty = t, .value = .{ .term = k } } };
    }

    pub fn bind(s: *Builder, p: hir.Pat, v: ?g.Operand, o: O) anyerror!void {
        const i = @backingInt(p);
        switch (s.h.pats[i]) {
            .wild => {},
            .bind => |b| {
                if (b.sub != .none) return pattern.destructure(s, p, v, o);
                try s.declare(p, o);
                if (v) |value| try s.initialize(p, value, o);
            },
            .tuple, .ref, .tuple_struct, .struct_, .slice, .path, .or_ => try pattern.destructure(s, p, v, o),
            .rest, .never, .value, .range, .deref, .box, .guard, .err => return error.GapDestructuringBinding,
        }
    }

    /// Starts the storage of a binding.
    pub fn declare(s: *Builder, p: hir.Pat, o: O) !void {
        const b = s.h.pats[@backingInt(p)].bind;
        const at = @backingInt(b.local);
        if (s.map.contains(b.local)) return error.DuplicateBinding;
        const info = s.h.locals[at];
        const l = try s.local(s.t.local_ty[at], b.mode.is_mut, info.name, info.origin);
        try s.map.put(s.a, b.local, l);
        try s.live(l, o);
        if (s.simple(p)) try s.ascribe(p, .of(l), o);
    }

    /// The binding has the type of the value that the pattern takes.
    pub fn simple(s: *const Builder, p: hir.Pat) bool {
        const x = s.h.pats[@backingInt(p)];
        return x == .bind and x.bind.sub == .none and s.t.pat_mode[@backingInt(p)] == .move;
    }

    /// The source gives what `p` takes, found at `at`, a type.
    fn ascribe(s: *Builder, p: hir.Pat, at: g.Place, o: O) !void {
        const index = s.annotations.patterns.get(p) orelse return;
        try s.emit(.{ .ascribe = .{ .place = at, .to = .{ .annotation = index }, .variance = .covariant } }, o);
    }

    /// The source gives `p` a type: what each binding in it takes has exactly its part of that type.
    pub fn tied(s: *Builder, p: hir.Pat, o: O) !void {
        if (s.simple(p)) return;
        const index = s.annotations.patterns.get(p) orelse return;
        const derefs = s.t.pat_derefs[@backingInt(p)];
        const t = if (derefs.len != 0) derefs[0] else s.t.pat_ty[@backingInt(p)];
        try pattern.tie(s, p, index, t, o);
    }

    /// The same for a value of type `t`.
    pub fn given(s: *Builder, p: hir.Pat, v: g.Operand, t: T, o: O) !void {
        if (!s.simple(p) and s.annotations.patterns.contains(p)) try s.ascribe(p, try s.stand(v, t, o), o);
    }

    /// Where a value is. A constant gets a place that nothing drops: only its lifetimes count.
    pub fn stand(s: *Builder, v: g.Operand, t: T, o: O) !g.Place {
        switch (v) {
            .copy, .move => |p| return p,
            .constant => {},
        }
        const l = try s.local(t, true, .empty, o);
        try s.assign(.of(l), .{ .use = v }, o);
        return .of(l);
    }

    pub fn initialize(s: *Builder, p: hir.Pat, value: g.Operand, o: O) !void {
        const i = @backingInt(p);
        const l = s.map.get(s.h.pats[i].bind.local) orelse return error.UnboundLocal;
        switch (s.t.pat_mode[i]) {
            .move => try s.assign(.of(l), .{ .use = value }, o),
            .ref => |mut| {
                const src = switch (value) {
                    .copy, .move => |src| src,
                    // The binding's own temporary: what the pattern tested is no place.
                    .constant => temporary: {
                        const own = try s.temp(
                            s.ts.field(s.t.local_ty[@backingInt(s.h.pats[i].bind.local)], .ref, .ty),
                            o,
                        );
                        try s.assign(own, .{ .use = value }, o);
                        break :temporary own;
                    },
                };
                s.region += 1;
                try s.assign(
                    .of(l),
                    .{ .ref = .{
                        .kind = if (mut == .mut) .mutable else .shared,
                        .region = @fromBackingInt(s.region),
                        .place = src,
                    } },
                    o,
                );
            },
        }
    }

    pub fn copyable(s: *Builder, t: T, depth: u32) anyerror!bool {
        if (depth > 64) return error.GapTypeDepth;
        if (s.facts.behavior.get(t)) |mode| return mode == .copy;
        switch (s.ts.get(t)) {
            .prim, .ptr, .fn_def, .fn_ptr => return true,
            .ref => |r| return r.mutability == .not,
            .tuple => |v| {
                for (s.ts.items(v.elems)) |item| if (!try s.copyable(item.term(), depth + 1)) return false;
                return true;
            },
            .array => |v| return if (try s.copyable(v.elem, depth + 1)) true else error.GapAggregateMove,
            else => return s.facts.unknown(s.ts, t),
        }
    }

    fn literal(s: *Builder, t: T, v: hir.Lit) !g.Operand {
        return s.integer(t, switch (v) {
            .bool => |x| @intFromBool(x),
            .char => |x| x,
            .byte => |x| x,
            .int => |x| if (numbers.integer(s.ts, t)) |k| k.stored(x.value, false) else x.value,
            .float => |x| blk: {
                const text = s.facts.floats.get(x.text) orelse return error.GapFloatLiteral;
                switch (s.ts.get(t).prim) {
                    inline .f16, .f32, .f64, .f128 => |k| {
                        const F = switch (k) {
                            .f16 => f16,
                            .f32 => f32,
                            .f64 => f64,
                            .f128 => f128,
                            else => unreachable,
                        };
                        const value = if (F == f128)
                            try @import("quad.zig").parse(text)
                        else
                            try std.fmt.parseFloat(F, text);
                        // One that is too large is infinity. Only a lint objects, which core turns off for `1e16_f16`.
                        break :blk @as(@Int(.unsigned, @bitSizeOf(F)), @bitCast(value));
                    },
                    else => return error.InvalidFloatType,
                }
            },
            inline .str, .byte_str, .c_str => |x, k| return .{ .constant = .{
                .ty = t,
                .value = .{ .bytes = .{
                    .text = x,
                    .kind = @field(
                        @FieldType(@FieldType(@FieldType(g.Constant, "value"), "bytes"), "kind"),
                        @tagName(k),
                    ),
                } },
            } },
        });
    }

    pub fn result(s: *Builder, e: E) T {
        return adjust.resultType(s.t, e);
    }

    pub fn read(s: *Builder, t: T, p: P) !g.Operand {
        return if (try s.copyable(t, 0)) .{ .copy = p } else .{ .move = p };
    }

    /// `const { … }` may name every generic of the body around it.
    fn inlineConstant(s: *const Builder, t: T, def: ids.Def) g.Operand {
        return .{ .constant = .{ .ty = t, .value = .{ .item = .{ .def = def, .args = s.facts.generics } } } };
    }

    /// The constant item that expression `i` names.
    pub fn named(s: *const Builder, i: usize) ?g.Constant {
        const r = s.t.resolution[i];
        if (r != .item or !s.facts.constants.contains(r.item.def)) return null;
        return .{
            .ty = s.t.expr_ty[i],
            .value = .{ .item = .{ .def = r.item.def, .args = r.item.args } },
            .written = s.annotations.of(i),
        };
    }

    pub fn operand(s: *Builder, e: E) anyerror!g.Operand {
        return s.operandFor(e, false);
    }

    /// An operand that waits, until `release`, while the operation makes more.
    pub fn queued(s: *Builder, e: E) anyerror!g.Operand {
        return s.operandFor(e, !s.rooted);
    }

    fn operandFor(s: *Builder, e: E, wait: bool) anyerror!g.Operand {
        const i = @backingInt(e);
        const t = s.result(e);
        if (adjust.stepsOf(s.t, e).len == 0) {
            // It is passed where it stands. An instance may well know its size.
            if (s.facts.unsized.contains(t)) return .{ .move = try s.rawPlace(e) };
            if (s.h.exprs[i] == .lit and s.t.resolution[i] != .item) return s.literal(t, s.h.exprs[i].lit);
            // A shuffle takes its lane numbers from the operand itself, a block or a named constant.
            if (s.h.exprs[i] == .const_block) return s.inlineConstant(t, s.h.exprs[i].const_block);
            if (s.ts.tag(t) == .fn_def and s.h.exprs[i] == .path and s.t.resolution[i] == .item) {
                return .{ .constant = .{ .ty = t, .value = .zero_sized, .written = s.annotations.of(i) } };
            }
            if (s.h.exprs[i] == .path and !s.facts.guarded.contains(t)) if (s.named(i)) |c| return .{ .constant = c };
        }
        const d = try s.unsettled(t, s.h.expr_origins[i]);
        try s.into(e, d);
        if (!wait) try s.settle(d.local, s.h.expr_origins[i]) else if (try s.complete(d.local)) {
            try s.chain(d.local, s.active.items.len, s.h.expr_origins[i]);
            try s.active.append(s.a, d.local);
            s.waiting += 1;
        }
        try s.taken(d.local);
        if (s.facts.guarded.contains(t)) return .{ .move = d };
        return s.read(t, d);
    }

    fn bodyResult(s: *Builder, i: usize, e: hir.Opt(E), d: P, o: O) anyerror!void {
        const res = s.t.resolution[i];
        if (e != .none or res != .item) return s.optional(e, d, o);
        try s.callOne(i, d, unit);
    }

    /// Postconditions borrow the return slot after the body's temporaries
    /// have ended and before parameters are dropped. A closure has its own
    /// returns and never enters its parent's checks.
    /// Keeps the value on entry until the conditions on the result have read it.
    fn remember(s: *Builder, entry: hir.Body.Before) !void {
        const o = s.h.expr_origins[@backingInt(entry.value)];
        const l = try s.local(s.result(entry.value), false, .empty, o);
        try s.map.put(s.a, entry.local, l);
        try s.live(l, o);
        const mark = s.active.items.len;
        var kept = s.span(entry.clause);
        kept.locals = @backingInt(l);
        try s.into(entry.value, .of(l));
        try s.end(mark, o);
        kept.yes = s.current;
        if (s.facts.clauses) |list| try s.finished(list, &kept);
    }

    fn span(s: *Builder, index: u32) Clause {
        return .{
            .index = index,
            .from = s.current,
            .blocks = .{ .start = @intCast(s.blocks.items.len) },
            .statements = .{ .start = @intCast(s.statements.items.len) },
            .locals = @intCast(s.locals.items.len),
        };
    }

    fn finished(s: *Builder, list: *List(Clause), at: *Clause) !void {
        at.blocks.end = @intCast(s.blocks.items.len);
        at.statements.end = @intCast(s.statements.items.len);
        try list.append(s.a, at.*);
    }

    fn condition(s: *Builder, clause: hir.Body.Contract, index: usize) anyerror!void {
        const mark = s.active.items.len;
        var made = s.span(@intCast(index));
        s.in_condition = true;
        defer s.in_condition = false;
        const i = @backingInt(clause.condition);
        const o = s.h.expr_origins[i];
        const e = if (clause.ensures) blk: {
            const closure = s.h.exprs[i].closure;
            if (clause.success) {
                const arm = s.h.list(s.h.exprs[@backingInt(closure.body)].match.arms)[0];
                const name = s.h.list(s.h.pats[@backingInt(arm.pat)].tuple_struct.elems)[0];
                try s.declare(name, o);
                const value = try pattern.payload(
                    s,
                    o,
                    .of(.ret),
                    s.locals.items[@backingInt(g.Local.ret)].ty,
                    arm.pat,
                );
                try s.assign(
                    .of(s.map.get(s.h.pats[@backingInt(name)].bind.local).?),
                    .{ .ref = .{ .place = value, .region = .erased, .kind = .shared } },
                    o,
                );
                break :blk arm.body;
            }
            const p = closure.params[0].pat;
            if (s.simple(p)) {
                try s.declare(p, o);
                const binding = s.map.get(s.h.pats[@backingInt(p)].bind.local) orelse
                    return error.GapDestructuringBinding;
                try s.assign(.of(binding), .{ .ref = .{ .place = .of(.ret), .region = .erased, .kind = .shared } }, o);
            } else if (s.h.pats[@backingInt(p)] != .wild) return error.GapDestructuringBinding;
            break :blk closure.body;
        } else clause.condition;
        const value = try s.operand(e);
        const yes = try s.block();
        const no = try s.block();
        try s.branch(value, .bool, 1, yes, no, o);
        s.start(no);
        const panic = s.facts.contract_panic orelse return error.GapPanicRuntime;
        const ft = try s.ts.make(.{ .fn_def = .{ .def = panic, .args = .no_args } });
        const text = try s.ts.make(.{ .ref = .{ .ty = .prim(.str), .region = .re_erased, .mutability = .not } });
        const at = std.math.cast(u32, s.operands.items.len) orelse return error.TooManyOperands;
        try s.operands.append(s.a, try s.literal(text, .{ .str = s.facts.contract_messages[index] }));
        const dest = try s.local(.never, true, .empty, o);
        s.finish(
            .{ .call = .{
                .callee = .{ .constant = .{ .ty = ft, .value = .zero_sized } },
                .args = .{ .start = at, .len = 1 },
                .dest = .of(dest),
                .target = null,
                .unwind = s.unwind(s.active.items.len),
            } },
            o,
        );
        s.start(yes);
        if (clause.ensures) {
            if (s.facts.clauses) |list| {
                made.yes = yes;
                made.no = no;
                try s.finished(list, &made);
            }
        }
        try s.end(mark, o);
    }

    pub fn optional(s: *Builder, e: hir.Opt(E), d: P, o: O) anyerror!void {
        if (e.unwrap()) |v| return s.into(v, d);
        try s.assign(d, .{ .use = unit }, o);
    }

    fn letStatement(s: *Builder, l: @FieldType(hir.Stmt, "let"), at: O) anyerror!void {
        if (l.else_.unwrap()) |other|
            return pattern.letElse(
                s,
                l.pat,
                l.init.unwrap() orelse return error.MissingInitializer,
                other,
                at,
                l.short_head,
            );
        // No value has the type, which still has to be well formed. It need not have a size, and a local's must.
        if (l.init == .none and !s.simple(l.pat) and s.annotations.patterns.contains(l.pat)) {
            const ptr = try s.ts.make(.{ .ptr = .{ .ty = s.t.pat_ty[@backingInt(l.pat)], .mutability = .not } });
            try s.ascribe(l.pat, try s.project(.of(try s.local(ptr, false, .empty, at)), .deref), at);
        }
        if (s.h.pats[@backingInt(l.pat)] == .wild) {
            if (l.init.unwrap()) |init| try s.ignore(l.pat, init, at);
            return;
        }
        var base = s.active.items.len;
        const value = if (l.init.unwrap()) |init| try adjust.initializer(s, l.pat, init, &base) else null;
        const before = s.active.items.len;
        if (value) |x| try s.given(l.pat, x, s.result(l.init.unwrap().?), at);
        try s.bind(l.pat, value, at);
        if (l.init.unwrap()) |init| {
            if (s.simple(l.pat) and adjust.stepsOf(s.t, init).len == 0 and s.h.exprs[@backingInt(init)] == .local) {
                const from = try s.bound(s.h.exprs[@backingInt(init)].local);
                const to = s.map.get(s.h.pats[@backingInt(l.pat)].bind.local).?;
                if (from.path.len == 0 and
                    !s.locals.items[@backingInt(from.local)].mutable and
                    !s.locals.items[@backingInt(to)].mutable)
                {
                    try s.renamed.put(s.a, to, from.local);
                }
            }
        }
        try s.tied(l.pat, at);
        try s.endBelow(before, base, at);
        if (l.limit.unwrap()) |limit| try s.measured(l.pat, limit, false);
    }

    /// `let _ = e`. What the value borrows must still be there.
    fn ignore(s: *Builder, p: hir.Pat, e: E, at: O) anyerror!void {
        // A named place is mentioned without a read or a move.
        const mark, const value, const o = if (adjust.stepsOf(s.t, e).len == 0 and adjust.named(s, e)) blk: {
            const held = s.active.items.len;
            break :blk .{ held, try s.place(e), at };
        } else blk: {
            try adjust.extends(s, p, e);
            const held = s.active.items.len;
            const origin = s.h.expr_origins[@backingInt(e)];
            const tmp = try s.unsettled(s.result(e), origin);
            try s.into(e, tmp);
            try s.settle(tmp.local, origin);
            break :blk .{ held, tmp, origin };
        };
        try s.ascribe(p, value, o);
        try s.emit(.{ .mention = value }, o);
        try s.end(mark, o);
    }

    fn discard(s: *Builder, e: E) anyerror!void {
        const mark = s.active.items.len;
        const o = s.h.expr_origins[@backingInt(e)];
        switch (s.h.exprs[@backingInt(e)]) {
            .break_, .return_, .continue_ => try s.into(e, .of(.ret)),
            else => {
                const value = try s.unsettled(s.result(e), o);
                try s.into(e, value);
                try s.settle(value.local, o);
            },
        }
        try s.end(mark, o);
    }

    pub fn into(s: *Builder, e: E, d: P) anyerror!void {
        if (s.depth >= nesting.limit) return error.GapExpressionDepth;
        s.depth += 1;
        defer s.depth -= 1;
        const adj = adjust.stepsOf(s.t, e);
        if (adj.len != 0 and !(adj.len == 1 and adj[0].kind == .never_to_any)) {
            try adjust.apply(s, e, d, adj);
            return s.wrote(d);
        }
        const i = @backingInt(e);
        const reads = switch (s.h.exprs[i]) {
            .path, .local, .field, .member, .index => true,
            .unary => |u| u.op == .deref,
            else => false,
        };
        if (adj.len != 0 and reads and s.t.expr_ty[i] == T.never) {
            // Unlike a call or a loop, reading a value of `!` does not end the block by itself.
            const o = s.h.expr_origins[i];
            try s.rawValue(e, try s.temp(T.never, o));
            s.finish(.unreachable_, o);
            return s.start(try s.block());
        }
        return s.rawValue(e, d);
    }

    pub fn dispatch(s: *Builder, i: usize, d: P, args: g.Range) anyerror!void {
        const item = s.t.resolution[i].item;
        const ft = try s.ts.make(.{ .fn_def = .{ .def = item.def, .args = item.args } });
        // A return diverges after the call to from_output completes.
        const diverges = s.t.expr_ty[i] == T.never and
            s.h.exprs[i] != .return_ and
            !s.facts.projected.contains(item.def);
        const callee: g.Operand = .{ .constant = .{ .ty = ft, .value = .zero_sized, .written = s.annotations.of(i) } };
        try s.invoke(callee, args, if (diverges) null else d, s.h.expr_origins[i]);
    }

    /// `become f(args)`: the callee and the arguments are read, every local of the function ends, and then the call
    /// takes the function's place. What they read moves to temporaries first, which no end of a scope ends.
    fn tailCall(s: *Builder, e: E, o: O) anyerror!void {
        const i = @backingInt(e);
        const v = switch (s.h.exprs[i]) {
            .call => |v| v,
            else => return error.GapTailCallMethod,
        };
        const ft = s.result(v.callee);
        const tag = s.ts.tag(ft);
        if (tag != .fn_def and tag != .fn_ptr) return error.GapTailCallCallee;
        // An item that stands for `F: FnOnce` is called through `call_once`.
        const r = s.t.resolution[i];
        if (tag == .fn_def and r == .item and r.item.def != s.ts.get(ft).fn_def.def) return error.GapTailCallCallee;
        const callee = try s.handed(try s.operand(v.callee), o);
        const args = try nominal.taking(s, e, v.args, null);
        for (args.start..args.start + args.len) |at| s.operands.items[at] = try s.handed(s.operands.items[at], o);
        try s.leave(0, .{ .tail_call = .{ .callee = callee, .args = args } }, o);
        s.start(try s.block());
    }

    /// A temporary that holds `op` until a tail call takes it.
    fn handed(s: *Builder, op: g.Operand, o: O) !g.Operand {
        if (op == .constant) return op;
        const t = try g.operandType(s.ts, s.locals.items, s.projections.items, op);
        const l = try s.local(t, true, .empty, o);
        // A panic while the locals end would leave it to nobody.
        if (s.drops(l)) return error.GapTailCallDrop;
        if (!s.forever) try s.emit(.{ .storage_live = l }, o);
        try s.assign(.of(l), .{ .use = op }, o);
        return s.read(t, .of(l));
    }

    pub fn invoke(s: *Builder, callee: g.Operand, args: g.Range, result_place: ?P, o: O) !void {
        // A diverging call never reaches the code that coerces its result.
        const dest = result_place orelse try s.temp(T.never, o);
        const next = try s.block();
        const calm = switch (callee) {
            .constant => |c| s.ts.tag(c.ty) == .fn_def and s.facts.linear.calm.contains(s.ts.get(c.ty).fn_def.def),
            .copy, .move => false,
        };
        const away: g.Unwind = if (calm) .resume_ else s.unwind(s.active.items.len);
        s.finish(
            .{ .call = .{
                .callee = callee,
                .args = args,
                .dest = dest,
                .target = if (result_place == null) null else next,
                .unwind = away,
            } },
            o,
        );
        s.start(next);
        try s.gave(s.operands.items[args.start..][0..args.len]);
    }

    /// Only for what takes its operands on every way on. An arm of a `match` does not: another arm can leave the value
    /// there.
    pub fn gave(s: *Builder, ops: []const g.Operand) !void {
        if (s.forever) return;
        for (ops) |op| {
            if (op != .move or op.move.path.len != 0) continue;
            const l = op.move.local;
            if (s.locals.items[@backingInt(l)].name == .empty and s.drops(l)) try s.given_away.put(s.a, l, {});
        }
    }

    /// `e` names a place that holds a `t`.
    fn readInto(s: *Builder, e: E, t: T, d: P, o: O) !void {
        if (try s.copyable(t, 0)) try s.promotions.copies(s, e);
        const value: g.Rvalue = .{ .use = try s.read(t, try s.rawPlace(e)) };
        if (t != T.never or adjust.stepsOf(s.t, e).len == 0) return s.assign(d, value, o);
        // It stands for a value of another type, and no such value exists.
        try s.assign(try s.temp(t, o), value, o);
        const next = try s.block();
        s.finish(.unreachable_, o);
        s.start(next);
    }

    /// Nothing that `e` makes lives longer than `e`.
    fn alone(s: *Builder, e: E, d: P) !void {
        const o = s.h.expr_origins[@backingInt(e)];
        const scope = s.open();
        s.root = e;
        try s.into(e, d);
        try s.end(scope.base, o);
        try s.close(scope, o);
    }

    fn wrote(s: *Builder, d: P) void {
        s.written = if (d.path.len == 0 and s.unmade.contains(d.local)) d.local else null;
    }

    pub fn rawValue(s: *Builder, e: E, d: P) anyerror!void {
        s.written = null;
        const rooted = s.rooted;
        const o = s.h.expr_origins[@backingInt(e)];
        const node = s.h.exprs[@backingInt(e)];
        // What the head of a `for` made ends with the loop in every edition, also where the loop is a block's tail.
        const loops = node == .inline_for or (node == .match and node.match.source == .for_);
        if (loops) s.root = e;
        s.rooted = s.root == e;
        defer s.rooted = rooted;
        if (loops) {
            const scope = s.open();
            try s.make(e, d);
            try s.release(0, o);
            try s.end(scope.base, o);
            try s.close(scope, o);
        } else switch (node) {
            .if_, .loop, .block, .asm_, .repeat => {
                const scope = s.open();
                try s.make(e, d);
                try s.release(0, o);
                try s.close(scope, o);
            },
            else => {
                const waiting = s.waiting;
                try s.make(e, d);
                try s.release(waiting, o);
            },
        }
        s.wrote(d);
    }

    fn repeat(s: *Builder, child: E, t: T, d: P, o: O) anyerror!void {
        const array = s.ts.get(t);
        if (array != .array) return error.GapNonCopyRepeat;
        // Few enough elements that none is copied.
        if (@import("../paths.zig").count(s.ts, t)) |n| {
            if (n < 2 and !try s.copyable(array.array.elem, 0)) {
                if (n == 0) {
                    const kept = s.active.items.len;
                    const value = try s.temp(s.result(child), o);
                    try s.into(child, value);
                    try s.end(kept, o);
                }
                const one = if (n == 1) try s.operand(child) else null;
                // Taken here: the element may have put operands of its own there.
                const at = std.math.cast(u32, s.operands.items.len) orelse return error.TooManyOperands;
                if (one) |x| try s.operands.append(s.a, x);
                return s.assign(
                    d,
                    .{ .aggregate = .{ .kind = .{ .array = array.array.elem }, .fields = .{ .start = at, .len = n } } },
                    o,
                );
            }
        }
        // A constant is made anew for each element.
        const j = @backingInt(child);
        const made: ?@FieldType(@FieldType(g.Constant, "value"), "item") = if (adjust.stepsOf(s.t, child).len != 0)
            null
        else switch (s.h.exprs[j]) {
            .path => if (s.t.resolution[j] == .item and s.facts.constants.contains(s.t.resolution[j].item.def))
                .{ .def = s.t.resolution[j].item.def, .args = s.t.resolution[j].item.args }
            else
                null,
            .const_block => |def| .{ .def = def, .args = s.facts.generics },
            else => null,
        };
        const value: g.Operand = if (made) |item|
            .{ .constant = .{ .ty = s.t.expr_ty[j], .value = .{ .item = item } } }
        else blk: {
            if (!try s.copyable(array.array.elem, 0)) return error.GapNonCopyRepeat;
            break :blk try s.operand(child);
        };
        try s.assign(d, .{ .repeat = .{ .value = value, .len = array.array.len } }, o);
    }

    fn converted(s: *Builder, i: usize, d: P, call: @import("../literal.zig").Call) anyerror!void {
        const o = s.h.expr_origins[i];
        const node = s.h.exprs[i];
        const t = s.t.expr_ty[i];
        // A nested constructor already runs inside the constant being made.
        const inline_call = s.t.resolution[i].item.literal == .runtime or s.forever;
        const borrow = s.forever and t != call.output;
        const dest = if (borrow) try s.temp(call.output, o) else d;
        if (node == .array or node == .repeat) {
            if (inline_call) {
                try s.listCall(i, dest, call.input);
                if (borrow) try s.assign(d, .{ .ref = .{ .place = dest, .region = .erased, .kind = .shared } }, o);
                return;
            }
            const promoted = try s.promotions.list(
                s,
                @fromBackingInt(@as(u32, @intCast(i))),
                call.input,
                call.output,
                t,
                o,
            );
            return s.assign(d, .{ .use = promoted }, o);
        }
        const value: @import("../../types/query.zig").Literal = if (node == .unary)
            .{ .number = 0 -% s.h.exprs[@backingInt(node.unary.value)].lit.int.value }
        else if (node.lit == .int) .{ .number = node.lit.int.value } else .{ .text = node.lit.str };
        if (!inline_call) {
            const body = try s.a.create(g.Body);
            body.* = try call.body(s.a, s.ts, s.h.owner, t, value, o);
            return s.assign(d, .{ .use = try s.promotions.register(s, t, body) }, o);
        }
        try s.callOne(i, dest, try @import("../literal.zig").scalar(s.ts, call.input, value));
        if (borrow) try s.assign(d, .{ .ref = .{ .place = dest, .region = .erased, .kind = .shared } }, o);
    }

    pub fn listCall(s: *Builder, i: usize, d: P, input: T) anyerror!void {
        const o = s.h.expr_origins[i];
        const node = s.h.exprs[i];
        const p = try s.unsettled(input, o);
        if (node == .repeat) {
            try s.repeat(node.repeat.value, input, p, o);
        } else {
            const fields = try nominal.operands(s, node.array, null);
            try s.assign(
                p,
                .{ .aggregate = .{ .kind = .{ .array = s.ts.get(input).array.elem }, .fields = fields } },
                o,
            );
            try s.gave(s.operands.items[fields.start..][0..fields.len]);
        }
        try s.settle(p.local, o);
        try s.taken(p.local);
        try s.callOne(i, d, .{ .move = p });
    }

    fn callOne(s: *Builder, i: usize, d: P, arg: g.Operand) anyerror!void {
        const at = std.math.cast(u32, s.operands.items.len) orelse return error.TooManyOperands;
        try s.operands.append(s.a, arg);
        try s.dispatch(i, d, .{ .start = at, .len = 1 });
    }

    fn make(builder: *Builder, expression: E, destination: P) anyerror!void {
        const expr_index = @backingInt(expression);
        const expr_origin = builder.h.expr_origins[expr_index];
        const expr_type = builder.t.expr_ty[expr_index];
        const resolved = builder.t.resolution[expr_index];
        const mark = builder.active.items.len;
        if (resolved == .item) {
            if (builder.facts.literals.get(expr_index)) |call| return builder.converted(expr_index, destination, call);
        }
        if (builder.facts.constructors.count() != 0 and try nominal.construct(builder, expr_index, destination)) return;
        switch (builder.h.exprs[expr_index]) {
            .lit => |v| try builder.assign(destination, .{ .use = try builder.literal(expr_type, v) }, expr_origin),
            .path, .local, .field, .downcast, .index => {
                if (builder.named(expr_index)) |c| {
                    return builder.assign(destination, .{ .use = .{ .constant = c } }, expr_origin);
                }
                if (resolved == .const_param) {
                    return builder.assign(
                        destination,
                        .{ .use = .{ .constant = .{ .ty = expr_type, .value = .{ .term = resolved.const_param } } } },
                        expr_origin,
                    );
                }
                if (resolved == .item and builder.ts.tag(expr_type) == .fn_def) {
                    return builder.assign(
                        destination,
                        .{ .use = .{ .constant = .{
                            .ty = expr_type,
                            .value = .zero_sized,
                            .written = builder.annotations.of(expr_index),
                        } } },
                        expr_origin,
                    );
                }
                try builder.readInto(expression, expr_type, destination, expr_origin);
            },
            .const_block => |def| try builder.assign(
                destination,
                .{ .use = builder.inlineConstant(expr_type, def) },
                expr_origin,
            ),
            .borrow => |b| {
                if (adjust.shared(builder, b)) |def| {
                    return builder.assign(
                        destination,
                        .{ .use = .{ .constant = .{ .ty = expr_type, .value = .{ .static = def } } } },
                        expr_origin,
                    );
                }
                if (try builder.promotions.borrow(builder, b, expr_type, destination, expr_origin)) return;
                const accessed_place = try adjust.borrowed(builder, b.value);
                try adjust.borrow(builder, b, accessed_place, destination, expr_origin);
            },
            .unary => |unary_expr| {
                if (resolved == .item and unary_expr.op != .deref) {
                    return builder.dispatch(
                        expr_index,
                        destination,
                        try nominal.arguments(builder, &.{unary_expr.value}),
                    );
                }
                if (resolved != .builtin and unary_expr.op != .deref) return error.GapOverloadedUnary;
                switch (unary_expr.op) {
                    .deref => try builder.readInto(expression, expr_type, destination, expr_origin),
                    .neg => {
                        const n = builder.h.exprs[@backingInt(unary_expr.value)];
                        if (n == .lit and n.lit == .int) {
                            return builder.assign(
                                destination,
                                .{ .use = try builder.integer(
                                    expr_type,
                                    if (numbers.integer(builder.ts, expr_type)) |k|
                                        k.stored(n.lit.int.value, true)
                                    else
                                        0 -% n.lit.int.value,
                                ) },
                                expr_origin,
                            );
                        }
                        try math.neg(
                            builder,
                            expr_origin,
                            destination,
                            expr_type,
                            try builder.operand(unary_expr.value),
                        );
                    },
                    .not => try builder.assign(
                        destination,
                        .{ .unary = .{ .op = .not, .value = try builder.operand(unary_expr.value) } },
                        expr_origin,
                    ),
                }
            },
            .binary => |b| {
                if (resolved == .item) {
                    return builder.dispatch(
                        expr_index,
                        destination,
                        try nominal.arguments(builder, &.{ b.lhs, b.rhs }),
                    );
                }
                if (resolved != .builtin) return error.GapOverloadedBinary;
                if (b.op == .and_ or b.op == .or_) {
                    const rhs = try builder.block();
                    const join = try builder.block();
                    try builder.alone(b.lhs, destination);
                    try builder.branch(
                        .{ .copy = destination },
                        .bool,
                        @intFromBool(b.op == .and_),
                        rhs,
                        join,
                        expr_origin,
                    );
                    builder.start(rhs);
                    try builder.alone(b.rhs, destination);
                    builder.finish(.{ .goto = join }, expr_origin);
                    builder.start(join);
                } else {
                    const lhs = try builder.operand(b.lhs);
                    try math.binary(
                        builder,
                        expr_origin,
                        destination,
                        b.op,
                        builder.result(b.lhs),
                        lhs,
                        try builder.operand(b.rhs),
                    );
                }
            },
            .assign => |v| {
                const rhs = try builder.queued(v.rhs);
                const lhs = try builder.place(v.lhs);
                if (lhs.path.len == 0 and builder.teardowns.contains(lhs.local)) {
                    try builder.destroy(lhs.local, builder.active.items.len, expr_origin);
                } else if (lhs.path.len == 0 and builder.drops(lhs.local) or
                    builder.facts.behavior.get(builder.result(v.lhs)) == .drop)
                {
                    const next = try builder.block();
                    const failed = try builder.block();
                    builder.finish(
                        .{ .drop = .{ .place = lhs, .target = next, .unwind = .{ .cleanup = failed } } },
                        expr_origin,
                    );
                    // The place may be reached again after the panic, so it gets its new value there too.
                    builder.start(failed);
                    try builder.assign(lhs, .{ .use = rhs }, expr_origin);
                    builder.finish(switch (builder.unwind(builder.active.items.len)) {
                        .cleanup => |to| .{ .goto = to },
                        .resume_, .terminate, .unreachable_ => .unwind_resume,
                    }, expr_origin);
                    builder.blocks.items[@backingInt(failed)].cleanup = true;
                    builder.start(next);
                }
                try builder.assign(lhs, .{ .use = rhs }, expr_origin);
                try builder.assign(destination, .{ .use = unit }, expr_origin);
            },
            .assign_op => |v| {
                if (resolved == .item) {
                    return builder.dispatch(
                        expr_index,
                        destination,
                        try nominal.arguments(builder, &.{ v.lhs, v.rhs }),
                    );
                }
                if (resolved != .builtin) return error.GapOverloadedAssignment;
                const rhs = try builder.operand(v.rhs);
                const accessed_place = try builder.place(v.lhs);
                try math.binary(
                    builder,
                    expr_origin,
                    accessed_place,
                    v.op,
                    builder.result(v.lhs),
                    .{ .copy = accessed_place },
                    rhs,
                );
                try builder.assign(destination, .{ .use = unit }, expr_origin);
            },
            .call => |v| {
                const callee, const args = switch (builder.ts.tag(builder.result(v.callee))) {
                    .fn_def, .fn_ptr => |tag| blk: {
                        // An item that stands for `F: FnOnce` is called through `call_once`: a
                        // `#[track_caller]` one reports that method and not this call.
                        if (tag == .fn_def and
                            resolved == .item and
                            resolved.item.def != builder.ts.get(builder.result(v.callee)).fn_def.def)
                            break :blk try nominal.indirect(builder, v.callee, v.args, resolved, expr_origin);
                        const callee = try builder.operand(v.callee);
                        break :blk .{ callee, try nominal.taking(builder, expression, v.args, null) };
                    },
                    else => try nominal.indirect(builder, v.callee, v.args, resolved, expr_origin),
                };
                try builder.invoke(callee, args, if (expr_type == T.never) null else destination, expr_origin);
            },
            .array, .tuple => |v| {
                if (expr_type == T.unit) return builder.assign(destination, .{ .use = unit }, expr_origin);
                const kind: g.Aggregate = if (builder.ts.tag(expr_type) == .array)
                    .{ .array = builder.ts.get(expr_type).array.elem }
                else
                    .tuple;
                const fields = try nominal.operands(builder, v, null);
                try builder.assign(destination, .{ .aggregate = .{ .kind = kind, .fields = fields } }, expr_origin);
                try builder.gave(builder.operands.items[fields.start..][0..fields.len]);
            },
            .match => try pattern.match(builder, expression, destination),
            .if_ => try pattern.conditional(builder, expression, destination),
            .block => |v| {
                // They run where the constant is borrowed.
                const stmts = if (builder.forever) &.{} else builder.h.list(v.stmts);
                try adjust.outer(builder, stmts, v.labelled);
                var begin = builder.active.items.len;
                const exit = if (v.labelled) try builder.block() else null;
                if (exit) |x| {
                    try builder.labels.append(builder.a, .{
                        .of = expression,
                        .exit = x,
                        .head = null,
                        .dest = destination,
                        .mark = begin,
                    });
                }
                for (stmts) |st| switch (st) {
                    .expr => |x| try builder.discard(x.value),
                    .item => {},
                    .let => |l| {
                        const at = builder.h.pat_origins[@backingInt(l.pat)];
                        if (adjust.super(builder, l)) |init| {
                            const base = builder.active.items.len;
                            const value = try adjust.taken(builder, l.pat, init);
                            if (!builder.map.contains(builder.h.pats[@backingInt(l.pat)].bind.local)) {
                                try builder.declare(l.pat, at);
                            }
                            try builder.initialize(l.pat, value, at);
                            if (builder.active.items.len == base) continue;
                            // The temporaries of the initializer belong to what the block is in.
                            if (base != begin or v.labelled) return error.GapSuperLet;
                            begin = builder.active.items.len;
                            continue;
                        }
                        try builder.letStatement(l, at);
                    },
                };
                const tail = builder.active.items.len;
                // Each cell forms the tail block of its predecessor. Only the storage
                // still active here can be used in the next cell.
                if (builder.cell == expression) {
                    for (builder.active.items[begin..tail]) |l| try builder.session.append(builder.a, .{ .local = l });
                    builder.cell = v.tail.unwrap();
                }
                const jumps = builder.waits.items.len;
                // Only written blocks let tail temporaries outlive their locals.
                // A compiler-generated parameter scope ends the body first.
                const legacy = !v.parameter_scope and builder.h.longTemporaries(expr_origin);
                const waits = legacy and builder.anyDrops(builder.active.items[begin..]);
                if (waits) try builder.tails.append(builder.a, tail);
                if (!legacy) builder.root = v.tail.unwrap();
                // A block that never ends has no value, whatever type it stands for.
                if (v.tail != .none or builder.t.expr_ty[expr_index] != T.never) {
                    try builder.bodyResult(expr_index, v.tail, destination, expr_origin);
                }
                if (waits) builder.tails.items.len -= 1;
                if (!legacy or builder.active.items.len == tail) {
                    try builder.end(begin, expr_origin);
                } else {
                    // Earlier editions keep tail temporaries in the enclosing statement.
                    try builder.outlive(begin, tail, jumps, expr_origin);
                }
                if (exit) |x| {
                    builder.finish(.{ .goto = x }, expr_origin);
                    builder.start(x);
                    _ = builder.labels.pop();
                }
            },
            .loop => |v| {
                const head = try builder.block();
                const exit = try builder.block();
                try builder.labels.append(builder.a, .{
                    .of = expression,
                    .head = head,
                    .exit = exit,
                    .dest = destination,
                    .mark = mark,
                });
                builder.finish(.{ .goto = head }, expr_origin);
                builder.start(head);
                // A loop without an end still ends the lifetimes around it, as if a round could panic.
                const round = try builder.block();
                builder.finish(
                    .{ .false_unwind = .{ .real = round, .unwind = builder.unwind(builder.active.items.len) } },
                    expr_origin,
                );
                builder.start(round);
                try builder.discard(v.body);
                builder.finish(.{ .goto = head }, expr_origin);
                builder.start(exit);
                _ = builder.labels.pop();
            },
            .break_ => |v| {
                const l = builder.label(v.label) orelse return error.InvalidBreak;
                try builder.optional(v.value, l.dest, expr_origin);
                try builder.leave(l.mark, .{ .goto = l.exit }, expr_origin);
                builder.start(try builder.block());
            },
            .continue_ => |v| {
                const l = builder.label(v) orelse return error.InvalidContinue;
                try builder.leave(l.mark, .{ .goto = l.head orelse return error.InvalidContinue }, expr_origin);
                builder.start(try builder.block());
            },
            .return_ => |v| {
                if (builder.in_condition) return error.GapTailCall;
                try builder.bodyResult(expr_index, v, .of(.ret), expr_origin);
                if (builder.post) |post| {
                    try builder.leave(
                        post.mark,
                        .{ .goto = if (builder.h.succeeds(v)) post.target else post.past orelse post.target },
                        expr_origin,
                    );
                } else {
                    try builder.leave(0, .return_, expr_origin);
                }
                builder.start(try builder.block());
            },
            .closure => try closures.emit(builder, expr_index, expr_type, destination, expr_origin),
            .yield_, .suspend_ => {
                const payload = if (builder.h.exprs[expr_index] == .yield_)
                    if (builder.h.exprs[expr_index].yield_.unwrap()) |x| try builder.operand(x) else unit
                else
                    unit;
                const next = try builder.block();
                const dropped: ?g.Block = if (builder.anyDrops(builder.active.items)) try builder.block() else null;
                builder.finish(
                    .{ .yield = .{
                        .value = payload,
                        .resume_at = next,
                        .resume_arg = if (builder.context) |l| .of(l) else destination,
                        .on_drop = dropped,
                    } },
                    expr_origin,
                );
                if (dropped) |b| {
                    builder.start(b);
                    try builder.leave(0, .canceled, expr_origin);
                }
                builder.start(next);
                if (builder.context != null) try builder.assign(destination, .{ .use = unit }, expr_origin);
            },
            .cast => |v| {
                try adjust.cast(builder, v.value, destination, expr_type, expr_origin);
                if (builder.annotations.casts.get(expression)) |index| if (builder.claims) |list|
                    try list.append(builder.a, .{
                        .place = destination,
                        .ty = builder.annotations.types.items[index],
                        .origin = expr_origin,
                    })
                else
                    try builder.emit(
                        .{ .ascribe = .{
                            .place = destination,
                            .to = .{ .annotation = index },
                            .variance = .covariant,
                        } },
                        expr_origin,
                    );
            },
            .method => |v| {
                if (resolved != .item) return error.GapMethod;
                try builder.dispatch(
                    expr_index,
                    destination,
                    try nominal.taking(builder, expression, v.args, v.receiver),
                );
            },
            .struct_ => return error.GapStruct,
            .let_ => return error.GapLetChain,
            .repeat => |v| try builder.repeat(v.value, expr_type, destination, expr_origin),
            .assign_pat => return error.GapAssignmentPattern,
            .become_ => |v| try builder.tailCall(v, expr_origin),
            .asm_ => |v| try @import("assembly.zig").emit(builder, v, destination, expr_origin),
            .format => try @import("format.zig").emit(builder, expr_index, destination),
            // The sum of one call for each field on the path.
            .offset_of => {
                const steps = builder.t.offsets[resolved.offset.start..][0..resolved.offset.len];
                if (steps.len == 0) return error.GapOffset;
                const def = builder.facts.offset_of orelse return error.GapOffset;
                for (steps, 0..) |step, n| {
                    const own = if (n == 0) destination else try builder.temp(expr_type, expr_origin);
                    const at = std.math.cast(u32, builder.operands.items.len) orelse return error.TooManyOperands;
                    try builder.operands.appendSlice(
                        builder.a,
                        &.{
                            try builder.integer(.prim(.u32), step.variant),
                            try builder.integer(.prim(.u32), step.field),
                        },
                    );
                    const ft = try builder.ts.make(.{ .fn_def = .{
                        .def = def,
                        .args = try builder.ts.list(&.{.of(.ty, step.ty)}),
                    } });
                    try builder.invoke(
                        .{ .constant = .{ .ty = ft, .value = .zero_sized } },
                        .{ .start = at, .len = 2 },
                        own,
                        expr_origin,
                    );
                    if (n != 0) {
                        try builder.assign(
                            destination,
                            .{ .binary = .{ .op = .add, .lhs = .{ .copy = destination }, .rhs = .{ .copy = own } } },
                            expr_origin,
                        );
                    }
                }
            },
            .use_temp => |child| try builder.into(child, destination),
            .pin_mut => |child| try @import("future.zig").pinMut(builder, destination, expr_type, child, expr_origin),
            .task_context => try @import("future.zig").context(builder, destination, expr_type, expr_origin),
            .zero_sized => try builder.assign(
                destination,
                .{ .use = .{ .constant = .{ .ty = expr_type, .value = .zero_sized } } },
                expr_origin,
            ),
            .inline_for => |v| {
                const key = builder.t.pat_ty[@backingInt(v.pat)];
                const subject = builder.t.expr_ty[@backingInt(v.domain)];
                const active = !v.from_value and builder.ts.tag(subject) == .ref and builder.ts.tag(key) == .param;
                const payload = builder.ts.tag(key) == .ref;
                // The borrow that the arm or the payload's members are parts of lasts as long as the loop.
                const looked: P = if (active or payload) held: {
                    const accessed_place = try builder.temp(subject, expr_origin);
                    try builder.into(v.domain, accessed_place);
                    break :held accessed_place;
                } else undefined;
                if (!active and !payload and hir.reflection(builder.h.exprs[@backingInt(v.domain)]) == null) {
                    try builder.discard(v.domain);
                }
                if (active) try builder.members.put(builder.a, key, try builder.project(looked, .deref));
                const round_mark = builder.active.items.len;
                const done = try builder.block();
                const exit = try builder.block();
                const head = if (active) done else try builder.block();
                try builder.labels.append(builder.a, .{
                    .of = expression,
                    .head = head,
                    .exit = exit,
                    .dest = destination,
                    .mark = round_mark,
                });
                // A value chooses exactly one arm. A query or payload can
                // have zero or many members, so check both edges.
                if (!active) {
                    const round = try builder.block();
                    builder.finish(.{ .goto = head }, expr_origin);
                    builder.start(head);
                    builder.finish(.{ .false_edge = .{ .real = done, .imaginary = round } }, expr_origin);
                    builder.start(round);
                }
                const value: g.Operand = if (payload)
                    .{ .copy = try builder.memberBorrow(try builder.project(looked, .deref), key, expr_origin) }
                else
                    .{ .constant = .{ .ty = key, .value = .zero_sized } };
                try builder.bind(v.pat, value, expr_origin);
                try builder.discard(v.body);
                try builder.end(round_mark, expr_origin);
                builder.finish(.{ .goto = head }, expr_origin);
                builder.start(done);
                try builder.assign(destination, .{ .use = unit }, expr_origin);
                builder.finish(.{ .goto = exit }, expr_origin);
                builder.start(exit);
                _ = builder.labels.pop();
                try builder.end(mark, expr_origin);
            },
            .member => try builder.readInto(expression, expr_type, destination, expr_origin),
            .err => return error.GapErrorExpression,
        }
    }
};

/// Use the same promoted body when the caller itself may never be compiled.
pub fn constantList(
    a: A,
    ts: ty.Types,
    q: anytype,
    h: *const hir.Body,
    t: *const typed.Typed,
    i: usize,
    call: @import("../literal.zig").Call,
) anyerror!g.Body {
    var cache: @import("../../types/solve/root.zig").Cache = .{};
    const facts = try nominal.collect(a, ts, q, &cache, h, t, t.expr_ty[i], .whole);
    var s: Builder = .{
        .facts = facts,
        .a = a,
        .h = h,
        .ts = ts,
        .t = t,
        .overflow = true,
        .annotations = facts.annotations.?,
    };
    _ = try s.promotions.list(
        &s,
        @fromBackingInt(@as(u32, @intCast(i))),
        call.input,
        call.output,
        t.expr_ty[i],
        h.expr_origins[i],
    );
    const bodies = try s.promotions.finish(s.annotations.written.items);
    var body = bodies[bodies.len - 1].*;
    body.written = &.{};
    body.claims = &.{};
    return body;
}

pub fn build(a: A, ts: ty.Types, h: *const hir.Body, t: *const typed.Typed, output: T, overflow: bool) !g.Body {
    return withFacts(a, ts, h, t, output, overflow, .{});
}

pub fn withFacts(
    a: A,
    ts: ty.Types,
    h: *const hir.Body,
    t: *const typed.Typed,
    output: T,
    overflow: bool,
    facts: Facts,
) !g.Body {
    return inner(a, ts, h, t, output, overflow, facts, null);
}

pub fn inner(
    a: A,
    ts: ty.Types,
    h: *const hir.Body,
    t: *const typed.Typed,
    output: T,
    overflow: bool,
    facts: Facts,
    env: ?*closures.Environment,
) !g.Body {
    if (t.faults.len != 0) return error.GapFaultedBody;
    const o = h.expr_origins[@backingInt(h.value)];
    var s = Builder{ .env = env, .facts = facts, .a = a, .h = h, .ts = ts, .t = t, .overflow = overflow };
    if (facts.annotations) |x| s.annotations = x else try s.annotations.collect(a, h, t);
    // `h` holds the expressions of the closures too, and each of them comes here.
    if (env == null) {
        try s.statements.ensureTotalCapacity(a, h.exprs.len);
        try s.origins.ensureTotalCapacity(a, h.exprs.len);
        try s.locals.ensureTotalCapacity(a, 1 + h.locals.len);
    }
    _ = try s.block();
    _ = try s.local(output, true, .empty, o);
    const offset: usize = @intFromBool(env != null);
    if (env) |capture| _ = try s.local(capture.ty, false, .empty, o);
    for (h.params) |p| {
        const i = @backingInt(p);
        if (s.simple(p)) {
            const b = h.pats[i].bind;
            const l = @backingInt(b.local);
            const into = try s.local(t.local_ty[l], b.mode.is_mut, h.locals[l].name, h.pat_origins[i]);
            try s.map.put(a, b.local, into);
            // Of a closure only: what a function's inputs say is in its signature.
            try s.ascribe(p, .of(into), h.pat_origins[i]);
            continue;
        }
        const into = try s.local(
            if (t.pat_derefs[i].len != 0) t.pat_derefs[i][0] else t.pat_ty[i],
            true,
            .empty,
            h.pat_origins[i],
        );
        try s.ascribe(p, .of(into), h.pat_origins[i]);
    }
    if (facts.context) |ctx| s.context = try s.local(ctx, true, .empty, o);
    for (1..h.params.len + 1 + offset) |i| {
        const l: g.Local = @fromBackingInt(@as(u32, @intCast(i)));
        if (s.drops(l) or (try teardown.parts(&s, l)).len != 0) try s.activate(l, s.locals.items[i].origin);
        if (i <= offset) continue;
        // What a pattern binds ends after the arguments that follow, and before its own.
        const p = h.params[i - 1 - offset];
        const j = @backingInt(p);
        if (h.pats[j] == .wild or s.simple(p)) continue;
        try s.bind(p, try s.read(s.locals.items[i].ty, .of(l)), h.pat_origins[j]);
    }
    if (env) |capture| {
        for (capture.record.captures[0..capture.binds], 0..) |cap, i| {
            const from = h.locals[@backingInt(cap.local)];
            const own = try s.local(cap.ty, facts.mutable[@backingInt(cap.local)], from.name, from.origin);
            try s.live(own, from.origin);
            try s.assign(.of(own), .{ .use = try s.read(cap.ty, try capture.slot(&s, i)) }, from.origin);
            try s.map.put(a, cap.local, own);
            if (i < capture.params.len) try s.ascribe(capture.params[i].pat, .of(own), from.origin);
        }
    }
    if (env == null) {
        for (h.contracts, 0..) |clause, index| {
            if (clause.native and !clause.ensures and !facts.contracts.proved(index)) try s.condition(clause, index);
        }
    }
    if (env == null) {
        for (h.befores) |entry| if (!facts.contracts.proved(entry.clause)) try s.remember(entry);
        for (h.contracts, 0..) |clause, index| {
            if (clause.native and clause.ensures and !facts.contracts.proved(index)) {
                if (s.post == null) s.post = .{ .target = try s.block(), .mark = s.active.items.len };
                if (clause.success and s.post.?.past == null) s.post.?.past = try s.block();
            }
        }
        for (h.input_bounds) |bound| try s.measured(bound.pat, bound.limit, true);
        if (h.output_limit != .none and s.post == null) {
            s.post = .{ .target = try s.block(), .mark = s.active.items.len };
        }
    }
    s.root = h.value;
    if (facts.session and env == null) s.cell = h.value;
    try s.into(h.value, .of(.ret));
    if (s.post) |post| {
        try s.end(post.mark, o);
        s.finish(.{ .goto = post.target }, o);
        s.start(post.target);
        if (post.past) |past| {
            for (h.contracts, 0..) |clause, index| {
                if (clause.success and !facts.contracts.proved(index)) try s.condition(clause, index);
            }
            s.finish(.{ .goto = past }, o);
            s.start(past);
        }
        if (h.output_limit.unwrap()) |limit| try s.measured(null, limit, false);
        for (h.contracts, 0..) |clause, index| {
            if (clause.native and clause.ensures and !clause.success and !facts.contracts.proved(index)) {
                try s.condition(clause, index);
            }
        }
    }
    try s.end(0, o);
    s.finish(.return_, o);
    try s.unify();
    if (env) |v| try v.rewrite(&s);
    if (facts.linear.ends.count() != 0) {
        for (h.exprs, 1..) |expr, number| {
            if (expr != .block or !expr.block.with) continue;
            for (h.stmts[expr.block.stmts.start..][0..expr.block.stmts.len]) |stmt| {
                const pat = h.pats[@backingInt(stmt.let.pat)];
                const l = s.map.get(pat.bind.local) orelse continue;
                s.locals.items[@backingInt(l)].given = true;
                s.locals.items[@backingInt(l)].with = @intCast(number);
            }
        }
    }
    // Neither binding can change, so both are the same provider.
    var same = s.renamed.keyIterator();
    while (same.next()) |l| s.locals.items[@backingInt(l.*)].given = true;
    return .{
        .phase = .built,
        .owner = h.owner,
        .args = @intCast(h.params.len + offset + @intFromBool(s.context != null)),
        .session = s.session.items,
        .locals = s.locals.items,
        .blocks = s.blocks.items,
        .end_calls = s.end_calls.items,
        .statements = s.statements.items,
        .statement_origins = s.origins.items,
        .projections = s.projections.items,
        .operands = s.operands.items,
        .targets = s.targets.items,
        .promoted = try s.promotions.finish(s.annotations.written.items),
        .asms = s.asms.items,
        .annotations = s.annotations.types.items,
        .written = s.annotations.written.items,
    };
}
