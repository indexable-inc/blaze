//! The graph of one instance: the generic body with the answers to its questions put in. See
//! `flow/questions.zig`. Nothing here visits a statement that asks nothing.
const std = @import("std");
const cfg = @import("../flow/graph.zig");
const fold = @import("../types/fold.zig");
const graphs = @import("../flow/stored.zig");
const tidy = @import("../flow/drops/tidy.zig");
const questions = @import("../flow/questions.zig");
const tys = @import("../types/ty.zig");
const code = @import("../code/lower.zig");
const places = @import("../code/places.zig");
const slices = @import("../code/slices.zig");
const soft = @import("../code/soft.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const intrinsics = @import("intrinsics.zig");
const assembly = @import("assembly.zig");
const IdMap = @import("../map.zig").Map;
const walk = @import("walk.zig");
const Queue = @import("mod.zig").Queue;
const Body = cfg.Body;
const Stored = graphs.Stored;
const T = tys.Term;

/// What this program knows about the stored bodies that it uses.
pub const Bodies = struct {
    /// The answers that no argument changes, by body and by whether its cleanups count.
    fixed: IdMap(Slot, []const Fixed) = .empty,
    /// The bodies without the drops that end nothing, by body and by which of `Questions.drops` those are.
    drained: std.StringHashMapUnmanaged(*const Stored) = .empty,

    const Slot = struct { asked: usize, cleanup: enum(u64) { dead, live } };
};
const Fixed = struct { at: questions.At, term: T };

const Drained = struct {
    /// Null where nothing ends the one of `drops`.
    ended: []const ?T,
    drops: []const questions.Drop,
    body: *const Body,
    ts: tys.Types,

    pub fn owes(s: Drained, d: @FieldType(cfg.Terminator, "drop")) !bool {
        const t = try cfg.placeType(s.ts, s.body.locals, s.body.projections, d.place);
        for (s.drops, s.ended) |x, key| if (x.ty == t and x.shell == d.shell) return key != null;
        return error.InvalidQuestion;
    }
};

/// The whole instance, with the walks of its loops in place.
pub fn make(queue: *Queue, stored: *const Stored, args: T, depth: u32) anyerror!Body {
    const g = try raw(queue, stored, args, depth);
    if (queue.program != null) return g;
    const out = if (queue.out.cell == null and walk.any(queue, &g)) try walk.run(queue, g, depth) else g;
    try walk.demand(queue, &out, depth);
    return out;
}

/// The instance that `key` names, null if it has no source body or must stay a function of its own.
pub fn open(q: *Queue, key: tys.Ty, depth: u32) !?Body {
    const target = try q.dispatch.resolve(q, key);
    if (q.ts.tag(target) != .fn_def) return null;
    const f = q.ts.get(target).fn_def;
    if (q.madeOf(target) == null) {
        if (f.def.isMade() or q.dispatch.forwards.contains(target)) return null;
        const kind = q.q.kind(f.def);
        if (kind != .fn_ and kind != .assoc_fn) return null;
        if (q.q.node(f.def) != .item_fn or q.q.node(f.def).item_fn.body == .none) return null;
        const marks = try q.dispatch.marksOf(q, f.def);
        if (marks.naked or marks.linkage != .external or try q.dispatch.tracks(q, f.def)) return null;
        // A panic in it ends the program, where one in the loop does not.
        if (q.edges != .none and try q.quiet(target)) return null;
    }
    const stored = try q.named(target);
    // Its only instance frees such a graph. See `Stored.leave`.
    if (stored.passed) return null;
    return try raw(q, stored, f.args, depth);
}

/// The instance as its own function says it. What a loop may put in place is called and not demanded: see `walk.asks`.
pub fn raw(queue: *Queue, stored: *const Stored, args: T, depth: u32) anyerror!Body {
    const a = queue.scratch;
    const shared = stored.questions != null;
    var g: Body = undefined;
    var asked: questions.Source = undefined;
    var ended: []const ?T = undefined;
    const cell = if (queue.out.cell) |c|
        (if (queue.program == null and c.entry == stored.head.owner) c else null)
    else
        null;
    if (shared and cell == null) {
        const x = stored.questions.?;
        var generic = stored;
        asked = .{ .stored = x };
        ended = try ends(queue, asked, args);
        if (std.mem.findScalar(?T, ended, null) != null) {
            generic = try drained(queue, generic, x, ended);
            asked = .{ .stored = generic.questions.? };
            ended = try ends(queue, asked, args);
        }
        g = try generic.body(a);
    } else {
        // Only this instance has the body, so it is asked here and nothing of it is kept.
        const listed = try a.create(questions.Listed);
        asked = .{ .listed = listed };
        g = try stored.body(a);
        if (cell) |c| try c.slice(queue, &g);
        listed.* = try questions.list(a, queue.ts, queue.q, &g);
        ended = try ends(queue, asked, args);
        if (std.mem.findScalar(?T, ended, null) != null) {
            const whole = g;
            g = try tidy.settle(a, whole, Drained{
                .ended = ended,
                .drops = listed.drops,
                .body = &whole,
                .ts = queue.ts,
            });
            listed.* = try questions.list(a, queue.ts, queue.q, &g);
            ended = try ends(queue, asked, args);
        }
    }
    const kept = queue.edges == .kept and queue.program == null;
    const sides: []const questions.Side = if (kept) &.{ .always, .cleanup } else &.{.always};
    var room: [2]questions.Asked = undefined;
    const parts = room[0..sides.len];
    var count: usize = 1;
    for (parts, sides) |*part, side| {
        part.* = try asked.asked(a, side);
        count += part.open.len;
    }

    const answers = try a.alloc(T, count);
    answers[0] = args;
    var n: usize = 1;
    for (parts) |part| {
        for (part.open) |t| {
            answers[n] = try ask(queue, t, args);
            n += 1;
        }
    }
    // All of these are this instance's own.
    const blocks = @constCast(g.blocks);
    const statements = @constCast(g.statements);
    const operands = @constCast(g.operands);
    const projections = @constCast(g.projections);
    const locals = @constCast(g.locals);
    const constant = try settled(queue, &g, asked, sides, shared and cell == null);
    var starts: [std.enums.values(questions.Column).len][*]u32 = undefined;
    inline for (.{ locals, projections, operands, statements, blocks }, .{
        .locals,
        .projections,
        .operands,
        .statements,
        .blocks,
    }) |column, name|
        starts[@backingInt(@as(questions.Column, name))] = @ptrCast(@alignCast(column.ptr));
    for (parts) |part| {
        for (part.holes) |hole| {
            hole.at.in(T, &starts).* = answers[hole.answer];
        }
    }
    for (constant) |x| x.at.in(T, &starts).* = x.term;

    for (blocks) |*block| {
        if (block.cleanup and !kept) {
            block.* = .{ .origin = block.origin, .statements = .{}, .terminator = .unreachable_ };
            continue;
        }
        switch (block.terminator) {
            inline .call, .assert, .drop => |*x| x.unwind = unwind(queue, x.unwind),
            else => {},
        }
    }
    var unsized = false;
    var routines: soft.Set = .empty;
    const row = if (queue.program == null) if (queue.out.target) |target| ssa.convention.of(target) else null else null;
    for (parts) |part| {
        for (part.events) |e| switch (e) {
            .constant => |at| {
                const k = at.in(cfg.Constant, &starts);
                // Of the constants of a block only its callee can be a function.
                if (queue.program == null and at.column == .blocks and walk.asks(queue, k.ty)) continue;
                try value(queue, stored, k, args, depth);
            },
            .thread_local => |d| try queue.bind(d, depth),
            .callee => |x| switch (blocks[x.block].terminator) {
                inline .call, .tail_call => |*c, tag| {
                    const t = try queue.represent(x.ty, args);
                    // The type alone says which function runs, so the value may come from anywhere: `twice(&g)()`.
                    if (queue.ts.tag(t) == .fn_def) {
                        c.callee = .{ .constant = .{ .ty = t, .value = .zero_sized } };
                        try value(queue, stored, &c.callee.constant, args, depth);
                    } else if (tag == .call and
                        queue.edges != .none and
                        c.unwind != .unreachable_ and
                        try queue.quiet(t))
                    {
                        c.unwind = .unreachable_;
                    }
                },
                else => return error.InvalidQuestion,
            },
            .drop => |x| if (queue.program == null and !walk.asks(queue, ended[x.ends].?))
                try queue.demand(ended[x.ends].?, depth + 1),
            .choice => |first| {
                const op = &operands[first + intrinsics.Rewrite.branch(queue)];
                if (op.* != .constant) continue;
                op.constant.ty = try queue.represent(op.constant.ty, args);
                try value(queue, stored, &op.constant, args, depth);
            },
            .cast => |i| try cast(queue, &g, &statements[i].assign.value.cast, depth),
            .unsize => |x| unsized = try unsize(
                queue,
                statements[x.statement].assign.value.cast.ty,
                x.from,
                args,
                depth,
            ) or unsized,
            .float => |i| if (row) |r| try routine(queue, r, &g, statements[i], &routines),
        };
    }

    var rewrite: intrinsics.Rewrite = .{
        .a = a,
        .ts = queue.ts,
        .b = &g,
        .blocks = blocks,
        .depth = depth,
        .owner = stored.head.owner,
    };
    if (unsized) try @import("coerce.zig").structs(queue, &rewrite, depth);
    for (blocks, 0..) |*block, i| {
        if (block.terminator == .drop) try rewrite.drop(queue, block);
        if (block.terminator != .call) continue;
        const c = &block.terminator.call;
        if (queue.edges != .none and
            c.unwind != .unreachable_ and
            c.callee == .constant and
            try queue.quiet(c.callee.constant.ty))
        {
            c.unwind = .unreachable_;
        }
        if (queue.program == null) try assembly.call(queue, &rewrite, i, args, depth);
        const rule = try queue.dispatch.rule(queue, block.terminator.call.callee) orelse continue;
        if (rule == .symbol) continue;
        const machine = try intrinsics.machine(
            queue,
            rule,
            block.terminator.call.callee.constant.ty,
            rewrite.owner,
        ) orelse {
            try rewrite.call(queue, i, rule);
            continue;
        };
        if (row) |r| switch (machine) {
            .vector => |x| if (x.rootsHalves()) soft.rooted(r, &routines),
            .transfer => |x| if (x.routine()) |name| routines.insert(name),
            else => {},
        };
    }
    rewrite.finish();
    if (row) |r| {
        // What replaced a call or a cast stands behind the statements of the body.
        for (g.statements[statements.len..]) |stmt| try routine(queue, r, &g, stmt, &routines);
        var it = routines.iterator();
        while (it.next()) |x| try queue.softFloat(x, depth);
    }
    return g;
}

/// A list holds the arguments of a constant, which may be open: see `Key.complete`.
fn ask(queue: *Queue, t: T, args: T) !T {
    if (queue.ts.tag(t) != .list) return queue.represent(t, args);
    if (!queue.ts.flags(args).has_param) return queue.concrete(t, args);
    const given = try fold.forCode(queue.ts, try fold.subst(queue.ts, t, args));
    return if (queue.ts.flags(given).has_param) given else queue.concrete(given, T.no_args);
}

/// What ends each of `drops`, null where nothing does.
fn ends(queue: *Queue, asked: questions.Source, args: T) ![]const ?T {
    const out = try queue.scratch.alloc(?T, asked.drops().len);
    for (asked.drops(), out) |d, *to| {
        to.* = switch (try queue.ending(try queue.represent(d.ty, args), if (d.shell) .shell else .whole)) {
            .item => |key| key,
            .trivial => null,
        };
    }
    return out;
}

fn drained(queue: *Queue, generic: *const Stored, asked: *const questions.Questions, ended: []const ?T) !*const Stored {
    const a = queue.scratch;
    const name = try a.alloc(u8, @sizeOf(usize) + ended.len);
    std.mem.writeInt(usize, name[0..@sizeOf(usize)], @intFromPtr(asked), .native);
    for (name[@sizeOf(usize)..], ended) |*byte, key| byte.* = @intFromBool(key != null);
    if (queue.bodies.drained.get(name)) |known| return known;
    const whole = try generic.body(a);
    const less = try tidy.settle(a, whole, Drained{
        .ended = ended,
        .drops = asked.drops,
        .body = &whole,
        .ts = queue.ts,
    });
    const out = try queue.a.create(Stored);
    out.* = try graphs.alone(queue.a, .stays, a, queue.ts, queue.q, less, generic.promoted);
    try queue.bodies.drained.put(queue.a, try queue.a.dupe(u8, name), out);
    return out;
}

fn settled(
    queue: *Queue,
    b: *const Body,
    asked: questions.Source,
    sides: []const questions.Side,
    keep: bool,
) ![]const Fixed {
    const slot: Bodies.Slot = .{ .asked = address(asked), .cleanup = if (sides.len == 2) .live else .dead };
    const r = if (keep) queue.q.reads else null;
    // Constants never keep cleanups, so a body has one slot while reads are recorded.
    if (keep) {
        if (queue.bodies.fixed.get(slot)) |known| {
            queue.origins.fixed.met(r, slot.asked);
            return known;
        }
    }
    if (r) |x| x.open();
    defer queue.origins.fixed.close(r, slot.asked);
    const a = queue.scratch;
    var terms: std.ArrayList(T) = .empty;
    var out: std.ArrayList(Fixed) = .empty;
    for (sides) |side| {
        const part = try asked.once(a, side);
        for (part.closed) |t| try terms.append(a, try ask(queue, t, T.no_args));
        for (part.fixed) |hole| {
            const t = terms.items[hole.answer];
            if (t != held(b, hole.at)) try out.append(a, .{ .at = hole.at, .term = t });
        }
    }
    if (!keep) return out.items;
    const own = try queue.a.dupe(Fixed, out.items);
    try queue.bodies.fixed.put(queue.a, slot, own);
    return own;
}

/// Of the questions of a stored body, which stay where they are.
fn address(asked: questions.Source) usize {
    return switch (asked) {
        inline else => |x| @intFromPtr(x),
    };
}

fn held(b: *const Body, at: questions.At) T {
    return switch (at.column) {
        inline else => |name| {
            const words: [*]const u32 = @ptrCast(@alignCast(@field(b, @tagName(name)).ptr));
            return @fromBackingInt(words[at.word]);
        },
    };
}

fn unwind(queue: *const Queue, v: cfg.Unwind) cfg.Unwind {
    // A constant that panics is an error, so its evaluation never unwinds.
    return if (queue.program != null) .unreachable_ else switch (queue.edges) {
        .none => .unreachable_,
        .kept => v,
        .end => if (v == .unreachable_) v else .terminate,
    };
}

/// Demands or evaluates what the constant names.
fn value(queue: *Queue, generic: *const Stored, k: *const cfg.Constant, args: T, depth: u32) !void {
    if (queue.ts.tag(k.ty) == .fn_def and try queue.dispatch.intrinsic(queue, k.ty)) return;
    switch (k.value) {
        .item => |key| if (key.promoted != null) {
            errdefer if (queue.out.constant == @TypeOf(key.def).none) {
                queue.out.constant = key.def;
            };
            std.debug.assert(key.args == args);
            try queue.promote(generic, key, depth);
        } else try queue.evaluate(key),
        .static => |d| try queue.bind(d, depth),
        .bytes => |lit| try queue.hold(lit),
        // Whoever wrote the name of the instance has the memory of a constant in it.
        .term => |term| if (queue.asks != null and
            queue.ts.tag(term) == .ct_tree and
            !queue.pool.trees.contains(term))
        {
            queue.outside = true;
        },
        .zero_sized, .assembly => {},
    }
    return names(queue, k, depth);
}

/// Demands the function that a constant is, and what code needs to name it.
pub fn names(queue: *Queue, k: *const cfg.Constant, depth: u32) !void {
    if (queue.program == null and queue.ts.tag(k.ty) == .fn_def) try queue.demand(k.ty, depth + 1);
    // Functions lower in parallel and cannot add data.
    if (queue.program != null) return;
    if (queue.asks) |asks| {
        if (try code.constants.find(&queue.pool, k.*)) |found| {
            try asks.roots.put(asks.a, found.image, {});
        }
    }
    try queue.pool.reach(queue.ts, k.*);
    try queue.placed(depth + 1);
}

fn cast(queue: *Queue, g: *const Body, c: *@FieldType(cfg.Rvalue, "cast"), depth: u32) !void {
    const ts = queue.ts;
    const from = try cfg.operandType(ts, g.locals, g.projections, c.value);
    switch (c.kind) {
        .closure_fn => {
            const key = try @import("callable.zig").pointed(queue, from, c.ty);
            c.kind = .reify_fn;
            c.value = .{ .constant = .{ .ty = key, .value = .zero_sized } };
            if (queue.program != null) return;
            try queue.demand(key, depth + 1);
            try queue.addressed(key, depth + 1);
        },
        .reify_fn => if (queue.program == null) try queue.addressed(from, depth + 1),
        .ptr_to_ptr => if (slices.fat(ts, &queue.records, c.ty)) {
            const source = try code.records_api.tail(ts, &queue.records, try places.pointee(ts, from));
            const object = try code.records_api.tail(ts, &queue.records, try places.pointee(ts, c.ty));
            if (ts.tag(source) == .dynamic and ts.tag(object) == .dynamic) {
                try queue.dispatch.recast(queue, source, object);
            }
        },
        else => return error.InvalidQuestion,
    }
}

/// Returns whether the cast changes a struct, which `coerce.structs` takes apart.
fn unsize(queue: *Queue, to: T, from: T, args: T, depth: u32) !bool {
    const ts = queue.ts;
    const plain = try queue.concrete(from, args);
    if (ts.tag(to) == .adt) return true;
    const object = try places.pointee(ts, to);
    try queue.dispatch.vtable(queue, try places.pointee(ts, plain), object, depth);
    return false;
}

/// Code calls these routines without naming them. That is no edge for effects: arithmetic has none.
fn routine(
    queue: *Queue,
    row: *const ssa.convention.Convention,
    g: *const Body,
    stmt: cfg.Statement,
    set: *soft.Set,
) !void {
    if (stmt == .copy_nonoverlapping) return set.insert(.memcpy);
    if (stmt != .assign) return;
    const operand = switch (stmt.assign.value) {
        .binary => |x| x.lhs,
        .cast => |x| x.value,
        else => return,
    };
    try soft.needs(
        queue.ts,
        row,
        try cfg.operandType(queue.ts, g.locals, g.projections, operand),
        stmt.assign.value,
        set,
    );
}
