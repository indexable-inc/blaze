//! The builder schedules potential drops, including cleanup and overwrite.
//! Each flag belongs to a storage location. A call initializes its destination
//! only on the normal edge. A destructor consumes its value even when it unwinds.
const std = @import("std");
const g = @import("../graph.zig");
const ty = @import("../../types/ty.zig");
const Origin = @import("../../body/hir.zig").Origin;
const A = std.mem.Allocator;

const Facts = @import("../build/facts.zig").Facts;

pub fn elaborate(a: A, ts: ty.Types, b: *const g.Body) !g.Body {
    return lower(a, ts, b, null);
}

pub fn elaborateWithFacts(a: A, ts: ty.Types, b: *const g.Body, facts: Facts) !g.Body {
    return lower(a, ts, b, facts);
}

fn lower(a: A, ts: ty.Types, b: *const g.Body, facts: ?Facts) !g.Body {
    if (b.phase != .built) return error.ExpectedBuiltBody;
    var rewrite = false;
    var drops = false;
    var suspended = facts != null and (facts.?.context != null or facts.?.generator);
    for (b.blocks) |block| switch (block.terminator) {
        .false_edge, .false_unwind => rewrite = true,
        .drop => |d| {
            if (facts == null and d.place.path.len != 0) return error.GapProjectedDrop;
            drops = true;
        },
        .yield => if (facts == null) {
            return error.GapCoroutineTransform;
        } else {
            suspended = true;
        },
        .assert, .goto, .switch_int, .return_, .unwind_resume, .unwind_terminate, .unreachable_, .call, .tail_call, .asm_ => {},
    };
    for (b.statements) |stmt| switch (stmt) {
        .ascribe, .mention, .fake_read => rewrite = true,
        .assign => |x| if (x.value == .ref) {
            if (x.value.ref.kind == .fake) return error.GapFakeBorrow;
            rewrite = true;
        },
        .set_discriminant, .storage_dead, .storage_live, .assume, .copy_nonoverlapping => {},
    };
    var out = b.*;
    out.phase = if (suspended) .checked else .lowered;
    out.annotations = &.{};
    if (!drops and !rewrite) return out;

    var s = Pass{ .a = a, .b = b, .linear = if (facts) |f| f.linear else .{} };
    try s.operands.appendSlice(a, b.operands);
    try s.blocks.resize(a, b.blocks.len);
    try s.stmts.ensureTotalCapacity(a, b.statements.len);
    try s.origins.ensureTotalCapacity(a, b.statements.len);
    for (b.blocks, 0..) |block, i| {
        const start = s.cursor();
        // The builder emits a distinct loop header, never a backedge to entry.
        if (i == 0 and drops) try s.setup(ts, facts);
        const r = block.statements;
        for (b.statements[r.start..][0..r.len], b.statement_origins[r.start..][0..r.len]) |stmt, o| try s.statement(stmt, o);
        var term = block.terminator;
        try s.terminator(&term, block.origin);
        const span = s.since(start);
        if (drops) try s.split(&term, block);
        s.blocks.items[i] = .{ .statements = span, .terminator = term, .origin = block.origin, .cleanup = block.cleanup };
    }
    if (drops) {
        out.projections = s.paths_table.projections.items;
        out.targets = s.targets.items;
        out.operands = s.operands.items;
        out.locals = s.locals.items;
    }
    out.statements = s.stmts.items;
    out.statement_origins = s.origins.items;
    out.blocks = s.blocks.items;
    return out;
}

const Node = struct {
    children: g.Range = .{},
    /// Variants of an enum that a move takes apart.
    opened: g.Range = .{},
    leaves: g.Range = .{},
    tracked: bool = false,
};
/// Without glue only a contextual drop ends it. The flag of an enum says that it is whole. Those of its opened payloads say
/// what is left after a move took it apart, so they start clear.
const Leaf = struct { place: g.Place, flag: g.Local, glue: bool, contextual: bool = false, payload: bool = false };
const Opened = struct { variant: u32, fields: g.Range };
/// What a move takes, and the enums it goes through on the way, outermost first.
const Target = struct {
    leaves: g.Range = .{},
    crossed: [64]struct { whole: g.Local, fields: g.Range } = undefined,
    count: usize = 0,
};

/// Each structural subtree covers a contiguous range of flags in field order.
const Paths = struct {
    nodes: std.ArrayList(Node) = .empty,
    leaves: std.ArrayList(Leaf) = .empty,
    projections: std.ArrayList(g.Projection) = .empty,
    opened: std.ArrayList(Opened) = .empty,
    /// By enum: the variants that some move of this body goes into.
    taken: @import("../../map.zig").Map(ty.Ty, std.ArrayList(u32)) = .empty,

    fn init(s: *Paths, a: A, b: *const g.Body) !void {
        try s.projections.appendSlice(a, b.projections);
        try s.nodes.appendNTimes(a, .{}, b.locals.len);
    }

    fn take(s: *Paths, a: A, b: *const g.Body, p: g.Place) !void {
        var t = b.locals[@backingInt(p.local)].ty;
        for (b.projection(p)) |x| switch (x) {
            .field => |f| t = f.ty,
            .downcast => |v| {
                const list = try s.taken.getOrPut(a, t);
                if (!list.found_existing) list.value_ptr.* = .empty;
                if (std.mem.indexOfScalar(u32, list.value_ptr.items, v) == null) try list.value_ptr.append(a, v);
            },
            .deref, .index, .constant_index, .subslice => return,
        };
    }

    fn track(s: *Paths, a: A, ts: ty.Types, b: *const g.Body, facts: ?Facts, l: g.Local) ![]const Leaf {
        const i = @backingInt(l);
        if (s.nodes.items[i].tracked) return &.{};
        var stack: [64]g.Projection = undefined;
        const start = s.leaves.items.len;
        try s.descend(a, ts, facts, b.locals.len, i, l, b.locals[i].ty, &stack, 0, false);
        return s.leaves.items[start..];
    }

    fn descend(s: *Paths, a: A, ts: ty.Types, facts: ?Facts, base: usize, node: usize, l: g.Local, t: ty.Ty, stack: *[64]g.Projection, depth: usize, payload: bool) anyerror!void {
        const start = s.leaves.items.len;
        var current: Node = .{ .tracked = true };
        const unit = if (facts) |f| f.linear.unit(t) and f.behavior.get(t) == .move else false;
        const elements = if (facts) |f| (if (unit) null else f.parts(ts, t)) else null;
        const glue = elements == null and ((depth == 0 and !unit) or (facts != null and try needsDrop(ts, facts.?, t)));
        if (elements) |list| {
            if (depth >= stack.len) return error.GapAggregateDropDepth;
            current.children = try s.each(a, ts, facts, base, l, list, stack, depth, payload);
        } else if (glue or unit) {
            const p: g.Place = .{ .local = l, .path = .{ .start = @intCast(s.projections.items.len), .len = @intCast(depth) } };
            try s.projections.appendSlice(a, stack[0..depth]);
            const flag = std.math.cast(u32, base + start) orelse return error.TooManyDropFlags;
            try s.leaves.append(a, .{ .place = p, .flag = @fromBackingInt(flag), .glue = glue, .payload = payload });
            if (glue and facts != null and !facts.?.linear.holds(t)) if (s.taken.get(t)) |variants| {
                if (depth + 1 >= stack.len) return error.GapAggregateDropDepth;
                var rows: std.ArrayList(Opened) = .empty;
                for (variants.items) |v| {
                    const info = facts.?.variants.get(.{ .t = t, .index = v }) orelse return error.GapVariantDropFields;
                    stack[depth] = .{ .downcast = v };
                    try rows.append(a, .{ .variant = v, .fields = try s.each(a, ts, facts, base, l, info.elems, stack, depth + 1, true) });
                }
                current.opened = .{ .start = @intCast(s.opened.items.len), .len = @intCast(rows.items.len) };
                try s.opened.appendSlice(a, rows.items);
            };
        }
        current.leaves = .{ .start = @intCast(start), .len = @intCast(s.leaves.items.len - start) };
        s.nodes.items[node] = current;
    }

    fn each(s: *Paths, a: A, ts: ty.Types, facts: ?Facts, base: usize, l: g.Local, list: ty.List, stack: *[64]g.Projection, depth: usize, payload: bool) !g.Range {
        const fields = ts.items(list);
        const first = s.nodes.items.len;
        try s.nodes.appendNTimes(a, .{}, fields.len);
        for (fields, 0..) |field, index| {
            stack[depth] = .{ .field = .{ .index = @intCast(index), .ty = field.term() } };
            try s.descend(a, ts, facts, base, first + index, l, field.term(), stack, depth + 1, payload);
        }
        return .{ .start = @intCast(first), .len = @intCast(fields.len) };
    }

    fn needsDrop(ts: ty.Types, facts: Facts, t: ty.Ty) !bool {
        if (facts.behavior.get(t)) |mode| return mode == .drop;
        switch (ts.tag(t)) {
            .prim, .ref, .ptr, .fn_ptr, .fn_def => return false,
            else => return error.GapTupleFieldDropQuery,
        }
    }

    /// The node of a place, or the leaf that contains it.
    fn at(s: *const Paths, p: g.Place) struct { tracked: bool, inside: bool, leaves: g.Range, children: g.Range } {
        var node = s.nodes.items[@backingInt(p.local)];
        var inside = false;
        for (s.projections.items[p.path.start..][0..p.path.len]) |projection| {
            inside = projection != .field or projection.field.index >= node.children.len;
            if (inside) break;
            node = s.nodes.items[node.children.start + projection.field.index];
        }
        return .{ .tracked = node.tracked, .inside = inside, .leaves = node.leaves, .children = node.children };
    }

    /// The place lies behind a pointer or inside a value that ends whole.
    fn beyond(s: *const Paths, p: g.Place) bool {
        var node = s.nodes.items[@backingInt(p.local)];
        for (s.projections.items[p.path.start..][0..p.path.len]) |projection| switch (projection) {
            .deref, .index, .constant_index, .subslice => return true,
            .downcast => return false,
            .field => |f| {
                if (f.index >= node.children.len) return true;
                node = s.nodes.items[node.children.start + f.index];
            },
        };
        return false;
    }

    fn affected(s: *const Paths, p: g.Place) ![]Leaf {
        const found = try s.target(p);
        return s.leaves.items[found.leaves.start..][0..found.leaves.len];
    }

    fn target(s: *const Paths, p: g.Place) !Target {
        var node = s.nodes.items[@backingInt(p.local)];
        var out: Target = .{};
        if (!node.tracked) return out;
        var within: ?g.Range = null;
        for (s.projections.items[p.path.start..][0..p.path.len]) |projection| {
            // Nothing below needs a drop.
            if (node.leaves.len == 0) return out;
            switch (projection) {
                .downcast => |v| {
                    if (within != null) return error.GapPartialDropFlag;
                    const fields = for (s.opened.items[node.opened.start..][0..node.opened.len]) |row| {
                        if (row.variant == v) break row.fields;
                    } else return error.GapPartialDropFlag;
                    if (out.count == out.crossed.len) return error.GapAggregateDropDepth;
                    out.crossed[out.count] = .{ .whole = s.leaves.items[node.leaves.start].flag, .fields = fields };
                    out.count += 1;
                    within = fields;
                },
                .field => |f| {
                    const fields = within orelse node.children;
                    within = null;
                    if (f.index >= fields.len) return error.GapPartialDropFlag;
                    node = s.nodes.items[fields.start + f.index];
                },
                .deref, .index, .constant_index, .subslice => return error.GapPartialDropFlag,
            }
        }
        out.leaves = node.leaves;
        return out;
    }
};

const Pass = struct {
    a: A,
    b: *const g.Body,
    linear: Facts.Linear,
    operands: std.ArrayList(g.Operand) = .empty,
    paths_table: Paths = .{},
    /// Collects what moves take apart, before any flag exists.
    scanning: bool = false,
    values: [2]g.Operand = undefined,
    locals: std.ArrayList(g.LocalInfo) = .empty,
    blocks: std.ArrayList(g.BlockInfo) = .empty,
    stmts: std.ArrayList(g.Statement) = .empty,
    origins: std.ArrayList(Origin) = .empty,
    targets: std.ArrayList(g.Target) = .empty,

    fn setup(s: *Pass, ts: ty.Types, facts: ?Facts) !void {
        for (&s.values, 0..) |*op, i| {
            const v = try ts.make(.{ .ct_int = .{ .ty = .bool, .w0 = @intCast(i), .w1 = 0, .w2 = 0, .w3 = 0 } });
            op.* = .{ .constant = .{ .ty = .bool, .value = .{ .term = v } } };
        }
        try s.targets.appendSlice(s.a, s.b.targets);
        try s.locals.appendSlice(s.a, s.b.locals);
        try s.paths_table.init(s.a, s.b);
        s.scanning = true;
        for (s.b.statements, s.b.statement_origins) |st, o| try s.uses(st, o);
        for (s.b.blocks) |block| try s.used(block.terminator, block.origin);
        s.scanning = false;
        for (s.b.blocks) |block| {
            if (block.terminator != .drop or block.terminator.drop.inside) continue;
            const l = block.terminator.drop.place.local;
            const i = @backingInt(l);
            const o = s.b.locals[i].origin;
            const first = s.paths_table.leaves.items.len;
            _ = try s.paths_table.track(s.a, ts, s.b, facts, l);
            for (s.paths_table.leaves.items[first..]) |leaf| {
                try s.locals.append(s.a, .{ .ty = .bool, .mutable = true, .origin = o });
                try s.writeFlag(leaf.flag, !leaf.payload and i > 0 and i <= s.b.args, o);
            }
            if (block.terminator.drop.with != null) for (try s.paths_table.affected(block.terminator.drop.place)) |*leaf| {
                leaf.contextual = true;
            };
        }
    }

    fn cursor(s: *const Pass) u32 {
        return @intCast(s.stmts.items.len);
    }

    fn since(s: *const Pass, start: u32) g.Range {
        return .{ .start = start, .len = s.cursor() - start };
    }

    fn emit(s: *Pass, stmt: g.Statement, o: Origin) !void {
        try s.stmts.append(s.a, stmt);
        try s.origins.append(s.a, o);
    }

    fn set(s: *Pass, p: g.Place, live: bool, o: Origin) !void {
        if (try s.part(p, live, o)) return;
        // The whole owns what a store puts inside it.
        if (live and s.paths_table.beyond(p)) return;
        const found = try s.paths_table.target(p);
        if (live and found.count != 0) return error.GapVariantWrite;
        for (found.crossed[0..found.count]) |x| {
            try s.share(x.whole, x.fields, found.leaves, o);
            try s.writeFlag(x.whole, false, o);
        }
        for (s.paths_table.leaves.items[found.leaves.start..][0..found.leaves.len]) |leaf| try s.writeFlag(leaf.flag, live and !leaf.payload, o);
    }

    /// Each part of a whole enum is owned, except for what a move takes now.
    fn share(s: *Pass, whole: g.Local, nodes: g.Range, taken: g.Range, o: Origin) !void {
        for (s.paths_table.nodes.items[nodes.start..][0..nodes.len]) |node| {
            if (node.children.len != 0) {
                try s.share(whole, node.children, taken, o);
            } else if (node.leaves.len != 0 and (node.leaves.start < taken.start or node.leaves.start >= taken.start + taken.len)) {
                const flag = g.Place.of(s.paths_table.leaves.items[node.leaves.start].flag);
                try s.emit(.{ .assign = .{ .place = flag, .value = .{ .binary = .{ .op = .bit_or, .lhs = .{ .copy = flag }, .rhs = .{ .copy = .of(whole) } } } } }, o);
            }
        }
    }

    fn writeFlag(s: *Pass, f: g.Local, live: bool, o: Origin) !void {
        try s.emit(.{ .assign = .{ .place = .of(f), .value = .{ .use = s.values[@intFromBool(live)] } } }, o);
    }

    // Initialization proved that a contextual value moved in part is owed nowhere.
    fn part(s: *Pass, p: g.Place, live: bool, o: Origin) !bool {
        const node = s.paths_table.at(p);
        if (!node.tracked or !node.inside) return false;
        if (node.leaves.len == 0) return true;
        const leaf = s.paths_table.leaves.items[node.leaves.start];
        if (!leaf.contextual) return false;
        const last = s.b.projection(p)[p.path.len - 1];
        const held = last != .field or s.linear.holds(last.field.ty);
        if (live == held) return error.GapTeardownPart;
        if (!live) try s.writeFlag(leaf.flag, false, o);
        return true;
    }

    fn consume(s: *Pass, op: g.Operand, o: Origin) !void {
        if (op != .move) return;
        if (s.scanning) try s.paths_table.take(s.a, s.b, op.move) else try s.set(op.move, false, o);
    }

    fn consumeList(s: *Pass, r: g.Range, o: Origin) !void {
        for (s.b.operands[r.start..][0..r.len]) |v| try s.consume(v, o);
    }

    fn statement(s: *Pass, stmt: g.Statement, o: Origin) !void {
        var lowered = stmt;
        switch (lowered) {
            .fake_read => |x| {
                if (x.cause != .destructure or s.paths_table.nodes.items.len == 0) return;
                const node = s.paths_table.at(x.place);
                if (node.inside or node.children.len != 0) return;
                for (s.paths_table.leaves.items[node.leaves.start..][0..node.leaves.len]) |leaf| if (leaf.contextual) try s.writeFlag(leaf.flag, false, o);
                return;
            },
            .ascribe, .mention => return,
            .assign => |*x| if (x.value == .ref) {
                x.value.ref.region = .erased;
                if (x.value.ref.kind == .two_phase) x.value.ref.kind = .mutable;
            },
            .set_discriminant, .storage_live, .storage_dead, .assume, .copy_nonoverlapping => {},
        }
        try s.emit(lowered, o);
        if (s.paths_table.nodes.items.len == 0) return;
        try s.uses(stmt, o);
        switch (stmt) {
            .assign => |x| try s.set(x.place, true, o),
            .storage_live, .storage_dead => |l| try s.set(.of(l), false, o),
            .set_discriminant => |x| if ((try s.paths_table.affected(x.place)).len != 0) return error.GapVariantDropFlag,
            .assume, .copy_nonoverlapping => {},
            .ascribe, .mention, .fake_read => unreachable,
        }
    }

    fn uses(s: *Pass, stmt: g.Statement, o: Origin) !void {
        switch (stmt) {
            .assign => |x| {
                switch (x.value) {
                    .use => |op| try s.consume(op, o),
                    inline .repeat, .cast, .unary => |v| try s.consume(v.value, o),
                    inline .checked, .unchecked, .binary => |v| {
                        try s.consume(v.lhs, o);
                        try s.consume(v.rhs, o);
                    },
                    .aggregate => |v| try s.consumeList(v.fields, o),
                    .ref, .raw_ref, .thread_local, .discriminant, .size_of, .align_of, .runtime_check => {},
                }
            },
            .assume => |op| try s.consume(op, o),
            .copy_nonoverlapping => |x| {
                try s.consume(x.from, o);
                try s.consume(x.to, o);
                try s.consume(x.count, o);
            },
            .storage_live, .storage_dead, .set_discriminant, .ascribe, .mention, .fake_read => {},
        }
    }

    fn terminator(s: *Pass, t: *g.Terminator, o: Origin) !void {
        switch (t.*) {
            inline .false_edge, .false_unwind => |x| t.* = .{ .goto = x.real },
            .drop, .call, .tail_call, .switch_int, .assert, .asm_, .yield, .return_, .unreachable_, .unwind_resume, .unwind_terminate, .goto => {},
        }
        if (s.paths_table.nodes.items.len != 0) try s.used(t.*, o);
    }

    fn used(s: *Pass, t: g.Terminator, o: Origin) !void {
        switch (t) {
            .switch_int => |x| try s.consume(x.value, o),
            .call => |x| {
                try s.consume(x.callee, o);
                try s.consumeList(x.args, o);
            },
            .assert => |x| try s.consume(x.cond, o),
            .asm_ => return error.GapAsmDropFlag,
            .goto, .drop, .tail_call, .return_, .unreachable_, .unwind_resume, .unwind_terminate => {},
            .yield => |y| try s.consume(y.value, o),
            .false_edge, .false_unwind => {},
        }
    }

    fn appendBlock(s: *Pass, t: g.Terminator, r: g.Range, o: Origin, cleanup: bool) !g.Block {
        const id = std.math.cast(u32, s.blocks.items.len) orelse return error.TooManyDropBlocks;
        try s.blocks.append(s.a, .{ .terminator = t, .statements = r, .origin = o, .cleanup = cleanup });
        return @fromBackingInt(id);
    }

    fn fresh(s: *Pass, t: ty.Ty, o: Origin) !g.Place {
        try s.locals.append(s.a, .{ .ty = t, .mutable = true, .origin = o });
        return .of(@fromBackingInt(@as(u32, @intCast(s.locals.items.len - 1))));
    }

    fn teardown(s: *Pass, leaf: Leaf, with: g.Teardown, target: g.Block, unwind: g.Unwind, o: Origin) !g.Terminator {
        const c = with.call;
        var context: g.Operand = .{ .copy = c.context };
        if (c.by) |kind| {
            const r = try s.fresh(c.ty, o);
            try s.emit(.{ .assign = .{ .place = r, .value = .{ .ref = .{ .kind = kind, .region = .erased, .place = c.context } } } }, o);
            context = .{ .move = r };
        }
        const start: u32 = @intCast(s.operands.items.len);
        try s.operands.appendSlice(s.a, &.{ .{ .move = leaf.place }, context });
        return .{ .call = .{ .callee = .{ .constant = .{ .ty = c.callee, .value = .zero_sized } }, .args = .{ .start = start, .len = 2 }, .dest = try s.fresh(.unit, o), .target = target, .unwind = unwind } };
    }

    fn guarded(s: *Pass, leaf: Leaf, with: ?g.Teardown, target: g.Block, unwind: g.Unwind, o: Origin, cleanup: bool) !g.Terminator {
        const start = s.cursor();
        try s.writeFlag(leaf.flag, false, o);
        const end: g.Terminator = if (with) |w| try s.teardown(leaf, w, target, unwind, o) else .{ .drop = .{ .place = leaf.place, .target = target, .unwind = unwind } };
        const block = try s.appendBlock(end, s.since(start), o, cleanup);
        const i: u32 = @intCast(s.targets.items.len);
        try s.targets.append(s.a, .{ .value = 1, .block = block });
        return .{ .switch_int = .{ .value = .{ .copy = .of(leaf.flag) }, .ty = .bool, .targets = .{ .start = i, .len = 1 }, .otherwise = target } };
    }

    fn split(s: *Pass, t: *g.Terminator, source: g.BlockInfo) !void {
        const next: g.Block = @fromBackingInt(@as(u32, @intCast(s.blocks.items.len)));
        const start = s.cursor();
        const o = source.origin;
        var extra = source;
        if (t.* == .drop) {
            if (t.drop.inside) return;
            const leaves = try s.paths_table.affected(t.drop.place);
            const with = t.drop.with;
            var kept: usize = 0;
            for (leaves) |leaf| kept += @intFromBool(leaf.glue or with != null);
            var target = t.drop.target;
            var unwind = t.drop.unwind;
            var i = leaves.len;
            while (i > 0) {
                i -= 1;
                const leaf = leaves[i];
                if (!leaf.glue and with == null) continue;
                kept -= 1;
                const branch = try s.guarded(leaf, with, target, unwind, o, source.cleanup);
                if (kept == 0) {
                    t.* = branch;
                    return;
                }
                target = try s.appendBlock(branch, .{}, o, source.cleanup);
                // Each field's panic edge starts at the next field. Share the
                // cleanup suffix across all earlier fields.
                if (!source.cleanup and (unwind == .cleanup or unwind == .resume_)) {
                    const tail = if (unwind == .cleanup) unwind.cleanup else try s.appendBlock(.unwind_resume, .{}, o, true);
                    const clean = try s.guarded(leaf, with, tail, .terminate, o, true);
                    unwind = .{ .cleanup = try s.appendBlock(clean, .{}, o, true) };
                }
            }
            t.* = .{ .goto = target };
            return;
        } else if (t.* == .call) {
            const dst = t.call.dest;
            const target = t.call.target orelse return;
            if ((try s.paths_table.affected(dst)).len == 0) return;
            try s.set(dst, true, o);
            extra.terminator = .{ .goto = target };
            t.call.target = next;
        } else return;
        extra.statements = s.since(start);
        try s.blocks.append(s.a, extra);
    }
};

test "rust.flow drop flags clear moves before calls and initialize only on success" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const ts: ty.Types = .{ .global = try a.create(ty.Global) };
    try ts.global.init(a);

    const o: Origin = .{
        .place = .{ .buffer = @fromBackingInt(0), .node = @fromBackingInt(0) },
        .token = @fromBackingInt(0),
    };
    const def = try @import("../../ids.zig").Def.init(@fromBackingInt(0), 1);
    const f = try ts.make(.{ .fn_def = .{ .def = def, .args = .no_args } });
    const adt = try ts.make(.{ .adt = .{ .def = try .init(@fromBackingInt(0), 2), .args = .no_args } });
    const arg: g.Place = .of(@fromBackingInt(1));
    const done: g.Block = @fromBackingInt(1);
    const cleanup: g.Block = @fromBackingInt(2);
    const b: g.Body = .{
        .phase = .built,
        .owner = try .init(@fromBackingInt(0), 3),
        .args = 1,
        .locals = &.{
            .{ .ty = .unit, .mutable = true, .origin = o },
            .{ .ty = adt, .mutable = true, .origin = o },
        },
        .blocks = &.{
            .{ .origin = o, .statements = .{ .len = 1 }, .terminator = .{ .call = .{
                .callee = .{ .constant = .{ .ty = f, .value = .zero_sized } },
                .args = .{ .len = 1 },
                .dest = arg,
                .target = done,
                .unwind = .{ .cleanup = cleanup },
            } } },
            .{ .origin = o, .statements = .{}, .terminator = .{ .drop = .{
                .place = arg,
                .target = @fromBackingInt(3),
                .unwind = .resume_,
            } } },
            .{ .origin = o, .statements = .{}, .cleanup = true, .terminator = .{ .drop = .{
                .place = arg,
                .target = @fromBackingInt(4),
                .unwind = .terminate,
            } } },
            .{ .origin = o, .statements = .{ .start = 1, .len = 1 }, .terminator = .return_ },
            .{ .origin = o, .statements = .{}, .cleanup = true, .terminator = .unwind_resume },
        },
        .statements = &.{
            .{ .mention = arg },
            .{ .assign = .{ .place = .of(.ret), .value = .{ .use = .{ .constant = .{ .ty = .unit, .value = .zero_sized } } } } },
        },
        .statement_origins = &.{ o, o },
        .operands = &.{.{ .move = arg }},
        .targets = &.{},
        .promoted = &.{},
        .annotations = &.{},
        .asms = &.{},
        .projections = &.{},
    };
    const validate = @import("../validate.zig").validate;
    try validate(&b);
    const out = try elaborate(a, ts, &b);
    try validate(&out);
    try t.expectEqual(3, out.locals.len);
    try t.expectEqual(8, out.blocks.len);
    const flag_local: g.Local = @fromBackingInt(2);
    const call = out.blocks[0].terminator.call;
    try t.expectEqual(cleanup, call.unwind.cleanup);
    try t.expectEqual(done, out.blocks[@backingInt(call.target.?)].terminator.goto);
    try t.expectEqual(2, out.blocks[0].statements.len);
    for ([_]u32{ 0, 0, 5, 6, 7 }, [_]u32{ 0, 1, 0, 0, 0 }, [_]u32{ 1, 0, 1, 0, 0 }) |block, offset, value| {
        const stmt = out.statements[out.blocks[block].statements.start + offset].assign;
        try t.expectEqual(flag_local, stmt.place.local);
        try t.expectEqual(value, ts.get(stmt.value.use.constant.value.term).ct_int.w0);
    }
    for (1..3) |i| {
        const branch = out.blocks[i].terminator.switch_int;
        try t.expectEqual(flag_local, branch.value.copy.local);
        const drop = out.blocks[@backingInt(out.targets[branch.targets.start].block)];
        try t.expectEqual(i == 2, drop.cleanup);
        try t.expectEqual(branch.otherwise.?, drop.terminator.drop.target);
    }
    try t.expectEqual(g.Phase.built, b.phase);
    try t.expectEqual(1, b.blocks[0].statements.len);

    var changed = b;
    const blocks = try a.dupe(g.BlockInfo, b.blocks);
    changed.blocks = blocks;
    blocks[1].terminator.drop.place.path.len = 1;
    try t.expectError(error.GapProjectedDrop, elaborate(a, ts, &changed));
    blocks[1].terminator = .{ .yield = .{
        .value = .{ .move = arg },
        .resume_at = done,
        .resume_arg = arg,
        .on_drop = null,
    } };
    try t.expectError(error.GapCoroutineTransform, elaborate(a, ts, &changed));
}

test "rust.flow partial tuple move clears one flag and panic drops the live suffix" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const ts: ty.Types = .{ .global = try a.create(ty.Global) };
    try ts.global.init(a);
    const o: Origin = .{ .place = .{ .buffer = @fromBackingInt(0), .node = @fromBackingInt(0) }, .token = @fromBackingInt(0) };
    const data = try ts.make(.{ .adt = .{ .def = try .init(@fromBackingInt(0), 1), .args = .no_args } });
    const fields = try ts.list(&.{ .of(.ty, data), .of(.ty, .bool), .of(.ty, data), .of(.ty, data) });
    const tuple = try ts.make(.{ .tuple = .{ .elems = fields } });
    const arg: g.Local = @fromBackingInt(1);
    const b: g.Body = .{
        .phase = .built,
        .owner = try .init(@fromBackingInt(0), 2),
        .args = 1,
        .locals = &.{
            .{ .ty = data, .mutable = true, .origin = o },
            .{ .ty = tuple, .mutable = false, .origin = o },
        },
        .blocks = &.{
            .{ .origin = o, .statements = .{ .len = 1 }, .terminator = .{ .drop = .{ .place = .of(arg), .target = @fromBackingInt(1), .unwind = .resume_ } } },
            .{ .origin = o, .statements = .{}, .terminator = .return_ },
        },
        .projections = &.{.{ .field = .{ .index = 2, .ty = data } }},
        .statements = &.{.{ .assign = .{ .place = .of(.ret), .value = .{ .use = .{ .move = .{ .local = arg, .path = .{ .len = 1 } } } } } }},
        .statement_origins = &.{o},
        .operands = &.{},
        .targets = &.{},
        .asms = &.{},
        .annotations = &.{},
        .promoted = &.{},
    };
    var facts: Facts = .{};
    try t.expectError(error.GapTupleFieldDropQuery, elaborateWithFacts(a, ts, &b, facts));
    try facts.behavior.put(a, data, .drop);
    const out = try elaborateWithFacts(a, ts, &b, facts);
    try @import("../validate.zig").validate(&out);
    try t.expectEqual(5, out.locals.len);
    try t.expectEqual(5, out.blocks[0].statements.len);
    const moved = out.statements[4].assign;
    try t.expectEqual(3, @backingInt(moved.place.local));
    try t.expectEqual(0, ts.get(moved.value.use.constant.value.term).ct_int.w0);
    var next: g.Block = .entry;
    var unwind: g.Block = undefined;
    for ([_]u32{ 0, 2, 3 }, 2..) |field, flag| {
        const guard = out.blocks[@backingInt(next)].terminator.switch_int;
        try t.expectEqual(flag, @backingInt(guard.value.copy.local));
        const d = out.blocks[@backingInt(out.targets[guard.targets.start].block)].terminator.drop;
        try t.expectEqual(field, out.projection(d.place)[0].field.index);
        if (field == 0) unwind = d.unwind.cleanup;
        next = d.target;
    }
    try t.expect(out.blocks[@backingInt(next)].terminator == .return_);
    for ([_]u32{ 2, 3 }, 3..) |field, flag| {
        const guard = out.blocks[@backingInt(unwind)].terminator.switch_int;
        try t.expectEqual(flag, @backingInt(guard.value.copy.local));
        const d = out.blocks[@backingInt(out.targets[guard.targets.start].block)].terminator.drop;
        try t.expectEqual(field, out.projection(d.place)[0].field.index);
        try t.expect(d.unwind == .terminate);
        unwind = d.target;
    }
    var overwrite = b;
    var blocks = b.blocks[0..2].*;
    blocks[0].terminator.drop.place.path.len = 1;
    overwrite.blocks = &blocks;
    const replaced = try elaborateWithFacts(a, ts, &overwrite, facts);
    try @import("../validate.zig").validate(&replaced);
    const guard = replaced.blocks[0].terminator.switch_int;
    try t.expectEqual(3, @backingInt(guard.value.copy.local));
    const drop = replaced.blocks[@backingInt(replaced.targets[guard.targets.start].block)].terminator.drop;
    try t.expectEqual(2, replaced.projection(drop.place)[0].field.index);
    try t.expectEqual(1, @backingInt(drop.target));
    try t.expect(out.blocks[@backingInt(unwind)].terminator == .unwind_resume);
}

test "rust.flow consuming capture and partial struct move use field drop flags" {
    const rust = @import("../../mod.zig");
    const Input = struct {
        fn read(_: A, _: []const u8) anyerror![]const u8 {
            return
            \\fn f(x:Pair)->R {let take=move || x; let y=take(); y.0}
            \\fn invalid(x:Locked)->R {x.0}
            \\struct Locked(R);
            \\impl D for Locked {fn release(&mut self){}}
            \\#[lang="sized"] trait S {}
            \\#[lang="copy"] trait C {}
            \\#[lang="drop"] trait D {fn release(&mut self);}
            \\struct R(i32);
            \\struct Pair(R,R);
            \\impl D for R {fn release(&mut self){}}
            ;
        }
    };
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(rust.names.Symbols);
    try symbols.init(a);
    const ts: ty.Types = .{ .global = try a.create(ty.Global), .local = try a.create(ty.Types.Local) };
    try ts.global.init(a);
    try ts.local.?.init(a);
    const names = try rust.names.build(a, .{ .symbols = symbols, .id = @fromBackingInt(0), .name = "sample", .file = "flow.rs", .read = Input.read, .edition = .rust2024 });
    var db = try rust.items.Database(rust.names.Crate).init(a, symbols, ts.global, &.{&names}, &.{names.rows.len}, 1);
    var q = db.worker(a, 0);
    try q.buildIndex();
    const h = try rust.body.lower(a, &names, names.children(names.table.root)[0], symbols);
    const t = try rust.body.check(a, ts, &q, &h, .rust2024);
    var children: std.ArrayList(g.Body) = .empty;
    var cache: rust.flow.Cache = .{};
    const result = try rust.flow.family(a, ts, &q, &cache, &h, &t, t.expr_ty[@backingInt(h.value)], .rust2024, true, &children);
    try std.testing.expect(result == .body);
    try std.testing.expectEqual(1, children.items.len);
    for ([_]g.Body{ result.body, children.items[0] }) |body| {
        var calls: usize = 0;
        for (body.blocks) |bb| {
            try std.testing.expect(bb.terminator != .drop);
            if (bb.terminator == .call) calls += 1;
        }
        try std.testing.expect(calls >= 2);
    }
    const bad = try rust.body.lower(a, &names, names.children(names.table.root)[1], symbols);
    const typed = try rust.body.check(a, ts, &q, &bad, .rust2024);
    const rejected = try rust.flow.runWithItems(a, ts, &q, &cache, &bad, &typed, typed.expr_ty[@backingInt(bad.value)], .rust2024, true);
    try std.testing.expect(rejected == .fault);
    try std.testing.expectEqual(509, @backingInt(rejected.fault.code));
}

// Each number is the order of the drops as rustc runs them, one digit each.
test "rust.flow moves out of an enum payload drop the rest once" {
    const traits = "#[lang=\"copy\"] trait Copy {} #[lang=\"drop\"] trait Drop {fn drop(&mut self);} fn drop<T>(_:T){} struct D(*mut i32,i32); impl Drop for D{fn drop(&mut self){unsafe{*self.0=*self.0*10+self.1;}}} enum E{Two(D,D),One(D),No} enum W{In(E,D),Out} ";
    const run = " fn f()->i32{let mut n=0; go(&mut n,true); n}";
    const skip = " fn f()->i32{let mut n=0; go(&mut n,false); n}";
    inline for (.{
        .{ "fn go(l:*mut i32,c:bool){let o=E::Two(D(l,1),D(l,2)); if let E::Two(a,_)=o {if c {drop(a);} unsafe{*l=*l*10+5;}} unsafe{*l=*l*10+6;}}", 5162, 1562 },
        .{ "fn go(l:*mut i32,c:bool){let o=if c {E::Two(D(l,1),D(l,2))} else {E::One(D(l,3))}; match o {E::Two(_,b)=>drop(b), E::One(_)=>{}, E::No=>{}} unsafe{*l=*l*10+6;}}", 63, 261 },
        .{ "fn go(l:*mut i32,c:bool){let mut o=E::Two(D(l,1),D(l,2)); if c {if let E::Two(a,_)=o {drop(a);} o=E::One(D(l,3));} unsafe{*l=*l*10+6;} o=E::One(D(l,4)); unsafe{*l=*l*10+7;}}", 61274, 126374 },
        .{ "fn go(l:*mut i32,c:bool){let t=(D(l,4),W::In(E::Two(D(l,1),D(l,2)),D(l,3))); if c {if let W::In(E::Two(_,b),_)=t.1 {drop(b);}} unsafe{*l=*l*10+6;}}", 64123, 26413 },
        .{ "fn go(l:*mut i32,c:bool){let mut i=0; while i<2 {let o=E::Two(D(l,1),D(l,2)); if c==(i==0) {if let E::Two(_,b)=o {drop(b);}} i=i+1; unsafe{*l=*l*10+6;}}}", 612261, 261612 },
        .{ "union U{a:u32,b:u8} fn go(l:*mut i32,c:bool){let u=if c {U{b:3}} else {U{a:259}}; unsafe{*l=*l*10+u.b as i32;}}", 3, 3 },
    }) |row| {
        inline for (.{ skip, run }, .{ row[1], row[2] }) |end, expected| try @import("../../code/dispatch.zig").expectEdition(traits ++ row[0] ++ end, expected, .rust2024);
    }
}

// The drops of rustc in the 2021 edition, then in the 2024 edition.
test "rust.flow temporaries of a block tail end where the edition says" {
    const traits = "#[lang=\"copy\"] trait Copy {} #[lang=\"drop\"] trait Drop {fn drop(&mut self);} fn drop<T>(_:T){} struct D(*mut i32,i32); impl Drop for D{fn drop(&mut self){unsafe{*self.0=*self.0*10+self.1;}}} enum E{Two(D,D),One(D),No} fn peek(_:&D)->i32{8} ";
    const skip = " fn f()->i32{let mut n=0; go(&mut n,false); n}";
    const run = " fn f()->i32{let mut n=0; go(&mut n,true); n}";
    inline for (.{
        .{ "fn go(l:*mut i32,_:bool){let x={let a=D(l,1); peek(&D(l,2))}; unsafe{*l=*l*10+x;}}", .{ 128, 128, 218, 218 } },
        .{ "fn go(l:*mut i32,_:bool){let x={let a=D(l,1); peek(&D(l,2))+{let b=D(l,3); peek(&D(l,4))}}; unsafe{*l=*l*10+x;}}", .{ 31436, 31436, 43226, 43226 } },
        .{ "fn go(l:*mut i32,c:bool){let _a=D(l,1); if c {let b=D(l,2); peek(&D(l,3)); peek(&D(l,4)); } else {let b=D(l,5); peek(&D(l,6));}}", .{ 651, 3421, 651, 3421 } },
        .{ "fn go(l:*mut i32,c:bool){let a=D(l,1); match if c {E::One(D(l,2))} else {E::No} {E::One(d)=>{peek(&D(l,3)); drop(d)}, E::Two(..)=>{}, E::No=>{}}}", .{ 1, 321, 1, 321 } },
        .{ "fn go(l:*mut i32,c:bool){inner(l,c); unsafe{*l=*l*10+7;}} fn inner(l:*mut i32,c:bool)->i32{let a=D(l,1); peek(&D(l,2))}", .{ 127, 127, 217, 217 } },
    }) |row| {
        inline for (.{ skip, run, skip, run }, [_]@import("../../ids.zig").Edition{ .rust2021, .rust2021, .rust2024, .rust2024 }, row[1]) |end, edition, expected| try @import("../../code/dispatch.zig").expectEdition(traits ++ row[0] ++ end, expected, edition);
    }
}
