//! What a lowered body asks of its arguments, listed once when the body is stored. An instance answers
//! each question once, puts the answers into copies of the columns and never walks the graph.
const std = @import("std");
const g = @import("graph.zig");
const ty = @import("../types/ty.zig");
const ids = @import("../ids.zig");
const IdMap = @import("../map.zig").Map;
const hasAttribute = @import("../items/data.zig").hasAttribute;
const Worker = @import("../items/mod.zig").CrateDatabase.Worker;
const A = std.mem.Allocator;
const T = ty.Term;

/// The intrinsic that calls one of two functions: its second argument in a constant, its third in the program.
pub const chooser = "const_eval_select";

pub const Column = enum(u3) { locals, projections, operands, statements, blocks };

/// A word of a column. A copy of the column has it at the same distance from its start.
pub const At = packed struct(u32) {
    column: Column,
    word: u29,

    pub fn in(at: At, comptime V: type, starts: *const [std.enums.values(Column).len][*]u32) *V {
        return @ptrCast(@alignCast(starts[@backingInt(at.column)] + at.word));
    }
};
pub const Hole = struct { at: At, answer: u32 };

/// What code needs beside the types it holds.
pub const Event = union(enum) {
    /// The constant here, unless it only holds a number.
    constant: At,
    thread_local: ids.Def,
    /// A value of this type is called.
    callee: struct { block: u32, ty: T },
    /// `ends` counts `Questions.drops`.
    drop: struct { block: u32, ends: u32 },
    /// The statements with a cast that can name a function or an object.
    cast: u32,
    unsize: struct { statement: u32, from: T },
    /// The statement whose value a cast to `T via W` keeps.
    witness: u32,
    /// The statement can need a routine for a half or a quad.
    float: u32,
    /// The first operand of a call of `chooser`. Only one of its functions belongs to an instance.
    choice: u32,
};

/// What the blocks that run while unwinding ask is apart: many instances have none.
pub const Part = struct {
    /// The distinct terms that hold a parameter. The answers of both parts count on from 1; 0 is the
    /// list of arguments itself.
    open: []const T = &.{},
    holes: []const Hole = &.{},
    /// The distinct terms that do not. A program answers them once. Both parts count on from 0.
    closed: []const T = &.{},
    fixed: []const Hole = &.{},
    events: []const Event = &.{},
};
pub const Drop = struct { ty: T, shell: bool };

pub const Questions = struct {
    always: Part,
    cleanup: Part,
    /// Distinct. Their answers decide which blocks an instance has, so they come first.
    drops: []const Drop,
};

/// `ts` makes types that live as long as `a`.
pub fn list(a: A, scratch: A, ts: ty.Types, q: *Worker, b: *const g.Body) !*const Questions {
    var s: Lister = .{ .a = scratch, .ts = ts, .q = q, .b = b };
    for (b.locals) |*local| try s.walk(.locals, &local.ty);
    for (b.projections) |*step| try s.walk(.projections, step);
    const always = try s.part(a, false);
    const cleanup = try s.part(a, true);
    const out = try a.create(Questions);
    out.* = .{ .always = always, .cleanup = cleanup, .drops = try a.dupe(Drop, s.drops.items) };
    return out;
}

const Lister = struct {
    a: A,
    ts: ty.Types,
    q: *Worker,
    b: *const g.Body,
    numbers: IdMap(T, u32) = .empty,
    /// The types of the constants without a value that an event names already.
    named: IdMap(T, void) = .empty,
    counts: struct { open: u32 = 1, closed: u32 = 0 } = .{},
    open: std.ArrayList(T) = .empty,
    closed: std.ArrayList(T) = .empty,
    holes: std.ArrayList(Hole) = .empty,
    fixed: std.ArrayList(Hole) = .empty,
    events: std.ArrayList(Event) = .empty,
    drops: std.ArrayList(Drop) = .empty,

    fn part(s: *Lister, a: A, cleanup: bool) !Part {
        for (s.b.blocks, 0..) |*bb, i| if (bb.cleanup == cleanup) try s.block(@intCast(i), bb);
        const out: Part = .{
            .open = try a.dupe(T, s.open.items),
            .holes = try a.dupe(Hole, s.holes.items),
            .closed = try a.dupe(T, s.closed.items),
            .fixed = try a.dupe(Hole, s.fixed.items),
            .events = try a.dupe(Event, s.events.items),
        };
        inline for (.{ "open", "holes", "closed", "fixed", "events" }) |name| @field(s, name).clearRetainingCapacity();
        return out;
    }

    fn block(s: *Lister, i: u32, bb: *const g.BlockInfo) !void {
        const r = bb.statements;
        for (s.b.statements[r.start..][0..r.len], r.start..) |*stmt, n| try s.statement(@intCast(n), stmt);
        switch (bb.terminator) {
            inline .call, .tail_call => |*c| {
                if (c.callee != .constant) try s.event(.{ .callee = .{ .block = i, .ty = try s.typeOf(c.callee) } });
                if (c.callee == .constant and s.chooses(c.callee.constant.ty) and c.args.len == 3) {
                    try s.operands(.{ .start = c.args.start, .len = 1 });
                    try s.event(.{ .choice = c.args.start });
                } else try s.operands(c.args);
            },
            .drop => |d| {
                const question: Drop = .{ .ty = try g.placeType(s.ts, s.b.locals, s.b.projections, d.place), .shell = d.shell };
                const n = for (s.drops.items, 0..) |x, n| {
                    if (x.ty == question.ty and x.shell == question.shell) break n;
                } else n: {
                    try s.drops.append(s.a, question);
                    break :n s.drops.items.len - 1;
                };
                try s.event(.{ .drop = .{ .block = i, .ends = @intCast(n) } });
            },
            else => {},
        }
        try s.walk(.blocks, &bb.terminator);
    }

    fn chooses(s: *Lister, callee: T) bool {
        if (s.ts.tag(callee) != .fn_def) return false;
        const d = s.ts.get(callee).fn_def.def;
        return d.crate < s.q.db.crates.len and s.q.kind(d) == .fn_ and std.mem.eql(u8, s.q.text(s.q.name(d)), chooser) and hasAttribute(s.q, d, "rustc_intrinsic");
    }

    fn statement(s: *Lister, i: u32, stmt: *const g.Statement) !void {
        if (stmt.* == .assign) switch (stmt.assign.value) {
            .aggregate => |x| try s.operands(x.fields),
            .cast => |*c| {
                if (c.kind == .witness) {
                    try s.walk(.statements, &stmt.assign.place);
                    try s.walk(.statements, &c.value);
                    // Its value moves then, so whatever names a place in it comes before.
                    return s.event(.{ .witness = i });
                }
                const from = try s.typeOf(c.value);
                switch (c.kind) {
                    .closure_fn, .reify_fn => try s.event(.{ .cast = i }),
                    .ptr_to_ptr => if (!s.thin(c.ty)) try s.event(.{ .cast = i }),
                    .unsize => try s.event(.{ .unsize = .{ .statement = i, .from = from } }),
                    else => {},
                }
                if (s.wide(from) or s.wide(c.ty)) try s.event(.{ .float = i });
            },
            .binary => |x| if (s.wide(try s.typeOf(x.lhs))) try s.event(.{ .float = i }),
            else => {},
        };
        try s.walk(.statements, stmt);
    }

    fn typeOf(s: *Lister, op: g.Operand) !T {
        return g.operandType(s.ts, s.b.locals, s.b.projections, op);
    }

    /// Whether an instance can have a half or a quad here.
    fn wide(s: *Lister, t: T) bool {
        const f = s.ts.flags(t);
        return f.has_param or f.has_alias or t == T.prim(.f16) or t == T.prim(.f128);
    }

    /// Whether every instance has a pointer without metadata here.
    fn thin(s: *Lister, t: T) bool {
        return switch (s.ts.get(t)) {
            inline .ref, .ptr => |p| s.ts.tag(p.ty) == .prim,
            else => false,
        };
    }

    fn event(s: *Lister, e: Event) !void {
        try s.events.append(s.a, e);
    }

    fn operands(s: *Lister, r: g.Range) !void {
        for (s.b.operands[r.start..][0..r.len]) |*op| try s.walk(.operands, op);
    }

    fn walk(s: *Lister, comptime column: Column, p: anytype) error{ OutOfMemory, GapBodySize }!void {
        const V = std.meta.Child(@TypeOf(p));
        if (V == T) return s.term(try s.at(column, p), p.*);
        if (V == g.Constant) return s.constant(column, p);
        switch (@typeInfo(V)) {
            .@"struct" => |info| if (info.layout != .@"packed") inline for (comptime std.meta.fieldNames(V)) |name| try s.walk(column, &@field(p, name)),
            .@"union" => switch (p.*) {
                inline else => |*x| try s.walk(column, x),
            },
            .optional => if (p.*) |*x| try s.walk(column, x),
            .pointer => @compileError("a hole must lie in its column, and this lies behind a pointer: " ++ @typeName(V)),
            else => {},
        }
        if (V == g.Rvalue and p.* == .thread_local) try s.event(.{ .thread_local = p.thread_local });
    }

    fn at(s: *Lister, comptime column: Column, p: anytype) !At {
        const start = @intFromPtr(@field(s.b, @tagName(column)).ptr);
        return .{ .column = column, .word = std.math.cast(u29, @divExact(@intFromPtr(p) - start, 4)) orelse return error.GapBodySize };
    }

    fn constant(s: *Lister, comptime column: Column, k: *const g.Constant) !void {
        try s.walk(column, &k.ty);
        const f = s.ts.flags(k.ty);
        switch (k.value) {
            .zero_sized => {
                if (!f.has_param and !f.has_alias and s.ts.tag(k.ty) != .fn_def) return;
                if ((try s.named.getOrPut(s.a, k.ty)).found_existing) return;
            },
            .term => |*t| {
                try s.walk(column, t);
                if (s.ts.tag(t.*) == .ct_int) return;
            },
            // A promoted constant has the arguments of its body.
            .item => |*x| if (x.promoted != null) try s.holes.append(s.a, .{ .at = try s.at(column, &x.args), .answer = 0 }) else try s.walk(column, &x.args),
            .static, .bytes, .assembly => {},
        }
        try s.event(.{ .constant = try s.at(column, k) });
    }

    fn term(s: *Lister, place: At, t: T) !void {
        if (t == T.unit or t == T.no_args or s.ts.tag(t) == .prim) return;
        const open = s.ts.flags(t).has_param;
        const slot = try s.numbers.getOrPut(s.a, t);
        const count = if (open) &s.counts.open else &s.counts.closed;
        if (!slot.found_existing) {
            slot.value_ptr.* = count.*;
            count.* += 1;
            try (if (open) &s.open else &s.closed).append(s.a, t);
        }
        try (if (open) &s.holes else &s.fixed).append(s.a, .{ .at = place, .answer = slot.value_ptr.* });
    }
};
