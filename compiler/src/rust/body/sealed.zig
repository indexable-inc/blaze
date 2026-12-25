//! A sealed buffer can expose its length while reserving changes to its owner.
//! Copying the length preserves the invariant. Moving out storage or mutating
//! a field through a shared reference can break it just as assignment can.
//!
//! A seal protects a place. Follow its projections to the operation that
//! uses it, including the borrow inserted for a method receiver.
const hir = @import("hir.zig");
const typed = @import("typed.zig");
const ty = @import("../types/ty.zig");
const Def = @import("../ids.zig").Def;
const patterns = @import("sealed_patterns.zig");

pub const Use = enum { read, value, write };

pub fn outside(c: anytype, owner: Def) !bool {
    if (owner.crate != c.b.owner.crate) return true;
    const scope = c.q.parent(owner) orelse return error.FieldVisibility;
    return !try @import("../names/defs.zig").within(c.q, scope, c.b.owner);
}

pub fn blaze(c: anytype) bool {
    return c.q.db.crates.inReuseKey()[c.b.owner.crate].options.edition == .blaze2027;
}

pub fn copied(c: anytype, value: ty.Ty) !bool {
    if (c.q.lang(.copy) == null and c.ts.tag(value) == .adt) return false;
    return @import("check/closure.zig").copied(c, value);
}

fn frozen(c: anytype, value: ty.Ty) !bool {
    if (c.ts.tag(value) == .prim) return true;
    const tr = c.q.lang(.freeze) orelse return c.q.lang(.unsafe_cell) == null;
    const env = try @import("check/calls.zig").environment(c);
    const snap = c.table.snapshot();
    defer c.table.rollback(snap);
    var solver = @import("../types/solve/root.zig").Solver(@TypeOf(c.q)).init(c.q, &c.table, c.cache, env);
    return (try solver.require(tr, value)).status == .yes;
}

pub fn access(c: anytype, owner: Def, field: Def, value: ty.Ty, use: Use, origin: hir.Origin) !?typed.Fault {
    if (!blaze(c)) return .{ .origin = origin, .code = if (field == Def.none) .private_constructor else .private };
    if (use != .write and try frozen(c, value) and (use == .read or try copied(c, value))) return null;
    const methods = try @import("changers.zig").names(c.a, c.q, owner, field);
    return .{ .origin = origin, .code = .sealed_field, .name = try c.q.symbol(methods) };
}

const Consumer = union(enum) {
    direct: Use,
    projection: usize,
    pattern: hir.Pat,
    arms: hir.Range(hir.Arm),
};

/// Built only for bodies that actually project a sealed field from outside.
fn consumers(c: anytype) ![]Consumer {
    const b = c.b;
    const uses = try c.a.alloc(Consumer, b.exprs.len);
    @memset(uses, .{ .direct = .value });
    for (b.exprs, 0..) |n, i| switch (n) {
        inline .assign, .assign_op => |x| uses[@backingInt(x.lhs)] = .{ .direct = .write },
        .borrow => |x| uses[@backingInt(x.value)] = .{ .direct = if (x.mutability == .mut) .write else .read },
        .pin_mut => |e| uses[@backingInt(e)] = .{ .direct = .write },
        inline .field, .index, .member, .downcast => |x| uses[@backingInt(x.value)] = .{ .projection = i },
        .unary => |x| if (x.op == .deref) {
            uses[@backingInt(x.value)] = .{ .projection = i };
        },
        .use_temp => |e| uses[@backingInt(e)] = .{ .projection = i },
        .let_ => |x| uses[@backingInt(x.value)] = .{ .pattern = x.pat },
        .match => |x| uses[@backingInt(x.value)] = .{ .arms = x.arms },
        .format => |x| for (x.args) |e| {
            uses[@backingInt(e)] = .{ .direct = .read };
        },
        .asm_ => |x| for (x.operands) |op| switch (op) {
            .out => |o| if (o.place.unwrap()) |e| {
                uses[@backingInt(e)] = .{ .direct = .write };
            },
            .in_out => |o| uses[@backingInt(o.place.unwrap() orelse o.value)] = .{ .direct = .write },
            .in, .const_, .sym, .label => {},
        },
        .lit,
        .path,
        .local,
        .binary,
        .assign_pat,
        .cast,
        .call,
        .method,
        .if_,
        .loop,
        .block,
        .const_block,
        .break_,
        .continue_,
        .return_,
        .become_,
        .task_context,
        .suspend_,
        .yield_,
        .closure,
        .tuple,
        .array,
        .repeat,
        .struct_,
        .offset_of,
        .inline_for,
        .zero_sized,
        .err,
        => {},
    };
    for (b.stmts) |s| {
        if (s == .let) {
            if (s.let.init.unwrap()) |e| uses[@backingInt(e)] = .{ .pattern = s.let.pat };
        }
    }
    return uses;
}

fn classify(c: anytype, t: *const typed.Typed, uses: []const Consumer, start: usize) !Use {
    var i = start;
    for (0..uses.len) |_| {
        for (t.adjusts[t.adjust_at[i]..t.adjust_at[i + 1]]) |adj| switch (adj.kind) {
            .borrow => |b| return if (b.mutability == .mut) .write else .read,
            .borrow_raw => |m| return if (m == .mut) .write else .read,
            .deref => |m| if (m == .mut) return .write,
            .convert, .never_to_any, .reify_fn, .unsafe_fn, .closure_fn, .mut_to_const_ptr, .unsize => {},
        };
        const use: Use = switch (uses[i]) {
            .projection => |next| {
                i = next;
                continue;
            },
            .direct => |u| u,
            .pattern => |p| try patterns.useOf(c, t, p),
            .arms => |arms| blk: {
                var result: Use = .read;
                for (c.b.list(arms)) |arm| switch (try patterns.useOf(c, t, arm.pat)) {
                    .write => return .write,
                    .value => result = .value,
                    .read => {},
                };
                break :blk result;
            },
        };
        if (i == start or use != .value) return use;
        return if (try copied(c, t.expr_ty[i])) .read else .write;
    }
    return error.FieldVisibility;
}

pub const Places = struct {
    uses: ?[]Consumer = null,

    pub fn project(self: *Places, c: anytype, t: *const typed.Typed, i: usize, owner: Def, field: Def) !?typed.Fault {
        if (!try outside(c, owner)) return null;
        if (self.uses == null) self.uses = try consumers(c);
        return access(c, owner, field, t.expr_ty[i], try classify(c, t, self.uses.?, i), c.b.expr_origins[i]);
    }
};
