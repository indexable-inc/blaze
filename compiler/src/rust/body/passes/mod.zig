//! Post-writeback checks. A path resolved entirely by names has already
//! passed module privacy. Type-dependent selections have not.
const std = @import("std");
const hir = @import("../hir.zig");
const typed = @import("../typed.zig");
const ty = @import("../../types/ty.zig");
const query = @import("../../items/query.zig");
const ids = @import("../../ids.zig");
pub const patterns = @import("patterns.zig");
const hazard = @import("../../ext/safe/hazard.zig");
const A = std.mem.Allocator;
const Fault = typed.Fault;

fn adjusted(ts: *const typed.Typed, e: hir.Expr) ty.Ty {
    const i = @backingInt(e);
    const end = ts.adjust_at[i + 1];
    return if (end == ts.adjust_at[i]) ts.expr_ty[i] else ts.adjusts[end - 1].target;
}

fn signature(ts: ty.Types, q: anytype, t: *const typed.Typed, node: hir.Node, i: usize) !?query.Signature {
    switch (node) {
        .call => |c| if (t.resolution[i] == .item and q.kind(t.resolution[i].item.def) == .assoc_fn) return try q.signature(t.resolution[i].item.def) else switch (ts.get(adjusted(t, c.callee))) {
            .ref => |r| if (ts.tag(r.ty) == .closure or ts.tag(r.ty) == .coroutine_closure) return null else return error.CallSafety,
            .fn_def => |f| {
                if (q.kind(f.def) == .constructor) return null;
                return try q.signature(f.def);
            },
            .fn_ptr => |f| return .{ .regions = f.regions, .sig = f.sig, .constness = .not, .has_self = false },
            .closure, .coroutine_closure => return null,
            else => return error.CallSafety,
        },
        .method, .binary, .unary, .assign_op, .index => {
            const r = t.resolution[i];
            if (r == .item) return try q.signature(r.item.def);
            if (node == .method) return error.MethodSafety;
            return null;
        },
        else => return null,
    }
}

fn namesHazard(q: anytype, d: ids.Def) bool {
    if (comptime !@hasDecl(@TypeOf(q.*), "node")) return false;
    const node = q.node(d);
    return node == .item_fn and node.item_fn.flags.names_hazard;
}

/// A function pointer names no hazard.
fn duty(ts: ty.Types, q: anytype, t: *const typed.Typed, node: hir.Node, i: usize) hazard.Set {
    if (comptime !@hasDecl(@TypeOf(q.*), "node")) return .{ .contract = true };
    if (t.resolution[i] == .item) return hazard.callee(q, t.resolution[i].item.def);
    if (node == .call) {
        const f = ts.get(adjusted(t, node.call.callee));
        if (f == .fn_def) return hazard.callee(q, f.fn_def.def);
    }
    return .{ .contract = true };
}

const Visit = struct {
    e: hir.Expr,
    grant: hazard.Set,
    use: enum { read, raw_address, write } = .read,

    fn push(v: Visit, a: A, stack: *std.ArrayList(Visit), e: hir.Expr) !void {
        try stack.append(a, .{ .e = e, .grant = v.grant });
    }

    fn optional(v: Visit, a: A, stack: *std.ArrayList(Visit), e: hir.Opt(hir.Expr)) !void {
        if (e.unwrap()) |expr| try v.push(a, stack, expr);
    }
};

fn safety(a: A, ts: ty.Types, q: anytype, b: *const hir.Body, t: *const typed.Typed, grant: hazard.Set) !?Fault {
    // Most functions have no operation needing a lexical scope walk.
    const hazards = try a.alloc(hazard.Set, b.exprs.len);
    defer a.free(hazards);
    var any = false;
    for (b.exprs, 0..) |n, i| {
        hazards[i] = if (try signature(ts, q, t, n, i)) |sig|
            (if (ts.get(sig.sig).sig.flags.is_unsafe) duty(ts, q, t, n, i) else .{})
        else switch (n) {
            .unary => |u| .{ .ptr = u.op == .deref and ts.tag(adjusted(t, u.value)) == .ptr },
            .field => |f| switch (ts.get(adjusted(t, f.value))) {
                .adt => |x| .{ .union_field = (try q.adt(x.def)).kind == .union_ },
                else => .{},
            },
            .path => blk: {
                const r = t.resolution[i];
                if (r == .item and q.kind(r.item.def) == .static) {
                    if (comptime !@hasDecl(@TypeOf(q.*), "node")) return error.StaticSafety;
                    const x = q.node(r.item.def).item_static;
                    break :blk .{ .sync = x.flags.is_mut, .contract = x.flags.is_unsafe, .ffi = x.value == .none and !x.flags.is_safe };
                }
                break :blk .{};
            },
            .asm_ => .{ .inline_asm = true },
            else => .{},
        };
        any = any or !hazards[i].empty();
    }
    if (!any) return null;
    var stack: std.ArrayList(Visit) = .empty;
    defer stack.deinit(a);
    try stack.append(a, .{ .e = b.value, .grant = grant });
    // Assembly label blocks start a safe context even inside unsafe blocks.
    for (b.exprs) |n| if (n == .asm_) {
        for (n.asm_.operands) |operand| if (operand == .label) {
            try stack.append(a, .{ .e = operand.label, .grant = .{} });
        };
    };
    while (stack.pop()) |v| {
        const i = @backingInt(v.e);
        const n = b.exprs[i];
        if (!hazards[i].within(v.grant) and
            !(v.use == .raw_address and (n == .unary or n == .path)) and
            !(v.use == .write and n == .field))
            return .{ .code = .needs_unsafe, .origin = b.expr_origins[i] };
        switch (n) {
            .lit, .path, .local, .continue_, .const_block, .offset_of => {},
            .block => |x| {
                const inner: Visit = .{ .e = v.e, .grant = if (x.is_unsafe) v.grant.with(x.grant) else v.grant };
                if (inner.grant == hazard.Set.all) continue;
                for (b.list(x.stmts)) |s| switch (s) {
                    .item => {},
                    .expr => |expr| try inner.push(a, &stack, expr.value),
                    .let => |l| {
                        try inner.optional(a, &stack, l.init);
                        try inner.optional(a, &stack, l.else_);
                    },
                };
                try inner.optional(a, &stack, x.tail);
            },
            .task_context => {},
            .pin_mut => |e| try v.push(a, &stack, e),
            .borrow => |x| try stack.append(a, .{ .e = x.value, .grant = v.grant, .use = if (x.raw) .raw_address else .read }),
            .assign => |x| {
                try stack.append(a, .{ .e = x.lhs, .grant = v.grant, .use = .write });
                try v.push(a, &stack, x.rhs);
            },
            inline .binary, .assign_op => |x| {
                try v.push(a, &stack, x.lhs);
                try v.push(a, &stack, x.rhs);
            },
            inline .unary, .cast, .field, .let_, .repeat => |x| try v.push(a, &stack, x.value),
            .index => |x| {
                try v.push(a, &stack, x.value);
                try v.push(a, &stack, x.index);
            },
            .call => |x| {
                try v.push(a, &stack, x.callee);
                for (b.list(x.args)) |arg| try v.push(a, &stack, arg);
            },
            .method => |x| {
                try v.push(a, &stack, x.receiver);
                for (b.list(x.args)) |arg| try v.push(a, &stack, arg);
            },
            .if_ => |x| {
                try v.push(a, &stack, x.cond);
                try v.push(a, &stack, x.then);
                try v.optional(a, &stack, x.else_);
            },
            .match => |x| {
                try v.push(a, &stack, x.value);
                for (b.list(x.arms)) |arm| {
                    try v.optional(a, &stack, arm.guard);
                    try v.push(a, &stack, arm.body);
                }
            },
            .loop => |x| try v.push(a, &stack, x.body),
            .break_ => |x| try v.optional(a, &stack, x.value),
            .return_, .yield_ => |x| try v.optional(a, &stack, x),
            .become_, .use_temp => |x| try v.push(a, &stack, x),
            .tuple, .array => |r| for (b.list(r)) |e| try v.push(a, &stack, e),
            .struct_ => |x| {
                if (x.base == .value) try v.push(a, &stack, x.base.value);
                for (b.list(x.fields)) |f| try v.push(a, &stack, f.value);
            },
            .closure => |x| try v.push(a, &stack, x.body),
            .format => |x| for (x.args) |e| try v.push(a, &stack, e),
            .assign_pat, .err, .asm_ => return error.UnsafeOperand,
        }
    }
    return null;
}

fn constCall(c: anytype, resolution: typed.Resolution) !bool {
    if (comptime !@hasField(@TypeOf(c.*), "table")) return false;
    if (resolution != .item) return false;
    const item = resolution.item;
    if (c.q.kind(item.def) != .assoc_fn) return false;
    const parent = c.q.parent(item.def) orelse return error.MissingMethodOwner;
    const args = c.ts.items(item.args);
    const count = (try c.q.generics(parent)).count();
    if (count > args.len) return error.MissingTraitArguments;
    const subst = try c.ts.list(args[0..count]);
    var tr = parent;
    var trait_args = subst;
    if (c.q.kind(parent) == .impl) {
        const header = (try c.q.impl(parent)).trait orelse return false;
        if (header.constness != .const_) return false;
        tr = header.def;
        trait_args = try @import("../../types/fold.zig").subst(c.ts, header.args, subst);
    }
    if (c.q.kind(tr) != .trait or !(try c.q.trait(tr)).flags.const_) return false;
    const goal = try c.ts.make(.{ .is_trait = .{
        .trait = tr,
        .args = trait_args,
        .regions = 0,
        .polarity = .positive,
        .constness = if (c.q.kind(c.b.owner) == .fn_ or c.q.kind(c.b.owner) == .assoc_fn) .maybe else .const_,
    } });
    const env = try @import("../check/calls.zig").environment(c);
    var solver = @import("../../types/solve/root.zig").Solver(@TypeOf(c.q)).init(c.q, &c.table, c.cache, env);
    return switch ((try solver.prove(goal)).status) {
        .yes => true,
        .no => false,
        .ambiguous => error.ConditionalConst,
        .overflow => error.ObligationOverflow,
    };
}

fn constness(c: anytype, t: *const typed.Typed) !?Fault {
    const ts = c.ts;
    const q = c.q;
    const b = c.b;
    for (b.exprs, 0..) |n, i| {
        const fault: Fault = .{ .code = .not_const, .origin = b.expr_origins[i] };
        if (try signature(ts, q, t, n, i)) |sig| switch (sig.constness) {
            .not => if (!try constCall(c, t.resolution[i])) return fault,
            .maybe => return error.ConditionalConst,
            .const_ => {},
        };
        switch (n) {
            .closure => return error.ConstClosure,
            .format => |x| if (x.args.len != 0) return error.ConstFormatting,
            .pin_mut, .task_context, .asm_, .yield_, .become_ => return error.ConstOperation,
            .cast => |x| {
                const source = ts.tag(adjusted(t, x.value));
                if ((source == .ptr or source == .fn_ptr) and ts.tag(t.expr_ty[i]) == .prim)
                    return error.ConstPointerAddress;
            },
            .binary => |x| if (ts.tag(adjusted(t, x.lhs)) == .ptr) return error.ConstPointerComparison,
            else => {},
        }
        for (t.adjusts[t.adjust_at[i]..t.adjust_at[i + 1]]) |adj| {
            if (adj.kind == .deref and adj.kind.deref != null) return error.ConstDeref;
        }
    }
    return null;
}

fn privacy(ts: ty.Types, q: anytype, b: *const hir.Body, t: *const typed.Typed) !?Fault {
    for (b.exprs, 0..) |n, i| {
        const r = t.resolution[i];
        const def = switch (n) {
            .field => |x| blk: {
                const base = ts.get(adjusted(t, x.value));
                if (base == .tuple) continue;
                if (base != .adt or r != .field) return error.FieldVisibility;
                const adt = try q.adt(base.adt.def);
                if (adt.kind == .enum_) return error.VariantField;
                break :blk adt.variants[0].fields[r.field];
            },
            .struct_ => {
                if (r != .item) return error.StructVisibility;
                if (q.kind(r.item.def) == .variant) continue;
                const adt = try q.adt(r.item.def);
                for (adt.variants[0].fields) |field| if (!try @import("../visibility.zig").visible(q, field, b.owner))
                    return .{ .origin = b.expr_origins[i], .code = .private };
                continue;
            },
            .method => if (r == .item) r.item.def else return error.MethodVisibility,
            .path => |p| if (p.rest.len != 0 and r == .item) r.item.def else continue,
            else => continue,
        };
        if (!try @import("../visibility.zig").visible(q, def, b.owner)) return .{ .origin = b.expr_origins[i], .code = .private };
    }
    return null;
}

fn run(a: A, ts: ty.Types, q: anytype, b: *const hir.Body, t: *const typed.Typed) !?Fault {
    return checked(&.{ .a = a, .ts = ts, .q = q, .b = b }, t);
}

pub fn checked(c: anytype, t: *const typed.Typed) !?Fault {
    const a = c.a;
    const ts = c.ts;
    const q = c.q;
    const b = c.b;
    if (try patterns.run(a, ts, b, t, q)) |fault| return fault;
    const owner = q.kind(b.owner);
    const sig = if (owner == .fn_ or owner == .assoc_fn) try q.signature(b.owner) else null;
    // `unsafe(ptr) fn` states a duty of its callers. Its body still marks its own operations.
    const open = if (sig) |s| ts.get(s.sig).sig.flags.is_unsafe and !namesHazard(q, b.owner) else false;
    if (try safety(a, ts, q, b, t, if (open) .all else .{})) |fault| return fault;
    if (comptime @hasField(std.meta.Child(@TypeOf(c)), "edition")) {
        if (c.edition == .blaze) if (try @import("../../ext/safe/arms.zig").check(ts, q, b, t)) |fault| return fault;
    }
    const const_body = if (sig) |s| s.constness == .const_ else owner == .const_ or owner == .assoc_const or owner == .anon_const or owner == .static;
    if (const_body) {
        if (try constness(c, t)) |fault| return fault;
    }
    return privacy(ts, q, b, t);
}

test "rust.body call safety, constness and visibility use different facts" {
    const t = std.testing;
    const global = try t.allocator.create(ty.Global);
    defer t.allocator.destroy(global);
    try global.init(t.allocator);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    const owner: ids.Def = .{ .crate = 0, .index = 0 };
    const callee: ids.Def = .{ .crate = 0, .index = 1 };
    const Fixture = struct {
        sigs: [2]query.Signature,
        public: bool = true,

        fn kind(_: *@This(), _: ids.Def) @import("../../names/defs.zig").Kind {
            return .fn_;
        }

        fn signature(f: *@This(), d: ids.Def) query.Error!query.Signature {
            return f.sigs[d.index];
        }

        pub fn visible(f: *@This(), _: ids.Def, _: ids.Def) bool {
            return f.public;
        }

        pub fn adt(_: *@This(), _: ids.Def) query.Error!*const query.Adt {
            return error.Reported;
        }
    };
    var q: Fixture = undefined;
    q.public = true;
    for (&q.sigs, 0..) |*s, i| s.* = .{
        .sig = try ts.make(.{ .sig = .{
            .tys = try ts.list(&.{.of(.ty, .unit)}),
            .flags = .{ .is_unsafe = i == 1 },
            .abi = .empty,
        } }),
        .has_self = false,
        .regions = 0,
        .constness = .not,
    };
    const origin: hir.Origin = .{ .place = .{ .buffer = @fromBackingInt(0), .node = .none }, .token = @fromBackingInt(0) };
    const path: hir.Path = .{ .base = .{ .res = .{ .def = callee } }, .args = &.{}, .rest = &.{@fromBackingInt(1)} };
    var nodes = [_]hir.Node{
        .{ .path = &path },
        .{ .call = .{ .callee = @fromBackingInt(0), .args = .{} } },
        .{ .block = .{ .stmts = .{}, .tail = .of(@fromBackingInt(1)), .is_unsafe = false, .labelled = false } },
    };
    const b: hir.Body = .{
        .owner = owner,
        .exprs = &nodes,
        .expr_origins = &.{ origin, origin, origin },
        .pats = &.{},
        .pat_origins = &.{},
        .ty_nodes = &.{},
        .locals = &.{},
        .arms = &.{},
        .stmts = &.{},
        .field_inits = &.{},
        .field_pats = &.{},
        .extra = &.{},
        .params = &.{},
        .value = @fromBackingInt(2),
    };
    const item: typed.Resolution = .{ .item = .{ .def = callee, .args = .no_args } };
    const output: typed.Typed = .{
        .expr_ty = &.{ try ts.make(.{ .fn_def = .{ .def = callee, .args = .no_args } }), .unit, .unit },
        .adjust_at = &.{ 0, 0, 0, 0 },
        .adjusts = &.{},
        .resolution = &.{ item, item, .builtin },
        .pat_ty = &.{},
        .pat_derefs = &.{},
        .pat_resolution = &.{},
        .pat_mode = &.{},
        .ty_nodes = &.{},
        .local_ty = &.{},
        .closures = &.{},
        .annotations = &.{},
        .faults = &.{},
    };
    try t.expectEqual(typed.Code.needs_unsafe, (try run(t.allocator, ts, &q, &b, &output)).?.code);
    nodes[2].block.is_unsafe = true;
    try t.expect(try run(t.allocator, ts, &q, &b, &output) == null);
    const block = nodes[2];
    const label: hir.Asm = .{ .template = &.{}, .operands = &.{.{ .label = @fromBackingInt(1) }}, .clobber_abis = &.{}, .options = .{} };
    nodes[2] = .{ .asm_ = &label };
    try t.expectEqual(typed.Code.needs_unsafe, (try safety(t.allocator, ts, &q, &b, &output, .all)).?.code);
    nodes[2] = block;
    q.sigs[0].constness = .const_;
    try t.expectEqual(typed.Code.not_const, (try run(t.allocator, ts, &q, &b, &output)).?.code);
    q.sigs[1].constness = .const_;
    q.public = false;
    try t.expectEqual(typed.Code.private, (try run(t.allocator, ts, &q, &b, &output)).?.code);
}
