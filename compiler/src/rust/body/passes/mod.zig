//! Post-writeback checks. A path resolved entirely by names has already
//! passed module privacy. Type-dependent selections have not.
const std = @import("std");
const nesting = @import("../../nesting.zig");
const hir = @import("../hir.zig");
const typed = @import("../typed.zig");
const ty = @import("../../types/ty.zig");
const query = @import("../../types/query.zig");
const ids = @import("../../ids.zig");
pub const patterns = @import("patterns.zig");
const hazard = @import("../../syntax/hazard.zig");
const A = std.mem.Allocator;
const Fault = typed.Fault;
const data = @import("../../items/data.zig");
const ArrayList = std.ArrayList;
const meta = std.meta;

fn adjusted(ts: *const typed.Typed, e: hir.Expr) ty.Ty {
    const i = @backingInt(e);
    const end = ts.adjust_at[i + 1];
    return if (end == ts.adjust_at[i]) ts.expr_ty[i] else ts.adjusts[end - 1].target;
}

fn signature(ts: ty.Types, q: anytype, t: *const typed.Typed, node: hir.Node, i: usize) !?query.Signature {
    switch (node) {
        .call => |c| if (t.resolution[i] == .item and q.kind(t.resolution[i].item.def) == .assoc_fn)
            return try q.signature(t.resolution[i].item.def)
        else switch (ts.get(adjusted(t, c.callee))) {
            .ref => |r| if (ts.tag(r.ty) == .closure or ts.tag(r.ty) == .coroutine_closure)
                return null
            else
                return error.CallSafety,
            .fn_def => |f| {
                if (q.kind(f.def) == .constructor) return null;
                return try q.signature(f.def);
            },
            .fn_ptr => |f| return .{ .regions = f.regions, .sig = f.sig, .constness = .not, .has_self = false },
            .closure, .coroutine_closure => return null,
            else => return error.CallSafety,
        },
        .method, .binary, .unary, .assign_op, .index, .lit, .array, .repeat, .block, .return_ => {
            const r = t.resolution[i];
            if (r == .item) return try q.signature(r.item.def);
            if (node == .method) return error.MethodSafety;
            return null;
        },
        .path,
        .local,
        .assign,
        .assign_pat,
        .borrow,
        .cast,
        .field,
        .if_,
        .let_,
        .match,
        .loop,
        .const_block,
        .break_,
        .continue_,
        .become_,
        .pin_mut,
        .task_context,
        .suspend_,
        .yield_,
        .closure,
        .tuple,
        .struct_,
        .offset_of,
        .format,
        .asm_,
        .use_temp,
        .inline_for,
        .member,
        .downcast,
        .zero_sized,
        .err,
        => return null,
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

/// A call written before the 2024 edition may name such a function without `unsafe`. rustc warns there.
fn onceSafe(ts: ty.Types, q: anytype, b: *const hir.Body, t: *const typed.Typed, node: hir.Node, i: usize) !bool {
    if (node != .call) return false;
    const callee = if (t.resolution[i] == .item)
        t.resolution[i].item.def
    else switch (ts.get(adjusted(t, node.call.callee))) {
        .fn_def => |f| f.def,
        else => return false,
    };
    const written = @import("../written.zig");
    if (comptime !written.known(@TypeOf(q))) return false;
    if (!data.hasAttribute(q, callee, .rustc_deprecated_safe_2024)) return false;
    return switch (written.edition(q, b.owner, b.expr_origins[@backingInt(node.call.callee)]) orelse return false) {
        .rust2015, .rust2018, .rust2021 => true,
        .rust2024, .blaze, .blaze2027 => false,
    };
}

pub const Visit = struct {
    e: hir.Expr,
    grant: hazard.Set,
    use: enum { read, raw_address, write } = .read,

    fn push(v: Visit, a: A, stack: *ArrayList(Visit), e: hir.Expr) !void {
        try stack.append(a, .{ .e = e, .grant = v.grant });
    }

    fn optional(v: Visit, a: A, stack: *ArrayList(Visit), e: hir.Opt(hir.Expr)) !void {
        if (e.unwrap()) |expr| try v.push(a, stack, expr);
    }

    /// `skip` passes over a block that grants everything.
    pub fn children(v: Visit, a: A, b: *const hir.Body, stack: *ArrayList(Visit), skip: bool) !void {
        switch (b.exprs[@backingInt(v.e)]) {
            .lit, .path, .local, .continue_, .const_block, .offset_of, .zero_sized => {},
            .block => |x| {
                const inner: Visit = .{ .e = v.e, .grant = if (x.is_unsafe) v.grant.with(x.grant) else v.grant };
                if (skip and inner.grant == hazard.Set.all) return;
                for (b.list(x.stmts)) |s| switch (s) {
                    .item => {},
                    .expr => |expr| try inner.push(a, stack, expr.value),
                    .let => |l| {
                        try inner.optional(a, stack, l.init);
                        try inner.optional(a, stack, l.else_);
                    },
                };
                try inner.optional(a, stack, x.tail);
            },
            .task_context, .suspend_ => {},
            .pin_mut => |e| try v.push(a, stack, e),
            .borrow => |x| try stack.append(a, .{
                .e = x.value,
                .grant = v.grant,
                .use = if (x.raw) .raw_address else .read,
            }),
            .assign => |x| {
                try stack.append(a, .{ .e = x.lhs, .grant = v.grant, .use = .write });
                try v.push(a, stack, x.rhs);
            },
            inline .binary, .assign_op => |x| {
                try v.push(a, stack, x.lhs);
                try v.push(a, stack, x.rhs);
            },
            inline .unary, .cast, .field, .downcast, .let_, .repeat => |x| try v.push(a, stack, x.value),
            .index => |x| {
                try v.push(a, stack, x.value);
                try v.push(a, stack, x.index);
            },
            .member => |x| {
                try v.push(a, stack, x.value);
                try v.push(a, stack, x.member);
            },
            .inline_for => |x| {
                try v.push(a, stack, x.domain);
                try v.push(a, stack, x.body);
            },
            .call => |x| {
                try v.push(a, stack, x.callee);
                for (b.list(x.args)) |arg| try v.push(a, stack, arg);
            },
            .method => |x| {
                try v.push(a, stack, x.receiver);
                for (b.list(x.args)) |arg| try v.push(a, stack, arg);
            },
            .if_ => |x| {
                try v.push(a, stack, x.cond);
                try v.push(a, stack, x.then);
                try v.optional(a, stack, x.else_);
            },
            .match => |x| {
                try v.push(a, stack, x.value);
                for (b.list(x.arms)) |arm| {
                    try v.optional(a, stack, arm.guard);
                    try v.push(a, stack, arm.body);
                }
            },
            .loop => |x| try v.push(a, stack, x.body),
            .break_ => |x| try v.optional(a, stack, x.value),
            .return_, .yield_ => |x| try v.optional(a, stack, x),
            .become_, .use_temp => |x| try v.push(a, stack, x),
            .tuple, .array => |r| for (b.list(r)) |e| try v.push(a, stack, e),
            .struct_ => |x| {
                if (x.base == .value) try v.push(a, stack, x.base.value);
                for (b.list(x.fields)) |f| try v.push(a, stack, f.value);
            },
            .closure => |x| try v.push(a, stack, x.body),
            .format => |x| for (x.args) |e| try v.push(a, stack, e),
            .assign_pat, .err, .asm_ => return error.UnsafeOperand,
        }
    }
};

fn safety(a: A, ts: ty.Types, q: anytype, b: *const hir.Body, t: *const typed.Typed, grant: hazard.Set) !?Fault {
    // Most functions have no operation needing a lexical scope walk.
    const hazards = try a.alloc(hazard.Set, b.exprs.len);
    defer a.free(hazards);
    var any = false;
    for (b.exprs, 0..) |n, i| {
        hazards[i] = if (try signature(ts, q, t, n, i)) |sig|
            (if (ts.field(sig.sig, .sig, .flags).is_unsafe and !try onceSafe(ts, q, b, t, n, i))
                duty(ts, q, t, n, i)
            else
                .{})
        else switch (n) {
            .unary => |u| .{ .ptr = u.op == .deref and ts.tag(adjusted(t, u.value)) == .ptr },
            .field => |f| switch (ts.get(adjusted(t, f.value))) {
                .adt => |x| blk: {
                    const adt = try q.adt(x.def);
                    if (adt.flags.unsafe_fields and
                        t.resolution[i] == .field and
                        isUnsafe(q, adt.variants[0].fields[t.resolution[i].field]))
                    {
                        break :blk .{ .contract = true };
                    }
                    break :blk .{ .union_field = adt.kind == .union_ };
                },
                else => .{},
            },
            .struct_ => switch (t.resolution[i]) {
                .item => |x| blk: {
                    const owner = if (q.kind(x.def) == .variant)
                        q.parent(x.def) orelse return error.VariantParent
                    else
                        x.def;
                    const adt = try q.adt(owner);
                    if (adt.flags.unsafe_fields) {
                        for (adt.variants) |v| {
                            if (v.def == x.def) for (v.fields) |f| if (isUnsafe(q, f)) break :blk .{ .contract = true };
                        }
                    }
                    break :blk .{};
                },
                else => .{},
            },
            .path => blk: {
                const r = t.resolution[i];
                if (r == .item and q.kind(r.item.def) == .static) {
                    if (comptime !@hasDecl(@TypeOf(q.*), "node")) return error.StaticSafety;
                    const x = q.node(r.item.def).item_static;
                    break :blk .{
                        .sync = x.flags.is_mut,
                        .contract = x.flags.is_unsafe,
                        .ffi = x.value == .none and !x.flags.is_safe,
                    };
                }
                break :blk .{};
            },
            .asm_ => |x| .{ .inline_asm = x.kind == .inline_ },
            else => .{},
        };
        any = any or !hazards[i].empty();
    }
    var reads: Reads(@TypeOf(q)) = .{ .ts = ts, .q = q, .b = b, .t = t };
    for (b.pats, 0..) |p, i| if (p == .struct_) try reads.note(a, i, p.struct_);
    defer a.free(reads.owned);
    if (!any and !reads.any) return null;
    for (b.params) |p| if (try reads.refused(p, grant)) |fault| return fault;
    var stack: ArrayList(Visit) = .empty;
    defer stack.deinit(a);
    try stack.append(a, .{ .e = b.value, .grant = grant });
    for (b.contracts) |clause| if (clause.native) try stack.append(a, .{ .e = clause.condition, .grant = .{} });
    for (b.befores) |entry| try stack.append(a, .{ .e = entry.value, .grant = .{} });
    // Assembly label blocks start a safe context even inside unsafe blocks.
    for (b.exprs) |n| {
        if (n == .asm_) {
            for (n.asm_.operands) |operand| {
                if (operand == .label) {
                    try stack.append(a, .{ .e = operand.label, .grant = .{} });
                }
            }
        }
    }
    while (stack.pop()) |v| {
        const i = @backingInt(v.e);
        const n = b.exprs[i];
        if (!hazards[i].within(v.grant) and
            !(v.use == .raw_address and (n == .unary or n == .path)) and
            !(v.use == .write and n == .field and !hazards[i].contract))
            return .{ .code = .needs_unsafe, .origin = b.expr_origins[i] };
        if (reads.any) if (try reads.within(v)) |fault| return fault;
        try v.children(a, b, &stack, true);
        // `u.a.b = x` only writes, unless a reference in `u.a` has to be read to get there.
        if (v.use == .write and
            n == .field and
            t.adjust_at[@backingInt(n.field.value)] == t.adjust_at[@backingInt(n.field.value) + 1])
            stack.items[stack.items.len - 1].use = .write;
    }
    return null;
}

fn isUnsafe(q: anytype, field: ids.Def) bool {
    if (comptime !@hasDecl(@TypeOf(q.*), "node")) return false;
    return q.node(field).field.flags.is_unsafe;
}

/// Finds the patterns that read a field of a union, or name an unsafe one.
fn Reads(comptime Q: type) type {
    return struct {
        ts: ty.Types,
        q: Q,
        b: *const hir.Body,
        t: *const typed.Typed,
        any: bool = false,
        /// By pattern: it stands for an unsafe field. Empty when none does.
        owned: []bool = &.{},

        const Self = @This();

        fn overlay(r: *const Self, i: usize) !bool {
            const k = r.ts.get(r.t.pat_ty[i]);
            return k == .adt and (try r.q.adt(k.adt.def)).kind == .union_;
        }

        fn note(r: *Self, a: A, i: usize, x: @FieldType(hir.PatNode, "struct_")) !void {
            const k = r.ts.get(r.t.pat_ty[i]);
            if (k != .adt) return;
            const adt = try r.q.adt(k.adt.def);
            if (adt.kind == .union_) r.any = true;
            if (comptime !@hasDecl(meta.Child(@TypeOf(r.q)), "name")) return;
            if (!adt.flags.unsafe_fields) return;
            const v = adt.variants[if (r.t.pat_resolution[i] == .variant) r.t.pat_resolution[i].variant else 0];
            for (v.fields) |field| {
                if (isUnsafe(r.q, field)) {
                    for (r.b.list(x.fields)) |f| {
                        if (f.name == r.q.name(field)) {
                            if (r.owned.len == 0) {
                                r.owned = try a.alloc(bool, r.b.pats.len);
                                @memset(r.owned, false);
                            }
                            r.owned[@backingInt(f.pat)] = true;
                            r.any = true;
                        }
                    }
                }
            }
        }

        /// The patterns that stand in `v` itself, in the scope that its parts have.
        fn within(r: *const Self, v: Visit) !?Fault {
            switch (r.b.exprs[@backingInt(v.e)]) {
                .block => |x| {
                    const grant = if (x.is_unsafe) v.grant.with(x.grant) else v.grant;
                    for (r.b.list(x.stmts)) |s| {
                        if (s == .let) if (try r.refused(s.let.pat, grant)) |fault| return fault;
                    }
                },
                .match => |x| for (r.b.list(x.arms)) |arm| if (try r.refused(arm.pat, v.grant)) |fault| return fault,
                .let_ => |x| return r.refused(x.pat, v.grant),
                .closure => |x| for (x.params) |p| if (try r.refused(p.pat, v.grant)) |fault| return fault,
                else => {},
            }
            return null;
        }

        fn refused(r: *const Self, p: hir.Pat, grant: hazard.Set) !?Fault {
            if (!r.any or (hazard.Set{ .union_field = true, .contract = true }).within(grant)) return null;
            const at = try r.read(p, grant, false, 0) orelse return null;
            return .{ .code = .needs_unsafe, .origin = r.b.pat_origins[@backingInt(at)] };
        }

        /// The first pattern inside a union's that looks at the field or binds it. `_` does neither.
        /// What stands for an unsafe field names it whatever it is.
        fn read(r: *const Self, p: hir.Pat, grant: hazard.Set, inside: bool, depth: u32) anyerror!?hir.Pat {
            if (depth > nesting.limit) return error.PatternDepth;
            const i = @backingInt(p);
            if (r.owned.len != 0 and r.owned[i] and !grant.contract) return p;
            const list = switch (r.b.pats[i]) {
                .wild, .rest, .never, .err => return null,
                .or_ => |x| {
                    for (r.b.list(x)) |s| if (try r.read(s, grant, inside, depth + 1)) |at| return at;
                    return null;
                },
                .guard => |x| return r.read(x.pat, grant, inside, depth + 1),
                .struct_ => |x| {
                    if (inside) return p;
                    const next = !grant.union_field and try r.overlay(i);
                    for (r.b.list(x.fields)) |f| if (try r.read(f.pat, grant, next, depth + 1)) |at| return at;
                    return null;
                },
                .value, .range, .path => return if (inside) p else null,
                .bind => |x| return if (inside)
                    p
                else if (x.sub.unwrap()) |s|
                    r.read(s, grant, false, depth + 1)
                else
                    null,
                .ref => |x| return if (inside) p else r.read(x.pat, grant, false, depth + 1),
                .deref, .box => |x| return if (inside) p else r.read(x, grant, false, depth + 1),
                .tuple, .slice => |x| x,
                .tuple_struct => |x| x.elems,
            };
            if (inside) return p;
            for (r.b.list(list)) |s| if (try r.read(s, grant, false, depth + 1)) |at| return at;
            return null;
        }
    };
}

/// An inline const is a body of its own that stays inside its `unsafe` block.
fn inherited(a: A, ts: ty.Types, q: anytype, d: ids.Def) !hazard.Set {
    if (comptime !@hasField(@TypeOf(q.*), "db")) return .{};
    var root = q.parent(d) orelse return .{};
    while (q.kind(root) == .closure or q.kind(root) == .module) root = q.parent(root) orelse return .{};
    const outer: hazard.Set = switch (q.kind(root)) {
        .fn_, .assoc_fn => if (ts.field((try q.signature(root)).sig, .sig, .flags).is_unsafe and !namesHazard(q, root))
            .all
        else
            .{},
        .const_, .assoc_const, .static => .{},
        .anon_const => try inherited(a, ts, q, root),
        else => return .{},
    };

    var arena: std.heap.ArenaAllocator = .init(a);
    defer arena.deinit();
    const b = @import("../lower/mod.zig").lower(arena.allocator(), q.bodySource(root), root, q.db.symbols) catch |err|
        return switch (err) {
            // The const is in the signature of a function that has no body.
            error.MissingBody => .{},
            else => err,
        };
    var stack: ArrayList(Visit) = .empty;
    try stack.append(arena.allocator(), .{ .e = b.value, .grant = outer });
    while (stack.pop()) |v| {
        const n = b.exprs[@backingInt(v.e)];
        if (n == .const_block and n.const_block == d) return v.grant;
        if (n == .asm_) continue;
        try v.children(arena.allocator(), &b, &stack, false);
    }
    return .{};
}

/// Marks what constant evaluation can reach: the body itself if it is const,
/// and the body of each `const` closure. Null when that is nothing.
pub fn constParts(a: A, b: *const hir.Body, const_body: bool) !?[]bool {
    var any = const_body;
    for (b.exprs) |n| any = any or (n == .closure and n.closure.is_const);
    if (!any) return null;
    const parts = try a.alloc(bool, b.exprs.len);
    errdefer a.free(parts);
    @memset(parts, const_body);
    var stack: ArrayList(Visit) = .empty;
    defer stack.deinit(a);
    for (b.exprs) |n| {
        if (n == .closure and n.closure.is_const != const_body) {
            try stack.append(a, .{ .e = n.closure.body, .grant = .{} });
            while (stack.pop()) |v| {
                const i = @backingInt(v.e);
                parts[i] = n.closure.is_const;
                if (b.exprs[i] != .closure) try v.children(a, b, &stack, false);
            }
        }
    }
    return parts;
}

/// Takes from `parts` what stands after an expression that never ends: rustc's rules for constants
/// hold for what control flow reaches, whatever a condition's value is.
fn dropUnreached(a: A, b: *const hir.Body, t: *const typed.Typed, parts: []bool) !void {
    const known = try a.alloc(?bool, b.exprs.len);
    defer a.free(known);
    @memset(known, null);
    var walk: Unreached = .{ .a = a, .b = b, .t = t, .known = known, .parts = parts };
    defer walk.dropped.deinit(a);
    for (b.exprs, 0..) |n, i| {
        if (n == .block or n == .call or n == .method) {
            _ = try walk.ends(@fromBackingInt(@as(u32, @intCast(i))));
        }
    }
    while (walk.dropped.pop()) |v| {
        const i = @backingInt(v.e);
        parts[i] = false;
        // A closure's body is a part of its own.
        if (b.exprs[i] != .closure) try v.children(a, b, &walk.dropped, false);
    }
}

const Unreached = struct {
    a: A,
    b: *const hir.Body,
    t: *const typed.Typed,
    known: []?bool,
    parts: []bool,
    dropped: ArrayList(Visit) = .empty,

    /// Whether nothing runs after this expression. Asked once for each, with the operands before it.
    fn ends(w: *Unreached, e: hir.Expr) A.Error!bool {
        const i = @backingInt(e);
        if (w.known[i]) |answer| return answer;
        const never = w.t.expr_ty[i] == ty.Term.never;
        const answer = switch (w.b.exprs[i]) {
            .return_, .break_, .continue_, .become_ => true,
            .loop => never,
            // A type that the context expects hides that no arm ends, so the arms say it.
            .if_ => |x| blk: {
                const cut = try w.ends(x.cond);
                const then = try w.next(cut, x.then);
                break :blk if (x.else_.unwrap()) |v| try w.next(cut, v) and then else cut;
            },
            .match => |x| blk: {
                const cut = try w.ends(x.value);
                var all = true;
                for (w.b.list(x.arms)) |arm| {
                    if (arm.guard.unwrap()) |v| _ = try w.next(cut, v);
                    all = try w.next(cut, arm.body) and all;
                }
                break :blk all;
            },
            .call => |x| try w.called(i, x.callee, x.args) or never,
            .method => |x| try w.called(i, x.receiver, x.args) or never,
            .block => |x| blk: {
                var cut = false;
                for (w.b.list(x.stmts)) |s| switch (s) {
                    .item => {},
                    .expr => |v| cut = try w.next(cut, v.value),
                    .let => |l| {
                        if (l.init.unwrap()) |v| cut = try w.next(cut, v);
                        if (l.else_.unwrap()) |v| if (cut) try w.drop(v);
                    },
                };
                if (x.tail.unwrap()) |v| cut = try w.next(cut, v);
                // A `break` can leave a labelled block before its end.
                break :blk never or cut and !x.labelled;
            },
            else => false,
        };
        w.known[i] = answer;
        return answer;
    }

    fn called(w: *Unreached, i: usize, first: hir.Expr, args: hir.Range(hir.Expr)) !bool {
        var cut = try w.ends(first);
        for (w.b.list(args)) |arg| cut = try w.next(cut, arg);
        if (cut) w.parts[i] = false;
        return cut;
    }

    /// `cut` says whether something before `e` ends; the answer says it for what follows.
    fn next(w: *Unreached, cut: bool, e: hir.Expr) !bool {
        if (!cut) return w.ends(e);
        try w.drop(e);
        return true;
    }

    fn drop(w: *Unreached, e: hir.Expr) !void {
        try w.dropped.append(w.a, .{ .e = e, .grant = .{} });
    }
};

/// A constant can show only a `&str` when it panics.
fn panicsWithOther(c: anytype, t: *const typed.Typed, n: hir.Node) !bool {
    if (comptime !@hasField(@TypeOf(c.*), "table")) return false;
    if (n != .call) return false;
    const callee = c.ts.get(adjusted(t, n.call.callee));
    if (callee != .fn_def) return false;
    switch (c.q.langOf(callee.fn_def.def) orelse return false) {
        .panic_display, .begin_panic => {},
        else => return false,
    }
    const shown = c.ts.get(c.ts.items(callee.fn_def.args)[0].term());
    return shown != .ref or shown.ref.ty != ty.Term.prim(.str);
}

/// Whether a constant may call `callee`, if that is a closure of this body.
fn constClosure(ts: ty.Types, t: *const typed.Typed, callee: ty.Ty) !bool {
    const def = switch (ts.get(callee)) {
        .ref => |r| return constClosure(ts, t, r.ty),
        inline .closure, .coroutine_closure => |x| x.def,
        else => return true,
    };
    for (t.closures) |closure| if (closure.def == def) return closure.signature.constness == .const_;
    return error.GapConstClosure;
}

fn constCall(c: anytype, resolution: typed.Resolution) !bool {
    if (comptime !@hasField(@TypeOf(c.*), "table")) return false;
    if (resolution != .item) return false;
    const item = resolution.item;
    const solve = @import("../../types/solve/root.zig");
    var solver = solve.Solver(@TypeOf(c.q)).init(
        c.q,
        &c.table,
        c.cache,
        try @import("../check/calls.zig").environment(c),
    );
    return decided(try solve.constItem(&solver, item.def, item.args, condition(c), ty.Term.err));
}

/// Whether a constant may take the step from `base` that an impl of `Deref` or `DerefMut` defines.
fn constDeref(c: anytype, base: ty.Ty, mut: ty.Mutability) !bool {
    if (comptime !@hasField(@TypeOf(c.*), "table")) return false;
    const tr = (if (mut == .mut) c.q.lang(.deref_mut) else c.q.lang(.deref)) orelse return error.MissingOperatorTrait;
    var solver = @import("../../types/solve/root.zig").Solver(@TypeOf(c.q)).init(
        c.q,
        &c.table,
        c.cache,
        try @import("../check/calls.zig").environment(c),
    );
    return decided(try solver.prove(try c.ts.make(.{ .is_trait = .{
        .regions = 0,
        .trait = tr,
        .args = try c.ts.list(&.{.of(.ty, base)}),
        .polarity = .positive,
        .constness = condition(c),
    } })));
}

fn condition(c: anytype) ty.Constness {
    return if (c.q.kind(c.b.owner) == .fn_ or c.q.kind(c.b.owner) == .assoc_fn) .maybe else .const_;
}

fn decided(answer: @import("../../types/solve/root.zig").Result) !bool {
    return switch (answer.status) {
        .yes => true,
        .no => false,
        .ambiguous => error.ConditionalConst,
        .overflow => error.ObligationOverflow,
    };
}

/// A promoted list has no access to its caller's stack. Check after inference so
/// each element and the constructor's length have their final types.
fn constantLists(c: anytype, t: *const typed.Typed) anyerror!?Fault {
    if (comptime !@hasDecl(@TypeOf(c.q.*), "literal")) return null;
    const b = c.b;
    var stack: ArrayList(Visit) = .empty;
    defer stack.deinit(c.a);
    for (b.exprs, 0..) |node, i| {
        const res = t.resolution[i];
        if (node != .array and node != .repeat) continue;
        if (res != .item or res.item.literal != .constant) continue;
        var open = c.ts.flags(res.item.args).has_param;
        try stack.append(c.a, .{ .e = @fromBackingInt(@as(u32, @intCast(i))), .grant = .{} });
        while (stack.pop()) |v| {
            const j = @backingInt(v.e);
            const n = b.exprs[j];
            const r = t.resolution[j];
            const fault: Fault = .{ .code = .not_const, .origin = b.expr_origins[j] };
            if (r == .const_param or
                (r == .item and c.ts.flags(r.item.args).has_param) or
                c.ts.flags(t.expr_ty[j]).has_param)
            {
                open = true;
            }
            switch (n) {
                .lit,
                .array,
                .tuple,
                .repeat,
                .const_block,
                .struct_,
                .unary,
                .binary,
                .field,
                .cast,
                .index,
                .offset_of,
                .zero_sized,
                => {},
                .path => if (r == .local or (r == .item and c.q.kind(r.item.def) == .static)) return fault,
                .block => |x| if (x.stmts.len != 0 or x.labelled or x.with) return fault,
                .method, .call => if (@import("../check/given.zig").of(t.given, v.e).len != 0) return fault,
                .local,
                .assign,
                .assign_op,
                .assign_pat,
                .borrow,
                .if_,
                .let_,
                .match,
                .loop,
                .break_,
                .continue_,
                .return_,
                .become_,
                .pin_mut,
                .task_context,
                .yield_,
                .suspend_,
                .format,
                .asm_,
                .use_temp,
                .inline_for,
                .member,
                .downcast,
                .closure,
                .err,
                => return fault,
            }
            if (n == .call and c.ts.tag(adjusted(t, n.call.callee)) != .fn_def) return fault;
            if (try signature(c.ts, c.q, t, n, j)) |sig| {
                if (sig.constness != .const_) return fault;
            }
            try v.children(c.a, b, &stack, false);
        }
        if (open) continue;
        const above = c.q.db.above orelse return error.GapLiteralEvaluator;
        const ft = try c.ts.make(.{ .fn_def = .{ .def = res.item.def, .args = res.item.args } });
        if (try above.literal(c.q, b.owner, ft, t.expr_ty[i], .{ .list = .{ .h = b, .t = t, .i = i } })) |message|
            return .{ .origin = b.expr_origins[i], .code = .literal_panic, .name = message };
    }
    return null;
}

fn constness(c: anytype, t: *const typed.Typed, const_body: bool) !?Fault {
    const ts = c.ts;
    const q = c.q;
    const b = c.b;
    const parts = try constParts(c.a, b, const_body) orelse return null;
    defer c.a.free(parts);
    try dropUnreached(c.a, b, t, parts);
    for (b.exprs, parts, 0..) |n, evaluated, i| {
        if (!evaluated) continue;
        const fault: Fault = .{ .code = .not_const, .origin = b.expr_origins[i] };
        if (try signature(ts, q, t, n, i)) |sig| switch (sig.constness) {
            .not => if (!try constCall(c, t.resolution[i])) return fault,
            .maybe => return error.ConditionalConst,
            .const_ => if (try panicsWithOther(c, t, n)) return fault,
        } else if (n == .call and !try constClosure(ts, t, adjusted(t, n.call.callee))) return fault;
        switch (n) {
            .closure => {},
            .path => if (comptime @hasDecl(@TypeOf(q.*), "attrs")) {
                const r = t.resolution[i];
                if (r == .item and q.kind(r.item.def) == .static and data.hasAttribute(q, r.item.def, .thread_local))
                    return .{ .code = .thread_local_in_constant, .origin = b.expr_origins[i] };
            },
            .format => |x| if (x.args.len != 0) return error.ConstFormatting,
            .pin_mut, .task_context, .asm_, .yield_, .suspend_, .become_ => return error.ConstOperation,
            .cast => |x| {
                const source = ts.tag(adjusted(t, x.value));
                if ((source == .ptr or source == .fn_ptr) and ts.tag(t.expr_ty[i]) == .prim)
                    return error.ConstPointerAddress;
            },
            .binary => |x| if (ts.tag(adjusted(t, x.lhs)) == .ptr) return error.ConstPointerComparison,
            else => {},
        }
        var base = t.expr_ty[i];
        for (t.adjusts[t.adjust_at[i]..t.adjust_at[i + 1]]) |adj| {
            if (adj.kind == .deref) if (adj.kind.deref) |mut| if (!try constDeref(c, base, mut)) return fault;
            base = adj.target;
        }
    }
    if (comptime @hasDecl(meta.Child(@TypeOf(q)), "lang")) {
        for (b.pats, 0..) |n, i| {
            if (n != .value and n != .path) continue;
            if (!patterns.textual(ts, t.pat_ty[i])) {
                if (ts.tag(t.pat_ty[i]) == .prim) continue;
                const e = patterns.compared(b, t, i) orelse continue;
                const v = try patterns.Constants.value(ts, b, t, q, e) orelse continue;
                if (!try patterns.spells(ts, v, 0)) continue;
            }
            if (try constCall(c, .{ .item = try @import("../check/operator.zig").textual(ts, q) })) break;
            // The pattern may stand in a part that no constant reaches.
            if (std.mem.indexOfScalar(bool, parts, false) != null) return error.GapClosureTextPattern;
            return .{ .code = .not_const, .origin = b.pat_origins[i] };
        }
    }
    return null;
}

/// Whether the body may name each item that it names.
fn privacy(c: anytype, t: *const typed.Typed) !?Fault {
    const ts = c.ts;
    const q = c.q;
    const b = c.b;
    const sealed = @import("../sealed.zig");
    const real = comptime @import("../written.zig").known(@TypeOf(q));
    var places: sealed.Places = .{};
    var signatures = if (real) @import("../../items/leaks.zig").atUse(c.a, q, b.owner) else {};
    defer if (real) signatures.deinit();
    if (real) if (try @import("../sealed_patterns.zig").check(c, t)) |fault| return fault;
    for (b.exprs, 0..) |n, i| {
        const r = t.resolution[i];
        if (real and r == .item and (n == .path or n == .method)) {
            if (try signatures.signature(r.item.def)) |hidden|
                return .{ .origin = b.expr_origins[i], .code = .private_type, .name = q.name(hidden) };
        }
        const def = switch (n) {
            .field => |x| blk: {
                const base = ts.get(adjusted(t, x.value));
                // What `inline for` knows about a member, as in `v.name`. No declaration gives it, so nothing hides it.
                if (base != .adt and r == .builtin) continue;
                if (base == .tuple) continue;
                if (base != .adt or r != .field) return error.FieldVisibility;
                const adt = try q.adt(base.adt.def);
                if (adt.kind == .enum_) return error.VariantField;
                const field = adt.variants[0].fields[r.field];
                if (real and adt.sealed) if (try places.project(c, t, i, base.adt.def, field)) |fault| return fault;
                break :blk field;
            },
            .struct_ => |x| {
                if (r != .item) return error.StructVisibility;
                if (q.kind(r.item.def) == .variant) continue;
                const adt = try q.adt(r.item.def);
                if (real and adt.sealed and try sealed.outside(c, r.item.def)) {
                    if (!sealed.blaze(c)) return .{ .origin = b.expr_origins[i], .code = .private_member };
                    return sealed.access(c, r.item.def, .none, .err, .write, b.expr_origins[i]);
                }
                for (adt.variants[0].fields) |field| {
                    // A union is made from one field. The others need no value, so nothing names them.
                    if (comptime @hasDecl(meta.Child(@TypeOf(q)), "name")) {
                        if (adt.kind == .union_ and q.name(field) != b.list(x.fields)[0].name) continue;
                    }
                    if (!try @import("../visibility.zig").visible(q, field, b.owner)) {
                        var fault: typed.Fault = .{ .origin = b.expr_origins[i], .code = .private_member };
                        if (comptime @hasDecl(meta.Child(@TypeOf(q)), "name")) {
                            fault.name = q.name(field);
                            fault.member = true;
                            fault.record_owner = q.name(r.item.def);
                        }
                        return fault;
                    }
                }
                continue;
            },
            .method => if (r == .item) r.item.def else return error.MethodVisibility,
            .path => |p| if (r == .item) blk: {
                if (real and q.kind(r.item.def) == .constructor) {
                    const owner = q.parent(r.item.def) orelse return error.ConstructorParent;
                    if (q.kind(owner) == .struct_ and (try q.adt(owner)).sealed and try sealed.outside(c, owner))
                        return sealed.access(c, owner, .none, .err, .write, b.expr_origins[i]);
                }
                if (p.rest.len == 0) continue;
                // What a trait's impl gives a pattern (`compared` in `check/mod.zig`) is as visible as the trait, which
                // found it.
                if (comptime @hasDecl(@TypeOf(q.*), "impl")) {
                    if (q.kind(r.item.def) == .assoc_const) {
                        const owner = q.parent(r.item.def) orelse return error.MissingAssociatedOwner;
                        if (q.kind(owner) == .impl and (try q.impl(owner)).trait != null) continue;
                    }
                }
                break :blk r.item.def;
            } else continue,
            .lit,
            .local,
            .unary,
            .binary,
            .assign,
            .assign_op,
            .assign_pat,
            .borrow,
            .cast,
            .call,
            .index,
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
            .pin_mut,
            .task_context,
            .suspend_,
            .yield_,
            .closure,
            .tuple,
            .array,
            .repeat,
            .offset_of,
            .format,
            .asm_,
            .use_temp,
            .inline_for,
            .member,
            .downcast,
            .zero_sized,
            .err,
            => continue,
        };
        if (!try @import("../visibility.zig").visible(q, def, b.owner)) {
            return .{ .origin = b.expr_origins[i], .code = .private_item };
        }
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
    if (comptime @hasDecl(@TypeOf(q.*), "attrs")) if (try @import("naked.zig").check(q, b)) |fault| return fault;
    const sig = if (owner == .fn_ or owner == .assoc_fn) try q.signature(b.owner) else null;
    // `unsafe(ptr) fn` states a duty of its callers. Its body still marks its own operations.
    const open = if (sig) |s| ts.field(s.sig, .sig, .flags).is_unsafe and !namesHazard(q, b.owner) else false;
    if (try safety(a, ts, q, b, t, if (open) .all else .{})) |fault| {
        const around = if (owner == .anon_const) try inherited(a, ts, q, b.owner) else hazard.Set{};
        if (around.empty()) return fault;
        if (try safety(a, ts, q, b, t, around)) |inside| return inside;
    }
    if (comptime @hasDecl(@TypeOf(q.*), "attrs")) {
        if (b.edition.isBlaze()) if (try @import("arms.zig").check(ts, q, b, t)) |fault| return fault;
    }
    const const_body = if (sig != null)
        try @import("../../types/solve/builtin.zig").constBody(q, b.owner)
    else
        owner == .const_ or owner == .assoc_const or owner == .anon_const or owner == .static;
    // The attribute marks a body the const evaluator replaces.
    const replaced = if (comptime @hasDecl(@TypeOf(q.*), "attrs"))
        data.hasAttribute(q, b.owner, .rustc_do_not_const_check)
    else
        false;
    if (!replaced) if (try constness(c, t, const_body)) |fault| return fault;
    if (try privacy(c, t)) |fault| return fault;
    return constantLists(c, t);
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

        pub fn kind(_: *@This(), _: ids.Def) @import("../../names/defs.zig").Kind {
            return .fn_;
        }

        pub fn signature(f: *@This(), d: ids.Def) query.Error!query.Signature {
            return f.sigs[d.index];
        }

        pub fn name(_: *@This(), _: ids.Def) ids.Symbol {
            return .empty;
        }

        pub fn parent(_: *@This(), _: ids.Def) ?ids.Def {
            return null;
        }

        pub fn impl(_: *@This(), _: ids.Def) query.Error!*const query.Impl {
            return error.Reported;
        }

        pub fn trait(_: *@This(), _: ids.Def) query.Error!*const query.Trait {
            return error.Reported;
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
    const origin: hir.Origin = .{
        .place = .{ .buffer = @fromBackingInt(0), .node = .none },
        .token = @fromBackingInt(0),
    };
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
    const label: hir.Asm = .{
        .kind = .inline_,
        .template = &.{},
        .operands = &.{.{ .label = @fromBackingInt(1) }},
        .clobber_abis = &.{},
        .options = .{},
    };
    nodes[2] = .{ .asm_ = &label };
    try t.expectEqual(typed.Code.needs_unsafe, (try safety(t.allocator, ts, &q, &b, &output, .all)).?.code);
    nodes[2] = block;
    q.sigs[0].constness = .const_;
    try t.expectEqual(typed.Code.not_const, (try run(t.allocator, ts, &q, &b, &output)).?.code);
    q.sigs[1].constness = .const_;
    q.public = false;
    try t.expectEqual(typed.Code.private_item, (try run(t.allocator, ts, &q, &b, &output)).?.code);
}
