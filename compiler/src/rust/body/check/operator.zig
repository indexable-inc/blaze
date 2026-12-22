//! Desugar only after checking operand types. A numeric inference variable
//! must stay numeric until fallback, even with no language items in scope.
const std = @import("std");
const ty = @import("../../types/ty.zig");
const h = @import("../hir.zig");
const L = @import("../../types/query.zig").LangItem;
const calls = @import("calls.zig");
const scope = @import("scope.zig");
const ops = @import("ops.zig");
const T = ty.Term;
const E = h.Expr;
const eq = @import("../../types/relate.zig").eq;

const Pair = struct { regular: L, assign: L };
const pairs = std.enums.directEnumArrayDefault(h.Op, ?Pair, null, 0, .{
    .eq = null,
    .ne = null,
    .lt = null,
    .le = null,
    .gt = null,
    .ge = null,
    .and_ = null,
    .or_ = null,
    .add = .{ .regular = .add, .assign = .add_assign },
    .sub = .{ .regular = .sub, .assign = .sub_assign },
    .mul = .{ .regular = .mul, .assign = .mul_assign },
    .div = .{ .regular = .div, .assign = .div_assign },
    .rem = .{ .regular = .rem, .assign = .rem_assign },
    .bit_and = .{ .regular = .bitand, .assign = .bitand_assign },
    .bit_or = .{ .regular = .bitor, .assign = .bitor_assign },
    .bit_xor = .{ .regular = .bitxor, .assign = .bitxor_assign },
    .shl = .{ .regular = .shl, .assign = .shl_assign },
    .shr = .{ .regular = .shr, .assign = .shr_assign },
});

const Operand = struct {
    at: E,
    ty: T,
    /// The operand's own type, when a `with` scope gave it a witness.
    own: ?T = null,

    fn wrap(x: *Operand, c: anytype, t: T) !void {
        if (t == try c.table.resolve(x.ty)) return;
        x.own = x.ty;
        x.ty = t;
    }
};
const Borrow = enum { value, shared, mutable };
pub const Operator = struct {
    trait: L,
    method: ?[]const u8 = null,
    lhs: Borrow = .value,
    rhs: Borrow = .value,
    project: bool = false,
};

/// `&&` and `||` have no trait.
pub fn of(op: h.Op, assign: bool) Operator {
    return switch (op) {
        .and_, .or_ => unreachable,
        .eq, .ne, .lt, .le, .gt, .ge => .{
            .trait = if (op == .eq or op == .ne) .eq else .partial_ord,
            .method = @tagName(op),
            .lhs = .shared,
            .rhs = .shared,
        },
        else => blk: {
            const pair = pairs[@backingInt(op)].?;
            break :blk .{ .trait = if (assign) pair.assign else pair.regular, .lhs = if (assign) .mutable else .value };
        },
    };
}

pub fn traitOf(q: anytype, item: L) ?@import("../../ids.zig").Def {
    return switch (item) {
        inline .add, .sub, .mul, .div, .rem, .bitand, .bitor, .bitxor, .shl, .shr, .add_assign, .sub_assign, .mul_assign, .div_assign, .rem_assign, .bitand_assign, .bitor_assign, .bitxor_assign, .shl_assign, .shr_assign, .eq, .partial_ord, .index, .index_mut, .neg, .not, .deref, .deref_mut => |tag| q.lang(tag),
        else => null,
    };
}

/// The type the right side coerces to, when one impl can apply to the left side.
/// `&K: PartialOrd<_>` leaves only another reference, so `&k <= p` takes `p: &mut K`.
pub fn wanted(c: anytype, left: T, op: h.Op, assign: bool) !?T {
    if (comptime !@hasField(@TypeOf(c.q.*), "db")) return null;
    if (c.scopes.now != null) return null;
    switch (c.ts.tag(left)) {
        .adt, .ref, .tuple, .array, .slice => {},
        else => return null,
    }
    const d = traitOf(c.q, of(op, assign).trait) orelse return null;
    const right = try c.table.fresh(.ty, .general);
    const args = try c.ts.list(&.{ .of(.ty, left), .of(.ty, right) });
    const goal = try c.ts.make(.{ .is_trait = .{ .trait = d, .args = args, .regions = 0, .constness = .not, .polarity = .positive } });
    var s = solver.Solver(@TypeOf(c.q)).init(c.q, &c.table, c.cache, try calls.environment(c));
    var goals: std.ArrayList(T) = .empty;
    defer goals.deinit(c.a);
    // `apply` states the goal again, with what it owes.
    const mark = c.table.owed.items.len;
    defer c.table.owed.shrinkRetainingCapacity(mark);
    _ = try s.expand(goal, &goals) orelse return null;
    return c.table.shallow(right);
}

pub fn binary(c: anytype, e: E, x: anytype, left: T, right: T, comptime assign: bool) anyerror!T {
    const op = of(x.op, assign);
    return apply(c, e, op, .{ .at = x.lhs, .ty = left }, .{ .at = x.rhs, .ty = right });
}

pub fn mutating(c: anytype, e: E) bool {
    var i = c.depth - 1;
    var child = e;
    while (i != 0) {
        i -= 1;
        const parent = c.stack[i];
        switch (c.b.exprs[@backingInt(parent)]) {
            inline .assign, .assign_op => |x| return x.lhs == child,
            .borrow => |x| return x.mutability == .mut,
            .field => {},
            inline .index, .member => |x| if (x.value != child) return false,
            .unary => |x| if (x.op != .deref) return false,
            else => return false,
        }
        child = parent;
    }
    return false;
}

pub fn unary(c: anytype, e: E, x: @FieldType(h.Node, "unary"), value: T) anyerror!T {
    const op: Operator = switch (x.op) {
        .neg => .{ .trait = .neg },
        .not => .{ .trait = .not },
        .deref => if (mutating(c, e)) .{ .trait = .deref_mut, .lhs = .mutable, .project = true } else .{ .trait = .deref, .lhs = .shared, .project = true },
    };
    return apply(c, e, op, .{ .at = x.value, .ty = value }, null);
}

pub fn index(c: anytype, e: E, x: @FieldType(h.Node, "index"), base: T, written: T) anyerror!T {
    const mark = c.table.owed.items.len;
    defer calls.place(c, mark, e);
    // A loop variable has its type only after the iterator is solved.
    const idx = try calls.known(c, written);
    var current = base;
    const mut = mutating(c, e);
    for (0..64) |_| {
        current = try calls.known(c, current);
        const k = c.ts.get(current);
        if (k == .array or k == .slice) {
            if (idx == T.usize or (c.ts.tag(idx) == .infer and c.ts.get(idx).infer.kind == .int)) {
                _ = try ops.coerce(c, x.index, idx, .usize);
                return if (k == .array) k.array.elem else k.slice.elem;
            }
            break;
        }
        if (k == .ref) {
            current = c.table.shallow(k.ref.ty);
            try c.adjust(x.value, .{ .deref = null }, current);
            continue;
        }
        if (k != .adt and k != .param and k != .dynamic) break;
        if (comptime @hasField(@TypeOf(c.q.*), "db")) if (!c.q.db.indexed) return error.MissingImplIndex;
        var s = solver.Solver(@TypeOf(c.q)).init(c.q, &c.table, c.cache, try calls.environment(c));
        // An index implementation on the wrapper takes precedence over
        // dereferencing it. Probe the shared operation before requiring mutation.
        if (c.q.lang(.index)) |tr| {
            const args = try c.ts.list(&.{ .of(.ty, current), .of(.ty, idx) });
            const goal = try c.ts.make(.{ .is_trait = .{ .trait = tr, .args = args, .regions = 0, .constness = .not, .polarity = .positive } });
            switch ((try s.prove(goal)).status) {
                .yes => break,
                .ambiguous => {
                    var candidates = c.q.implsOf(tr, .of(c.ts, current));
                    if (k != .adt or candidates.next() != null) break;
                    for (c.ts.items(s.env)) |arg| {
                        const pred = c.ts.get(arg.term());
                        if (pred == .is_trait and pred.is_trait.trait == tr) return error.AmbiguousIndex;
                    }
                },
                .no => {},
                .overflow => return error.IndexObligationOverflow,
            }
        }
        const next = try deref(c, &s, current) orelse break;
        if (mut) try mutable(c, e, current);
        try step(c, x.value, mutability(if (mut) .mutable else .shared), current, next);
        current = next;
    } else return error.IndexDerefDepth;
    const op: Operator = if (mut) .{ .trait = .index_mut, .lhs = .mutable, .project = true } else .{ .trait = .index, .lhs = .shared, .project = true };
    return apply(c, e, op, .{ .at = x.value, .ty = current }, .{ .at = x.index, .ty = idx });
}

fn mutability(mode: Borrow) ty.Mutability {
    return if (mode == .mutable) .mut else .not;
}

fn argument(c: anytype, input: Operand, expected: T, mode: Borrow) !void {
    const actual = if (mode == .value) input.ty else try ops.reference(c.ts, input.ty, mutability(mode));
    if (!try eq(&c.table, actual, expected)) return c.fault(input.at, .mismatched_types, actual, expected);
}

/// An operator whose operands inference had not decided when it was checked.
pub const Use = struct {
    at: E,
    op: Operator,
    lhs: Operand,
    rhs: ?Operand,

    fn borrow(u: Use, c: anytype) !void {
        const operands = [_]struct { ?Operand, Borrow }{ .{ u.lhs, u.op.lhs }, .{ u.rhs, u.op.rhs } };
        for (operands) |entry| {
            const mode = entry[1];
            const input = entry[0] orelse continue;
            if (mode == .value) {
                if (input.own) |own| try scope.receive(c, input.at, own, input.ty);
                continue;
            }
            const m = mutability(mode);
            try c.adjust(input.at, .{ .borrow = .{ .mutability = m, .two_phase = mode == .mutable and !u.op.project } }, try ops.reference(c.ts, input.own orelse input.ty, m));
            if (input.own) |own| try scope.receive(c, input.at, try ops.reference(c.ts, own, m), try ops.reference(c.ts, input.ty, m));
        }
    }
};

fn open(c: anytype, t: T) bool {
    const k = c.ts.get(c.table.shallow(t));
    return k == .infer and k.infer.kind == .general;
}

/// The goals of a deferred operator hold by now, for primitive operands through
/// the impls that forward to the built-in meaning. Those take that meaning.
pub fn decide(c: anytype) !void {
    for (c.operators.items) |u| {
        const primitive = ops.class(c.ts, c.table.shallow(u.lhs.ty)) != .other and
            (u.rhs == null or ops.class(c.ts, c.table.shallow(u.rhs.?.ty)) != .other);
        if (primitive) c.resolution[@backingInt(u.at)] = .builtin else try u.borrow(c);
    }
}

fn apply(c: anytype, e: E, op: Operator, left: Operand, right: ?Operand) anyerror!T {
    const d = traitOf(c.q, op.trait) orelse return error.MissingOperatorTrait;
    const name = op.method orelse @tagName(op.trait);
    const item = for ((try c.q.trait(d)).items) |candidate| {
        if (c.q.kind(candidate) == .assoc_fn and std.mem.eql(u8, c.q.text(c.q.name(candidate)), name)) break candidate;
    } else return error.OperatorMethod;
    const own = try c.ts.list(if (right) |r| &.{ ty.Arg.of(.ty, left.ty), ty.Arg.of(.ty, r.ty) } else &.{ty.Arg.of(.ty, left.ty)});
    const args = try scope.arguments(c, e, d, d, item, own);
    var lhs = left;
    var rhs = right;
    if (args != own) {
        const all = c.ts.items(args);
        try lhs.wrap(c, all[0].term());
        if (rhs) |*r| try r.wrap(c, all[1].term());
    }
    if ((try c.q.generics(item)).count() != c.ts.items(args).len) return error.OperatorGenerics;
    try @import("associated.zig").traitBound(c, e, d, args);
    try calls.bounds(c, e, d, args);
    try calls.bounds(c, e, item, args);
    const sig = try calls.deferProjections(c, e, try calls.signature(c, item, args));
    const terms = c.ts.items(c.ts.get(sig).sig.tys);
    if (terms.len != c.ts.items(args).len + 1) return error.OperatorArity;
    try argument(c, lhs, terms[0].term(), op.lhs);
    if (rhs) |r| try argument(c, r, terms[1].term(), op.rhs);
    const use: Use = .{ .at = e, .op = op, .lhs = lhs, .rhs = rhs };
    if (open(c, lhs.ty) or (rhs != null and open(c, rhs.?.ty))) try c.operators.append(c.a, use) else try use.borrow(c);
    c.resolution[@backingInt(e)] = .{ .item = .{ .def = item, .args = args } };
    const out = terms[terms.len - 1].term();
    if (!op.project) return out;
    const k = c.ts.get(out);
    if (k != .ref) return error.OperatorResult;
    return k.ref.ty;
}

test "rust.body operator dispatch records method, output projection and implicit loans" {
    const rust = @import("../../mod.zig");
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(@import("../../symbols.zig").Symbols);
    try symbols.init(a);
    const ts: ty.Types = .{ .global = try a.create(ty.Global), .local = try a.create(ty.Types.Local) };
    try ts.global.init(a);
    try ts.local.?.init(a);
    const fixture = struct {
        fn read(_: std.mem.Allocator, _: []const u8) anyerror![]const u8 {
            return
            \\#[lang="sized"] trait S {}
            \\#[lang="add"] trait A<R> { type Value; fn add(self, r:R)->Self::Value; }
            \\#[lang="add_assign"] trait B<R> { fn add_assign(&mut self, r:R); }
            \\#[lang="index"] trait C<R> { type Elem; fn index(&self, i:R)->&Self::Elem; }
            \\struct V(u32);
            \\impl A<u32> for V { type Value=u32; fn add(self,r:u32)->u32 {self.0+r} }
            \\impl B<u32> for V { fn add_assign(&mut self,r:u32) {self.0+=r;} }
            \\impl C<u32> for V { type Elem=u32; fn index(&self,i:u32)->&u32 {&self.0} }
            \\fn f(mut x:V)->u32 {x+=1u32; let y=x[0u32]; x+y}
            ;
        }
    };
    const names = try rust.names.build(a, .{ .symbols = symbols, .id = @fromBackingInt(0), .name = "sample", .file = "lib.rs", .read = fixture.read, .edition = .rust2024 });
    try t.expectEqual(0, names.faults().len);
    var db = try rust.items.Database(rust.names.Crate).init(a, symbols, ts.global, &.{&names}, &.{names.rows.len}, 1);
    var q = db.worker(a, 0);
    errdefer for (q.faults.items) |fault| std.debug.print("{s}\n", .{fault.reason});
    try q.buildIndex();
    for (db.definitions) |d| {
        if (q.kind(d) != .fn_) continue;
        const b = try @import("../lower/mod.zig").lower(a, &names, d, symbols);
        const result = try @import("mod.zig").check(a, ts, &q, &b, .rust2024);
        for (result.faults) |fault| std.debug.print("{t}\n", .{fault.code});
        try t.expectEqual(0, result.faults.len);
        var methods: usize = 0;
        for (result.resolution) |r| if (r == .item) {
            methods += 1;
        };
        try t.expectEqual(3, methods);
        try t.expectEqual(2, result.adjusts.len);
        try t.expect(result.adjusts[0].kind.borrow.two_phase);
        try t.expect(!result.adjusts[1].kind.borrow.two_phase);
        return;
    }
    return error.NoOperatorBody;
}

pub fn deref(c: anytype, s: anytype, base: T) anyerror!?T {
    // Without the trait nothing can overload `*`.
    const tr = c.q.lang(.deref) orelse return null;
    if (c.ts.tag(base) == .adt and !try @import("associated.zig").headed(c, s.env, tr, base)) return null;
    const target = c.q.lang(.deref_target) orelse return error.MissingDerefTarget;
    const next = try c.table.fresh(.ty, .general);
    const args = try c.ts.list(&.{.of(.ty, base)});
    const goal = try c.ts.make(.{ .is_projection = .{ .regions = 0, .def = target, .args = args, .term = .of(.ty, next) } });
    switch ((try s.prove(goal)).status) {
        .yes => return c.table.shallow(next),
        .no => return null,
        // The fresh output keeps a projection local even for a concrete
        // non-dereferenceable type. Ask about the input alone before stalling.
        .ambiguous => switch ((try s.require(tr, base)).status) {
            .no => return null,
            .yes, .ambiguous => {
                // What `Cow<?B>` derefs to follows from its only impl. Whether that applies is the step's goal.
                if (comptime !@hasField(@TypeOf(c.q.*), "db")) return error.AmbiguousDerefTarget;
                var goals: std.ArrayList(T) = .empty;
                defer goals.deinit(c.a);
                var to = (try s.expand(goal, &goals) orelse return error.AmbiguousDerefTarget).value.?;
                if ((try s.normalize(&to)).status != .yes or !try eq(&c.table, next, to)) return error.AmbiguousDerefTarget;
                return c.table.shallow(next);
            },
            .overflow => return error.MethodDerefDepth,
        },
        .overflow => return error.MethodDerefDepth,
    }
}

/// Takes an overloaded deref. A type that inference had not decided must still turn out to have it.
pub fn step(c: anytype, e: E, m: ty.Mutability, from: T, to: T) !void {
    try c.adjust(e, .{ .deref = m }, to);
    if (from.isLocal()) if (c.q.lang(.deref)) |tr| try @import("associated.zig").traitBound(c, e, tr, try c.ts.list(&.{.of(.ty, from)}));
}

pub fn mutable(c: anytype, e: E, base: T) !void {
    const tr = c.q.lang(.deref_mut) orelse return error.MissingMutableDeref;
    const args = try c.ts.list(&.{.of(.ty, base)});
    try @import("associated.zig").traitBound(c, e, tr, args);
}

// A candidate may require mutable access at the end of a chain. Earlier
// probes must not require mutable deref until the winning receiver is known.
pub fn makeMutable(c: anytype, e: E, initial: T, start: usize) !void {
    if (comptime !@hasField(@TypeOf(c.*), "changes")) return error.MutableTraitAutoderef;
    var base = initial;
    for (c.changes.items[start..]) |*change| {
        if (change.expr != e or change.adjustment.kind != .deref) return error.MethodAdjustmentOrder;
        if (change.adjustment.kind.deref != null) {
            try mutable(c, e, base);
            change.adjustment.kind.deref = .mut;
        }
        base = change.adjustment.target;
    }
}

const solver = @import("../../types/solve/root.zig");

pub fn field(c: anytype, e: E, x: @FieldType(h.Node, "field"), initial: T) anyerror!T {
    const mark = c.table.owed.items.len;
    defer calls.place(c, mark, e);
    var base = initial;
    const mut = mutating(c, e);
    for (0..64) |_| {
        base = try calls.known(c, base);
        switch (c.ts.get(base)) {
            .tuple => |tuple| {
                const text = c.q.text(x.name);
                if (text.len > 1 and text[0] == '0') return c.fault(e, .no_field, base, .err);
                for (text) |ch| if (!std.ascii.isDigit(ch)) return c.fault(e, .no_field, base, .err);
                const i = std.fmt.parseUnsigned(u32, text, 10) catch return c.fault(e, .no_field, base, .err);
                const elems = c.ts.items(tuple.elems);
                if (i >= elems.len) return c.fault(e, .no_field, base, .err);
                c.resolution[@backingInt(e)] = .{ .field = i };
                return elems[i].term();
            },
            .adt => {
                if (try @import("mod.zig").project(c, e, base, x.name)) |value| return value;
            },
            .ref => |r| {
                base = c.table.shallow(r.ty);
                try c.adjust(x.value, .{ .deref = null }, base);
                continue;
            },
            .param, .dynamic => {},
            .infer => return error.InferredFieldReceiver,
            else => return c.fault(e, .no_field, base, .err),
        }
        var s = solver.Solver(@TypeOf(c.q)).init(c.q, &c.table, c.cache, try calls.environment(c));
        const next = try deref(c, &s, base) orelse return c.fault(e, .no_field, base, .err);
        if (mut) try mutable(c, e, base);
        try step(c, x.value, mutability(if (mut) .mutable else .shared), base, next);
        base = next;
    }
    return error.FieldDerefDepth;
}

/// Whether dereferencing `from` arrives at what the shared reference `to` points at.
pub fn reaches(c: anytype, from: T, to: T) anyerror!bool {
    const dest = c.ts.get(to);
    if (dest != .ref or dest.ref.mutability == .mut or c.ts.tag(from) != .ref) return false;
    const target = c.table.shallow(dest.ref.ty);
    if (c.ts.tag(target) == .infer) return false;
    var s = solver.Solver(@TypeOf(c.q)).init(c.q, &c.table, c.cache, try calls.environment(c));
    var base = from;
    for (0..64) |_| {
        base = switch (c.ts.get(base)) {
            .ref => |r| c.table.shallow(r.ty),
            .adt, .param, .dynamic => try deref(c, &s, base) orelse return false,
            else => return false,
        };
        if (c.ts.tag(base) == .infer) return false;
        if (try eq(&c.table, base, target)) return true;
    }
    return error.CoercionDepth;
}

pub fn coerceReference(c: anytype, e: E, from: T, to: T) anyerror!T {
    const dest = c.ts.get(to).ref;
    var base = from;
    var s = solver.Solver(@TypeOf(c.q)).init(c.q, &c.table, c.cache, try calls.environment(c));
    for (0..64) |_| {
        switch (c.ts.get(base)) {
            .ref => |r| {
                if (dest.mutability == .mut and r.mutability != .mut) break;
                base = c.table.shallow(r.ty);
                try c.adjust(e, .{ .deref = null }, base);
            },
            .adt, .param, .dynamic => {
                const next = try deref(c, &s, base) orelse break;
                if (dest.mutability == .mut) try mutable(c, e, base);
                try step(c, e, dest.mutability, base, next);
                base = next;
            },
            else => break,
        }
        if (try eq(&c.table, base, dest.ty)) {
            try c.adjust(e, .{ .borrow = .{ .mutability = dest.mutability, .two_phase = false } }, to);
            return to;
        }
    } else return error.CoercionDepth;
    return c.fault(e, .mismatched_types, from, to);
}
