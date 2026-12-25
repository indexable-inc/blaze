//! Binder contents are entered even for an empty binder, as in Types.make.
const std = @import("std");
const IdMap = @import("../map.zig").Map;
const ty = @import("ty.zig");
const Types = ty.Types;
const Term = ty.Term;
const Arg = ty.Arg;

pub const Error = ty.Error ||
    error{ MissingArgument, WrongArgumentSort, BinderOverflow, FoldOverflow, NotFreeVariable };

pub fn subst(ts: Types, t: Term, args: Term) Error!Term {
    var walk: Walk = .{ .ts = ts, .op = .{ .subst = args } };
    return walk.run(t);
}

/// `erase(subst(t, args))` in one walk, without the term between them.
pub fn substErase(ts: Types, t: Term, args: Term) Error!Term {
    var walk: Walk = .{ .ts = ts, .op = .{ .plain = .{ .args = args, .which = .outer } } };
    return walk.run(t);
}

/// `eraseFree(subst(t, args))` in one walk.
pub fn substEraseFree(ts: Types, t: Term, args: Term) Error!Term {
    var walk: Walk = .{ .ts = ts, .op = .{ .plain = .{ .args = args, .which = .free } } };
    return walk.run(t);
}

/// Instantiate one binder. Pass its contents, without the binder itself.
pub fn open(ts: Types, t: Term, regions: Term) Error!Term {
    var walk: Walk = .{ .ts = ts, .op = .{ .open = regions } };
    return walk.run(t);
}

pub fn shift(ts: Types, t: Term, amount: u32) Error!Term {
    if (amount == 0) return t;
    var walk: Walk = .{ .ts = ts, .op = .{ .shift = amount } };
    return walk.run(t);
}

/// What a binder inside `t` names stays: `dyn for<'a> Fn(&'a u8)` asks more than any one lifetime.
pub fn erase(ts: Types, t: Term) Error!Term {
    var walk: Walk = .{ .ts = ts, .op = .{ .erase = .outer } };
    return walk.run(t);
}

/// As `erase`, but `'static` stays: it is no lifetime of a body.
pub fn eraseVague(ts: Types, t: Term) Error!Term {
    var walk: Walk = .{ .ts = ts, .op = .{ .erase = .vague } };
    return walk.run(t);
}

/// What machine code is keyed by. A lifetime that a binder inside `t` names stays, since `TypeId` and `type_name` tell
/// `for<'a> fn(&'a u8, &'static u8)` from `for<'a> fn(&'static u8, &'a u8)`. Its number follows from where it stands.
/// A goal is no type: what its own binder names is erased, since a signature that it is compared with has none left.
pub fn forCode(ts: Types, t: Term) Error!Term {
    if (!ts.flags(t).has_region) return t;
    const op = 7;
    if (ts.kept(op, t, .no_args)) |known| return known;
    const walk: Numbered = .{ .ts = ts };
    const result = try walk.visit(switch (ts.tag(t)) {
        .is_trait,
        .is_projection,
        .outlives_ty,
        .outlives_region,
        .const_has_type,
        .each_field,
        .const_holds,
        => try mapChildren(
            ts,
            t,
            Erased{ .ts = ts },
        ),
        else => try erase(ts, t),
    });
    try ts.keep(op, t, .no_args, result);
    return result;
}

/// The signature that a call through `pointer` has: the lifetimes that its binder names are erased.
pub fn called(ts: Types, pointer: Term) Error!Term {
    return erase(ts, ts.field(pointer, .fn_ptr, .sig));
}

pub fn eraseFree(ts: Types, t: Term) Error!Term {
    var walk: Walk = .{ .ts = ts, .op = .{ .erase = .free } };
    return walk.run(t);
}

/// A goal's own `for<'a>` regions stay: `for<'a> <T as P<'a>>::S: R<'a>` relates the two.
pub fn eraseKnown(ts: Types, t: Term) Error!Term {
    var walk: Walk = .{ .ts = ts, .op = .{ .erase = .known } };
    return walk.run(t);
}

/// An impl header's `'static` meets erased regions; its parameters still bind a goal's own.
pub fn eraseStatic(ts: Types, t: Term) Error!Term {
    var walk: Walk = .{ .ts = ts, .op = .{ .erase = .static } };
    return walk.run(t);
}

/// The lifetimes of binders that a normalization works under. A placeholder of `universe` stands for
/// `levels[index]`; level 0 is the outermost binder in the term, and a binder around the term is below 0.
pub const Held = struct {
    pub const Level = struct { binder: i32, index: u32 };
    universe: u32 = 0,
    levels: std.ArrayList(Level) = .empty,

    /// `t` stands under `binders` binders. What it names of them, and of binders further out, becomes a placeholder.
    pub fn hold(self: *Held, ts: Types, t: Term, binders: u32) Error!Term {
        var walk: Walk = .{ .ts = ts, .op = .{ .hold = .{ .held = self, .binders = binders } } };
        return walk.run(t);
    }

    /// The inverse, for the whole term.
    pub fn release(self: *const Held, ts: Types, t: Term) Error!Term {
        if (self.levels.items.len == 0) return t;
        var walk: Walk = .{ .ts = ts, .op = .{ .release = self } };
        return walk.run(t);
    }

    fn placeholder(self: *Held, ts: Types, level: Level) Error!Term {
        const i = for (self.levels.items, 0..) |l, i| {
            if (std.meta.eql(l, level)) break i;
        } else blk: {
            try self.levels.append(ts.allocator(), level);
            break :blk self.levels.items.len - 1;
        };
        return ts.make(.{ .re_placeholder = .{ .universe = self.universe, .index = @intCast(i) } });
    }
};

/// Replace a free variable in all sorts without capturing escaping regions.
pub fn replaceFree(ts: Types, t: Term, from: Term, to: Arg) Error!Term {
    const sort: ty.Sort = switch (ts.tag(from)) {
        .param, .infer, .placeholder => .ty,
        .re_param, .re_infer, .re_placeholder => .region,
        .ct_param, .ct_infer => .const_,
        else => return error.NotFreeVariable,
    };
    if (sort != to.sort) return error.WrongArgumentSort;
    var walk: Walk = .{ .ts = ts, .op = .{ .replace = .{
        .from = from,
        .to = to.term(),
        .facts = ts.flags(from),
    } } };
    return walk.run(t);
}

const Erased = struct {
    ts: Types,

    pub fn visit(self: Erased, t: Term) Error!Term {
        return erase(self.ts, t);
    }
};
const Numbered = struct {
    ts: Types,

    pub fn visit(self: Numbered, t: Term) Error!Term {
        if (!self.ts.flags(t).has_region) return t;
        const inner = try mapChildren(self.ts, t, self);
        if (!Types.binds(self.ts.tag(t))) return inner;
        var order: Ordered = .{ .ts = self.ts };
        defer order.met.deinit(self.ts.allocator());
        return mapChildren(self.ts, inner, &order);
    }
};

/// Numbers the lifetimes of one binder by where they first occur in it.
pub const Ordered = struct {
    ts: Types,
    depth: u32 = 0,
    met: std.ArrayList(u32) = .empty,

    pub fn visit(self: *Ordered, t: Term) Error!Term {
        if (self.ts.flags(t).outer <= self.depth) return t;
        if (self.depth == 128) return error.FoldOverflow;
        const kind = self.ts.tag(t);
        if (kind == .re_bound) {
            const b = self.ts.get(t).re_bound;
            if (b.depth != self.depth) return t;
            const at = std.mem.findScalar(u32, self.met.items, b.index) orelse at: {
                try self.met.append(self.ts.allocator(), b.index);
                break :at self.met.items.len - 1;
            };
            return self.ts.make(.{ .re_bound = .{ .depth = b.depth, .index = @intCast(at) } });
        }
        const enters: u32 = @intFromBool(Types.binds(kind));
        self.depth += enters;
        defer self.depth -= enters;
        return mapChildren(self.ts, t, self);
    }
};

const Walk = struct {
    // A shared subterm can occur under different numbers of binders.
    const Key = packed struct(u64) { term: Term, depth: u32 };
    const Erase = enum { outer, free, known, static, vague };
    ts: Types,
    depth: u32 = 0,
    nesting: u32 = 0,
    keys: [16]Key = undefined,
    outputs: [16]Term = undefined,
    used: usize = 0,
    spill: IdMap(u64, Term) = .empty,
    op: union(enum) {
        subst: Term,
        plain: struct { args: Term, which: Erase },
        open: Term,
        shift: u32,
        erase: Erase,
        replace: struct { from: Term, to: Term, facts: ty.Flags },
        hold: struct { held: *Held, binders: u32 },
        release: *const Held,
    },

    fn relevant(self: *Walk, f: ty.Flags) bool {
        return switch (self.op) {
            .subst => f.has_param,
            .open, .shift, .hold => f.outer > self.depth,
            .release => f.has_placeholder,
            .erase => f.has_region,
            .plain => f.has_param or f.has_region,
            .replace => |r| (f.has_infer and r.facts.has_infer) or
                (f.has_param and r.facts.has_param) or
                (f.has_placeholder and r.facts.has_placeholder),
        };
    }

    fn argument(self: *Walk, list: Term, index: u32, sort: ty.Sort) Error!Term {
        return shift(self.ts, try self.given(list, index, sort), self.depth);
    }

    fn given(self: *Walk, list: Term, index: u32, sort: ty.Sort) Error!Term {
        const args = self.ts.items(list);
        if (index >= args.len) return error.MissingArgument;
        const arg = args[index];
        if (arg.sort != sort) return error.WrongArgumentSort;
        return arg.term();
    }

    /// What a region becomes, or null for what is none.
    fn erased(self: *const Walk, kind: ty.Tag, t: Term, which: Erase) ?Term {
        const goes = switch (kind) {
            .re_erased => false,
            .re_static => which != .vague,
            .re_param, .re_infer => which != .static,
            .re_placeholder => which != .known and which != .static,
            .re_bound => (which == .outer or which == .vague) and self.ts.field(t, .re_bound, .depth) >= self.depth,
            else => return null,
        };
        return if (goes) .re_erased else t;
    }

    fn run(self: *Walk, t: Term) Error!Term {
        defer self.spill.deinit(self.ts.allocator());
        // A body asks for the same few types again and again.
        const op: u4, const args: Term = switch (self.op) {
            .subst => |args| .{ 1, args },
            .erase => |which| .{ 2 + @as(u4, @backingInt(which)), .no_args },
            .plain => |p| .{ if (p.which == .free) 8 else 9, p.args },
            .open, .shift, .replace, .hold, .release => return self.visit(t),
        };
        if (!self.relevant(self.ts.flags(t))) return t;
        // One look at the arguments is as cheap.
        if (Types.parts(self.ts.tag(t)) == 0 and self.ts.tag(t) != .list) return self.visit(t);
        if (self.ts.kept(op, t, args)) |known| return known;
        const result = try self.visit(t);
        try self.ts.keep(op, t, args, result);
        return result;
    }

    pub fn visit(self: *Walk, t: Term) Error!Term {
        if (!self.relevant(self.ts.flags(t))) return t;
        if (self.nesting == ty.nesting_limit) return error.FoldOverflow;
        self.nesting += 1;
        defer self.nesting -= 1;
        const kind = self.ts.tag(t);
        switch (self.op) {
            .subst => |args| switch (kind) {
                .param => return self.argument(args, self.ts.field(t, .param, .index), .ty),
                .re_param => return self.argument(args, self.ts.field(t, .re_param, .index), .region),
                .ct_param => return self.argument(args, self.ts.field(t, .ct_param, .index), .const_),
                else => {},
            },
            .shift => |amount| if (kind == .re_bound) {
                const b = self.ts.get(t).re_bound;
                // The summary stores depth + 1 in a u14.
                if (amount >= std.math.maxInt(u14) - b.depth) return error.BinderOverflow;
                return self.ts.make(.{ .re_bound = .{ .depth = b.depth + amount, .index = b.index } });
            },
            .open => |args| if (kind == .re_bound) {
                const b = self.ts.get(t).re_bound;
                if (b.depth == self.depth) return self.argument(args, b.index, .region);
                return self.ts.make(.{ .re_bound = .{ .depth = b.depth - 1, .index = b.index } });
            },
            .plain => |p| {
                const arg = switch (kind) {
                    .param => try self.given(p.args, self.ts.field(t, .param, .index), .ty),
                    .re_param => try self.given(p.args, self.ts.field(t, .re_param, .index), .region),
                    .ct_param => try self.given(p.args, self.ts.field(t, .ct_param, .index), .const_),
                    else => null,
                };
                // Erased where it stood, before the binders around `t`.
                if (arg) |x| {
                    return shift(
                        self.ts,
                        if (p.which == .free) try eraseFree(self.ts, x) else try erase(self.ts, x),
                        self.depth,
                    );
                }
                if (self.erased(kind, t, p.which)) |x| return x;
            },
            .erase => |which| if (self.erased(kind, t, which)) |x| return x,
            .replace => |r| if (t == r.from) return shift(self.ts, r.to, self.depth),
            .hold => |h| if (kind == .re_bound) {
                const b = self.ts.get(t).re_bound;
                return h.held.placeholder(self.ts, .{
                    .binder = @as(i32, @intCast(h.binders + self.depth)) - 1 - @as(i32, @intCast(b.depth)),
                    .index = b.index,
                });
            },
            .release => |held| if (kind == .re_placeholder and
                self.ts.field(t, .re_placeholder, .universe) == held.universe)
            {
                const level = held.levels.items[self.ts.field(t, .re_placeholder, .index)];
                return self.ts.make(.{ .re_bound = .{
                    .depth = @intCast(@as(i32, @intCast(self.depth)) - 1 - level.binder),
                    .index = level.index,
                } });
            },
        }
        const enters: u32 = @intFromBool(Types.binds(kind));
        const key: Key = .{ .term = t, .depth = self.depth };
        for (self.keys[0..self.used], 0..) |k, i| {
            if (k == key) return self.outputs[i];
        }
        if (self.spill.get(@bitCast(key))) |value| return value;
        self.depth += enters;
        defer self.depth -= enters;
        const result = try mapChildren(self.ts, t, self);
        if (self.used < self.keys.len) {
            self.keys[self.used] = key;
            self.outputs[self.used] = result;
            self.used += 1;
        } else try self.spill.put(self.ts.allocator(), @bitCast(key), result);
        return result;
    }
};

fn Result(comptime C: type) type {
    const R = @TypeOf(@as(C, undefined).visit(@as(Term, undefined)));
    return (ty.Error || @typeInfo(R).error_union.error_set)!Term;
}

fn skips(ctx: anytype, t: Term) bool {
    const C = @TypeOf(ctx);
    return if (comptime @hasDecl(if (@typeInfo(C) == .pointer) std.meta.Child(C) else C, "skips"))
        ctx.skips(t)
    else
        false;
}

/// The visitor controls recursion. An unchanged subtree never enters the interner.
/// A part that its `skips` accepts stays as it is, without a visit.
pub fn mapChildren(ts: Types, t: Term, ctx: anytype) Result(@TypeOf(ctx)) {
    const w = ts.words(t);
    const kind = ty.tagOf(w[0]);
    if (kind == .list) return mapList(ts, t, @ptrCast(w[1..]), ctx);
    var left = Types.parts(kind);
    var out: [8]u32 = undefined;
    var changed = false;
    while (left != 0) : (left &= left - 1) {
        const at = @ctz(left);
        const old = w[at];
        if (skips(ctx, @fromBackingInt(old & ty.id_bits))) continue;
        const new = @backingInt(try ctx.visit(@as(Term, @fromBackingInt(old & ty.id_bits))));
        if (new == old & ty.id_bits) continue;
        if (!changed) @memcpy(out[0..w.len], w);
        changed = true;
        out[at] = old & ~ty.id_bits | new;
    }
    return if (changed) ts.remade(out[0..w.len]) else t;
}

fn mapList(ts: Types, t: Term, args: []const Arg, ctx: anytype) Result(@TypeOf(ctx)) {
    var buf: [32]Arg = undefined;
    var out: ?[]Arg = null;
    const a = ts.allocator();
    defer if (out) |items| {
        if (items.len > buf.len) a.free(items);
    };
    for (args, 0..) |arg, i| {
        const new = if (skips(ctx, arg.term())) arg.term() else try ctx.visit(arg.term());
        if (out == null) {
            if (new == arg.term()) continue;
            out = if (args.len <= buf.len) buf[0..args.len] else try a.alloc(Arg, args.len);
            @memcpy(out.?[0..i], args[0..i]);
        }
        out.?[i] = .of(arg.sort, new);
    }
    return if (out) |items| ts.list(items) else t;
}

test "rust.types folds distinguish local, escaping and substituted regions" {
    const t = std.testing;
    const global = try t.allocator.create(ty.Global);
    defer t.allocator.destroy(global);
    try global.init(t.allocator);
    defer global.deinit();
    const local = try t.allocator.create(Types.Local);
    defer t.allocator.destroy(local);
    try local.init(t.allocator);
    defer local.deinit();
    const ts: Types = .{ .global = global, .local = local };

    const p = try ts.make(.{ .re_param = .{ .index = 0, .name = .empty } });
    const r = try ts.make(.{ .re_infer = .{ .id = 0 } });
    const bound = try ts.make(.{ .re_bound = .{ .depth = 0, .index = 0 } });
    const outer = try ts.make(.{ .re_bound = .{ .depth = 1, .index = 0 } });
    const farther = try ts.make(.{ .re_bound = .{ .depth = 2, .index = 0 } });
    const under = struct {
        fn pred(types: Types, a: Term, b: Term) !Term {
            return types.make(.{ .outlives_region = .{ .regions = 1, .a = a, .b = b } });
        }
    }.pred;

    const binds = try under(ts, bound, p);
    const escaped = try under(ts, bound, outer);
    const shifted = try under(ts, bound, farther);
    const regions = try ts.list(&.{.of(.region, bound)});
    try t.expectEqual(escaped, try subst(ts, binds, regions));
    try t.expectEqual(escaped, try replaceFree(ts, binds, p, .of(.region, bound)));
    try t.expectEqual(shifted, try shift(ts, escaped, 1));
    try t.expectEqual(escaped, try open(ts, shifted, .no_args));
    try t.expectEqual(escaped, try open(ts, escaped, regions));
    try t.expectEqual(binds, try shift(ts, binds, std.math.maxInt(u32)));
    try t.expectError(error.BinderOverflow, shift(ts, escaped, std.math.maxInt(u32)));
    try t.expectError(error.MissingArgument, open(ts, escaped, .no_args));
    try t.expectError(error.NotFreeVariable, replaceFree(ts, binds, bound, .of(.region, r)));

    const instantiated = try open(ts, escaped, try ts.list(&.{.of(.region, r)}));
    try t.expect(instantiated.isLocal());
    try t.expectEqual(try under(ts, bound, r), instantiated);
    try t.expectEqual(try under(ts, bound, .re_erased), try eraseFree(ts, instantiated));
    try t.expectEqual(try under(ts, bound, .re_erased), try erase(ts, escaped));
    try t.expectEqual(try under(ts, .re_erased, .re_erased), try forCode(ts, instantiated));
    try t.expectEqual(binds, try replaceFree(ts, instantiated, r, .of(.region, p)));

    // One walk gives what the two give, whatever stands for the parameter.
    const q = try ts.make(.{ .param = .{ .index = 1, .name = .empty } });
    const own = try ts.make(.{ .fn_ptr = .{
        .regions = 1,
        .sig = try ts.make(.{ .sig = .{
            .tys = try ts.list(&.{
                .of(.ty, try ts.make(.{ .ref = .{ .region = bound, .ty = .bool, .mutability = .not } })),
                .of(.ty, .unit),
            }),
            .flags = .{},
            .abi = .empty,
        } }),
    } });
    const both = try ts.make(.{ .outlives_ty = .{
        .regions = 1,
        .ty = try ts.make(.{ .ref = .{ .region = p, .ty = q, .mutability = .not } }),
        .region = outer,
    } });
    for ([_]Term{ p, r, bound, outer, .re_static, .re_erased }) |region| {
        for ([_]Term{
            q,
            own,
            .bool,
            try ts.make(.{ .ref = .{ .region = bound, .ty = own, .mutability = .not } }),
        }) |held| {
            const args = try ts.list(&.{ .of(.region, region), .of(.ty, held) });
            for ([_]Term{ both, binds, escaped, p, q, own }) |in| {
                try t.expectEqual(try erase(ts, try subst(ts, in, args)), try substErase(ts, in, args));
                try t.expectEqual(try eraseFree(ts, try subst(ts, in, args)), try substEraseFree(ts, in, args));
            }
        }
    }
}

test "rust.types substitution checks sorts, traverses projection outputs and handles wide lists" {
    const t = std.testing;
    const global = try t.allocator.create(ty.Global);
    defer t.allocator.destroy(global);
    try global.init(t.allocator);
    defer global.deinit();
    const ts: Types = .{ .global = global };

    const p = try ts.make(.{ .param = .{ .index = 0, .name = .empty } });
    const n = try ts.make(.{ .ct_param = .{ .index = 1, .name = .empty } });
    const value = try ts.make(.{ .ct_int = .{ .ty = .usize, .w0 = 12, .w1 = 0, .w2 = 0, .w3 = 0 } });
    const args = try ts.list(&.{ .of(.ty, .bool), .of(.const_, value) });
    const wrong = try ts.list(&.{ .of(.const_, value), .of(.ty, .bool) });
    const arr = try ts.make(.{ .array = .{ .elem = p, .len = n } });
    const expected = try ts.make(.{ .array = .{ .elem = .bool, .len = value } });
    const projection = try ts.make(.{ .is_projection = .{
        .regions = 0,
        .def = .fromRaw(1),
        .args = try ts.list(&.{.of(.ty, p)}),
        .term = .of(.ty, arr),
    } });
    const got = ts.get(try subst(ts, projection, args)).is_projection;
    const block = try ts.make(.{ .ct_unevaluated = .{
        .def = .fromRaw(2),
        .args = try ts.list(&.{ .of(.ty, p), .of(.const_, n) }),
    } });
    const clause = try ts.make(.{ .const_holds = .{ .value = block } });
    const applied = ts.get(try subst(ts, clause, args)).const_holds.value;
    try t.expectEqual(args, ts.get(applied).ct_unevaluated.args);
    try t.expectEqual(Term.bool, ts.items(got.args)[0].term());
    try t.expectEqual(Arg.of(.ty, expected), got.term);
    try t.expectError(error.WrongArgumentSort, subst(ts, arr, wrong));
    try t.expectError(error.MissingArgument, subst(ts, projection, .no_args));
    try t.expectEqual(expected, try subst(ts, expected, .no_args));

    var many: [128]Arg = @splat(.of(.ty, expected));
    const concrete = try ts.list(&many);
    for ([_]usize{ 0, 31, 32, 63, 127 }) |i| {
        many[i] = .of(.ty, arr);
        const input = try ts.list(&many);
        try t.expectEqual(concrete, try subst(ts, input, args));
        many[i] = .of(.ty, expected);
    }
}

test "rust.types folding shared terms uses the binder depth in the key" {
    const t = std.testing;
    const global = try t.allocator.create(ty.Global);
    defer t.allocator.destroy(global);
    try global.init(t.allocator);
    defer global.deinit();
    const ts: Types = .{ .global = global };
    const p = try ts.make(.{ .re_param = .{ .index = 0, .name = .empty } });
    const bound = try ts.make(.{ .re_bound = .{ .depth = 0, .index = 0 } });
    const ref = try ts.make(.{ .ref = .{ .region = p, .ty = .unit, .mutability = .not } });
    const sig = try ts.make(.{ .sig = .{ .tys = try ts.list(&.{.of(.ty, ref)}), .flags = .{}, .abi = .empty } });
    const ptr = try ts.make(.{ .fn_ptr = .{ .regions = 1, .sig = sig } });
    var pair = try ts.list(&.{ .of(.ty, ref), .of(.ty, ptr) });
    for (0..32) |_| {
        const tuple = try ts.make(.{ .tuple = .{ .elems = pair } });
        pair = try ts.list(&.{ .of(.ty, tuple), .of(.ty, tuple) });
    }
    var result = try subst(ts, pair, try ts.list(&.{.of(.region, bound)}));
    for (0..32) |_| result = ts.field(ts.items(result)[0].term(), .tuple, .elems);
    const items = ts.items(result);
    try t.expectEqual(bound, ts.field(items[0].term(), .ref, .region));
    const nested = ts.field(ts.field(items[1].term(), .fn_ptr, .sig), .sig, .tys);
    try t.expectEqual(try shift(ts, bound, 1), ts.field(ts.items(nested)[0].term(), .ref, .region));
}
