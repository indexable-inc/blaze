//! A body checks an `inline for` once. The type of its binding and the type of
//! `x.[f]` are two parameters of the body, numbered after the owner's own. A
//! goal that no bound proves for them must hold for every member.
const std = @import("std");
const ty = @import("ty.zig");
const fold = @import("fold.zig");
const ids = @import("../ids.zig");
const Origin = @import("../names/defs.zig").Origin;
const query = @import("query.zig");
const solver = @import("solve/root.zig");
const T = ty.Term;

pub fn domainOf(ts: ty.Types, q: anytype, container: T, variants: bool) !T {
    const def = (if (variants) q.lang(.blaze_variants) else q.lang(.blaze_fields)) orelse
        return error.MissingMemberDomain;
    const list = [_]ty.Arg{ .of(.ty, container), .of(.ty, T.unit) };
    return ts.make(.{ .adt = .{ .def = def, .args = try ts.list(list[0..@as(usize, if (variants) 1 else 2)]) } });
}

pub const Unroll = struct {
    /// fields_of(value) evaluates a shared borrow once. A bare borrow
    /// instead dispatches on an enum's active variant.
    from_value: bool = false,
    /// Counts the unrolled loops of the body.
    index: u32,
    pat: ids.Pat,
    domain: ids.Expr,
    body: ids.Expr,
    /// Everything `pat` and `body` own lies between these two in each column.
    first: Mark,
    last: Mark,
    pub const Mark = struct { expr: u32, pat: u32, local: u32 };

    pub fn borrowedDomain(x: *const Unroll, ts: ty.Types, q: anytype, pointee: T) !T {
        if (!x.from_value) return domainOf(ts, q, pointee, true);
        var base = pointee;
        while (ts.tag(base) == .ref) base = ts.field(base, .ref, .ty);
        return domainOf(ts, q, base, false);
    }

    pub fn holds(x: *const Unroll, e: ids.Expr) bool {
        return @backingInt(e) >= x.first.expr and @backingInt(e) < x.last.expr;
    }
};

pub const Loop = struct {
    unroll: *const Unroll,
    origin: Origin,
    /// Can mention the parameters of the loops around this one.
    domain: T,
    active: bool = false,
    payload: bool = false,
    /// The types of the binding and of the place it selects, or of a variant's view.
    key: T,
    value: T,

    pub fn container(l: Loop, ts: ty.Types) T {
        return ts.items(ts.field(l.domain, .adt, .args))[0].term();
    }
};
/// Lives in the inference table, which every solver of a body already has.
pub const Loops = struct {
    /// Outer loops precede inner ones.
    items: std.ArrayList(Loop) = .empty,
    /// The furthest member at which a goal failed since the last one that held:
    /// a method probe asks about receivers that no member could have. The index
    /// is the outer loop's; the rest names the innermost loop at fault.
    culprit: ?struct { loop: Origin, index: u32, field: ids.Symbol, ty: T } = null,

    pub fn find(l: *const Loops, key: T) ?*const Loop {
        for (l.items.items) |*loop| if (loop.key == key) return loop;
        return null;
    }

    /// Whether the type depends on a member.
    pub fn inside(l: *const Loops, ts: ty.Types, t: T) !bool {
        for (l.items.items) |loop| if (try mentions(ts, t, .{ .key = loop.key, .value = loop.value })) return true;
        return false;
    }
};

pub const Params = struct { key: T, value: T };

pub fn params(ts: ty.Types, base: u32, index: u32) !Params {
    const at = try std.math.add(u32, base, try std.math.mul(u32, index, 2));
    return .{
        .key = try ts.make(.{ .param = .{ .index = at, .name = .empty } }),
        .value = try ts.make(.{ .param = .{ .index = at + 1, .name = .empty } }),
    };
}

const Mentions = struct {
    ts: ty.Types,
    loop: Params,
    found: bool = false,

    pub fn visit(m: *Mentions, t: T) anyerror!T {
        if (m.found or !m.ts.flags(t).has_param) return t;
        if (t == m.loop.key or t == m.loop.value) {
            m.found = true;
            return t;
        }
        return fold.mapChildren(m.ts, t, m);
    }
};

pub fn mentions(ts: ty.Types, t: T, loop: Params) !bool {
    if (!ts.flags(t).has_param) return false;
    var m: Mentions = .{ .ts = ts, .loop = loop };
    _ = try m.visit(t);
    return m.found;
}

pub fn assign(ts: ty.Types, t: T, loop: Params, to: Params) !T {
    if (!ts.flags(t).has_param) return t;
    return fold.replaceFree(
        ts,
        try fold.replaceFree(ts, t, loop.key, .of(.ty, to.key)),
        loop.value,
        .of(.ty, to.value),
    );
}

/// The variant of an enum that a `VariantOf` or a variant's own type names.
pub const Chosen = struct { base: T, index: u32 };

pub fn variant(
    ts: ty.Types,
    q: anytype,
    t: T,
    which: enum { blaze_variant_of, blaze_variant_representing_type },
) !?Chosen {
    if (ts.tag(t) != .adt) return null;
    const x = ts.get(t).adt;
    const lang = switch (which) {
        inline else => |w| q.lang(@field(query.LangItem, @tagName(w))),
    };
    if (lang != x.def) return null;
    const args = ts.items(x.args);
    if (args.len != 2 or args[0].sort != .ty or args[1].sort != .const_) return error.MemberDomainArguments;
    if (ts.tag(args[1].term()) != .ct_int) return null;
    return .{ .base = args[0].term(), .index = ts.field(args[1].term(), .ct_int, .w0) };
}

/// What a domain ranges over, in declaration order: the fields of a struct, a
/// tuple or a variant's view, or the variants of an enum.
pub const Members = struct {
    names: ids.Symbol = .empty,
    container: T,
    kind: union(enum) {
        tuple: ty.List,
        fields: struct { defs: []const ids.Def, args: ty.List, variant: ?Chosen },
        variants: []const query.Adt.Variant,
    },

    pub fn of(ts: ty.Types, q: anytype, domain: T) !?Members {
        if (ts.tag(domain) != .adt) return null;
        const d = ts.get(domain).adt;
        const container = ts.items(d.args)[0].term();
        return ofContainer(ts, q, container, q.lang(.blaze_variants) == d.def);
    }

    pub fn ofContainer(ts: ty.Types, q: anytype, container: T, variants: bool) !?Members {
        const view = try variant(ts, q, container, .blaze_variant_of);
        const owner = if (view) |v| v.base else container;
        switch (ts.get(owner)) {
            .tuple => |t| return .{ .container = container, .names = t.names, .kind = .{ .tuple = t.elems } },
            .adt => |x| {
                const adt = try q.adt(x.def);
                if (variants)
                    return if (adt.kind == .enum_)
                        .{ .container = container, .kind = .{ .variants = adt.variants } }
                    else
                        null;
                if (adt.kind != @as(@TypeOf(adt.kind), if (view == null) .struct_ else .enum_)) return null;
                const index = if (view) |v| v.index else 0;
                if (index >= adt.variants.len) return error.MemberVariant;
                return .{
                    .container = container,
                    .kind = .{ .fields = .{ .defs = adt.variants[index].fields, .args = x.args, .variant = view } },
                };
            },
            else => return null,
        }
    }

    pub fn count(f: Members, ts: ty.Types) u32 {
        return @intCast(switch (f.kind) {
            .tuple => |elems| ts.items(elems).len,
            .fields => |s| s.defs.len,
            .variants => |v| v.len,
        });
    }

    pub fn name(f: Members, q: anytype, i: u32) !ids.Symbol {
        if (comptime !@hasField(std.meta.Child(@TypeOf(q)), "db")) return error.MemberFacts;
        switch (f.kind) {
            .tuple => {
                if (f.names != .empty) {
                    var names = std.mem.splitScalar(u8, q.text(f.names)[1..], ',');
                    for (0..i) |_| _ = names.next();
                    return q.symbol(names.next().?);
                }
            },
            .fields => |s| {
                const label = q.name(s.defs[i]);
                if (label != .empty) return label;
            },
            .variants => |v| return q.name(v[i].def),
        }
        // Tuple structs and tuple variants have no field token either.
        var digits: [10]u8 = undefined;
        return q.db.symbols.intern(std.fmt.bufPrint(&digits, "{d}", .{i}) catch return error.MemberCount);
    }

    pub fn at(f: Members, ts: ty.Types, q: anytype, i: u32) !Params {
        if (f.kind == .variants) {
            const args = try ts.list(&.{ .of(.ty, f.container), .of(.const_, try number(ts, i)) });
            return .{
                .key = try ts.make(.{ .adt = .{
                    .def = q.lang(.blaze_variant_representing_type) orelse return error.MissingVariantType,
                    .args = args,
                } }),
                .value = try ts.make(.{ .adt = .{
                    .def = q.lang(.blaze_variant_of) orelse return error.MissingVariantView,
                    .args = args,
                } }),
            };
        }
        return .{
            .key = try fieldKey(ts, q, f.container, 0, i),
            .value = try f.fieldType(ts, q, i),
        };
    }

    pub fn fieldType(f: Members, ts: ty.Types, q: anytype, i: u32) !T {
        return f.fieldTypeWithRegions(ts, q, i, .erase);
    }

    pub fn fieldTypeWithRegions(
        f: Members,
        ts: ty.Types,
        q: anytype,
        i: u32,
        comptime regions: enum { keep, erase },
    ) !T {
        return switch (f.kind) {
            .tuple => |elems| ts.items(elems)[i].term(),
            .fields => |s| try (if (regions == .keep) fold.subst else fold.substErase)(
                ts,
                try q.typeOf(s.defs[i]),
                s.args,
            ),
            .variants => unreachable,
        };
    }
};

pub fn fieldKey(ts: ty.Types, q: anytype, base: T, v: u32, i: u32) !T {
    const def = q.lang(.field_representing_type) orelse return error.MissingFieldType;
    const args = try ts.list(&.{ .of(.ty, base), .of(.const_, try number(ts, v)), .of(.const_, try number(ts, i)) });
    return ts.make(.{ .adt = .{ .def = def, .args = args } });
}

fn number(ts: ty.Types, n: u32) !T {
    return ts.make(.{ .ct_int = .{ .ty = .prim(.u32), .w0 = n, .w1 = 0, .w2 = 0, .w3 = 0 } });
}

/// Whether code that names no field may read and write all of them.
/// Null while the type is open.
pub fn reflectable(ts: ty.Types, q: anytype, t: T, from: ?ids.Def) !?bool {
    if (comptime !@hasDecl(std.meta.Child(@TypeOf(q)), "marks")) return error.MemberFacts;
    switch (ts.get(t)) {
        .tuple => return true,
        .adt => |x| {
            if (q.lang(.blaze_variant_of) == x.def) return true;
            const adt = try q.adt(x.def);
            // A reference to a packed field can be unaligned.
            if (adt.kind != .struct_ or adt.repr.pack != null) return false;
            // Generic reflection grants writes to every field, even through a shared API.
            if (adt.sealed) {
                const caller = from orelse return false;
                if (caller.crate != x.def.crate) return false;
                const scope = q.parent(x.def) orelse return error.FieldVisibility;
                return try @import("../names/defs.zig").within(q, scope, caller);
            }
            if ((try q.marks(x.def)).contains(.reflect)) return true;
            for (adt.variants[0].fields) |f| if (q.column(f, .vis) != .public) return false;
            return true;
        },
        .param, .placeholder, .alias, .infer => return null,
        else => return false,
    }
}

const Each = @FieldType(ty.Kind, "each_field");

pub fn instance(ts: ty.Types, p: Each, value: T) !T {
    const args = try solver.concat(ts, &.{.of(.ty, value)}, ts.items(p.args)[1..]);
    return ts.make(.{ .is_trait = .{
        .trait = p.trait,
        .args = args,
        .regions = 0,
        .polarity = .positive,
        .constness = .not,
    } });
}

pub const Failure = struct { name: ids.Symbol, ty: T, goal: T };

/// Replay on a diagnostic probe because a cached rejection has no field index.
pub fn checkFields(s: anytype, goal: T, failed: ?*?Failure) anyerror!solver.Result {
    if (comptime !@hasField(@TypeOf(s.q.*), "db")) return error.MemberFacts;
    // Diagnostic replay can start with the original inference variable even
    // though search already resolved it to the caller's container.
    const resolved = try s.table.resolve(goal);
    const p = s.ts.get(resolved).each_field;
    var base = s.ts.items(p.args)[0].term();
    // Even a known shape like Pair<T> can carry the exact premise. Expanding
    // it first would demand a separate bound on T from a forwarding caller.
    if (s.ts.flags(base).has_param) {
        for (s.ts.items(s.env)) |fact| if (fact.term() == resolved) return solver.yes;
    }
    const normal = try s.normalize(&base);
    if (normal.status != .yes) return normal;
    if (s.ts.tag(base) == .infer) return solver.ambiguous;
    const visible = try reflectable(s.ts, s.q, base, null) orelse {
        return if (s.table.intercrate or s.ts.flags(resolved).has_infer) solver.ambiguous else solver.no(resolved);
    };
    if (!visible) return solver.no(goal);
    const fields = try Members.ofContainer(s.ts, s.q, base, false) orelse return solver.no(goal);
    for (0..fields.count(s.ts)) |i| {
        const value = try fields.fieldType(s.ts, s.q, @intCast(i));
        const need = try instance(s.ts, p, value);
        const result = try s.prove(need);
        if (result.status == .yes) continue;
        if (result.status == .no) {
            if (failed) |out| out.* = .{ .name = try fields.name(s.q, @intCast(i)), .ty = value, .goal = need };
        }
        return result;
    }
    return solver.yes;
}

/// Proves a goal for each member in one table, so that a variable gets one
/// value for all of them. Null when the goal concerns no loop.
pub fn prove(s: anytype, input: T) anyerror!?solver.Result {
    const loops = &s.table.loops;
    const before = loops.culprit;
    const result = try each(s, input) orelse return null;
    if (result.status != .no or s.ts.tag(input) != .is_projection) return result;
    const p = s.ts.get(input).is_projection;
    if (p.regions != 0 or p.term.sort != .ty) return result;
    // Members can disagree on an associated type. Until unrolling it is only itself.
    const tr = s.q.parent(p.def) orelse return error.MissingProjectionParent;
    const bound = try each(s, try s.traitGoal(tr, try query.front(s.q, s.ts, tr, p.args))) orelse return result;
    if (bound.status != .yes) return bound;
    loops.culprit = before;
    return try s.itself(try s.table.resolve(input));
}

fn each(s: anytype, input: T) anyerror!?solver.Result {
    const loops = &s.table.loops;
    const g = try s.table.resolve(input);
    if (!s.ts.flags(g).has_param) return null;
    // A container can depend on an outer member that the goal does not name.
    var need: u64 = 0;
    const items = loops.items.items;
    if (items.len > 64) return error.GapLoopCount;
    var k = items.len;
    var first: ?usize = null;
    while (k > 0) {
        k -= 1;
        const own: Params = .{ .key = items[k].key, .value = items[k].value };
        var used = try mentions(s.ts, g, own);
        for (items[k + 1 ..], k + 1..) |inner, j| {
            if (used) break;
            used = need >> @intCast(j) & 1 != 0 and try mentions(s.ts, inner.domain, own);
        }
        if (!used) continue;
        need |= @as(u64, 1) << @intCast(k);
        first = k;
    }
    const at = first orelse return null;
    // The answer belongs to this body's loops, not to the parameters.
    try s.askedAbout(.unknown);
    const loop = items[at];
    var domain = try s.table.resolve(loop.domain);
    const normal = try s.normalize(&domain);
    if (normal.status != .yes) return normal;
    const all = try Members.of(s.ts, s.q, domain) orelse return null;
    const saved = try s.table.a.alloc(T, items.len - at - 1);
    defer s.table.a.free(saved);
    for (saved, items[at + 1 ..]) |*old, inner| old.* = inner.domain;
    defer for (saved, items[at + 1 ..]) |old, *inner| {
        inner.domain = old;
    };
    const own: Params = .{ .key = loop.key, .value = loop.value };
    const snap = s.table.snapshot();
    var held = false;
    defer if (held) s.table.commit(snap) else s.table.rollback(snap);
    for (0..all.count(s.ts)) |i| {
        const member = try all.at(s.ts, s.q, @intCast(i));
        for (saved, items[at + 1 ..]) |old, *inner| inner.domain = try assign(s.ts, old, own, member);
        const before = loops.culprit;
        loops.culprit = null;
        const result = try s.prove(try assign(s.ts, g, own, member));
        const inner = loops.culprit;
        loops.culprit = before;
        if (result.status == .yes) continue;
        if (result.status == .no and (if (before) |c| c.index < i else true)) {
            loops.culprit = inner orelse
                .{ .loop = loop.origin, .index = 0, .field = try all.name(s.q, @intCast(i)), .ty = member.value };
            loops.culprit.?.index = @intCast(i);
        }
        return .{ .status = result.status, .failed = if (result.status == .no) input else null };
    }
    held = true;
    loops.culprit = null;
    return solver.yes;
}

/// `V: Variant<E>` holds for the type of each variant of `E`, and its view is a `VariantOf`.
pub fn implements(s: anytype, t: T, base: T, view: ?T) !?bool {
    const v = try variant(s.ts, s.q, t, .blaze_variant_representing_type) orelse return switch (s.ts.get(t)) {
        .infer, .param, .placeholder, .alias => null,
        else => false,
    };
    const eq = @import("relate.zig").eq;
    if (!try eq(s.table, base, v.base)) return false;
    const expected = view orelse return true;
    const def = s.q.lang(.blaze_variant_of) orelse return error.MissingVariantView;
    return try eq(s.table, expected, try s.ts.make(.{ .adt = .{ .def = def, .args = s.ts.field(t, .adt, .args) } }));
}

/// Whether a value of `t` can be read as any of its variants.
pub fn enumerable(ts: ty.Types, q: anytype, t: T) !?bool {
    return switch (ts.get(t)) {
        .adt => |x| {
            const adt = try q.adt(x.def);
            return adt.kind == .enum_ and adt.repr.pack == null;
        },
        .param, .placeholder, .alias, .infer => null,
        else => false,
    };
}
