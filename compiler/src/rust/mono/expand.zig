//! Unrolls the member loops of one instance, on typed HIR, before flow.
//!
//! `'a: inline for PAT in DOMAIN BODY` becomes
//! `'a: { DOMAIN; '_0: { let PAT = <member 0>; BODY } '_1: { .. } .. }`.
//! A copy appends rows and never moves one, so ids outside a loop stay valid
//! and a loop inside a copy is met later in the same pass.
const std = @import("std");
const ty = @import("../types/ty.zig");
const hir = @import("../body/hir.zig");
const typed = @import("../body/typed.zig");
const ids = @import("../ids.zig");
const members = @import("../types/members.zig");
const T = ty.Term;
const E = hir.Expr;
const List = std.ArrayList;
const mem = std.mem;
const Allocator = std.mem.Allocator;

/// Nodes one body may have after unrolling.
const limit = 1 << 22;

pub const Body = struct {
    h: hir.Body,
    t: typed.Typed,
    /// Copies made, and the member of the last one.
    copies: u32 = 0,
    last: ids.Symbol = .empty,
};

/// Owner arguments followed by the loops' own parameters, unchanged.
pub fn arguments(a: Allocator, ts: ty.Types, args: T, base: u32, loops: u32) !T {
    const own = ts.items(args);
    if (own.len != base) return error.MemberArguments;
    const all = try a.alloc(ty.Arg, base + 2 * loops);
    @memcpy(all[0..base], own);
    for (0..loops) |i| {
        const p = try members.params(ts, base, @intCast(i));
        all[base + 2 * i] = .of(.ty, p.key);
        all[base + 2 * i + 1] = .of(.ty, p.value);
    }
    return ts.list(all);
}

/// Makes at most `most` copies, so that a caller can find the one with a fault.
pub fn unroll(queue: anytype, a: Allocator, h: *const hir.Body, t: *const typed.Typed, base: u32, most: u32) !Body {
    var u: Unroller = undefined;
    u.a = a;
    u.ts = queue.ts;
    u.payloads = .empty;
    inline for (columns) |c| {
        @field(u, c[0]) = .empty;
        const src = @field(if (c[1]) h else t, c[0]);
        try @field(u, c[0]).ensureTotalCapacity(a, src.len * 2);
        @field(u, c[0]).appendSliceAssumeCapacity(src);
    }
    // Copies land behind the rows scanned so far.
    var copies: u32 = 0;
    var last: ids.Symbol = .empty;
    var i: usize = 0;
    while (i < u.exprs.items.len) : (i += 1) {
        if (u.exprs.items[i] != .inline_for) continue;
        const loop = u.exprs.items[i].inline_for;
        const di = @backingInt(loop.domain);
        const source = try queue.concrete(u.expr_ty.items[di], T.no_args);
        const payload = u.payloads.get(loop.domain);
        const borrowed = u.ts.tag(source) == .ref;
        const active = payload == null and borrowed and !loop.from_value;
        const domain = if (payload) |p|
            p.domain
        else if (borrowed)
            try loop.borrowedDomain(u.ts, queue.q, u.ts.field(source, .ref, .ty))
        else
            source;
        const all = try members.Members.of(u.ts, queue.q, domain) orelse return error.MemberContainer;
        if (queue.q.lang(.blaze_variants) == u.ts.field(domain, .adt, .def)) {
            if (all.kind != .variants or try members.enumerable(u.ts, queue.q, all.container) != true) {
                return error.MemberContainer;
            }
        } else if (try members.reflectable(u.ts, queue.q, all.container, h.owner) != true) return error.PrivateMember;
        if (hir.reflection(u.exprs.items[di]) != null) {
            // The domain is a query. No value of Fields or Variants is constructed.
            u.exprs.items[di] = .zero_sized;
            u.expr_ty.items[di] = T.unit;
        }
        const own = try members.params(u.ts, base, loop.index);
        const count = @min(all.count(u.ts), most - copies);
        copies += count;
        if (count != 0) last = try all.name(queue.q, count - 1);
        const annotations = try u.take("annotations", loop);
        const outlives = try u.take("outlives", loop);
        const given = try u.take("given", loop);
        const goals = try u.take("member_goals", loop);
        const steps = try a.alloc(hir.Stmt, if (active) 1 else count + 1);
        const arms = try a.alloc(hir.Arm, if (active) count else 0);
        const origin = u.expr_origins.items[i];
        for (0..count) |k| {
            const m = try all.at(u.ts, queue.q, @intCast(k));
            var step: Step = .{
                .loop = loop,
                .label = @fromBackingInt(@as(u32, @intCast(i))),
                .own = own,
                .to = .{ .key = m.key, .value = try queue.concrete(m.value, T.no_args) },
                .field = @intCast(k),
                .variant = if (all.kind == .fields) all.kind.fields.variant else null,
                .annotations = annotations,
                .outlives = outlives,
                .given = given,
                .member_goals = goals,
            };
            if (payload) |p| step.binding = p.locals[k];
            if (active) {
                const pat = try u.variantPattern(queue, origin, source, all, &step);
                arms[k] = .{ .pat = pat, .guard = .none, .body = try u.copy(queue, all, step) };
            } else {
                steps[k + 1] = .{ .expr = .{ .value = try u.copy(queue, all, step), .semi = true } };
            }
        }
        const dispatch = if (active) try u.node(origin, .{ .match = .{
            .value = loop.domain,
            .arms = try u.append(hir.Arm, "arms", arms),
            .source = .match,
        } }, T.unit) else loop.domain;
        steps[0] = .{ .expr = .{ .value = dispatch, .semi = true } };
        const stmts = try u.append(hir.Stmt, "stmts", steps);
        u.exprs.items[i] = .{ .block = .{ .stmts = stmts, .tail = .none, .is_unsafe = false, .labelled = true } };
        u.retire(loop);
    }
    var out: Body = .{ .h = h.*, .t = t.*, .copies = copies, .last = last };
    inline for (columns) |c| @field(if (c[1]) out.h else out.t, c[0]) = @field(u, c[0]).items;
    out.h.unrolled = 0;
    return out;
}

fn typeTag(queue: anytype, t: T) ![]const u8 {
    const k = queue.ts.get(t);
    if (k == .prim) return @tagName(k.prim);
    if (k == .arbitrary_int) return if (k.arbitrary_int.value.signed) "int_bits" else "uint_bits";
    if (k == .ref) return if (k.ref.ty == T.prim(.str)) "str" else "ref";
    if (k == .fn_ptr) return "fn";
    if (k == .ptr or k == .tuple or k == .array or k == .slice) return @tagName(k);
    if (k == .adt) return switch ((try queue.q.adt(k.adt.def)).kind) {
        .enum_ => "enum",
        .struct_ => "struct",
        .union_ => "union",
    };
    return error.MemberTypeTag;
}

fn number(value: u64) hir.Lit {
    return .{ .int = .{ .value = value, .suffix = .usize } };
}

fn metadata(a: Allocator, queue: anytype, all: members.Members, step: *const Step, slot: hir.Metadata) !hir.Lit {
    const q = queue.q;
    const index = step.field;
    switch (slot) {
        .value, .payload => return error.MemberConstructor,
        .tag => {
            const d = all.kind.variants[index].def;
            return .{ .str = q.fact(d, .shell).metadata.items[d.index].variant_tag orelse q.name(d) };
        },
        .index => return number(index),
        .size, .@"align" => {
            const layout = try queue.layout.get(step.to.value);
            if (layout.metadata != .none) return error.UnsizedMember;
            return number(if (slot == .size) layout.size else layout.alignment);
        },
        .offset => {
            const layout = try queue.layout.get(all.container);
            if (index >= layout.offsets.len) return error.MemberOffset;
            return number(layout.offsets[index]);
        },
        .ty_name => return .{ .str = try q.symbol(try @import("type_name.zig").of(queue, step.to.value)) },
        .type_tag => return .{ .str = try q.symbol(try typeTag(queue, step.to.value)) },
        .name, .lower, .snake, .kebab, .screaming => {},
    }
    switch (all.kind) {
        .tuple => {},
        .fields => |f| q.read(f.defs[index], .shell),
        .variants => |v| q.read(v[index].def, .shell),
    }
    const name = try all.name(q, index);
    if (slot == .name) return .{ .str = name };
    const text = q.text(name);
    const ascii = std.ascii;
    const sep: u8 = if (slot == .kebab) '-' else '_';
    var out: List(u8) = .empty;
    defer out.deinit(a);
    for (text, 0..) |ch, i| {
        if (slot != .lower and i != 0 and ascii.isUpper(ch)) {
            const prev = text[i - 1];
            const acronym = ascii.isUpper(prev) and i + 1 < text.len and ascii.isLower(text[i + 1]);
            if (ascii.isLower(prev) or ascii.isDigit(prev) or prev >= 128 or acronym) try out.append(a, sep);
        }
        try out.append(a, if (ch == '_') sep else if (slot == .screaming) ascii.toUpper(ch) else ascii.toLower(ch));
    }
    return .{ .str = try q.symbol(out.items) };
}

/// Name, and whether the column belongs to the HIR.
const columns = .{
    .{ "exprs", true },           .{ "expr_origins", true }, .{ "pats", true },      .{ "pat_origins", true },
    .{ "locals", true },          .{ "arms", true },         .{ "stmts", true },     .{ "field_inits", true },
    .{ "field_pats", true },      .{ "extra", true },        .{ "expr_ty", false },  .{ "adjust_at", false },
    .{ "adjusts", false },        .{ "resolution", false },  .{ "pat_ty", false },   .{ "pat_derefs", false },
    .{ "pat_resolution", false }, .{ "pat_mode", false },    .{ "local_ty", false }, .{ "annotations", false },
    .{ "member_goals", false },   .{ "outlives", false },    .{ "given", false },    .{ "offsets", false },
};

const Payload = struct { domain: T, locals: []const hir.Local };

const Step = struct {
    payload: ?Payload = null,
    binding: ?hir.Local = null,
    member_goals: []const typed.MemberGoal,
    loop: *const hir.Unroll,
    /// The loop itself, which stays as the target of `break`.
    label: E,
    own: members.Params,
    to: members.Params,
    field: u32,
    /// Set when the fields are those of a variant, seen through its view.
    variant: ?members.Chosen,
    /// Those of the template.
    annotations: []const typed.Typed.Annotation,
    outlives: []const typed.Outlives,
    given: []const typed.Given,
    /// First row of the copy, per column.
    at: hir.Unroll.Mark = undefined,
    block: E = undefined,

    fn moved(id: u32, first: u32, last: u32, at: u32) u32 {
        return if (id >= first and id <= last) id - first + at else id;
    }

    fn shift(s: *const Step, e: E) E {
        const i = @backingInt(e);
        return if (i < s.loop.last.expr)
            @fromBackingInt(moved(i, s.loop.first.expr, s.loop.last.expr, s.at.expr))
        else
            e;
    }

    fn shiftPat(s: *const Step, p: hir.Pat) hir.Pat {
        const i = @backingInt(p);
        return if (i < s.loop.last.pat) @fromBackingInt(moved(i, s.loop.first.pat, s.loop.last.pat, s.at.pat)) else p;
    }

    fn shiftLocal(s: *const Step, l: hir.Local) hir.Local {
        const i = @backingInt(l);
        return if (i < s.loop.last.local)
            @fromBackingInt(moved(i, s.loop.first.local, s.loop.last.local, s.at.local))
        else
            l;
    }

    /// An end can equal the end of this loop.
    fn shiftMark(s: *const Step, m: hir.Unroll.Mark) hir.Unroll.Mark {
        return .{
            .expr = moved(m.expr, s.loop.first.expr, s.loop.last.expr, s.at.expr),
            .pat = moved(m.pat, s.loop.first.pat, s.loop.last.pat, s.at.pat),
            .local = moved(m.local, s.loop.first.local, s.loop.last.local, s.at.local),
        };
    }
};

const Unroller = struct {
    a: Allocator,
    ts: ty.Types,
    payloads: std.AutoHashMapUnmanaged(E, Payload),
    member_goals: List(typed.MemberGoal),
    exprs: List(hir.Node),
    expr_origins: List(hir.Origin),
    pats: List(hir.PatNode),
    pat_origins: List(hir.Origin),
    locals: List(hir.LocalInfo),
    arms: List(hir.Arm),
    stmts: List(hir.Stmt),
    field_inits: List(hir.FieldInit),
    field_pats: List(hir.FieldPat),
    extra: List(u32),
    expr_ty: List(T),
    adjust_at: List(u32),
    adjusts: List(typed.Adjust),
    resolution: List(typed.Resolution),
    offsets: List(typed.Offset),
    pat_ty: List(T),
    pat_derefs: List([]const T),
    pat_resolution: List(typed.Resolution),
    pat_mode: List(typed.BindingMode),
    local_ty: List(T),
    annotations: List(typed.Typed.Annotation),
    outlives: List(typed.Outlives),
    /// Stays sorted by call: the ids of a copy are the highest.
    given: List(typed.Given),

    fn append(u: *Unroller, comptime V: type, comptime column: []const u8, items: []const V) !hir.Range(V) {
        const start = @field(u, column).items.len;
        if (items.len > limit or start > limit - items.len) return error.GapUnrolledSize;
        try @field(u, column).appendSlice(u.a, items);
        return .{ .start = @intCast(start), .len = @intCast(items.len) };
    }

    fn node(u: *Unroller, origin: hir.Origin, n: hir.Node, t: T) !E {
        const id = u.exprs.items.len;
        if (id >= limit) return error.GapUnrolledSize;
        try u.exprs.append(u.a, n);
        try u.expr_origins.append(u.a, origin);
        try u.expr_ty.append(u.a, t);
        try u.resolution.append(u.a, .builtin);
        try u.adjust_at.append(u.a, @intCast(u.adjusts.items.len));
        return @fromBackingInt(@as(u32, @intCast(id)));
    }

    /// Moves the rows about a loop's body out of a column that names its places.
    fn take(
        u: *Unroller,
        comptime column: []const u8,
        loop: *const hir.Unroll,
    ) ![]const @typeInfo(@FieldType(@FieldType(Unroller, column), "items")).pointer.child {
        const list = &@field(u, column);
        var out: @TypeOf(list.*) = .empty;
        var kept: usize = 0;
        for (list.items) |row| {
            const inside = if (comptime mem.eql(u8, column, "outlives") or mem.eql(u8, column, "member_goals"))
                loop.holds(row.at)
            else if (comptime mem.eql(u8, column, "given"))
                loop.holds(row.call)
            else switch (row.on) {
                inline .pat, .constructor => |p| @backingInt(p) >= loop.first.pat and @backingInt(p) < loop.last.pat,
                inline .expr, .args, .owner, .signature => |e| loop.holds(e),
            };
            if (inside) {
                try out.append(u.a, row);
            } else {
                list.items[kept] = row;
                kept += 1;
            }
        }
        list.shrinkRetainingCapacity(kept);
        return out.items;
    }

    fn pattern(
        u: *Unroller,
        origin: hir.Origin,
        n: hir.PatNode,
        t: T,
        mode: typed.BindingMode,
        resolution: typed.Resolution,
        derefs: []const T,
    ) !hir.Pat {
        const id = u.pats.items.len;
        if (id >= limit) return error.GapUnrolledSize;
        try u.pats.append(u.a, n);
        try u.pat_origins.append(u.a, origin);
        try u.pat_ty.append(u.a, t);
        try u.pat_mode.append(u.a, mode);
        try u.pat_resolution.append(u.a, resolution);
        try u.pat_derefs.append(u.a, derefs);
        return @fromBackingInt(@as(u32, @intCast(id)));
    }

    // Positional patterns use declaration order even for named fields. Matching
    // the reference once keeps every borrow under the discriminant test.
    fn variantPattern(
        u: *Unroller,
        queue: anytype,
        origin: hir.Origin,
        source: T,
        all: members.Members,
        s: *Step,
    ) !hir.Pat {
        const v = all.kind.variants[s.field];
        const domain = try members.domainOf(u.ts, queue.q, s.to.value, false);
        const fields = try members.Members.of(u.ts, queue.q, domain) orelse return error.MemberVariant;
        const locals = try u.a.alloc(hir.Local, v.fields.len);
        const start = u.extra.items.len;
        for (locals, 0..) |*local, i| {
            const member = try fields.at(u.ts, queue.q, @intCast(i));
            const t = try queue.concrete(member.value, T.no_args);
            local.* = @fromBackingInt(@as(u32, @intCast(u.locals.items.len)));
            try u.locals.append(u.a, .{ .name = .empty, .origin = origin, .kind = .binding });
            try u.local_ty.append(
                u.a,
                try u.ts.make(.{ .ref = .{ .ty = t, .region = .re_erased, .mutability = .not } }),
            );
            const pat = try u.pattern(
                origin,
                .{ .bind = .{ .local = local.*, .mode = .{}, .sub = .none } },
                t,
                .{ .ref = .not },
                .{ .local = local.* },
                &.{},
            );
            try u.extra.append(u.a, @backingInt(pat));
        }
        s.payload = .{ .domain = domain, .locals = locals };
        const path = try u.a.create(hir.Path);
        path.* = .{ .base = .{ .res = .{ .def = v.def } }, .args = &.{}, .rest = &.{} };
        return u.pattern(
            origin,
            .{ .tuple_struct = .{ .path = path, .elems = .{ .start = @intCast(start), .len = @intCast(locals.len) } } },
            all.container,
            .move,
            .{ .variant = s.field },
            try u.a.dupe(T, &.{source}),
        );
    }

    /// Returns the block of one iteration.
    fn copy(u: *Unroller, queue: anytype, all: members.Members, step: Step) anyerror!E {
        var s = step;
        const first = s.loop.first;
        const last = s.loop.last;
        const origin = u.expr_origins.items[@backingInt(s.label)];
        s.block = try u.node(origin, .err, T.unit);
        const value = if (s.binding) |l| blk: {
            const e = try u.node(origin, .{ .local = l }, u.local_ty.items[@backingInt(l)]);
            u.resolution.items[@backingInt(e)] = .{ .local = l };
            break :blk e;
        } else try u.node(origin, .zero_sized, s.to.key);
        s.at = .{
            .expr = @intCast(u.exprs.items.len),
            .pat = @intCast(u.pats.items.len),
            .local = @intCast(u.locals.items.len),
        };
        for (first.local..last.local) |i| {
            try u.locals.append(u.a, u.locals.items[i]);
            try u.local_ty.append(u.a, try u.assign(&s, u.local_ty.items[i]));
        }
        for (first.pat..last.pat) |i| {
            const n = try u.move(&s, u.pats.items[i]);
            try u.pats.append(u.a, n);
            try u.pat_origins.append(u.a, u.pat_origins.items[i]);
            try u.pat_ty.append(u.a, try u.assign(&s, u.pat_ty.items[i]));
            try u.pat_mode.append(u.a, u.pat_mode.items[i]);
            try u.pat_resolution.append(u.a, try u.move(&s, u.pat_resolution.items[i]));
            const derefs = u.pat_derefs.items[i];
            const own = try u.a.alloc(T, derefs.len);
            for (derefs, own) |t, *o| o.* = try u.assign(&s, t);
            try u.pat_derefs.append(u.a, own);
        }
        for (first.expr..last.expr) |i| {
            const n = u.exprs.items[i];
            const selected = u.selects(&s, i);
            var resolution = try u.move(&s, u.resolution.items[i]);
            const moved: hir.Node = if (selected)
                .{ .field = .{ .value = s.shift(n.member.value), .name = .empty } }
            else if (n == .field and resolution == .builtin and u.metadataBase(&s, n.field.value)) blk: {
                const slot = std.meta.stringToEnum(hir.Metadata, queue.q.text(n.field.name)) orelse
                    return error.MemberMetadata;
                if (slot == .payload) {
                    break :blk .{ .borrow = .{ .raw = false, .mutability = .not, .value = s.shift(n.field.value) } };
                }
                if (slot != .value) break :blk .{ .lit = try metadata(u.a, queue, all, &s, slot) };
                const v = all.kind.variants[s.field];
                if (v.shape != .unit) return error.MemberConstructor;
                const ctor = v.constructor orelse return error.MemberConstructor;
                const path = try u.a.create(hir.Path);
                path.* = .{ .base = .{ .res = .{ .def = ctor } }, .args = &.{}, .rest = &.{} };
                resolution = .{ .item = .{ .def = ctor, .args = u.ts.field(all.container, .adt, .args) } };
                break :blk .{ .path = path };
            } else switch (n) {
                .continue_ => |to| if (to == s.label)
                    .{ .break_ = .{ .label = s.block, .value = .none } }
                else
                    try u.move(&s, n),
                else => try u.move(&s, n),
            };
            const id = try u.node(u.expr_origins.items[i], moved, try u.assign(&s, u.expr_ty.items[i]));
            u.resolution.items[@backingInt(id)] = if (selected) .{ .field = s.field } else resolution;
            for (u.adjust_at.items[i]..u.adjust_at.items[i + 1]) |j| {
                const adj = u.adjusts.items[j];
                try u.adjusts.append(u.a, .{ .kind = adj.kind, .target = try u.assign(&s, adj.target) });
            }
            u.adjust_at.items[@backingInt(id) + 1] = @intCast(u.adjusts.items.len);
        }
        if (s.variant) |v| {
            for (first.expr..last.expr) |i| {
                if (!u.selects(&s, i)) continue;
                const id = @backingInt(s.shift(@fromBackingInt(@intCast(i))));
                const inner = u.exprs.items[id].field.value;
                const payload = try u.node(
                    u.expr_origins.items[i],
                    .{ .downcast = .{ .value = inner, .variant = v.index } },
                    v.base,
                );
                u.exprs.items[id].field.value = payload;
            }
        }
        for (s.member_goals) |row| try u.member_goals.append(u.a, try u.move(&s, row));
        for (s.annotations) |row| try u.annotations.append(u.a, try u.move(&s, row));
        for (s.outlives) |row| try u.outlives.append(u.a, try u.move(&s, row));
        for (s.given) |row| try u.given.append(u.a, try u.move(&s, row));
        const stmts = try u.append(hir.Stmt, "stmts", &.{
            .{ .let = .{ .pat = s.shiftPat(s.loop.pat), .ty = .none, .init = .of(value), .else_ = .none } },
            .{ .expr = .{ .value = s.shift(s.loop.body), .semi = true } },
        });
        u.exprs.items[@backingInt(s.block)] = .{ .block = .{
            .stmts = stmts,
            .tail = .none,
            .is_unsafe = false,
            .labelled = true,
        } };
        return s.block;
    }

    fn metadataBase(u: *const Unroller, s: *const Step, e: E) bool {
        const t = u.expr_ty.items[@backingInt(e)];
        if (s.binding == null) return t == s.own.key;
        return u.ts.tag(t) == .ref and u.ts.field(t, .ref, .ty) == s.own.value;
    }

    fn selects(u: *const Unroller, s: *const Step, i: usize) bool {
        const n = u.exprs.items[i];
        return n == .member and u.expr_ty.items[@backingInt(n.member.member)] == s.own.key;
    }

    fn assign(u: *Unroller, s: *const Step, t: T) !T {
        return members.assign(u.ts, t, s.own, s.to);
    }

    /// Rewrites every id and type of a row. Lists get rows of their own.
    fn move(u: *Unroller, s: *const Step, v: anytype) anyerror!@TypeOf(v) {
        const V = @TypeOf(v);
        switch (V) {
            E => return s.shift(v),
            hir.Pat => return s.shiftPat(v),
            hir.Local => return s.shiftLocal(v),
            hir.Opt(E), hir.Opt(hir.Pat) => return if (v.unwrap()) |id| .of(try u.move(s, id)) else .none,
            T => return u.assign(s, v),
            *const hir.Closure => return error.GapMemberClosure,
            *const hir.Asm => return error.GapMemberAssembly,
            *const hir.Unroll => {
                const out = try u.a.create(hir.Unroll);
                const d = u.expr_ty.items[@backingInt(v.domain)];
                if (u.payloads.get(v.domain)) |payload| {
                    try u.payloads.put(u.a, s.shift(v.domain), payload);
                } else if (!v.from_value and u.ts.tag(d) == .ref and u.ts.field(d, .ref, .ty) == s.own.key) {
                    try u.payloads.put(u.a, s.shift(v.domain), s.payload orelse return error.MemberVariant);
                }
                out.* = .{
                    .from_value = v.from_value,
                    .index = v.index,
                    .pat = s.shiftPat(v.pat),
                    .domain = s.shift(v.domain),
                    .body = s.shift(v.body),
                    .first = s.shiftMark(v.first),
                    .last = s.shiftMark(v.last),
                };
                return out;
            },
            *const hir.Format => {
                const out = try u.a.create(hir.Format);
                const args = try u.a.alloc(E, v.args.len);
                for (v.args, args) |e, *o| o.* = s.shift(e);
                out.* = .{ .pieces = v.pieces, .args = args, .written = v.written };
                return out;
            },
            // What a path means is in `resolution`.
            *const hir.Path, ?*const hir.Path.Args, hir.TyNode, hir.Opt(hir.TyNode), ids.Def => return v,
            hir.Range(E), hir.Range(hir.Pat) => {
                const start = u.extra.items.len;
                for (0..v.len) |i| {
                    const id: V.Item = @fromBackingInt(u.extra.items[v.start + i]);
                    try u.extra.append(u.a, @backingInt(try u.move(s, id)));
                }
                return .{ .start = @intCast(start), .len = v.len };
            },
            hir.Range(hir.Arm) => return u.rows(s, v, "arms"),
            hir.Range(hir.Stmt) => return u.rows(s, v, "stmts"),
            hir.Range(hir.FieldInit) => return u.rows(s, v, "field_inits"),
            hir.Range(hir.FieldPat) => return u.rows(s, v, "field_pats"),
            hir.Range(typed.Offset) => return u.rows(s, v, "offsets"),
            else => {},
        }
        var out = v;
        switch (@typeInfo(V)) {
            .@"struct" => |info| if (info.layout != .@"packed" and !@hasDecl(V, "Item"))
                inline for (comptime std.meta.fieldNames(V)) |name| {
                    @field(out, name) = try u.move(s, @field(v, name));
                },
            .@"union" => switch (v) {
                inline else => |payload, tag| {
                    if (V == hir.Node and tag == .const_block) return error.GapMemberConst;
                    out = @unionInit(V, @tagName(tag), try u.move(s, payload));
                },
            },
            .@"enum", .int, .bool, .void, .optional => {},
            else => comptime unreachable,
        }
        return out;
    }

    fn rows(u: *Unroller, s: *const Step, v: anytype, comptime column: []const u8) !@TypeOf(v) {
        const start = @field(u, column).items.len;
        for (0..v.len) |i| try @field(u, column).append(u.a, try u.move(s, @field(u, column).items[v.start + i]));
        return .{ .start = @intCast(start), .len = v.len };
    }

    /// Later stages read whole columns, so the template must say nothing.
    fn retire(u: *Unroller, loop: *const hir.Unroll) void {
        const first = loop.first;
        const last = loop.last;
        @memset(u.exprs.items[first.expr..last.expr], .err);
        @memset(u.expr_ty.items[first.expr..last.expr], T.unit);
        @memset(u.resolution.items[first.expr..last.expr], .builtin);
        for (u.adjusts.items[u.adjust_at.items[first.expr]..u.adjust_at.items[last.expr]]) |*adj| {
            adj.* = .{ .kind = .never_to_any, .target = T.unit };
        }
        @memset(u.pats.items[first.pat..last.pat], .err);
        @memset(u.pat_ty.items[first.pat..last.pat], T.unit);
        @memset(u.pat_resolution.items[first.pat..last.pat], .builtin);
        @memset(u.pat_derefs.items[first.pat..last.pat], &.{});
        @memset(u.local_ty.items[first.local..last.local], T.unit);
    }
};

comptime {
    // A new column must be copied too, or named here as one that is not. The conditions of a contract and the bounds of
    // its parameters are outside every loop, and unrolling only adds rows.
    const skipped = .{
        "owner",         "input_bounds", "output_limit", "ty_nodes",    "params",  "value",
        "contracts",     "befores",      "unrolled",     "edition",     "foreign", "capabilities",
        "passes",        "args",         "closures",     "opaque_defs", "faults",  "fields",
        "label_indices",
    };
    @setEvalBranchQuota(20000);
    const known = blk: {
        var names: []const []const u8 = &.{};
        for (columns) |c| names = names ++ .{c[0]};
        for (skipped) |n| names = names ++ .{n};
        break :blk names;
    };
    for (.{ hir.Body, typed.Typed }) |V| {
        for (std.meta.fieldNames(V)) |name| {
            for (known) |k| {
                if (mem.eql(u8, k, name)) break;
            } else @compileError("unrolling drops the column " ++ name);
        }
    }
}
