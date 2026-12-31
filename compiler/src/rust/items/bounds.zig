//! Lower declaration bounds once, keeping the binder on each predicate.
const std = @import("std");
const IdMap = @import("../map.zig").Map;
const ids = @import("../ids.zig");
const tree = @import("../syntax/tree.zig");
const ty = @import("../types/ty.zig");
const query = @import("../types/query.zig");
const paths = @import("paths.zig");
const lower = @import("lower.zig");
const constrained = @import("constrained.zig");
const generics = @import("generics.zig");
const SelfBorrow = @import("elision.zig").SelfBorrow;
const Context = @import("context.zig").Context;
const Def = ids.Def;
const Error = query.Error;
const Term = ty.Term;
const signature = @import("signature.zig");
const ArrayList = std.ArrayList;
const mem = std.mem;

const Set = struct {
    preds: ArrayList(Term) = .empty,
    // A where clause may relax an earlier parameter's implicit bound.
    sizedness: IdMap(Term, enum { relaxed, named }) = .empty,

    fn add(s: *Set, q: anytype, k: ty.Kind) Error!void {
        try s.preds.append(q.a, try q.types.make(k));
    }

    fn positive(s: *Set, q: anytype, subject: Term, tr: Def) Error!void {
        try s.add(q, .{ .is_trait = .{
            .regions = 0,
            .trait = tr,
            .args = try q.types.list(&.{.of(.ty, subject)}),
            .polarity = .positive,
            .constness = .not,
        } });
    }

    fn sized(s: *Set, q: anytype, d: Def, subject: Term) Error!void {
        const said = s.sizedness.get(subject) orelse
            return s.positive(q, subject, q.lang(.sized) orelse return q.fail(d, "missing lang sized"));
        // `?Sized` alone means `MetaSized`; `?Sized + PointeeSized` does not.
        if (said == .relaxed) if (q.lang(.meta_sized)) |meta| try s.positive(q, subject, meta);
    }

    const SelfBounds = enum { header, alias_proof, supertraits };

    fn collectSelfBounds(s: *Set, q: anytype, d: Def, which: SelfBounds) Error!void {
        const sub = try lower.selfType(q, d);
        try s.bounds(q, d, .{}, sub, try traitBounds(q, d));
        if (which != .header) try s.addImplicitMetaSized(q, d, sub);
        try s.clauses(q, d, if (which == .supertraits) .of_self else .all);
    }

    fn addImplicitMetaSized(s: *Set, q: anytype, d: Def, sub: Term) Error!void {
        const meta = q.lang(.meta_sized) orelse return;
        if (s.sizedness.contains(sub) or d == meta or d == q.lang(.pointee_sized)) return;
        if (!(try q.trait(d)).flags.auto) try s.positive(q, sub, meta);
    }

    fn bounds(s: *Set, q: anytype, d: Def, base: Context, subject: Term, list: tree.List) Error!void {
        for (q.source(d).tree.list(list)) |n| try s.bound(q, d, base, subject, n);
    }

    /// The bounds of `d`, an `impl Trait` argument of a function.
    fn argument(s: *Set, q: anytype, d: Def, receiver: ?*SelfBorrow) Error!void {
        const owner = q.parent(d) orelse return q.fail(d, "argument owner");
        const own = (try q.generics(owner)).own;
        const elides = own[0].sort == .region and own[0].synthetic;
        var next = if (elides) try generics.argumentRegions(q, owner, d) else 0;
        try s.bounds(q, d, .{
            .impl_region = if (elides) &next else null,
            .shown = lower.shows(q, owner),
            .receiver = receiver,
            // Each lifetime of a binder in here is bound inside of the signature.
            .depth = 1,
        }, try q.param(d), q.node(d).ty_impl.bounds);
    }

    fn bound(s: *Set, q: anytype, d: Def, base: Context, subject: Term, n: tree.Index) Error!void {
        const t = &q.source(d).tree;
        var c = base;
        switch (t.get(n)) {
            .bound_use => {}, // captures belong to the opaque's generics
            .bound_outlives => |b| {
                const r = try region(q, d, &c, b.lifetime);
                try s.add(q, .{ .outlives_ty = .{ .regions = c.regions, .ty = subject, .region = r } });
            },
            .bound_trait => |b| try s.traitBound(q, d, c, subject, b),
            // An object type written as its trait alone.
            .ty_path => |x| try s.traitBound(q, d, c, subject, .{ .binder = .{}, .flags = .{}, .path = x.path }),
            else => return q.fail(d, "invalid bound node"),
        }
    }

    fn traitBound(
        s: *Set,
        q: anytype,
        d: Def,
        base: Context,
        subject: Term,
        b: @FieldType(tree.Node, "bound_trait"),
    ) Error!void {
        const t = &q.source(d).tree;
        var c = try base.under(q, d, b.binder);
        const segments = t.list(t.as(.path, b.path).segments);
        if (segments.len == 0) return q.fail(d, "empty trait path");
        const a = t.as(.segment, segments[segments.len - 1]).args;
        c.input = a != .none and t.tag(a) == .paren_args;
        if (c.input) {
            c.shut = true;
            c.impl_region = null;
            c.shown = false;
        }
        var tr = if (b.flags.callback) blk: {
            const target = (if (b.flags.once) q.lang(.fn_once) else q.lang(.@"fn")) orelse
                return q.fail(d, "missing callable trait");
            break :blk try paths.makeRef(q, d, &c, target, segments[segments.len - 1], subject);
        } else try paths.traitRef(q, d, &c, b.path, subject);
        if (b.flags.is_async) {
            tr.def = switch (q.langOf(tr.def) orelse return q.gap(d, "async bound")) {
                .@"fn" => q.lang(.async_fn),
                .fn_mut => q.lang(.async_fn_mut),
                .fn_once => q.lang(.async_fn_once),
                else => null,
            } orelse return q.gap(d, "async bound");
        }
        if (b.flags.maybe) {
            if (tr.def != q.lang(.sized)) return q.gap(d, "relaxed non-sized bound");
            const said = try s.sizedness.getOrPut(q.a, subject);
            if (!said.found_existing) said.value_ptr.* = .relaxed;
            return;
        }
        if (tr.def == q.lang(.sized) or tr.def == q.lang(.meta_sized) or tr.def == q.lang(.pointee_sized))
            try s.sizedness.put(q.a, subject, .named);
        try s.add(q, .{ .is_trait = .{
            .regions = c.regions,
            .trait = tr.def,
            .args = tr.args,
            .polarity = if (b.flags.negative) .negative else .positive,
            .constness = if (b.flags.is_const) .const_ else if (b.flags.maybe_const) .maybe else .not,
        } });
        if (a != .none) try s.bindings(q, d, &c, tr, a);
    }

    fn bindings(s: *Set, q: anytype, d: Def, outer: *Context, tr: paths.TraitRef, a: tree.Index) Error!void {
        const src = q.source(d);
        const t = &src.tree;
        switch (t.get(a)) {
            .paren_args => |p| {
                // `AsyncFn(A) -> B`, also written `async Fn(A) -> B`.
                const out = if (q.langOf(tr.def)) |item| switch (item) {
                    .async_fn, .async_fn_mut, .async_fn_once => q.lang(.async_fn_once_output),
                    else => q.lang(.fn_once_output),
                } else q.lang(.fn_once_output);
                const value: Term = if (p.output == .none) .unit else try lower.lower(q, d, outer, p.output);
                try constrained.check(q, d, .bound, q.types.items(tr.args), value);
                try s.add(q, .{ .is_projection = .{
                    .regions = outer.regions,
                    .def = out orelse return q.fail(d, "missing callable output"),
                    .args = tr.args,
                    .term = .of(.ty, value),
                } });
            },
            .angle_args => |angle| for (t.list(angle.args)) |child| switch (t.get(child)) {
                inline .assoc_eq, .assoc_bound => |binding, tag| {
                    const name = src.tokens.text.at(@backingInt(binding.name));
                    const found = try paths.constrained(q, d, tr, name, outer.regions);
                    const m = found.item;
                    var inner = outer.*;
                    inner.regions = found.binder;
                    const c = &inner;
                    const args = try paths.args(q, d, c, m.def, binding.args, m.args);
                    if (tag == .assoc_eq) {
                        if (t.tag(binding.value) == .arg_const) return q.gap(d, "associated const equality");
                        c.object = .re_static;
                        const value = try lower.lower(q, d, c, binding.value);
                        try constrained.check(q, d, .bound, q.types.items(args), value);
                        try s.add(q, .{ .is_projection = .{
                            .regions = c.regions,
                            .def = m.def,
                            .args = args,
                            .term = .of(.ty, value),
                        } });
                    } else {
                        const proj = try q.types.make(.{ .alias = .{
                            .kind = .projection,
                            .def = m.def,
                            .args = args,
                        } });
                        try s.bounds(q, d, c.*, proj, binding.bounds);
                    }
                },
                else => {}, // positional arguments are in tr.args
            },
            else => return q.gap(d, "return type notation"),
        }
    }

    fn outlives(s: *Set, q: anytype, d: Def, token: tree.Token, b: tree.List) Error!void {
        var c: Context = .{ .named = true };
        const a = try region(q, d, &c, token);
        const t = &q.source(d).tree;
        for (t.list(b)) |n| {
            const tok = switch (t.get(n)) {
                .bound_outlives => |x| x.lifetime,
                .lifetime => t.token(n),
                else => return q.fail(d, "non-region lifetime bound"),
            };
            try s.add(q, .{ .outlives_region = .{ .regions = 0, .a = a, .b = try region(q, d, &c, tok) } });
        }
    }

    fn fieldBounds(
        s: *Set,
        q: anytype,
        d: Def,
        b: @FieldType(tree.Node, "where_bound"),
        field: tree.Tree.FieldBinder,
    ) Error!void {
        if (q.kind(d) != .fn_ and q.kind(d) != .assoc_fn and q.kind(d) != .impl) {
            return q.gap(d, "field bound outside a function or impl");
        }
        const t = &q.source(d).tree;
        var cx: Context = .{ .named = true };
        // Resolve the written domain before erasing the binder name. The
        // predicate keeps only the container and the trait's free arguments.
        if (field.written) |bind| {
            const r = try paths.resolved(q, d, bind.path, "unresolved binder domain");
            if (r.unresolved != 0 or r.res != .def or q.lang(.blaze_field) != r.res.def)
                return q.gap(d, "non-finite binder domain");
            // The field protocol supplies one projected type. Its spelling
            // belongs to the declaration, even when the domain is imported.
            const name = q.source(d).tokens.text.at(@backingInt(bind.projection));
            var found = false;
            for (q.children(r.res.def)) |item| {
                if (q.kind(item) != .assoc_type) continue;
                if (found or q.name(item) != name) return q.fail(d, "invalid field projection");
                found = true;
            }
            if (!found) return q.fail(d, "missing field projection");
        }
        const container = try lower.lower(q, d, &cx, field.container);
        var one: Set = .{};
        defer one.sizedness.deinit(q.a);
        defer one.preds.deinit(q.a);
        for (t.list(b.bounds)) |node| {
            if (t.tag(node) != .bound_trait) return q.gap(d, "non-trait field bound");
            const tr = t.as(.bound_trait, node);
            if (tr.binder.len != 0 or @as(u32, @bitCast(tr.flags)) != 0) return q.gap(d, "qualified field bound");
            // A default like Rhs = Self must never pick the container as Self.
            one.preds.clearRetainingCapacity();
            try one.traitBound(q, d, cx, .err, tr);
            if (one.preds.items.len != 1) return q.gap(d, "associated binding in field bound");
            const pred = q.types.get(one.preds.items[0]).is_trait;
            const tail = q.types.items(pred.args)[1..];
            for (tail) |arg| {
                if (q.types.flags(arg.term()).has_err) return q.gap(d, "field bound with a default that uses Self");
            }
            const args = try @import("../types/solve/root.zig").concat(q.types, &.{.of(.ty, container)}, tail);
            try s.add(q, .{ .each_field = .{ .trait = pred.trait, .args = args } });
        }
    }

    /// The clauses to read. What they bound is judged as written, since lowering it can ask for the very bounds
    /// being gathered.
    const Clauses = union(enum) { all, of_self, of_item: struct { def: Def, ty: Term } };

    fn clauses(s: *Set, q: anytype, d: Def, which: Clauses) Error!void {
        const t = &q.source(d).tree;
        const g = switch (q.node(d)) {
            .item_fn => |x| x.generics,
            .item_struct => |x| x.generics,
            .item_union => |x| x.generics,
            .item_enum => |x| x.generics,
            .item_impl => |x| x.generics,
            .item_trait => |x| x.generics,
            .item_trait_alias => |x| x.generics,
            .item_type => |x| x.generics,
            .item_const => |x| x.generics,
            else => return,
        };
        if (g == .none) return;
        for (t.list(t.as(.generics, g).where_)) |n| switch (t.get(n)) {
            .where_bound => |b| {
                if (t.fieldBinder(b)) |field| {
                    if (which == .all) try s.fieldBounds(q, d, b, field);
                    continue;
                }
                switch (which) {
                    .all => {},
                    .of_self => if (!try namesSelf(q, d, b.ty)) continue,
                    .of_item => |item| {
                        const bounded = paths.unparen(t, b.ty);
                        if (t.tag(bounded) != .ty_path) continue;
                        const path = t.as(.path, t.as(.ty_path, bounded).path);
                        const segments = t.list(path.segments);
                        if (q.source(d).tokens.text.at(@backingInt(t.token(segments[segments.len - 1]))) !=
                            q.name(item.def))
                        {
                            continue;
                        }
                        if (path.qself != .none) {
                            if (path.trait_len + 1 != segments.len and path.trait_len != 0 or
                                !try namesSelf(q, d, path.qself))
                            {
                                continue;
                            }
                        } else {
                            const p = try paths.resolved(
                                q,
                                d,
                                t.as(.ty_path, bounded).path,
                                "unresolved where subject",
                            );
                            if (p.res != .self_type or p.unresolved != 1) continue;
                        }
                    },
                }
                var c = try Context.clause(q, d, b.binder, b.bounds);
                const sub = try lower.lower(q, d, &c, b.ty);
                if (which == .of_item and sub != which.of_item.ty) continue;
                try s.bounds(q, d, c, sub, b.bounds);
            },
            .where_const => |b| if (which == .all) {
                const condition = q.find(d, b.value) orelse return q.fail(d, "unindexed where const condition");
                const value = try q.types.make(.{ .ct_unevaluated = .{ .def = condition, .args = try q.identity(d) } });
                try s.add(q, .{ .const_holds = .{ .value = value } });
            },
            .where_outlives => |b| if (which == .all) try s.outlives(q, d, b.lifetime, b.bounds),
            else => return q.gap(d, "unknown where predicate"),
        };
    }
};

fn namesSelf(q: anytype, d: Def, n: tree.Index) Error!bool {
    const t = &q.source(d).tree;
    const bare = paths.unparen(t, n);
    if (t.tag(bare) != .ty_path) return false;
    const p = try paths.resolved(q, d, t.as(.ty_path, bare).path, "unresolved where subject");
    return p.res == .self_type and p.unresolved == 0;
}

fn region(q: anytype, d: Def, c: *Context, tok: tree.Token) Error!Term {
    return lower.lifetime(q, d, c, @fromBackingInt(@backingInt(tok)));
}

pub fn predicates(q: anytype, d: Def) Error!@import("../types/cache.zig").Predicates {
    const kind = q.kind(d);
    const trait = kind == .trait or kind == .trait_alias;
    const written = switch (kind) {
        .trait => try q.declaredPredicates(d),
        .trait_alias => try collect(q, d, .alias_proof),
        else => try declared(q, d),
    };
    const bare = @import("../types/cache.zig").Predicates{ .all = written };
    if (!trait and kind != .impl and kind != .fn_ and kind != .assoc_fn) return bare;
    if (!try q.impliedBounds(d)) return bare;
    var header = Header(@TypeOf(q)){ .q = q, .owner = d, .written = written };
    if (trait) {
        var supers: Set = .{};
        try supers.bounds(q, d, .{}, try lower.selfType(q, d), try traitBounds(q, d));
        for (supers.preds.items) |p| {
            if (q.types.tag(p) == .is_trait) _ = try header.visit(p);
        }
    } else if (kind == .impl) {
        const block = try q.impl(d);
        if (block.trait) |tr| {
            try header.include(tr.def, tr.args);
            _ = try header.visit(tr.args);
        } else _ = try header.visit(block.self);
    } else {
        // The body that says the errors of `Result<T, _>` is checked under these bounds.
        const sig = try q.outline(d);
        _ = try header.visit(sig.sig);
        if (sig.suspends()) _ = try header.visit(try signature.outlined(q, d));
    }
    if (header.origins.items.len == 0) return bare;
    return .{ .all = header.all.items, .origins = header.origins.items };
}

pub fn declared(q: anytype, d: Def) Error![]const ty.Pred {
    return collect(q, d, .header);
}

/// Notes in `receiver` the references to `Self` in the bounds of `d`, an `impl Trait` in the type of that receiver.
pub fn argumentLends(q: anytype, d: Def, receiver: *SelfBorrow) Error!void {
    var s: Set = .{};
    try s.argument(q, d, receiver);
}

fn collect(q: anytype, d: Def, which: Set.SelfBounds) Error![]const ty.Pred {
    switch (q.kind(d)) {
        .trait,
        .trait_alias,
        .fn_,
        .assoc_fn,
        .assoc_type,
        .assoc_const,
        .const_,
        .impl,
        .type_alias,
        .struct_,
        .union_,
        .enum_,
        => {},
        else => return &.{},
    }
    var s: Set = .{};
    const g = try q.generics(d);
    for (g.own, g.start..) |p, i| {
        if (p.hole != null) {
            const value = try p.term(q.types, @intCast(i));
            if (p.const_ty) |t| {
                try s.add(q, .{ .const_has_type = .{ .value = value, .ty = t } });
            } else {
                try s.sized(q, d, value);
            }
            continue;
        }
        if (p.def == d) continue;
        switch (q.node(p.def)) {
            .param_type => |x| try s.bounds(q, p.def, .{ .named = true }, try q.param(p.def), x.bounds),
            .ty_impl => try s.argument(q, p.def, null),
            .param_const => |x| {
                var c: Context = .{ .named = true };
                try s.add(q, .{ .const_has_type = .{
                    .value = try q.param(p.def),
                    .ty = try lower.lower(q, p.def, &c, x.ty),
                } });
            },
            .param_lifetime => |x| if (x.bounds.len > 0) try s.outlives(q, p.def, x.name, x.bounds),
            else => return q.fail(d, "generic parameter node"),
        }
    }
    switch (q.kind(d)) {
        .trait, .trait_alias => try s.collectSelfBounds(q, d, which),
        else => try s.clauses(q, d, .all),
    }
    for (g.own) |p| if (p.sort == .ty and p.def != d) try s.sized(q, d, try q.param(p.def));
    return s.preds.items;
}

/// The types of `where T:` with no bound. No predicate comes of such a clause, but the type has to be one that can
/// exist.
pub fn unbounded(q: anytype, d: Def, out: *ArrayList(Term), a: mem.Allocator) Error!void {
    const t = &q.source(d).tree;
    const g = switch (q.node(d)) {
        inline else => |x| if (@typeInfo(@TypeOf(x)) == .@"struct" and @hasField(@TypeOf(x), "generics"))
            x.generics
        else
            return,
    };
    if (g == .none) return;
    for (t.list(t.as(.generics, g).where_)) |n| {
        if (t.tag(n) == .where_bound) {
            const b = t.as(.where_bound, n);
            if (b.bounds.len != 0) continue;
            var c = try Context.clause(q, d, b.binder, b.bounds);
            const lowered = try lower.lower(q, d, &c, b.ty);
            const regions = try a.alloc(ty.Arg, b.binder.len);
            @memset(regions, .of(.region, .re_erased));
            try out.append(
                a,
                if (regions.len == 0)
                    lowered
                else
                    @import("../types/fold.zig").open(
                        q.types,
                        lowered,
                        try q.types.list(regions),
                    ) catch |err| switch (err) {
                        error.OutOfMemory => return error.OutOfMemory,
                        else => return q.gap(d, "binder of a where clause"),
                    },
            );
        }
    }
}

pub fn traitBounds(q: anytype, d: Def) Error!tree.List {
    return switch (q.node(d)) {
        .item_trait => |x| x.bounds,
        .item_trait_alias => |x| x.bounds,
        else => q.fail(d, "expected trait"),
    };
}

/// What follows from `T: d`. An alias stands for all it says, of other types as well.
pub fn superPredicates(q: anytype, d: Def) Error![]const ty.Pred {
    if (q.kind(d) == .trait_alias) return q.predicates(d);
    var s: Set = .{};
    try s.collectSelfBounds(q, d, .supertraits);
    return s.preds.items;
}

fn futureBounds(s: *Set, q: anytype, d: Def, sub: Term, owner: Def) Error!void {
    const output = try signature.declared(q, owner);
    const result = @import("../types/fold.zig").shift(q.types, output, 1) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => return q.gap(d, "async output binder"),
    };
    try s.positive(q, sub, q.lang(.future_trait) orelse return q.fail(d, "missing future trait"));
    try s.add(q, .{ .is_projection = .{
        .regions = 0,
        .def = q.lang(.future_output) orelse return q.fail(d, "missing future output"),
        .args = try q.types.list(&.{.of(.ty, sub)}),
        .term = .of(.ty, result),
    } });
}

/// The associated type of the iterator trait: what `next` gives.
pub fn walkItem(q: anytype, d: Def) Error!Def {
    const tr = q.lang(.iterator) orelse return q.fail(d, "missing iterator trait");
    for ((try q.trait(tr)).items) |item| if (q.kind(item) == .assoc_type) return item;
    return q.fail(d, "missing iterator item");
}

/// `Iterator<Item = T>` for the walk that a call of `fn f(..) yields T` gives.
fn walkBounds(s: *Set, q: anytype, d: Def, sub: Term, owner: Def) Error!void {
    const each = try signature.declared(q, owner);
    const result = @import("../types/fold.zig").shift(q.types, each, 1) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => return q.gap(d, "yielded type binder"),
    };
    try s.positive(q, sub, q.lang(.iterator) orelse return q.fail(d, "missing iterator trait"));
    try s.add(q, .{ .is_projection = .{
        .regions = 0,
        .def = try walkItem(q, d),
        .args = try q.types.list(&.{.of(.ty, sub)}),
        .term = .of(.ty, result),
    } });
}

pub fn itemBounds(q: anytype, d: Def) Error![]const ty.Pred {
    var s: Set = .{};
    if (q.kind(d) == .assoc_type) {
        const sub = try q.types.make(.{ .alias = .{ .kind = .projection, .def = d, .args = try q.identity(d) } });
        try s.bounds(q, d, .{ .named = true }, sub, q.node(d).item_type.bounds);
        // `trait T where Self::X: B` promises that of `X` to every user, as `type X: B` does.
        const owner = q.parent(d) orelse return q.fail(d, "associated type without parent");
        if (q.kind(owner) == .trait) try s.clauses(q, owner, .{ .of_item = .{ .def = d, .ty = sub } });
        try s.sized(q, d, sub);
        return s.preds.items;
    }
    if (q.kind(d) != .opaque_type) return q.fail(d, "expected associated or opaque type");
    const owner = query.definer(q, d) orelse return q.fail(d, "opaque without parent");
    const raw = try q.typeOf(d);
    const original = q.types.items(q.types.field(raw, .alias, .args));
    const count = if (q.kind(owner) == .fn_ or q.kind(owner) == .assoc_fn) (try q.outline(owner)).regions else 0;
    const regions = try q.a.alloc(ty.Arg, count);
    @memset(regions, .of(.region, .re_erased));
    const args = try q.a.dupe(ty.Arg, original);
    // Captured signature regions become parameters after the owner's generics.
    // Their new positions need not be contiguous in the original binder.
    for (args, 0..) |*arg, i| {
        const r = q.types.get(arg.term());
        if (r != .re_bound) continue;
        if (r.re_bound.index >= count) return q.fail(d, "opaque capture outside signature");
        arg.* = .of(.region, try q.types.make(.{ .re_param = .{ .index = @intCast(i), .name = .empty } }));
        regions[r.re_bound.index] = arg.*;
    }
    const sub = try q.types.make(.{ .alias = .{ .kind = .opaque_, .def = d, .args = try q.types.list(args) } });
    switch (q.node(d)) {
        .ty_impl => |x| {
            var ctx: Context = .{ .depth = 1 };
            if (q.kind(owner) == .fn_ or q.kind(owner) == .assoc_fn) {
                const sig = try q.outline(owner);
                if (sig.elided) |r| {
                    ctx.output = @import("../types/fold.zig").shift(q.types, r, 1) catch |err| switch (err) {
                        error.OutOfMemory => return error.OutOfMemory,
                        else => return q.gap(d, "opaque lifetime binder"),
                    };
                }
            }
            try s.bounds(q, d, ctx, sub, x.bounds);
        },
        .item_fn => |f| if (f.flags.is_async)
            try futureBounds(&s, q, d, sub, owner)
        else if (f.flags.is_gen)
            try walkBounds(&s, q, d, sub, owner)
        else
            return q.gap(d, "opaque function"),
        else => return q.fail(d, "opaque without explicit bounds"),
    }
    const mapping = try q.types.list(regions);
    for (s.preds.items) |*p| {
        p.* = @import("../types/fold.zig").open(q.types, p.*, mapping) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            else => return q.fail(d, "opaque bound substitution"),
        };
    }
    try s.sized(q, d, sub);
    return s.preds.items;
}

fn less(_: void, a: Def, b: Def) bool {
    return a.raw() < b.raw();
}

/// The lifetime that `tr`, or any trait above it, asks of every implementor, under the object's own binder.
fn objectDefault(q: anytype, d: Def, tr: paths.TraitRef, regions: u32) Error!?Term {
    return objectBound(q, d, tr, regions) catch |err| switch (err) {
        error.MissingArgument,
        error.WrongArgumentSort,
        error.BinderOverflow,
        error.FoldOverflow,
        error.NotFreeVariable,
        => q.fail(d, "object lifetime substitution"),
        else => |e| e,
    };
}

/// To outlive every lifetime is to outlive `'static`, so that is what each binder is opened with.
fn objectBound(
    q: anytype,
    d: Def,
    tr: paths.TraitRef,
    regions: u32,
) (Error || @import("../types/fold.zig").Error)!?Term {
    const fold = @import("../types/fold.zig");
    const Trait = struct { def: Def, args: Term };
    var above: std.array_hash_map.Auto(Trait, void) = .empty;
    try above.put(q.a, .{ .def = tr.def, .args = try unbound(q, tr.args, regions) }, {});
    const self = q.types.items(tr.args)[0].term();
    var found: ?Term = null;
    var ambiguous = false;
    var i: usize = 0;
    while (i < above.count()) : (i += 1) {
        const at = above.keys()[i];
        for (try q.superPredicates(at.def)) |raw| switch (q.types.get(try fold.subst(q.types, raw, at.args))) {
            .outlives_ty => |o| {
                if (try unbound(q, o.ty, o.regions) != self) continue;
                const r = try unbound(q, o.region, o.regions);
                if (r == ty.Term.re_static) return r;
                if (found != null and r != found) ambiguous = true;
                found = r;
            },
            .is_trait => |x| {
                const args = try unbound(q, x.args, x.regions);
                if (x.polarity != .positive or q.types.items(args)[0].term() != self) continue;
                if (above.count() == 1024) return q.gap(d, "supertraits that grow without end");
                try above.put(q.a, .{ .def = x.trait, .args = args }, {});
            },
            else => {},
        };
    }
    if (ambiguous) return q.fail(d, "E0227");
    return if (found) |r| try fold.shift(q.types, r, 1) else null;
}

/// Refuses `dyn for<'a> A<&'a u8>` where `trait A<T>: B<X = T>`: `X` is one type of the object, and `'a` is any. Takes
/// out of `listed` what a supertrait says as well: `dyn B<X = u8, Y = i8>` is `dyn B<Y = i8>` where `trait B: A<X =
/// u8>`.
fn objectBindings(q: anytype, d: Def, tr: paths.TraitRef, regions: u32, listed: *ArrayList(ty.Arg)) Error!void {
    // The trait itself is the first of `listed`.
    const own = q.types.flags(tr.args).outer != 0;
    if (!own and listed.items.len == 1) return;
    const Trait = @FieldType(ty.Kind, "is_trait");
    var above: std.array_hash_map.Auto(Trait, void) = .empty;
    try above.put(
        q.a,
        .{ .regions = regions, .trait = tr.def, .args = tr.args, .constness = .not, .polarity = .positive },
        {},
    );
    const self = q.types.items(tr.args)[0];
    var i: usize = 0;
    while (i < above.count()) : (i += 1) {
        const at = above.keys()[i];
        for (try q.superPredicates(at.trait)) |raw| {
            if (q.types.tag(raw) != .is_trait and q.types.tag(raw) != .is_projection) continue;
            const said = @import("../types/solve/bounds.zig").implied(q.types, at, raw) catch |err| switch (err) {
                error.OutOfMemory => return error.OutOfMemory,
                else => return q.fail(d, "object supertrait substitution"),
            };
            switch (q.types.get(said)) {
                .is_trait => |x| {
                    if (x.polarity != .positive or q.types.items(x.args)[0] != self) continue;
                    if (above.count() == 1024) return q.gap(d, "supertraits that grow without end");
                    try above.put(q.a, x, {});
                },
                .is_projection => |x| if (q.types.items(x.args)[0] == self) {
                    if (own) try constrained.check(q, d, .bound, q.types.items(x.args), x.term.term());
                    const same = try q.types.make(.{ .exists_projection = .{
                        .def = x.def,
                        .args = try q.types.list(q.types.items(x.args)[1..]),
                        .term = x.term,
                    } });
                    if (mem.indexOfScalar(ty.Arg, listed.items, .of(.ty, same))) |at_| _ = listed.orderedRemove(at_);
                },
                else => {},
            }
        }
    }
}

/// An object type says the value of each associated type that a caller could name: no impl is there to ask.
fn objectValues(q: anytype, d: Def, tr: paths.TraitRef, said: []const ty.Arg) Error!void {
    if (q.kind(tr.def) != .trait) return;
    const fold = @import("../types/fold.zig");
    next: for (try q.valueless(tr.def)) |open| {
        const want = q.types.get(try erased(q, d, fold.substErase(q.types, open, tr.args))).alias;
        for (said) |x| switch (q.types.get(x.term())) {
            .exists_projection => |v| if (v.def == want.def) {
                const args = q.types.items(try erased(q, d, fold.erase(q.types, v.args)));
                if (mem.eql(ty.Arg, args, q.types.items(want.args)[1..])) continue :next;
            },
            else => {},
        };
        return q.fail(d, "E0191");
    }
}

fn erased(q: anytype, d: Def, t: anyerror!Term) Error!Term {
    return t catch |err| switch (err) {
        error.OutOfMemory => error.OutOfMemory,
        else => q.fail(d, "object supertrait substitution"),
    };
}

fn unbound(q: anytype, t: Term, regions: u32) !Term {
    const args = try q.a.alloc(ty.Arg, regions);
    @memset(args, .of(.region, .re_static));
    return @import("../types/fold.zig").open(q.types, t, try q.types.list(args));
}

/// Refuses a bound on an associated type in the arguments of `path`, the trait of an object.
fn onlyValues(q: anytype, d: Def, path: tree.Index) Error!void {
    const t = &q.source(d).tree;
    const args = t.lastArgs(path);
    if (args == .none or t.tag(args) != .angle_args) return;
    for (t.list(t.as(.angle_args, args).args)) |n| {
        if (t.tag(n) == .assoc_bound)
            return q.failAt(d, n, "E0191 a trait object gives an associated type a value: `X = T`, not a bound");
    }
}

/// `nodes` are the bounds after `dyn`, or the one path of a bare trait.
pub fn dynamic(q: anytype, d: Def, c: *Context, nodes: []const tree.Index) Error!Term {
    const t = &q.source(d).tree;
    var explicit: ?Term = null;
    var autos: ArrayList(Def) = .empty;
    var out: ArrayList(ty.Arg) = .empty;
    var principal: ?paths.TraitRef = null;
    var regions: u32 = 0;
    for (nodes) |node| {
        if (t.tag(node) == .bound_outlives) {
            if (explicit != null) return q.fail(d, "E0226");
            explicit = try region(q, d, c, t.as(.bound_outlives, node).lifetime);
        }
    }
    var s: Set = .{};
    const inner = c.inside();
    for (nodes) |node| {
        if (t.tag(node) == .bound_outlives) continue;
        const flags: tree.BoundFlags, const path = switch (t.get(node)) {
            .bound_trait => |b| .{ b.flags, b.path },
            .ty_path => |x| .{ .{}, x.path },
            else => return q.fail(d, "invalid object bound"),
        };
        try onlyValues(q, d, path);
        if (flags.maybe or flags.negative or flags.maybe_const or flags.is_const) {
            return q.gap(d, "qualified object bound");
        }
        s.preds.clearRetainingCapacity();
        // Existentials omit argument zero. Use a distinct placeholder while
        // elaborating the principal's associated bindings.
        const self = try q.types.make(.{ .placeholder = .{ .universe = std.math.maxInt(u32), .id = 0 } });
        try s.bound(q, d, inner, self, node);
        for (s.preds.items) |p| switch (q.types.get(p)) {
            .is_trait => |tr| {
                const args = q.types.items(tr.args);
                if (args.len == 0 or args[0].term() != self) return q.gap(d, "object bound on another type");
                if ((try q.trait(tr.trait)).flags.auto) {
                    if (args.len != 1) return q.gap(d, "generic auto trait");
                    try autos.append(q.a, tr.trait);
                } else {
                    if (principal != null) return q.fail(d, "E0225");
                    principal = .{ .def = tr.trait, .args = tr.args };
                    regions = @max(regions, tr.regions);
                    const tail = try q.types.list(args[1..]);
                    if (q.types.flags(tail).has_placeholder) return q.fail(d, "object default references Self");
                    try out.append(
                        q.a,
                        .of(.ty, try q.types.make(.{ .exists_trait = .{ .trait = tr.trait, .args = tail } })),
                    );
                }
            },
            .is_projection => |proj| {
                const args = q.types.items(proj.args);
                if (args.len == 0 or args[0].term() != self) return q.gap(d, "object projection");
                regions = @max(regions, proj.regions);
                const tail = try q.types.list(args[1..]);
                if (q.types.flags(tail).has_placeholder) return q.fail(d, "object projection references Self");
                for (out.items) |given| switch (q.types.get(given.term())) {
                    .exists_projection => |x| if (x.def == proj.def) return q.fail(d, "E0719"),
                    else => {},
                };
                try out.append(
                    q.a,
                    .of(
                        .ty,
                        try q.types.make(.{ .exists_projection = .{
                            .def = proj.def,
                            .args = tail,
                            .term = proj.term,
                        } }),
                    ),
                );
            },
            else => return q.gap(d, "object predicate"),
        };
    }
    if (principal) |tr| try objectBindings(q, d, tr, regions, &out);
    mem.sort(Def, autos.items, {}, less);
    for (autos.items, 0..) |tr, i| {
        if (i != 0 and autos.items[i - 1] == tr) continue;
        try out.append(q.a, .of(.ty, try q.types.make(.{ .exists_auto = .{ .trait = tr } })));
    }
    if (out.items.len == 0) return q.fail(d, "E0224");
    if (principal) |tr| try objectValues(q, d, tr, out.items);
    // A lifetime the trait asks of every implementor wins over the enclosing type's.
    const bound = if (explicit == null) if (principal) |tr| try objectDefault(q, d, tr, regions) else null else null;
    // The object's own binder encloses its lifetime too. A body infers what it leaves out.
    const r: Term = bound orelse
        if (explicit orelse c.object) |x| @import("../types/fold.zig").shift(q.types, x, 1) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            else => return q.fail(d, "object lifetime binder"),
        } else if (c.holes == null) .re_static else .re_erased;
    return q.types.make(.{ .dynamic = .{ .regions = regions, .preds = try q.types.list(out.items), .region = r } });
}

fn rooted(ts: ty.Types, subject: Term) bool {
    var t = subject;
    while (ts.tag(t) == .alias and ts.field(t, .alias, .kind) == .projection)
        t = ts.items(ts.field(t, .alias, .args))[0].term();
    return ts.tag(t) == .param;
}

fn assumption(ts: ty.Types, pred: Term) bool {
    const k = ts.get(pred);
    if (ts.flags(pred).outer != 0) return false;
    if (k == .is_trait) return rooted(ts, ts.items(k.is_trait.args)[0].term());
    if (k == .is_projection) return rooted(ts, ts.items(k.is_projection.args)[0].term());
    if (k == .outlives_ty) return rooted(ts, k.outlives_ty.ty);
    return (k == .outlives_region or k == .const_holds) and ts.flags(pred).has_param;
}

fn Header(comptime Q: type) type {
    return struct {
        q: Q,
        owner: Def,
        written: []const Term,
        all: ArrayList(Term) = .empty,
        origins: ArrayList(Def) = .empty,
        seen: IdMap(Term, void) = .empty,
        depth: usize = 0,

        fn include(h: *@This(), source: Def, args: Term) Error!void {
            const q = h.q;
            for (try q.declaredPredicates(source)) |p| {
                const pred = try paths.subst(q, h.owner, p, args);
                if (!assumption(q.types, pred)) continue;
                if (h.all.items.len == 0) try h.all.appendSlice(q.a, h.written);
                if (mem.findScalar(Term, h.all.items, pred) != null) continue;
                try h.all.append(q.a, pred);
                try h.origins.append(q.a, source);
            }
        }

        pub fn visit(h: *@This(), term: Term) Error!Term {
            const q = h.q;
            const ts = q.types;
            if (!ts.flags(term).has_param or (try h.seen.getOrPut(q.a, term)).found_existing) return term;
            if (h.depth == ty.nesting_limit) return q.gap(h.owner, "header nesting limit");
            h.depth += 1;
            defer h.depth -= 1;
            const k = ts.get(term);
            if (k == .adt) try h.include(k.adt.def, k.adt.args);
            if (k == .is_trait) try h.include(k.is_trait.trait, k.is_trait.args);
            if (k == .alias and k.alias.kind == .projection) {
                const tr = q.parent(k.alias.def) orelse return q.fail(h.owner, "missing associated parent");
                try h.include(tr, k.alias.args);
            }
            if (k == .dynamic) {
                for (ts.items(k.dynamic.preds)) |arg| {
                    const p = ts.get(arg.term());
                    if (p == .exists_trait) {
                        try h.include(
                            p.exists_trait.trait,
                            try @import("../types/solve/root.zig").concat(
                                ts,
                                &.{.of(.ty, term)},
                                ts.items(p.exists_trait.args),
                            ),
                        );
                    }
                }
            }
            return @import("../types/fold.zig").mapChildren(ts, term, h);
        }
    };
}
