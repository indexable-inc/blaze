//! Instantiate paths at the use site. Trait references include the subject at slot zero.
const std = @import("std");
const IdMap = @import("../map.zig").Map;
const ids = @import("../ids.zig");
const tree = @import("../syntax/tree.zig");
const ty = @import("../types/ty.zig");
const fold = @import("../types/fold.zig");
const lo = @import("lower.zig");
const Context = @import("context.zig").Context;
const Said = @import("context.zig").Said;
const Error = @import("../types/query.zig").Error;
const Def = ids.Def;
const Index = tree.Index;
const generics = @import("generics.zig");

const wrong_argument_count = "E0107";
const argument_order = "E0747";
const not_a_trait = "E0404";
const no_such_associated = "E0220";
const arguments_refused = "E0109";
pub const TraitRef = struct { def: Def, args: ty.List };

pub fn subst(q: anytype, d: Def, term: ty.Term, list: ty.List) Error!ty.Term {
    return fold.subst(q.types, term, list) catch |e| switch (e) {
        error.OutOfMemory => error.OutOfMemory,
        else => q.fail(d, "type argument substitution"),
    };
}

fn segmentArgs(q: anytype, d: Def, seg: Index) Index {
    return q.source(d).tree.as(.segment, seg).args;
}

/// The bounds of a type that is a trait object, or null for any other type.
/// Before 2021 a path to a trait is one without `dyn`. The path's own token
/// decides, so a macro keeps the edition of the crate that wrote it, also for a path that it is given.
pub fn object(q: anytype, d: Def, at: *const Index) ?[]const Index {
    const n = at.*;
    const src = q.source(d);
    const tr = &src.tree;
    if (tr.tag(n) == .ty_dyn) return tr.list(tr.as(.ty_dyn, n).bounds);
    if (tr.tag(n) != .ty_path) return null;
    const token = @backingInt(tr.token(n));
    const bare = src.tokens.origin != .file and src.tokens.origin.at(token).wrap == .bare;
    if (!bare and @backingInt(src.tokens.editionAt(token)) >= @backingInt(ids.Edition.rust2021)) return null;
    const p = tr.as(.ty_path, n).path;
    if (tr.as(.path, p).qself != .none) return null;
    const r = q.path(d, p) orelse return null;
    if (r.unresolved != 0 or r.res != .def) return null;
    return switch (q.kind(r.res.def)) {
        .trait, .trait_alias => at[0..1],
        else => null,
    };
}

pub fn unparen(tr: *const tree.Tree, n: Index) Index {
    var node = n;
    while (tr.tag(node) == .ty_paren) node = tr.as(.ty_paren, node).ty;
    return node;
}

// A containing parameter's outlives requirement takes precedence over
// the trait's own object default. Only the immediately enclosing type counts.
fn objectRegion(q: anytype, d: Def, n: Index, param: Def, prefix: []const ty.Arg) Error!?ty.Region {
    const tr = &q.source(d).tree;
    var node = unparen(tr, n);
    for (object(q, d, &node) orelse return null) |b| if (tr.tag(b) == .bound_outlives) return null;
    const owner = q.parent(param) orelse return q.fail(d, "object parameter owner");
    const subject = try q.param(param);
    var answer: ?ty.Region = null;
    for (try q.predicates(owner)) |pred| {
        const p = q.types.get(pred);
        if (p != .outlives_ty or p.outlives_ty.ty != subject) continue;
        if (p.outlives_ty.regions != 0) return q.gap(d, "higher-ranked parameter lifetime");
        const r = try subst(q, d, p.outlives_ty.region, try q.types.list(prefix));
        if (answer != null and answer != r) return q.fail(d, "E0228");
        answer = r;
    }
    return answer;
}

fn fieldContext(c: *const Context) bool {
    var scope = c;
    while (!scope.shut) scope = scope.around orelse return true;
    return false;
}

pub fn args(q: anytype, d: Def, c: *Context, target: Def, arguments: Index, prefix: ty.List) Error!ty.List {
    return argumentsFor(q, d, c, target, arguments, prefix, null);
}

fn argumentsFor(
    q: anytype,
    d: Def,
    c: *Context,
    target: Def,
    arguments: Index,
    prefix: ty.List,
    selected: ?[]const bool,
) Error!ty.List {
    const tr = &q.source(d).tree;
    const g = try q.generics(target);
    const supplied = q.types.items(prefix);
    if (supplied.len > g.count()) return q.fail(d, wrong_argument_count);
    const nodes: []const Index = if (arguments == .none) &.{} else switch (tr.get(arguments)) {
        .angle_args => |a| tr.list(a.args),
        .paren_args => |a| {
            if (g.count() != supplied.len + 1 or !((try q.trait(target)).flags.paren_sugar)) return q.fail(d, "E0658");
            const inputs = try q.a.alloc(ty.Arg, a.inputs.len);
            var said: Said = .{};
            c.said = &said;
            c.said_depth = 0;
            for (tr.list(a.inputs), inputs) |n, *arg| arg.* = .of(.ty, try lo.lower(q, d, c, n));
            c.input = false;
            c.said = null;
            c.output = said.output();
            const tuple = try q.types.make(.{ .tuple = .{ .elems = try q.types.list(inputs) } });
            const all = try q.a.alloc(ty.Arg, g.count());
            @memcpy(all[0..supplied.len], supplied);
            all[supplied.len] = .of(.ty, tuple);
            return q.types.list(all);
        },
        else => return q.gap(d, "return type notation"),
    };
    // Associated constraints belong to the predicate, not to the argument vector.
    var stop = nodes.len;
    for (nodes, 0..) |n, i| switch (tr.tag(n)) {
        .assoc_eq, .assoc_bound => {
            if (q.kind(target) != .trait and q.kind(target) != .trait_alias) return q.fail(d, "E0229");
            stop = @min(i, stop);
        },
        else => if (i > stop) return q.fail(d, argument_order),
    };
    // All lifetimes are written or none is. One in the wrong place is another fault.
    var regions: usize = 0;
    for (nodes) |n| regions += @intFromBool(tr.tag(n) == .lifetime);
    const written = regions != 0;
    if (regions != 0) {
        for (supplied.len..g.count()) |i| {
            if (g.at(@intCast(i)).sort != .region) continue;
            if (regions == 0) return q.fail(d, wrong_argument_count);
            regions -= 1;
        }
        if (regions != 0) return q.fail(d, wrong_argument_count);
    }
    if (supplied.len == g.count()) return if (stop == 0) prefix else q.fail(d, wrong_argument_count);
    var local: [12]ty.Arg = undefined;
    const all = if (g.count() <= local.len) local[0..g.count()] else try q.a.alloc(ty.Arg, g.count());
    @memcpy(all[0..supplied.len], supplied);
    var at: usize = 0;
    for (supplied.len..all.len) |i| {
        const p = g.at(@intCast(i));
        const n = if (at < stop) nodes[at] else Index.none;
        const region = n != .none and tr.tag(n) == .lifetime;
        if (selected) |used| {
            if (!used[i]) {
                if (n != .none and (p.sort != .region or region)) at += 1;
                all[i] = .of(p.sort, try p.term(q.types, @intCast(i)));
                continue;
            }
        }
        if (p.sort == .region and !region) {
            if (written) return q.fail(d, argument_order);
            // Only a type's own name may leave them out: what a trait's item borrows from is not to be seen there.
            if (q.kind(target) == .assoc_type) return q.fail(d, wrong_argument_count);
            // A hidden region is explicit in fields, even when a sibling
            // field already established the enclosing type's lifetime.
            if (q.kind(d) == .field and fieldContext(c) and try generics.fieldOwner(q, d) != null) {
                const message = try std.fmt.allocPrint(
                    q.a,
                    "missing lifetime in field, write `{s}<'_>`",
                    .{q.text(q.name(target))},
                );
                defer q.a.free(message);
                return q.fail(d, message);
            }
            all[i] = .of(.region, if (p.synthetic) try lo.lifetime(q, d, c, .none) else try lo.hidden(q, d, c));
            continue;
        }
        if (n == .none) {
            const default = p.default orelse return q.fail(d, wrong_argument_count);
            all[i] = .of(p.sort, try subst(q, d, default.term(), try q.types.list(all[0..i])));
            continue;
        }
        if (region and p.sort != .region) return q.fail(d, argument_order);
        at += 1;
        const value = switch (p.sort) {
            .region => try lo.lifetime(q, d, c, @fromBackingInt(@backingInt(tr.token(n)))),
            .ty => blk: {
                if (tr.tag(n) == .arg_const) return q.fail(d, argument_order);
                const saved = c.object;
                defer c.object = saved;
                c.object = try objectRegion(q, d, n, p.def, all[0..i]);
                break :blk try lo.lower(q, d, c, n);
            },
            .const_ => blk: {
                const declared = try q.typeOf(p.def);
                const expected = if (q.types.flags(declared).has_param)
                    try subst(q, d, declared, try q.types.list(all[0..i]))
                else
                    declared;
                break :blk try lo.constant(q, d, c, n, expected);
            },
        };
        all[i] = .of(p.sort, value);
    }
    if (at != stop) return q.fail(d, wrong_argument_count);
    return q.types.list(all);
}

/// The name that says what a path is.
fn lastSegment(q: anytype, d: Def, n: Index) Index {
    const tr = &q.source(d).tree;
    const segments = tr.list(tr.as(.path, n).segments);
    return if (segments.len == 0) n else segments[segments.len - 1];
}

pub fn makeRef(q: anytype, d: Def, c: *Context, target: Def, seg: Index, subject: ty.Ty) Error!TraitRef {
    switch (q.kind(target)) {
        .trait, .trait_alias => {},
        else => return q.failAt(d, seg, not_a_trait),
    }
    const prefix = try q.types.list(&.{.of(.ty, subject)});
    return .{ .def = target, .args = try args(q, d, c, target, segmentArgs(q, d, seg), prefix) };
}

/// What the names step says of a path. `what` is for a path it does not know, which is a fault of ours.
pub fn resolved(q: anytype, d: Def, n: Index, what: []const u8) Error!@import("../names/defs.zig").Partial {
    const r = q.path(d, n) orelse return q.fail(d, what);
    return if (r.res == .err) q.report(d, .blocked, "refused name") else r;
}

pub fn traitRef(q: anytype, d: Def, c: *Context, n: Index, subject: ty.Ty) Error!TraitRef {
    const tr = &q.source(d).tree;
    const segments = tr.list(tr.as(.path, n).segments);
    const r = try resolved(q, d, n, "unresolved trait");
    if (segments.len == 0 or r.unresolved != 0 or r.res != .def) return q.failAt(d, lastSegment(q, d, n), not_a_trait);
    return makeRef(q, d, c, r.res.def, segments[segments.len - 1], subject);
}

/// `list` without the binder around it, whose lifetimes join another binder after its first `into`.
/// Without one they become erased: an item cannot say which they are, and a body infers them.
fn unbound(q: anytype, d: Def, regions: u32, list: ty.List, into: ?u32) Error!ty.List {
    if (regions == 0) return list;
    const opened = try q.a.alloc(ty.Arg, regions);
    defer q.a.free(opened);
    for (opened, 0..) |*r, i| {
        r.* = .of(
            .region,
            if (into) |n|
                try q.types.make(.{ .re_bound = .{ .depth = 0, .index = n + @as(u32, @intCast(i)) } })
            else
                .re_erased,
        );
    }
    return fold.open(q.types, list, try q.types.list(opened)) catch |e| switch (e) {
        error.OutOfMemory => error.OutOfMemory,
        else => q.fail(d, "bound lifetimes of a trait"),
    };
}

/// Whether a lifetime of `list` is one that `unbound` erased.
fn uninferred(q: anytype, d: Def, list: ty.List) Error!bool {
    var walk: struct {
        ts: ty.Types,
        found: bool = false,

        pub fn visit(w: *@This(), t: ty.Term) anyerror!ty.Term {
            w.found = w.found or t == ty.Term.re_erased;
            return fold.mapChildren(w.ts, t, w);
        }
    } = .{ .ts = q.types };
    _ = walk.visit(list) catch |e|
        return if (e == error.OutOfMemory) error.OutOfMemory else q.fail(d, "lifetimes of a trait");
    return walk.found;
}

/// The predicate as a supertrait of `tr`. `trait T: P<X: Q>` also says `Self::X: Q`, whose items are not those of `Self`.
fn supertrait(q: anytype, tr: Def, pred: ty.Pred) Error!?@FieldType(ty.Kind, "is_trait") {
    const p = q.types.get(pred);
    if (p != .is_trait or p.is_trait.polarity == .negative) return null;
    return if (q.types.items(p.is_trait.args)[0].term() == try lo.selfType(q, tr)) p.is_trait else null;
}

// Deduplicate diamonds by instantiated trait, not just by trait definition.
pub const Search = struct {
    name: ids.Symbol,
    found: ?TraitRef = null,
    /// The lifetimes of the binder that a constraint is read under. A supertrait's `for<'a>` adds its own to it:
    /// `T: S<X = u8>` with `S: for<'a> P<'a>` says `for<'a> <T as P<'a>>::X == u8`. Null erases them.
    binder: ?u32 = null,
    /// `binder` where the item was found.
    under: u32 = 0,
    small: [8]u64 = undefined,
    used: usize = 0,
    spill: IdMap(u64, void) = .empty,
    /// Whether a trait or one above it declares `name`.
    declares: IdMap(Def, bool) = .empty,

    // Resolve the subject syntactically. Lowering the enclosing type here
    // would need the very projection we are trying to resolve.
    pub fn source(s: *Search, q: anytype, d: Def, n: Index, subject: ty.Ty) Error!void {
        const t = &q.source(d).tree;
        const path_node = t.as(.path, n);
        const r = q.path(d, n) orelse return;
        if (r.res != .def) return;
        const qualified = path_node.trait_len != 0;
        if (!qualified and r.unresolved != 0) return;
        var target = r.res.def;
        if (qualified and q.kind(target) == .assoc_type) target = q.parent(target) orelse return;
        const kind = q.kind(target);
        const trait = kind == .trait or kind == .trait_alias;
        if (!trait and kind != .struct_ and kind != .enum_ and kind != .union_) return;
        const segments = t.list(path_node.segments);
        const end = if (qualified) path_node.trait_len else segments.len;
        if (end == 0 or end > segments.len) return;
        const given = segmentArgs(q, d, segments[end - 1]);
        if (given == .none or t.tag(given) != .angle_args) return;
        const g = try q.generics(target);
        var slot: u32 = @intFromBool(trait);
        for (t.list(t.as(.angle_args, given).args)) |node| {
            if (t.tag(node) == .lifetime) continue;
            while (slot < g.count() and g.at(slot).sort == .region) slot += 1;
            if (slot >= g.count()) return;
            defer slot += 1;
            const bare = unparen(t, node);
            if (t.tag(bare) != .ty_path) continue;
            const arg = q.path(d, t.as(.ty_path, bare).path) orelse continue;
            if (arg.unresolved != 0 or arg.res != .def or q.kind(arg.res.def) != .param_type) continue;
            if (try q.param(arg.res.def) != subject) continue;
            for (try q.declaredPredicates(target)) |pred| {
                const k = q.types.get(pred);
                if (k != .is_trait or k.is_trait.polarity == .negative) continue;
                const candidate = k.is_trait;
                const parts = q.types.items(candidate.args);
                if (q.types.tag(parts[0].term()) != .param or q.types.field(parts[0].term(), .param, .index) != slot) {
                    continue;
                }
                if (!try s.leads(q, candidate.trait)) continue;
                const actual = blk: {
                    if (parts.len == 1) break :blk try q.types.list(&.{.of(.ty, subject)});
                    const used = try q.a.alloc(bool, g.count());
                    defer q.a.free(used);
                    @memset(used, false);
                    var mentions = @import("unused.zig").Mentions{ .ts = q.types, .used = used };
                    defer mentions.seen.deinit(q.types.allocator());
                    _ = mentions.visit(candidate.args) catch |err| return q.failed(d, err);
                    // An omitted default can itself depend on an earlier slot.
                    var i = g.count();
                    while (i != 0) {
                        i -= 1;
                        if (used[i]) {
                            if (g.at(i).default) |arg_default| {
                                _ = mentions.visit(arg_default.term()) catch |err| return q.failed(d, err);
                            }
                        }
                    }
                    var ctx: Context = .{ .input = true, .regions = (try q.generics(d)).late_regions };
                    const prefix = if (trait) prefix: {
                        const base_ty: ty.Term = if (!used[0]) .err else if (qualified)
                            try lo.lower(q, d, &ctx, path_node.qself)
                        else if (q.kind(d) == .impl or q.kind(d) == .trait)
                            try lo.selfType(q, d)
                        else
                            return q.fail(d, no_such_associated);
                        break :prefix try q.types.list(&.{.of(.ty, base_ty)});
                    } else ty.Term.no_args;
                    const actuals = try argumentsFor(q, d, &ctx, target, given, prefix, used);
                    break :blk try subst(q, d, try unbound(q, d, candidate.regions, candidate.args, null), actuals);
                };
                try s.visit(q, d, .{ .def = candidate.trait, .args = actual });
            }
        }
    }

    /// False when `r` was met before.
    fn enter(s: *Search, q: anytype, d: Def, r: TraitRef) Error!bool {
        const key = @as(u64, r.def.raw()) << 32 | @backingInt(r.args);
        for (s.small[0..s.used]) |k| if (k == key) return false;
        if (s.used < s.small.len) {
            s.small[s.used] = key;
            s.used += 1;
            return true;
        }
        if ((try s.spill.getOrPut(q.a, key)).found_existing) return false;
        if (s.spill.count() > 256) return q.gap(d, "supertrait expansion limit");
        return true;
    }

    /// Looks at each trait once, whatever its arguments.
    fn leads(s: *Search, q: anytype, tr: Def) Error!bool {
        const known = try s.declares.getOrPut(q.a, tr);
        if (known.found_existing) return known.value_ptr.*;
        // For a cycle, which its own query refuses.
        known.value_ptr.* = false;
        const found = found: {
            for (q.children(tr)) |item| if (q.kind(item) == .assoc_type and q.name(item) == s.name) break :found true;
            for (try q.superPredicates(tr)) |pred| {
                const super = try supertrait(q, tr, pred) orelse continue;
                if (try s.leads(q, super.trait)) break :found true;
            }
            break :found false;
        };
        try s.declares.put(q.a, tr, found);
        return found;
    }

    fn visit(s: *Search, q: anytype, d: Def, r: TraitRef) Error!void {
        if (!try s.enter(q, d, r)) return;
        try s.own(q, d, r);
        for (try q.superPredicates(r.def)) |pred| {
            const super = try supertrait(q, r.def, pred) orelse continue;
            // Not for the usual few supertraits, where it would cost more than it saves.
            if (s.used == s.small.len and !try s.leads(q, super.trait)) continue;
            const outer = s.binder;
            defer s.binder = outer;
            if (outer) |n| {
                s.binder = std.math.add(u32, n, super.regions) catch return q.gap(d, "supertrait expansion limit");
            }
            try s.visit(q, d, .{
                .def = super.trait,
                .args = try subst(q, d, try unbound(q, d, super.regions, super.args, outer), r.args),
            });
        }
    }

    fn own(s: *Search, q: anytype, d: Def, r: TraitRef) Error!void {
        for (q.children(r.def)) |item| {
            if (q.kind(item) != .assoc_type or q.name(item) != s.name) continue;
            if (s.found != null) return q.fail(d, "E0221");
            s.found = .{ .def = item, .args = r.args };
            s.under = s.binder orelse 0;
            return;
        }
    }

    // Decide whether the trait contributes before lowering any argument.
    // Otherwise T: A<T::X> + B recurses into A while searching B for X.
    fn bound(s: *Search, q: anytype, d: Def, c: *Context, n: Index, subject: ty.Ty) Error!void {
        const r = try resolved(q, d, n, "unresolved projection bound");
        if (r.res != .def or r.unresolved != 0) return q.failAt(d, lastSegment(q, d, n), not_a_trait);
        const target = r.res.def;
        if (q.kind(target) != .trait and q.kind(target) != .trait_alias) {
            return q.failAt(d, lastSegment(q, d, n), not_a_trait);
        }
        var probe: Search = .{ .name = s.name };
        try probe.visit(q, d, .{ .def = target, .args = try q.identity(target) });
        if (probe.found == null) return;
        const written = try traitRef(q, d, c, n, subject);
        // What a bound that contributes says of its items is part of the answer: `T: Iterator<Item = T::Item>` is a
        // cycle.
        const tr = &q.source(d).tree;
        const segments = tr.list(tr.as(.path, n).segments);
        const given = tr.as(.segment, segments[segments.len - 1]).args;
        if (given != .none and tr.tag(given) == .angle_args) {
            for (tr.list(tr.as(.angle_args, given).args)) |child| {
                if (tr.tag(child) != .assoc_eq) continue;
                const value = tr.as(.assoc_eq, child).value;
                if (tr.tag(value) == .arg_const) continue;
                var ctx = c.*;
                ctx.object = .re_static;
                _ = try lo.lower(q, d, &ctx, value);
            }
        }
        try s.visit(q, d, .{ .def = written.def, .args = try unbound(q, d, c.regions, written.args, null) });
    }

    /// `binder`: of the `where` clause around the bounds.
    fn bounds(s: *Search, q: anytype, d: Def, binder: tree.List, list: tree.List, subject: ty.Ty) Error!void {
        const tr = &q.source(d).tree;
        for (tr.list(list)) |node| {
            if (tr.tag(node) != .bound_trait) continue;
            const b = tr.as(.bound_trait, node);
            if (b.flags.maybe or b.flags.negative) continue;
            if (b.binder.len != 0 and binder.len != 0) return q.fail(d, "E0316");
            const names = if (b.binder.len != 0) b.binder else binder;
            const segments = tr.list(tr.as(.path, b.path).segments);
            const a = if (segments.len == 0) .none else tr.as(.segment, segments[segments.len - 1]).args;
            const input = a != .none and tr.tag(a) == .paren_args;
            var ctx: Context = .{
                .binder = .of(q, d, names),
                .regions = names.len,
                .input = input,
                .shut = input,
                .named = true,
            };
            try s.bound(q, d, &ctx, b.path, subject);
        }
    }
};

/// Where the trait is written, its own item hides those of its supertraits. `T::X` finds them all.
pub fn member(q: anytype, d: Def, r: TraitRef, name: ids.Symbol) Error!TraitRef {
    var s: Search = .{ .name = name };
    try s.own(q, d, r);
    if (s.found == null) try s.visit(q, d, r);
    return s.found orelse q.fail(d, no_such_associated);
}

/// The item under a binder of `binder` lifetimes, and how many the binder needs.
pub fn constrained(
    q: anytype,
    d: Def,
    r: TraitRef,
    name: ids.Symbol,
    binder: u32,
) Error!struct { item: TraitRef, binder: u32 } {
    var s: Search = .{ .name = name, .binder = binder };
    try s.own(q, d, r);
    if (s.found == null) try s.visit(q, d, r);
    return .{ .item = s.found orelse return q.fail(d, no_such_associated), .binder = s.under };
}

// Projection syntax can refer back to itself while instantiating a bound,
// before any new definition query is made. Frames only live on the stack.
pub const Projection = struct {
    owner: Def,
    subject: ty.Ty,
    name: ids.Symbol,
    parent: ?*const Projection,
};

// Reading predicates here would cycle for T: A<B = T::X>. Read only trait
// headers with this subject, leaving equality constraints to the predicate query.
pub fn inferred(q: anytype, d: Def, subject: ty.Ty, name: ids.Symbol, self_owner: ?Def) Error!TraitRef {
    var s: Search = .{ .name = name };
    var cursor = q.projection;
    while (cursor) |frame| : (cursor = frame.parent) {
        if (frame.owner == d and frame.subject == subject and frame.name == name) {
            if (try q.impliedBounds(d)) return q.fail(d, "E0391");
            try q.note(.{
                .def = d,
                .state = .wrong,
                .reason = try q.symbol("recursive projection bound"),
                .path = try q.a.dupe(@import("../types/cache.zig").Step, q.stack.items),
            });
            return error.Cycle;
        }
    }
    const frame = Projection{ .owner = d, .subject = subject, .name = name, .parent = q.projection };
    q.projection = &frame;
    defer q.projection = frame.parent;
    // The bounds are read where they are declared, also for a type that a macro in the body wrote.
    const expansion = q.expansion;
    q.expansion = null;
    defer q.expansion = expansion;
    // `Self::X` in an impl of a trait is that trait's item, also when a bound on the type has an `X`.
    if (self_owner) |item| {
        if (q.kind(item) == .impl and q.node(item).item_impl.trait != .none) {
            var header: u32 = generics.implSelfRegions(q, item);
            var ctx: Context = .{ .impl_region = &header, .shown = true };
            try s.bound(q, item, &ctx, q.node(item).item_impl.trait, subject);
            return s.found orelse q.fail(d, no_such_associated);
        }
    }
    // An item inside a function has parameters of its own, with the same numbers.
    var owner: ?Def = d;
    while (owner) |item| : (owner = if ((try q.generics(item)).parent == null) null else q.parent(item)) {
        const tr = &q.source(item).tree;
        const g = try q.generics(item);
        if (try q.impliedBounds(item)) try generics.projectionSources(q, item, &s, subject);
        // Its supertraits are read as written: `trait T: Q + P<Self::X>` asks for the `X` of `Q`.
        if (q.kind(item) == .trait and try lo.selfType(q, item) == subject) {
            const r: TraitRef = .{ .def = item, .args = try q.identity(item) };
            if (try s.enter(q, d, r)) {
                try s.own(q, d, r);
                try s.bounds(q, item, .{}, try @import("bounds.zig").traitBounds(q, item), subject);
            }
        }
        for (g.own) |p| {
            if (q.kind(p.def) != .param_type or try q.param(p.def) != subject) continue;
            try s.bounds(q, p.def, .{}, q.node(p.def).param_type.bounds, subject);
        }
        const gen = switch (q.node(item)) {
            inline .item_struct,
            .item_union,
            .item_enum,
            .item_impl,
            .item_trait,
            .item_trait_alias,
            .item_fn,
            .item_const,
            .item_type,
            => |v| v.generics,
            else => continue,
        };
        if (gen == .none) continue;
        for (tr.list(tr.as(.generics, gen).where_)) |n| {
            if (tr.tag(n) != .where_bound) continue;
            const b = tr.as(.where_bound, n);
            if (tr.fieldBinder(b) != null) continue;
            // A macro's `$t:ty` arrives in parentheses.
            const bounded = unparen(tr, b.ty);
            if (tr.tag(bounded) != .ty_path) continue;
            const r = q.path(item, tr.as(.ty_path, bounded).path) orelse continue;
            if (r.unresolved != 0) continue;
            const t = switch (r.res) {
                .def => |v| if (q.kind(v) == .param_type) try q.param(v) else continue,
                .self_type => |v| try lo.selfType(q, v),
                else => continue,
            };
            if (t != subject) continue;
            try s.bounds(q, item, b.binder, b.bounds, subject);
        }
    }
    return s.found orelse q.fail(d, no_such_associated);
}

fn base(q: anytype, d: Def, c: *Context, target: Def, seg: Index) Error!ty.Ty {
    const arguments = segmentArgs(q, d, seg);
    switch (q.kind(target)) {
        .param_type, .param_impl => {
            if (arguments != .none) return q.fail(d, arguments_refused);
            if (c.generics) |g| return (try generics.lookup(q, g, target)) orelse q.fail(d, "E0128");
            return q.param(target);
        },
        .struct_, .enum_, .union_ => return q.types.make(.{ .adt = .{
            .def = target,
            .args = try args(q, d, c, target, arguments, .no_args),
        } }),
        .foreign_type => {
            if (arguments != .none) return q.fail(d, arguments_refused);
            return q.types.make(.{ .foreign = .{ .def = target } });
        },
        .type_alias => {
            const given = try args(q, d, c, target, arguments, .no_args);
            // The value can name an argument twice, and what a body left out in it is the same in both places.
            const same = if (c.holes) |table|
                @import("../types/holes.zig").named(table, given) catch |err|
                    return if (err == error.OutOfMemory) error.OutOfMemory else q.fail(d, "alias argument")
            else
                given;
            return subst(q, d, try q.typeOf(target), same);
        },
        .trait, .trait_alias => return q.fail(d, "E0782"),
        .assoc_type => return q.fail(d, "E0223"),
        else => return q.fail(d, "E0573"),
    }
}

fn hasBounds(q: anytype, r: @import("../names/defs.zig").Res) bool {
    return switch (r) {
        .def => |v| q.kind(v) == .param_type or q.kind(v) == .param_impl,
        .self_type => |v| switch (q.kind(v)) {
            .trait, .trait_alias => true,
            .impl => q.node(v).item_impl.trait != .none,
            else => false,
        },
        else => false,
    };
}

pub fn path(q: anytype, d: Def, c: *Context, n: Index) Error!ty.Ty {
    return pathTo(q, d, c, n, std.math.maxInt(usize));
}

/// The type that the first `len` segments of a path name: `T::Wide` in `T::Wide::ZERO`.
pub fn pathTo(q: anytype, d: Def, c: *Context, n: Index, len: usize) Error!ty.Ty {
    const src = q.source(d);
    const p = src.tree.as(.path, n);
    const segments = src.tree.list(p.segments);
    var pos: usize = 0;
    var subject: ty.Ty = undefined;
    var qualified: ?TraitRef = null;
    var self_owner: ?Def = null;
    // The bounds in scope name the items of a parameter and of `Self`, by those names and no other.
    var bounded = false;
    if (p.qself != .none) {
        subject = try lo.lower(q, d, c, p.qself);
        pos = p.trait_len;
        if (pos >= segments.len) return q.fail(d, "invalid qualified type");
        if (pos == 0) {
            // `<Self>::X` is `Self::X`.
            const only = unparen(&src.tree, p.qself);
            if (src.tree.tag(only) == .ty_path) {
                if (q.path(d, src.tree.as(.ty_path, only).path)) |r| {
                    if (r.unresolved == 0 and r.res == .self_type) self_owner = r.res.self_type;
                    bounded = r.unresolved == 0 and hasBounds(q, r.res);
                }
            }
        } else {
            const part = try resolved(q, d, n, "unresolved qualified trait");
            if (part.res != .def) return q.failAt(d, segments[pos - 1], not_a_trait);
            var target = part.res.def;
            if (q.kind(target) == .assoc_type) {
                target = q.parent(target) orelse return q.fail(d, "missing associated parent");
            }
            qualified = try makeRef(q, d, c, target, segments[pos - 1], subject);
        }
    } else {
        const part = try resolved(q, d, n, "unresolved type");
        if (part.unresolved >= segments.len) return q.fail(d, "E0412");
        pos = segments.len - part.unresolved;
        const seg = segments[pos - 1];
        bounded = hasBounds(q, part.res);
        subject = switch (part.res) {
            .arbitrary_int => |v| if (segmentArgs(q, d, seg) == .none)
                try q.types.make(.{ .arbitrary_int = .{ .value = .{ .signed = v.signed, .bits = v.bits } } })
            else
                return q.fail(d, arguments_refused),
            .prim => |v| if (segmentArgs(q, d, seg) == .none) .prim(v) else return q.fail(d, arguments_refused),
            .self_type => |v| blk: {
                if (segmentArgs(q, d, seg) != .none) return q.fail(d, arguments_refused);
                self_owner = v;
                if (c.generics) |g| if (try generics.lookup(q, g, v)) |t| break :blk t;
                break :blk try lo.selfType(q, v);
            },
            .def => |v| try base(q, d, c, v, seg),
            else => return q.fail(d, "E0573"),
        };
    }
    for (segments[pos..@max(pos, @min(len, segments.len))]) |seg| {
        const sym = src.tokens.text.at(@backingInt(src.tree.token(seg)));
        const m = if (qualified) |r0|
            try member(q, d, r0, sym)
        else if (bounded)
            try inferred(q, d, subject, sym, self_owner)
        else
            return q.fail(d, "E0223");
        bounded = false;
        // A body infers the lifetimes that a declaration must name.
        if (c.holes == null and c.output != @as(?ty.Region, .re_erased) and try uninferred(q, d, m.args)) {
            return q.fail(d, "E0212");
        }
        self_owner = null;
        const list = try args(q, d, c, m.def, segmentArgs(q, d, seg), m.args);
        subject = try q.types.make(.{ .alias = .{ .kind = .projection, .def = m.def, .args = list } });
        qualified = null;
    }
    return subject;
}
