//! Passes over frozen item answers. Overlap needs a complete impl index.
const std = @import("std");
const ids = @import("../ids.zig");
const query = @import("query.zig");
const ty = @import("../types/ty.zig");
const types = @import("../types/mod.zig");
const Def = ids.Def;
const Error = query.Error;

const hasAttribute = @import("data.zig").hasAttribute;

const Coverage = enum { local, uncovered, foreign };

fn coverage(q: anytype, d: Def, t: ty.Term, depth: u32) Error!Coverage {
    if (depth == 256) return q.fail(d, "orphan type depth");
    return switch (q.types.get(t)) {
        .param => .uncovered,
        .ref => |r| coverage(q, d, r.ty, depth + 1),
        .adt => |a| {
            if (a.def.crate == d.crate) return .local;
            if ((try q.adt(a.def)).flags.fundamental) {
                for (q.types.items(a.args)) |arg| {
                    if (arg.sort != .ty) continue;
                    const found = try coverage(q, d, arg.term(), depth + 1);
                    if (found != .foreign) return found;
                }
            }
            return .foreign;
        },
        .foreign => |f| if (f.def.crate == d.crate) .local else .foreign,
        .dynamic => if (query.SelfKey.of(q.types, t).dynamic) |tr|
            (if (tr.crate == d.crate) Coverage.local else Coverage.foreign)
        else
            .foreign,
        .alias => return q.fail(d, "orphan projection normalization"),
        .pattern => |p| coverage(q, d, p.ty, depth + 1),
        else => .foreign,
    };
}

fn inherentOwner(q: anytype, d: Def, i: *const query.Impl) Error!void {
    const nominal: ?Def = switch (q.types.get(i.self)) {
        inline .adt, .foreign => |a| a.def,
        .dynamic => query.SelfKey.of(q.types, i.self).dynamic orelse return q.fail(d, "E0785"),
        .param, .alias => return q.fail(d, "E0118"),
        else => null,
    };
    const code = if (nominal) |owner| blk: {
        if (owner.crate == d.crate) return;
        if (!hasAttribute(q, owner, "rustc_has_incoherent_inherent_impls")) return q.fail(d, "E0116");
        break :blk "E0116";
    } else blk: {
        var root = d;
        while (q.parent(root)) |p| root = p;
        if (hasAttribute(q, root, "rustc_coherence_is_core")) return;
        break :blk "E0390";
    };
    if (i.items.len == 0) return q.fail(d, code);
    for (i.items) |member| {
        if (!hasAttribute(q, member, "rustc_allow_incoherent_impl")) return q.fail(member, code);
    }
}

pub fn orphan(q: anytype, d: Def) Error!void {
    if (q.kind(d) != .impl) return;
    const i = try q.impl(d);
    const tr = i.trait orelse return inherentOwner(q, d, i);
    if (tr.def.crate == d.crate) return;
    var uncovered = false;
    for (q.types.items(tr.args)) |arg| {
        if (arg.sort != .ty) continue;
        switch (try coverage(q, d, arg.term(), 0)) {
            .uncovered => uncovered = true,
            .foreign => {},
            .local => {
                if (uncovered) return q.fail(d, "E0210");
                if ((try q.trait(tr.def)).flags.auto) {
                    switch (q.types.get(i.self)) {
                        inline .adt, .foreign => |a| if (a.def.crate != d.crate) return q.fail(d, "E0321"),
                        else => return q.fail(d, "E0321"),
                    }
                }
                return;
            },
        }
    }
    return q.fail(d, if (uncovered) "E0210" else "E0117");
}

fn propagate(q: anytype, d: Def, err: anyerror) Error {
    return switch (err) {
        error.OutOfMemory => error.OutOfMemory,
        error.Reported => error.Reported,
        error.Cycle => error.Cycle,
        else => q.fail(d, @errorName(err)),
    };
}

fn instantiate(q: anytype, d: Def, table: *types.infer.Table) !ty.Term {
    const g = try q.generics(d);
    const args = try table.a.alloc(ty.Arg, g.count());
    defer table.a.free(args);
    for (args, 0..) |*a, n| {
        const sort = g.at(@intCast(n)).sort;
        a.* = .of(sort, try table.fresh(sort, .general));
    }
    return table.ts.list(args);
}

fn overlaps(q: anytype, first: Def, second: Def) anyerror!bool {
    var local: ty.Types.Local = undefined;
    const a = q.query_scratch orelse q.types.allocator();
    try local.init(a);
    defer local.deinit();
    const ts: ty.Types = .{ .global = q.types.global, .local = &local };
    var table: types.infer.Table = .init(a, ts);
    defer table.deinit();
    var cache: types.solve.Cache = .{};
    var solver = types.solve.Solver(@TypeOf(q)).init(q, &table, &cache, .no_args);
    const defs = [_]Def{ first, second };
    var substitutions: [2]ty.List = undefined;
    var heads: [2]ty.Term = undefined;
    for (defs, 0..) |d, n| {
        const i = try q.impl(d);
        substitutions[n] = try instantiate(q, d, &table);
        const head = if (i.trait) |tr| tr.args else i.self;
        heads[n] = try types.fold.subst(ts, head, substitutions[n]);
    }
    if (ts.flags(heads[0]).has_alias or ts.flags(heads[1]).has_alias) {
        // If even fresh variables cannot unify the heads, no evaluation
        // of their constants or projections can make them overlap.
        {
            const snap = table.snapshot();
            defer table.rollback(snap);
            var obligations: std.ArrayList(types.relate.Deferred) = .empty;
            defer obligations.deinit(a);
            var shapes: [2]ty.Term = undefined;
            for (heads, &shapes) |head, *shape| {
                shape.* = try types.relate.generalize(&table, try types.fold.eraseFree(ts, head), &obligations);
            }
            if (!try types.relate.eq(&table, shapes[0], shapes[1])) return false;
        }
        for (&heads) |*head| {
            if ((try solver.normalize(head)).status != .yes) return error.OverlapNormalization;
        }
    }
    // Different named regions cannot prove disjointness.
    for (&heads) |*head| head.* = try types.fold.eraseFree(ts, head.*);
    if (!try types.relate.eq(&table, heads[0], heads[1])) return false;
    var ambiguous = false;
    for (defs, substitutions) |d, args| {
        for (try q.predicates(d)) |bound| {
            var goal = try types.fold.subst(ts, bound, args);
            switch (ts.tag(goal)) {
                .outlives_region, .outlives_ty, .const_has_type => continue,
                .is_trait => {
                    // Overlap at runtime suffices even if only one impl can run in const contexts.
                    var pred = ts.get(goal).is_trait;
                    if (pred.constness == .maybe) {
                        pred.constness = .not;
                        goal = try ts.make(.{ .is_trait = pred });
                    }
                },
                else => {},
            }
            switch ((try solver.prove(goal)).status) {
                .yes => {},
                .no => {
                    // A foreign trait may acquire a new upstream impl.
                    const k = ts.get(goal);
                    if (k != .is_trait or k.is_trait.trait.crate != d.crate) return error.IntercrateOverlap;
                    return false;
                },
                .overflow => return error.OverlapOverflow,
                .ambiguous => ambiguous = true,
            }
        }
    }
    if (ambiguous) return error.AmbiguousOverlap;
    return true;
}

const Member = struct {
    name: ids.Symbol,
    is_type: bool,

    fn key(q: anytype, d: Def) Member {
        return .{ .name = q.name(d), .is_type = q.kind(d) == .assoc_type };
    }
};
const Members = std.AutoHashMapUnmanaged(Member, Def);

pub fn coherence(q: anytype, d: Def) Error!void {
    if (q.kind(d) != .impl) return;
    const i = try q.impl(d);
    const key = query.SelfKey.of(q.types, i.self);
    if (i.trait) |tr| {
        const flags = (try q.trait(tr.def)).flags;
        var candidates = q.implsOf(tr.def, key);
        while (candidates.next()) |other| {
            if (d.crate == other.crate and other.index >= d.index) continue;
            const j = try q.impl(other);
            const opposite = j.trait.?.polarity != tr.polarity;
            if (!opposite and flags.marker) continue;
            if (!(overlaps(q, d, other) catch |err| return propagate(q, d, err))) continue;
            if (opposite) return q.fail(d, "E0751");
            if (i.has_defaults or j.has_defaults or flags.specialization) return q.fail(d, "impl specialization");
            return q.fail(d, "E0119");
        }
    } else {
        var names: Members = .empty;
        const a = q.types.allocator();
        defer names.deinit(a);
        for (i.items) |item| try names.put(a, Member.key(q, item), item);
        for (q.inherentImpls(key)) |other| {
            if (d.crate == other.crate and other.index >= d.index) continue;
            for ((try q.impl(other)).items) |item| {
                const duplicate = names.get(Member.key(q, item)) orelse continue;
                if (overlaps(q, d, other) catch |err| return propagate(q, d, err)) return q.fail(duplicate, "E0592");
                break;
            }
        }
    }
}

fn required(q: anytype, d: Def) bool {
    return switch (q.node(d)) {
        .item_type => |x| x.ty == .none,
        .item_const => |x| x.value == .none,
        .item_fn => |x| x.body == .none,
        else => false,
    };
}

const Parameters = struct {
    ts: ty.Types,
    found: []bool,
    inputs: bool = false,
    changed: ?*std.ArrayList(usize) = null,
    depth: u32 = 0,
    seen: std.AutoHashMapUnmanaged(ty.Term, void) = .empty,

    pub fn visit(self: *Parameters, t: ty.Term) types.fold.Error!ty.Term {
        if (!self.ts.flags(t).has_param) return t;
        if ((try self.seen.getOrPut(self.ts.allocator(), t)).found_existing) return t;
        if (self.depth == 256) return error.FoldOverflow;
        self.depth += 1;
        defer self.depth -= 1;
        switch (self.ts.get(t)) {
            inline .param, .ct_param, .re_param => |v| {
                if (v.index >= self.found.len) return error.MissingArgument;
                if (!self.found[v.index]) {
                    if (self.changed) |list| try list.append(self.ts.allocator(), v.index);
                    if (!self.inputs) self.found[v.index] = true;
                }
            },
            // Associated types and unevaluated expressions need not be injective.
            .alias, .ct_unevaluated => if (self.inputs) return types.fold.mapChildren(self.ts, t, self),
            else => return types.fold.mapChildren(self.ts, t, self),
        }
        return t;
    }
};

fn constrained(q: anytype, d: Def, i: *const query.Impl) Error!void {
    const g = try q.generics(d);
    if (g.own.len == 0) return;
    const a = q.types.allocator();
    var stack: [16]bool = undefined;
    const used = if (g.count() <= stack.len) stack[0..g.count()] else try a.alloc(bool, g.count());
    defer if (used.len > stack.len) a.free(used);
    @memset(used, false);
    var params: Parameters = .{ .ts = q.types, .found = used };
    defer params.seen.deinit(a);
    const term = if (i.trait) |tr| tr.args else i.self;
    _ = params.visit(term) catch |err| return propagate(q, d, err);
    for (g.own, used[g.start..]) |param, present| {
        if (param.sort == .region or present) continue;
        try constrainProjections(q, d, i, &params);
        break;
    }
    for (g.own, used[g.start..]) |param, present| {
        if (param.sort != .region and !present) return q.fail(param.def, "E0207");
    }
}

fn constrainProjections(q: anytype, d: Def, i: *const query.Impl, output: *Parameters) Error!void {
    const Rule = struct { pending: usize, term: ty.Term };
    const a = q.types.allocator();
    const watchers = try a.alloc(std.ArrayList(usize), output.found.len);
    defer a.free(watchers);
    @memset(watchers, .empty);
    defer for (watchers) |*list| list.deinit(a);
    var rules: std.ArrayList(Rule) = .empty;
    defer rules.deinit(a);
    var ready: std.ArrayList(usize) = .empty;
    defer ready.deinit(a);
    var missing: std.ArrayList(usize) = .empty;
    defer missing.deinit(a);
    var inputs: Parameters = .{ .ts = q.types, .found = output.found, .inputs = true, .changed = &missing };
    defer inputs.seen.deinit(a);
    for (try q.predicates(d)) |pred| {
        if (q.types.tag(pred) != .is_projection) continue;
        const p = q.types.get(pred).is_projection;
        // An impl cannot determine its parameters from its own associated type.
        if (i.trait) |tr| {
            if (p.args == tr.args and q.parent(p.def) == tr.def) continue;
        }
        inputs.seen.clearRetainingCapacity();
        missing.clearRetainingCapacity();
        _ = inputs.visit(p.args) catch |err| return propagate(q, d, err);
        const index = rules.items.len;
        try rules.append(a, .{ .pending = missing.items.len, .term = p.term.term() });
        for (missing.items) |n| try watchers[n].append(a, index);
        if (missing.items.len == 0) try ready.append(a, index);
    }
    output.changed = &missing;
    defer output.changed = null;
    while (ready.pop()) |index| {
        missing.clearRetainingCapacity();
        _ = output.visit(rules.items[index].term) catch |err| return propagate(q, d, err);
        for (missing.items) |n| {
            for (watchers[n].items) |j| {
                rules.items[j].pending -= 1;
                if (rules.items[j].pending == 0) try ready.append(a, j);
            }
        }
    }
}

fn openSignature(table: *types.infer.Table, tys: ty.List, count: u32, rigid: bool) !ty.List {
    var buf: [16]ty.Arg = undefined;
    const args = if (count <= buf.len) buf[0..count] else try table.a.alloc(ty.Arg, count);
    defer if (count > buf.len) table.a.free(args);
    const universe = if (rigid) try table.enter() else table.universe;
    for (args, 0..) |*arg, i| arg.* = .of(.region, if (rigid)
        try table.ts.make(.{ .re_placeholder = .{ .universe = universe, .index = @intCast(i) } })
    else
        try table.fresh(.region, .general));
    return types.fold.open(table.ts, tys, try table.ts.list(args));
}

// For every trait lifetime, there must be an instantiation of the impl's
// independent late regions. Repeated occurrences share the same variable.
fn matchesBinder(table: *types.infer.Table, left: ty.List, actual: u32, right: ty.List, required_count: u32) !bool {
    const expected = try openSignature(table, right, required_count, true);
    const provided = try openSignature(table, left, actual, false);
    if (!try types.relate.eq(table, provided, expected)) return false;
    return try table.resolve(provided) == expected;
}

fn matchesMethod(q: anytype, owner: Def, left: ty.Term, actual: u32, right: ty.Term, required_count: u32) !bool {
    var local: ty.Types.Local = undefined;
    const a = q.query_scratch orelse q.types.allocator();
    try local.init(a);
    defer local.deinit();
    var table: types.infer.Table = .init(a, .{ .global = q.types.global, .local = &local });
    defer table.deinit();
    if (actual != 0 and try matchesBinder(&table, left, actual, right, required_count)) return true;
    if (!q.types.flags(left).has_alias and !q.types.flags(right).has_alias) return false;
    if (actual == 0 and required_count == 0 and q.types.flags(left).has_alias) {
        const snap = table.snapshot();
        defer table.rollback(snap);
        var obligations: std.ArrayList(types.relate.Deferred) = .empty;
        defer obligations.deinit(a);
        const shape = try types.relate.generalize(&table, left, &obligations);
        if (try types.relate.eq(&table, shape, right)) {
            for (obligations.items) |o| {
                const target = table.shallow(o.target);
                if (target.isLocal() or !try @import("inline_const.zig").equivalent(q, o.alias, target)) break;
            } else return true;
        }
    }
    var cache: types.solve.Cache = .{};
    const predicates = try q.predicates(owner);
    const env = try a.alloc(ty.Arg, predicates.len);
    defer a.free(env);
    for (env, predicates) |*arg, pred| arg.* = .of(.ty, pred);
    var solver = types.solve.Solver(@TypeOf(q)).init(q, &table, &cache, try table.ts.list(env));
    var lhs = left;
    var rhs = right;
    if ((try solver.normalize(&lhs)).status != .yes or (try solver.normalize(&rhs)).status != .yes) return error.MethodNormalization;
    return lhs == rhs or (actual != 0 and try matchesBinder(&table, lhs, actual, rhs, required_count));
}

// An impl can name its own final associated type even when the global
// solver cannot select a unique candidate under generic arguments.
fn MethodTypes(comptime Q: type) type {
    return struct {
        q: Q,
        owner: Def,
        members: *const Members,
        trait: Def,
        args: ty.List,
        seen: std.AutoHashMapUnmanaged(ty.Term, ty.Term) = .empty,
        depth: usize = 0,

        pub fn visit(v: *@This(), t: ty.Term) Error!ty.Term {
            const q = v.q;
            if (!q.types.flags(t).has_alias) return t;
            if (v.seen.get(t)) |result| return result;
            if (v.depth == 256) return q.fail(v.trait, "method projection depth");
            v.depth += 1;
            defer v.depth -= 1;
            if (q.types.tag(t) == .alias) {
                const p = q.types.get(t).alias;
                if (p.kind == .projection and p.args == v.args and q.parent(p.def) == v.trait) {
                    if (v.members.get(Member.key(q, p.def))) |def| {
                        if (!q.node(def).item_type.flags.is_default and (try q.generics(def)).own.len == 0) return q.typeOf(def);
                    }
                }
            }
            const result = try types.fold.mapChildren(q.types, t, v);
            try v.seen.put(q.types.allocator(), t, result);
            return result;
        }
    };
}

fn checkMethod(q: anytype, member: Def, decl: Def, args: ty.List, projections: anytype) Error!void {
    const sig = try q.signature(member);
    const expected = try q.signature(decl);
    if (sig.has_self != expected.has_self) return q.fail(member, if (sig.has_self) "E0185" else "E0186");
    const x = q.types.get(sig.sig).sig;
    const y = q.types.get(expected.sig).sig;
    if (q.types.items(x.tys).len != q.types.items(y.tys).len) return q.fail(member, "E0050");
    if (x.flags.is_unsafe != y.flags.is_unsafe or x.abi != y.abi or x.flags.variadic != y.flags.variadic) return q.fail(member, "E0053");
    const g = try q.generics(member);
    const required_g = try q.generics(decl);
    if (g.own.len != required_g.own.len) return q.fail(member, "E0049");
    for (g.own, required_g.own) |actual, formal| {
        if (actual.sort != formal.sort) return q.fail(member, "E0049");
        if (actual.synthetic != formal.synthetic) return q.fail(member, "E0643");
    }
    const own = q.types.items(try q.identity(member))[g.start..];
    const subst = try types.solve.concat(q.types, q.types.items(args), own);
    var expected_types = types.fold.subst(q.types, y.tys, subst) catch |err| return propagate(q, member, err);
    if (expected_types == x.tys) return;
    if (q.types.flags(expected_types).has_alias) {
        expected_types = try projections.visit(expected_types);
        if (expected_types == x.tys) return;
    }
    const lhs = q.types.flags(x.tys);
    const rhs = q.types.flags(expected_types);
    if (lhs.has_alias or rhs.has_alias or sig.regions != 0) {
        if (matchesMethod(q, projections.owner, x.tys, sig.regions, expected_types, expected.regions) catch |err| return propagate(q, member, err)) return;
    }
    if (lhs.has_region or rhs.has_region) return q.fail(member, "method signature variance");
    return q.fail(member, "E0053");
}

fn checkImpl(q: anytype, d: Def) Error!void {
    const i = try q.impl(d);
    const a = q.types.allocator();
    try constrained(q, d, i);
    var members: Members = .empty;
    defer members.deinit(a);
    for (i.items) |item| {
        const entry = try members.getOrPut(a, Member.key(q, item));
        if (entry.found_existing) return q.fail(item, if (i.trait == null) "E0592" else "E0201");
        entry.value_ptr.* = item;
    }
    const unsafe_ = q.node(d).item_impl.flags.is_unsafe;
    const tr = i.trait orelse {
        if (unsafe_) return q.fail(d, "E0197");
        return;
    };
    const trait = try q.trait(tr.def);
    if (trait.flags.deny_explicit_impl) return q.fail(d, "E0322");
    if (tr.polarity == .negative) {
        if (unsafe_) return q.fail(d, "E0198");
        if (i.items.len != 0) return q.fail(d, "E0749");
        return;
    }
    if (unsafe_ and !trait.flags.unsafe_) {
        for (q.children(d)) |child| {
            if (hasAttribute(q, child, "may_dangle")) break;
        } else return q.fail(d, "E0199");
    }
    if (!unsafe_ and trait.flags.unsafe_) return q.fail(d, "E0200");
    var projections: MethodTypes(@TypeOf(q)) = .{ .q = q, .owner = d, .trait = tr.def, .args = tr.args, .members = &members };
    defer projections.seen.deinit(a);
    for (trait.items) |decl| {
        const member = members.get(Member.key(q, decl)) orelse {
            if (required(q, decl) and !q.node(d).item_impl.flags.is_default) {
                if (trait.flags.specialization) return q.fail(d, "inherited specialized member");
                return q.fail(d, "E0046");
            }
            continue;
        };
        if (q.kind(member) != q.kind(decl)) return q.fail(member, if (q.kind(member) == .assoc_fn) "E0324" else "E0323");
        if (q.kind(member) == .assoc_fn) try checkMethod(q, member, decl, tr.args, &projections);
    }
    for (trait.items) |decl| _ = members.remove(Member.key(q, decl));
    var rest = members.valueIterator();
    if (rest.next()) |member| return q.fail(member.*, switch (q.kind(member.*)) {
        .assoc_type => "E0437",
        .assoc_fn => "E0407",
        else => "E0438",
    });
}

fn unsized(ts: ty.Types, t: ty.Term) bool {
    return switch (ts.get(t)) {
        .prim => |p| p == .str,
        .slice, .dynamic, .foreign => true,
        .tuple => |tuple| blk: {
            const elems = ts.items(tuple.elems);
            break :blk elems.len != 0 and unsized(ts, elems[elems.len - 1].term());
        },
        else => false,
    };
}

fn checkData(q: anytype, d: Def) Error!void {
    const adt = try q.adt(d);
    if (adt.kind == .union_ and adt.variants[0].fields.len == 0) return q.fail(d, "union without fields");
    if (adt.kind == .enum_ and adt.variants.len == 0 and (adt.repr.c or adt.repr.int != null)) return q.fail(d, "E0084");
    if (adt.repr.alignment != null and adt.repr.pack != null) return q.fail(d, "E0587");
    if (adt.repr.transparent and (adt.repr.c or adt.repr.pack != null or adt.repr.int != null or adt.repr.alignment != null)) return q.fail(d, "E0692");
    if (adt.repr.transparent and adt.kind == .enum_ and adt.variants.len != 1) return q.fail(d, "E0731");
    const a = q.types.allocator();
    var names: std.AutoHashMapUnmanaged(ids.Symbol, void) = .empty;
    defer names.deinit(a);
    for (adt.variants) |variant| {
        names.clearRetainingCapacity();
        for (variant.fields, 0..) |field, n| {
            if (variant.shape == .record and (try names.getOrPut(a, q.name(field))).found_existing)
                return q.fail(field, "E0124");
            const t = try q.typeOf(field);
            const allow_dst = adt.kind == .struct_ and n + 1 == variant.fields.len;
            if (!allow_dst and unsized(q.types, t)) return q.fail(field, "E0277");
            if (q.types.tag(t) == .adt and q.types.get(t).adt.def == d) return q.fail(field, "E0072");
        }
    }
}

pub fn wellFormed(q: anytype, d: Def) Error!void {
    switch (q.kind(d)) {
        .impl => try checkImpl(q, d),
        .struct_, .union_, .enum_ => try checkData(q, d),
        .fn_, .assoc_fn => {
            const sig = try q.signature(d);
            const types_list = q.types.items(q.types.get(sig.sig).sig.tys);
            if (unsized(q.types, types_list[types_list.len - 1].term())) return q.fail(d, "E0277");
        },
        .const_, .static => if (unsized(q.types, try q.typeOf(d))) return q.fail(d, "E0277"),
        else => {},
    }
}

test "rust.items impl method lifetime instantiation preserves repeated and rigid regions" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const global = try a.create(ty.Global);
    try global.init(a);
    const local = try a.create(ty.Types.Local);
    try local.init(a);
    const ts: ty.Types = .{ .global = global, .local = local };
    var table = types.infer.Table.init(a, ts);
    defer table.deinit();
    const r = try ts.make(.{ .re_bound = .{ .index = 0, .depth = 0 } });
    const s = try ts.make(.{ .re_bound = .{ .index = 1, .depth = 0 } });
    const fixed = try ts.make(.{ .re_param = .{ .index = 0, .name = .empty } });
    const independent = try ts.list(&.{ .of(.region, r), .of(.region, s) });
    const repeated = try ts.list(&.{ .of(.region, r), .of(.region, r) });
    const mixed = try ts.list(&.{ .of(.region, r), .of(.region, fixed) });
    try std.testing.expect(try matchesBinder(&table, independent, 2, mixed, 1));
    try std.testing.expect(!try matchesBinder(&table, repeated, 1, mixed, 1));
    try std.testing.expect(!try matchesBinder(&table, repeated, 1, independent, 2));
}
