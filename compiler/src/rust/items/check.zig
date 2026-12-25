//! Passes over frozen item answers. Overlap needs a complete impl index.
const std = @import("std");
const IdMap = @import("../map.zig").Map;
const ids = @import("../ids.zig");
const query = @import("../types/query.zig");
const ty = @import("../types/ty.zig");
const types = @import("../types/mod.zig");
const Def = ids.Def;
const Error = query.Error;

const hasAttribute = @import("data.zig").hasAttribute;

const overlap = @import("coherence.zig");
const methods = @import("methods.zig");
const unused = @import("unused.zig");
pub const orphan = overlap.orphan;
pub const coherence = overlap.coherence;
pub const runnable = @import("entry.zig").check;
const Member = overlap.Member;
const Members = overlap.Members;
const propagate = overlap.propagate;
const ArrayList = std.ArrayList;

fn required(q: anytype, d: Def) bool {
    return switch (q.node(d)) {
        .item_type => |x| x.ty == .none,
        .item_const => |x| x.value == .none,
        .item_fn => |x| x.body == .none,
        else => false,
    };
}

pub const Parameters = struct {
    ts: ty.Types,
    found: []bool,
    inputs: bool = false,
    changed: ?*ArrayList(usize) = null,
    depth: u32 = 0,
    seen: IdMap(ty.Term, void) = .empty,

    pub fn visit(self: *Parameters, t: ty.Term) types.fold.Error!ty.Term {
        if (!self.ts.flags(t).has_param) return t;
        if ((try self.seen.getOrPut(self.ts.allocator(), t)).found_existing) return t;
        if (self.depth == ty.nesting_limit) return error.FoldOverflow;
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
    for (used[g.start..]) |present| {
        if (!present) {
            try constrainProjections(q, d, if (i.trait) |tr| .{ .def = tr.def, .args = tr.args } else null, &params);
            break;
        }
    }
    var loose = false;
    for (g.own, used[g.start..]) |param, present| {
        if (!present) {
            if (param.sort != .region) return q.fail(param.def, "E0207");
            loose = true;
        }
    }
    if (loose) if (i.trait) |tr| for (i.items) |item| try fixed(q, item, tr.def, used);
}

/// A lifetime that nothing in the header of an impl fixes may be in no associated type, the one behind an
/// `impl Trait` or an `async fn` included: the value of a projection would not say which it is.
fn fixed(q: anytype, item: Def, tr: Def, used: []const bool) Error!void {
    const value = switch (q.kind(item)) {
        .assoc_type => try q.typeOf(item),
        .assoc_fn => for ((try q.trait(tr)).items) |decl| {
            if (q.name(decl) != q.name(item) or q.kind(decl) != .assoc_fn) continue;
            if (!try hides(q, decl)) return;
            const g = try q.generics(q.parent(item).?);
            // The hidden type of the method names every parameter in scope.
            if (try hides(q, item)) {
                for (g.own, used[g.start..]) |param, present| if (!present) return q.fail(param.def, "E0207");
            }
            break try result(q, item);
        } else return,
        else => return,
    };
    const a = q.types.allocator();
    const all = try a.alloc(bool, (try q.generics(item)).count());
    defer a.free(all);
    @memset(all, true);
    @memcpy(all[0..used.len], used);
    var missing: ArrayList(usize) = .empty;
    defer missing.deinit(a);
    var params: Parameters = .{ .ts = q.types, .found = all, .inputs = true, .changed = &missing };
    defer params.seen.deinit(a);
    _ = params.visit(value) catch |err| return propagate(q, item, err);
    if (missing.items.len == 0) return;
    const g = try q.generics(q.parent(item).?);
    return q.fail(g.own[missing.items[0] - g.start].def, "E0207");
}

/// Whether the result of a method has an `impl Trait` in it, as the future of an `async fn` is one.
fn hides(q: anytype, d: Def) Error!bool {
    const Opaque = struct {
        ts: ty.Types,
        found: bool = false,

        pub fn visit(w: *@This(), t: ty.Term) types.fold.Error!ty.Term {
            if (w.found or !w.ts.flags(t).has_alias) return t;
            const k = w.ts.get(t);
            if (k == .alias and k.alias.kind == .opaque_) w.found = true;
            return types.fold.mapChildren(w.ts, t, w);
        }
    };
    var w: Opaque = .{ .ts = q.types };
    _ = w.visit(try result(q, d)) catch |err| return propagate(q, d, err);
    return w.found;
}

fn result(q: anytype, d: Def) Error!ty.Term {
    const tys = q.types.items(q.types.get((try q.signature(d)).sig).sig.tys);
    return tys[tys.len - 1].term();
}

/// Marks what the clauses of `d` decide from what is marked. `own` is the trait that an impl is for.
pub fn constrainProjections(
    q: anytype,
    d: Def,
    own: ?struct { def: Def, args: ty.List },
    output: *Parameters,
) Error!void {
    const Rule = struct { pending: usize, term: ty.Term };
    const a = q.types.allocator();
    const watchers = try a.alloc(ArrayList(usize), output.found.len);
    defer a.free(watchers);
    @memset(watchers, .empty);
    defer for (watchers) |*list| list.deinit(a);
    var rules: ArrayList(Rule) = .empty;
    defer rules.deinit(a);
    var ready: ArrayList(usize) = .empty;
    defer ready.deinit(a);
    var missing: ArrayList(usize) = .empty;
    defer missing.deinit(a);
    var inputs: Parameters = .{ .ts = q.types, .found = output.found, .inputs = true, .changed = &missing };
    defer inputs.seen.deinit(a);
    for (try q.predicates(d)) |pred| {
        if (q.types.tag(pred) != .is_projection) continue;
        const p = q.types.get(pred).is_projection;
        // An impl cannot determine its parameters from its own associated type.
        if (own) |tr| {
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

const Traits = std.AutoArrayHashMapUnmanaged(Def, void);

/// `tr` and every trait above it.
fn above(q: anytype, a: std.mem.Allocator, tr: Def) Error!Traits {
    var set: Traits = .empty;
    errdefer set.deinit(a);
    try set.put(a, tr, {});
    var i: usize = 0;
    while (i < set.count()) : (i += 1) {
        for (try q.superPredicates(set.keys()[i])) |pred| {
            const p = q.types.get(pred);
            // An alias of traits speaks of other types too.
            if (p == .is_trait and
                p.is_trait.polarity == .positive and
                q.types.items(p.is_trait.args)[0].term() == q.types.items(try q.identity(set.keys()[i]))[0].term())
            {
                try set.put(a, p.is_trait.trait, {});
            }
        }
    }
    return set;
}

fn checkImpl(q: anytype, d: Def) Error!void {
    const i = try q.impl(d);
    const a = q.types.allocator();
    if (i.trait == null and q.types.tag(i.self) == .tuple and q.types.get(i.self).tuple.names != .empty)
        return q.fail(d, "a structural record cannot have an inherent impl");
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
    if (q.types.tag(i.self) == .dynamic) {
        for (q.types.items(q.types.field(i.self, .dynamic, .preds))) |p| {
            const of = switch (q.types.get(p.term())) {
                inline .exists_trait, .exists_auto => |x| x.trait,
                else => continue,
            };
            // The object is one of these already, with any arguments.
            var all = try above(q, a, of);
            defer all.deinit(a);
            if (all.contains(tr.def) and try q.objectSafe(tr.def)) return q.fail(d, "E0371");
        }
    }
    if (tr.polarity == .negative) {
        if (unsafe_) return q.fail(d, "E0198");
        if (i.items.len != 0) return q.fail(d, "E0749");
        return if (trait.flags.auto) @import("whole.zig").check(q, d, i);
    }
    // To copy an unsafe field is a promise about it.
    const promises = trait.flags.unsafe_ or
        (q.langOf(tr.def) == .copy and
            q.types.tag(i.self) == .adt and
            (try q.adt(q.types.field(i.self, .adt, .def))).flags.unsafe_fields);
    if (!promises) {
        const dangling = for (q.children(d)) |child| {
            if (hasAttribute(q, child, .may_dangle)) break true;
        } else false;
        if (unsafe_ != dangling) return q.fail(d, if (unsafe_) "E0199" else "E0569");
    }
    if (!unsafe_ and promises) return q.fail(d, "E0200");
    var projections: methods.MethodTypes(@TypeOf(q)) = .{
        .q = q,
        .owner = d,
        .trait = tr.def,
        .args = tr.args,
        .members = &members,
    };
    defer projections.seen.deinit(a);
    var inherited: Members = .empty;
    defer inherited.deinit(a);
    var searched = false;
    for (trait.items) |decl| {
        const member = members.get(Member.key(q, decl)) orelse {
            if ((required(q, decl) or try @import("data.zig").hiddenDefault(q, decl, d)) and
                !q.node(d).item_impl.flags.is_default)
            {
                if (!searched) {
                    try overlap.inheritedMembers(q, d, i, &inherited);
                    searched = true;
                }
                if (inherited.contains(Member.key(q, decl))) continue;
                if (trait.flags.specialization) return q.gap(d, "inherited specialized member");
                return q.fail(d, "E0046");
            }
            continue;
        };
        if (q.kind(member) != q.kind(decl)) {
            return q.fail(member, if (q.kind(member) == .assoc_fn) "E0324" else "E0323");
        }
        switch (q.kind(member)) {
            .assoc_fn => try methods.check(q, member, decl, tr.args, &projections),
            .assoc_type => try methods.checkType(q, member, decl, tr.args, &projections),
            .assoc_const => try methods.checkConst(q, member, decl, tr.args, &projections),
            else => {},
        }
    }
    for (trait.items) |decl| _ = members.remove(Member.key(q, decl));
    var rest = members.valueIterator();
    if (rest.next()) |member| return q.fail(member.*, switch (q.kind(member.*)) {
        .assoc_type => "E0437",
        .assoc_fn => "E0407",
        else => "E0438",
    });
    if (q.langOf(tr.def)) |item| switch (item) {
        .plain_data, .zeroable => try @import("bytes.zig").check(q, d, i, item == .plain_data),
        .drop, .async_drop => {
            try @import("whole.zig").check(q, d, i);
            if (item == .drop) try @import("fieldwise.zig").check(q, d, i, .drop);
        },
        inline .copy, .const_param_ty => |x| try @import("fieldwise.zig").check(q, d, i, switch (x) {
            .copy => .copy,
            else => .const_param_ty,
        }),
        else => {},
    };
}

fn checkData(q: anytype, d: Def) Error!void {
    const adt = try q.adt(d);
    if (adt.kind == .union_ and adt.variants[0].fields.len == 0) return q.fail(d, "union without fields");
    if (adt.kind == .enum_ and adt.variants.len == 0 and (adt.repr.c or adt.repr.int != null)) {
        return q.fail(d, "E0084");
    }
    if (adt.repr.alignment != null and adt.repr.pack != null) return q.fail(d, "E0587");
    if (adt.repr.transparent and
        (adt.repr.c or adt.repr.pack != null or adt.repr.int != null or adt.repr.alignment != null))
    {
        return q.fail(d, "E0692");
    }
    if (adt.repr.transparent and adt.kind == .enum_ and adt.variants.len != 1) return q.fail(d, "E0731");
    const a = q.types.allocator();
    var names: IdMap(ids.Symbol, void) = .empty;
    defer names.deinit(a);
    for (adt.variants) |variant| {
        names.clearRetainingCapacity();
        for (variant.fields) |field| {
            if (variant.shape == .record and (try names.getOrPut(a, q.name(field))).found_existing)
                return q.fail(field, "E0124");
        }
    }
}

pub fn wellFormed(q: anytype, d: Def) Error!void {
    if (q.kind(d) == .fn_ or q.kind(d) == .assoc_fn) try @import("literal.zig").check(q, d);
    switch (q.kind(d)) {
        .impl => try checkImpl(q, d),
        .assoc_fn => {
            const n = q.node(d);
            if (n == .item_fn and n.item_fn.flags.is_const) {
                const owner = q.parent(d).?;
                if (q.kind(owner) != .impl or (try q.impl(owner)).trait != null) return q.fail(d, "E0379");
            }
        },
        .struct_, .union_, .enum_ => {
            try checkData(q, d);
            // Every later question about a type without a size could run forever.
            const sized = @import("sizes.zig").check(q, d);
            try unused.data(q, d);
            try sized;
            if (q.kind(d) == .enum_) try @import("discriminants.zig").check(q, d, try q.adt(d));
        },
        .type_alias => try unused.alias(q, d),
        .fn_ => {
            if (q.parent(d)) |block| {
                if (q.kind(block) == .foreign_mod) {
                    for ((try q.generics(d)).own) |p| {
                        // One symbol is one function.
                        if (p.sort != .region) return q.fail(d, if (p.synthetic) "E0562" else "E0044");
                    }
                }
            }
            @import("entry.zig").handler(q, d) catch |err| return propagate(q, d, err);
        },
        // A block without functions names a convention as well.
        .foreign_mod => _ = try @import("signature.zig").convention(q, d, true, q.node(d).item_foreign_mod.abi),
        else => {},
    }
    try @import("wf.zig").check(q, d);
    @import("leaks.zig").check(q, d) catch |err| return propagate(q, d, err);
    @import("outlives.zig").check(q, d) catch |err| return propagate(q, d, err);
}
