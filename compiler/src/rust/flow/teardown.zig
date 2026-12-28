//! End::With and drop_with share the same provider choices. The builder
//! records candidates, then value flow selects the maker. Initialization keeps
//! only the drops where the value can still be owed, so a value that ended
//! by hand never counts as a use of its context.
const std = @import("std");
const IdMap = @import("../map.zig").Map;
const ids = @import("../ids.zig");
const query = @import("../types/query.zig");
const g = @import("graph.zig");
const ty = @import("../types/ty.zig");
const Ty = ty.Ty;
const Def = ids.Def;
const A = std.mem.Allocator;
const ArrayList = std.ArrayList;
const math = std.math;

/// How one binding type provides the context of one value type.
const Way = struct { callee: Ty, context: Ty, by: ?g.BorrowKind, deref: bool };
const Key = struct { value: Ty, binding: Ty };
/// Null when the same binding provides two contexts.
pub const Ways = IdMap(Key, ?Way);

/// Each type with an impl meets each distinct binding type of the body once.
pub fn collect(solver: anytype, build: anytype, held: anytype, bindings: []const Ty, ends: *IdMap(Ty, void)) !Ways {
    const behavior = &build.behavior;
    const q = solver.q;
    const ts = solver.ts;
    const a = solver.table.a;
    var out: Ways = .empty;
    if (q.teardowns().len == 0 and build.contexts.count() == 0) return out;
    var it = behavior.iterator();
    while (it.next()) |entry| {
        const value = entry.key_ptr.*;
        if (ts.tag(value) != .adt) continue;
        const id = held.find(value) orelse continue;
        if (!held.nodes.items[id].bits().linear) continue;
        const ending = build.endings.get(value);
        if (ending == null) {
            for (q.teardowns()) |tr| {
                var impls = q.implsOf(solver.table.home, tr, query.SelfKey.of(ts, value));
                if (impls.next() != null) break;
            } else continue;
        } else if (!build.contexts.contains(value)) continue;
        try ends.put(a, value, {});
        for (bindings) |binding| {
            const f = ts.flags(binding);
            if (f.has_alias or f.has_err or f.has_infer) continue;
            const slot = try out.getOrPut(a, .{ .value = value, .binding = binding });
            if (slot.found_existing) continue;
            var ways: [3]Way = undefined;
            var n: usize = 0;
            const target = ts.get(binding);
            const place = if (target == .ref) target.ref.ty else binding;
            if (behavior.get(binding) == .copy) {
                ways[n] = .{ .callee = undefined, .context = binding, .by = null, .deref = false };
                n += 1;
            }
            if (target != .ref or target.ref.mutability == .mut) {
                for ([_]ty.Mutability{ .not, .mut }) |m| {
                    const context = try ts.make(.{ .ref = .{ .region = .re_erased, .mutability = m, .ty = place } });
                    ways[n] = .{
                        .callee = undefined,
                        .context = context,
                        .by = if (m == .mut) .mutable else .shared,
                        .deref = target == .ref,
                    };
                    n += 1;
                }
            }
            var found: ?Way = null;
            var several = false;
            if (ending) |item| {
                for (ways[0..n]) |*way| {
                    if (way.context != item.context.?) continue;
                    way.callee = item.finish;
                    if (found != null) several = true;
                    found = way.*;
                }
            } else for (q.teardowns()) |tr| {
                for (ways[0..n]) |*way| {
                    const args = try ts.list(&.{ .of(.ty, value), .of(.ty, way.context) });
                    const chosen = try solver.selectImpl(tr, args) orelse continue;
                    const header = (try q.impl(chosen.def)).trait.?;
                    // An erased context matches `&'static C`, which no binding is known to hold.
                    const wanted = ts.get(ts.items(header.args)[1].term());
                    if (wanted == .ref and ts.tag(wanted.ref.region) == .re_static) continue;
                    if (entry.value_ptr.* == .copy) return error.GapTeardownCopy;
                    way.callee = try ts.make(.{ .fn_def = .{ .def = try end(q, ts, tr), .args = args } });
                    if (found != null) several = true;
                    found = way.*;
                }
            }
            if (found == null) {
                _ = out.remove(.{ .value = value, .binding = binding });
            } else {
                slot.value_ptr.* = if (several) null else found;
            }
        }
    }
    return out;
}

/// The one method of a trait with `#[blaze::drop_with]`: it takes the value and its context, and gives nothing.
fn end(q: anytype, ts: anytype, tr: Def) !Def {
    const items = (try q.trait(tr)).items;
    if (items.len != 1 or q.kind(items[0]) != .assoc_fn) return error.GapTeardownTrait;
    const tys = ts.items(ts.get((try q.signature(items[0])).sig).sig.tys);
    if (tys.len != 3 or tys[2].term() != Ty.unit) return error.GapTeardownTrait;
    for (tys[0..2], 0..) |arg, i| {
        const param = ts.get(arg.term());
        if (param != .param or param.param.index != i) return error.GapTeardownTrait;
    }
    return items[0];
}

/// What one drop ends. A struct or tuple without a teardown of its own ends
/// field by field in declaration order, and each field finds its own context.
pub const Part = struct { place: g.Place, with: ?g.Teardown = null, cleanup: g.Block = undefined };

/// Empty when no part has a context, so a value still owed is refused.
pub fn parts(s: anytype, l: g.Local) ![]Part {
    const linear = &s.facts.linear;
    if (linear.ends.count() == 0) return &.{};
    const t = s.locals.items[@backingInt(l)].ty;
    if (!linear.holds(t)) return &.{};
    var out: ArrayList(Part) = .empty;
    try split(s, l, .of(l), t, &out, 0);
    for (out.items) |p| if (p.with != null) return out.items;
    return &.{};
}

fn split(s: anytype, l: g.Local, place: g.Place, t: Ty, out: *ArrayList(Part), depth: u32) !void {
    if (depth >= 64) return error.GapAggregateDropDepth;
    if (s.facts.linear.holds(t)) {
        if (try find(s, l, t)) |with| return out.append(s.a, .{ .place = place, .with = with });
        if (!s.facts.linear.unit(t)) {
            if (s.facts.parts(s.ts, t)) |fields| {
                for (s.ts.items(fields), 0..) |f, i| {
                    const ft = f.term();
                    if (s.facts.behavior.get(ft) != .drop and !s.facts.linear.holds(ft)) continue;
                    try split(
                        s,
                        l,
                        try s.project(place, .{ .field = .{ .index = @intCast(i), .ty = ft } }),
                        ft,
                        out,
                        depth + 1,
                    );
                }
                return;
            }
        }
    }
    if (s.facts.behavior.get(t) == .drop) try out.append(s.a, .{ .place = place });
}

/// Collect contexts that outlive the value. A later binding shadows its namesake.
/// No binding leaves the drop out, so a value still owed is refused as before.
fn find(s: anytype, l: g.Local, value: Ty) !?g.Teardown {
    const start = s.end_calls.items.len;
    const args = s.h.params.len + @intFromBool(s.env != null);
    for (1..args + 1) |i| {
        const c: g.Local = @fromBackingInt(@as(u32, @intCast(i)));
        // Parameters end in reverse order, but one without a destructor stays readable.
        if (c == l or (i > @backingInt(l) and s.drops(c))) continue;
        if (try candidate(s, value, c, start)) return .ambiguous;
    }
    for (s.active.items) |c| {
        if (c == l) break;
        if (@backingInt(c) <= args) continue;
        if (try candidate(s, value, c, start)) return .ambiguous;
    }
    const len = s.end_calls.items.len - start;
    if (len == 0 and !s.facts.linear.ends.contains(value)) return null;
    if (len == 1) return .{ .call = s.end_calls.pop().? };
    if (s.end_calls.items.len > math.maxInt(u32)) return error.GapBodySize;
    return .{ .choices = .{ .start = @intCast(start), .len = @intCast(len) } };
}

fn candidate(s: anytype, value: Ty, c: g.Local, start: usize) !bool {
    const info = s.locals.items[@backingInt(c)];
    if (info.name == .empty) return false;
    const way = (s.facts.linear.teardown.get(.{ .value = value, .binding = info.ty }) orelse return false) orelse
        return true;
    if (way.by == .mutable and !way.deref and !info.mutable) return false;
    const place: g.Place = .of(c);
    const call: g.EndCall = .{
        .callee = way.callee,
        .context = if (way.deref) try s.project(place, .deref) else place,
        .by = way.by,
        .ty = way.context,
    };
    for (s.end_calls.items[start..]) |*outer| {
        const other = outer.context.local;
        if (s.locals.items[@backingInt(other)].name != info.name and original(s, other) != original(s, c)) continue;
        outer.* = call;
        return false;
    }
    try s.end_calls.append(s.a, call);
    return false;
}

/// The first binding of the value in `l`, where no binding on the way can change.
fn original(s: anytype, l: g.Local) g.Local {
    var at = l;
    while (s.renamed.get(at)) |from| at = from;
    return at;
}

const Fault = @import("fault.zig").Fault;
const Plan = @import("linear.zig").Plan;
const order = @import("order.zig");

/// A reference denotes its referent. Distinguish two fields of the same
/// owner even when their types and their lifetimes coincide.
const Identity = packed struct(u64) {
    root: g.Local,
    path: u32 = 0,
    const none: Identity = .{ .root = .ret };

    fn less(x: Identity, y: Identity) bool {
        return @as(u64, @bitCast(x)) < @as(u64, @bitCast(y));
    }
};

const Paths = struct {
    a: A,
    ids: IdMap(struct { parent: u32, step: g.Projection }, u32) = .empty,

    fn project(p: *Paths, source: Identity, steps: []const g.Projection) !Identity {
        if (source == Identity.none) return source;
        var out = source;
        for (steps) |step| {
            if (step == .deref) continue;
            const slot = try p.ids.getOrPut(p.a, .{ .parent = out.path, .step = step });
            if (!slot.found_existing) slot.value_ptr.* = p.ids.count();
            out.path = slot.value_ptr.*;
        }
        return out;
    }
};

/// At most two witnesses are needed to disprove uniqueness. A missing
/// witness means the path contributes no known origin.
const Sources = struct {
    first: Identity = Identity.none,
    second: Identity = Identity.none,
    /// Of a maker: the value came in from a caller, who alone knows more. As wide as the others, because rows are
    /// compared byte by byte and padding has no value.
    unseen: enum(u64) { no, yes } = .no,

    /// The only one that it can be.
    fn sole(s: Sources) ?Identity {
        return if (s.first == Identity.none or s.second != Identity.none or s.unseen == .yes) null else s.first;
    }

    fn add(s: *Sources, other: Sources) void {
        if (other.unseen == .yes) s.unseen = .yes;
        for ([_]Identity{ other.first, other.second }) |x| {
            if (x == Identity.none or x == s.first) continue;
            if (s.first == Identity.none or x.less(s.first)) {
                s.second = s.first;
                s.first = x;
            } else if (s.second == Identity.none or x.less(s.second)) s.second = x;
        }
    }
};

const Fact = struct {
    identity: Sources = .{},
    maker: Sources = .{},

    pub fn join(f: *Fact, other: Fact) bool {
        const old = f.*;
        f.identity.add(other.identity);
        f.maker.add(other.maker);
        return !std.meta.eql(old, f.*);
    }
};

/// What a call has for a value of one type: `alone` if it borrows its provider as `&mut`.
const Given = struct { from: Sources = .{}, count: usize = 0, alone: bool = false };

fn placeOf(op: g.Operand) ?g.Place {
    return switch (op) {
        .copy, .move => |p| p,
        .constant => null,
    };
}

const Rows = @import("states.zig").States(Fact);

const ProviderFlow = struct {
    b: *const g.Body,
    plan: *const Plan,
    row: *Rows,
    paths: *Paths,
    faults: *ArrayList(Fault),
    /// Locals that the body moves from anywhere. Where such a provider is now, its old name does not tell.
    moved: []bool,
    /// How many of the last arguments the `using` clause declares.
    using: u32,
    /// The local that each node of the plan is a part of.
    home: []const u32,

    fn edge(s: ProviderFlow, work: *order.Work, seen: []bool, target: usize) !void {
        if (!seen[target]) {
            seen[target] = true;
            try s.row.store(target);
        } else if (!try s.row.join(target)) return;
        work.put(target);
    }

    fn read(s: ProviderFlow, p: g.Place) Fact {
        var f = s.row.get(@backingInt(p.local));
        if (p.path.len != 0) {
            const at = s.plan.locate(p);
            if (at == .node) f.maker = s.row.get(s.b.locals.len + at.node).maker;
        }
        return f;
    }

    fn operand(s: ProviderFlow, op: g.Operand) Fact {
        return s.read(placeOf(op) orelse return .{});
    }

    /// Copy corresponding subtrees even when the two places have different
    /// sets of projections. An opaque call gives every part its result origin.
    fn tree(s: ProviderFlow, dest: u32, src: ?u32, fallback: Sources) void {
        const base = s.b.locals.len;
        const maker = if (src) |id| s.row.get(base + id).maker else fallback;
        s.row.at(base + dest).maker = maker;
        var child = s.plan.nodes[dest].first;
        while (child != math.maxInt(u32)) {
            const n = s.plan.nodes[child];
            s.tree(child, if (src) |id| s.plan.child(id, n.step) else null, maker);
            child = n.next;
        }
    }

    fn node(s: ProviderFlow, op: g.Operand) ?u32 {
        const at = s.plan.locate(placeOf(op) orelse return null);
        return if (at == .node) at.node else null;
    }

    fn store(s: ProviderFlow, dest: g.Place, f: Fact, src: ?u32) void {
        const local = s.row.at(@backingInt(dest.local));
        if (dest.path.len == 0) local.* = f else local.maker.add(f.maker);
        const at = s.plan.locate(dest);
        if (at == .node) s.tree(at.node, src, f.maker);
    }

    fn take(s: ProviderFlow, op: g.Operand) void {
        if (op != .move) return;
        s.moved[@backingInt(op.move.local)] = true;
        if (op.move.path.len == 0) s.store(op.move, .{}, null);
    }

    fn assign(s: ProviderFlow, dest: g.Place, v: g.Rvalue) !void {
        const info = s.b.locals[@backingInt(dest.local)];
        var f: Fact = .{ .identity = .{ .first = .{ .root = dest.local } } };
        switch (v) {
            .use => |op| {
                const from = s.operand(op);
                if (op == .move or info.given or info.name == .empty or s.plan.ts.tag(info.ty) == .ref) {
                    const root = from.identity.first.root;
                    if (root != .ret and
                        (info.name == .empty or
                            s.b.locals[@backingInt(root)].name != .empty or
                            s.plan.ts.tag(info.ty) == .ref))
                    {
                        f.identity = from.identity;
                    }
                }
                f.maker = from.maker;
                s.store(dest, f, s.node(op));
                if (op == .move and op.move.local != dest.local) s.take(op);
                return;
            },
            .ref => |r| {
                f = s.read(r.place);
                const steps = s.b.projection(r.place);
                f.identity.first = try s.paths.project(f.identity.first, steps);
                f.identity.second = try s.paths.project(f.identity.second, steps);
            },
            .cast => |c| f = s.operand(c.value),
            .repeat => |r| f.maker = s.operand(r.value).maker,
            .aggregate => |agg| {
                const fields = s.b.operands[agg.fields.start..][0..agg.fields.len];
                for (fields) |op| f.maker.add(s.operand(op).maker);
                s.store(dest, f, null);
                const at = s.plan.locate(dest);
                if (at == .node) {
                    const n = s.plan.nodes[at.node];
                    const variant = if (agg.kind == .adt) agg.kind.adt.variant else 0;
                    const parent = if (s.plan.types.nodes.items[n.type].is_enum)
                        s.plan.child(at.node, .{ .variant = true, .index = variant })
                    else
                        at.node;
                    if (parent) |id| {
                        for (fields, 0..) |op, i| {
                            const field = s.plan.child(id, .{ .variant = false, .index = @intCast(i) }) orelse continue;
                            s.tree(field, s.node(op), s.operand(op).maker);
                        }
                    }
                }
                for (fields) |op| s.take(op);
                return;
            },
            .raw_ref,
            .thread_local,
            .binary,
            .checked,
            .unchecked,
            .unary,
            .discriminant,
            .size_of,
            .align_of,
            .runtime_check,
            => {},
        }
        s.store(dest, f, null);
    }

    fn fits(s: ProviderFlow, t: Ty, arg: Ty, depth: usize) bool {
        if (depth == 64) return false;
        const facts = s.plan.facts;
        if (facts.teardown.get(.{ .value = t, .binding = arg })) |way| {
            if (way != null and way.?.context == arg) return true;
        }
        const k = s.plan.ts.get(arg);
        if (k == .ref) {
            if (facts.teardown.get(.{ .value = t, .binding = k.ref.ty })) |way| {
                if (way != null and way.?.context == arg) return true;
            }
        }
        const h = s.plan.types;
        const id = h.find(t) orelse return false;
        if (facts.unit(t)) return false;
        for (h.parts(id)) |part| {
            if (s.fits(h.nodes.items[part.node].t, arg, depth + 1)) return true;
        }
        return false;
    }

    /// Whether what ends `t`, or a part of it, borrows a provider of type `owner` as `&mut`.
    fn exclusive(s: ProviderFlow, t: Ty, owner: Ty, depth: usize) bool {
        if (depth == 64) return false;
        if (s.plan.facts.teardown.get(.{ .value = t, .binding = owner })) |way| {
            if (way) |w| return s.borrowsAlone(w.context);
        }
        const h = s.plan.types;
        const id = h.find(t) orelse return false;
        if (s.plan.facts.unit(t)) return false;
        for (h.parts(id)) |part| {
            if (s.exclusive(h.nodes.items[part.node].t, owner, depth + 1)) return true;
        }
        return false;
    }

    fn borrowsAlone(s: ProviderFlow, context: Ty) bool {
        const k = s.plan.ts.get(context);
        return k == .ref and k.ref.mutability == .mut;
    }

    /// Storage that no other name reaches: a unique borrow that came in, or a local that borrows nothing. All else can
    /// be a second handle to the same provider. Each call of `arena.alloc()` gives one, and so does a copy.
    fn alone(s: ProviderFlow, x: Identity) bool {
        if (x == Identity.none) return false;
        const ts = s.plan.ts;
        const at = @backingInt(x.root);
        const t = s.b.locals[at].ty;
        switch (ts.get(t)) {
            .ref => |r| return r.mutability == .mut and at <= s.b.args,
            .adt => |v| {
                if (s.moved[at]) return false;
                for (ts.items(v.args)) |arg| if (arg.sort == .region) return false;
                return true;
            },
            else => return false,
        }
    }

    fn handed(s: ProviderFlow, args: []const g.Operand, t: Ty) !Given {
        var out: Given = .{};
        for (args) |op| {
            const arg = try g.operandType(s.plan.ts, s.b.locals, s.b.projections, op);
            if (!s.fits(t, arg, 0)) continue;
            out.count += 1;
            out.from.add(s.operand(op).identity);
            out.alone = s.borrowsAlone(arg);
        }
        return out;
    }

    /// The parts of `node` get their storage from the same call.
    fn tie(s: ProviderFlow, id: u32, from: Sources) void {
        s.row.at(s.home[id]).maker.add(from);
        s.row.at(s.b.locals.len + id).maker.add(from);
        var child = s.plan.nodes[id].first;
        while (child != math.maxInt(u32)) : (child = s.plan.nodes[child].next) s.tie(child, from);
    }

    /// The maker of a value and what it meets now, if they are proved to be two providers.
    fn clash(s: ProviderFlow, maker: Sources, given: Given) ?Sources {
        const x = maker.sole() orelse return null;
        const y = given.from.sole() orelse return null;
        return if (given.count == 1 and given.alone and s.apart(x, y)) .{ .first = x, .second = y } else null;
    }

    /// Proved to be two providers. Only this refuses a program. That two names differ does not prove it.
    fn apart(s: ProviderFlow, x: Identity, y: Identity) bool {
        return x != y and s.alone(x) and s.alone(y);
    }

    fn issue(s: ProviderFlow, code: @FieldType(Fault, "code"), block: g.BlockInfo, sources: Sources) Fault {
        var f: Fault = .{ .code = code, .origin = block.origin };
        if (sources.first != Identity.none) {
            const l = s.b.locals[@backingInt(sources.first.root)];
            f.related = l.origin;
            f.through = l.name;
        }
        if (sources.second != Identity.none) {
            const l = s.b.locals[@backingInt(sources.second.root)];
            f.second_provider = l.origin;
            f.moved_name = l.name;
        }
        return f;
    }

    /// What a call would take for a `using` parameter: of the innermost `with` that has a candidate, or of the
    /// `using` clause. Null when there is none, or when one scope has two.
    fn current(s: ProviderFlow, calls: []const g.EndCall) ?g.EndCall {
        const clause = math.maxInt(u32);
        var best: ?g.EndCall = null;
        var scope: u32 = 0;
        var several = false;
        for (calls) |c| {
            const at = @backingInt(c.context.local);
            const of = if (at <= s.b.args and at > s.b.args - s.using) clause else s.b.locals[at].with;
            if (of == 0) continue;
            if (best != null and of == scope) {
                several = true;
                continue;
            }
            // An inner scope has the later locals, and the arguments come before all.
            if (best) |b| if (at < @backingInt(b.context.local)) continue;
            best = c;
            scope = of;
            several = false;
        }
        return if (several) null else best;
    }

    fn choose(s: ProviderFlow, a: A, block: *g.BlockInfo, calls: []const g.EndCall) !void {
        const drop = &block.terminator.drop;
        // No binding here could end it. Where it is lost by a panic alone, it leaks like any value that must be used
        // up.
        if (calls.len == 0 and block.cleanup) {
            drop.with = null;
            return;
        }
        const maker = s.read(drop.place).maker;
        // One binding leaves nothing to choose. It is refused only if it is proved to be another provider.
        const other = calls.len == 1 and
            s.clash(maker, .{
                .from = s.read(calls[0].context).identity,
                .count = 1,
                .alone = s.borrowsAlone(calls[0].ty),
            }) != null;
        if (calls.len == 1 and !other) {
            drop.with = .{ .call = calls[0] };
            return;
        }
        // No call that it went through had a provider for it, as for an empty list. That one owns no storage, so any
        // provider is right, and the end takes what a call would take where the value was bound.
        if (maker.first == Identity.none and maker.unseen == .no) {
            if (s.current(calls)) |c| {
                drop.with = .{ .call = c };
                return;
            }
        }
        var found: ?g.EndCall = null;
        var sources = maker;
        for (calls) |c| {
            const id = s.read(c.context).identity;
            if (id.first == Identity.none) continue;
            if (maker.first != Identity.none and maker.unseen == .no and maker.first != id.first) continue;
            sources.add(id);
            // When an exclusive loan is still in scope, use that reborrow.
            if (found == null or c.context.path.len != 0) found = c;
        }
        if (sources.second == Identity.none) {
            if (found) |c| {
                drop.with = .{ .call = c };
                return;
            }
            // Initialization diagnoses a moved binding and points to the move.
            if (maker.first == Identity.none and calls.len != 0) {
                drop.with = .{ .call = calls[0] };
                return;
            }
        }
        const several = calls.len > 1;
        var fault = s.issue(
            if (several) .linear_context else if (other) .provider_gone else .linear_drop,
            block.*,
            sources,
        );
        if (several and (maker.first == Identity.none or maker.unseen == .yes or found == null)) {
            var listed: IdMap(Identity, void) = .empty;
            var providers: ArrayList(@import("fault.zig").Provider) = .empty;
            for (calls) |c| {
                const id = s.read(c.context).identity;
                for ([_]Identity{ id.first, id.second }) |origin| {
                    if (origin == Identity.none or (try listed.getOrPut(a, origin)).found_existing) continue;
                    const l = s.b.locals[@backingInt(c.context.local)];
                    try providers.append(a, .{ .name = l.name, .origin = l.origin });
                }
            }
            fault.providers = providers.items;
        }
        const index = math.cast(u32, s.faults.items.len) orelse return error.GapBodySize;
        try s.faults.append(a, fault);
        drop.with = .{ .rejected = index };
    }
};

pub fn brand(ts: ty.Types, q: anytype, def: Def) !?usize {
    if (def == Def.none or (q.kind(def) != .fn_ and q.kind(def) != .assoc_fn)) return null;
    const list = ts.items(ts.get((try q.signature(def)).sig).sig.tys);
    return sourceOf(ts, list[0 .. list.len - 1], list[list.len - 1].term());
}

/// Compare the regions in the declaration. Substitution at the call site
/// can give distinct parameters the same lifetime.
fn sourceOf(ts: ty.Types, inputs: []const ty.Arg, value: Ty) ?usize {
    const output = ts.get(value);
    if (output != .adt) return null;
    var selected: ?usize = null;
    for (inputs, 0..) |arg, i| {
        const input = ts.get(arg.term());
        if (input != .ref) continue;
        const region = input.ref.region;
        if (ts.tag(region) != .re_param and ts.tag(region) != .re_bound) continue;
        for (ts.items(output.adt.args)) |param| {
            if (param.sort != .region or param.term() != region) continue;
            if (selected != null and selected != i) return null;
            selected = i;
        }
    }
    return selected;
}

fn homes(a: A, plan: *const Plan) ![]const u32 {
    const out = try a.alloc(u32, plan.nodes.len);
    var stack: ArrayList(u32) = .empty;
    for (plan.roots, 0..) |root, l| {
        if (root == math.maxInt(u32)) continue;
        try stack.append(a, root);
        while (stack.pop()) |id| {
            out[id] = @intCast(l);
            var child = plan.nodes[id].first;
            while (child != math.maxInt(u32)) : (child = plan.nodes[child].next) try stack.append(a, child);
        }
    }
    return out;
}

/// How many of the last arguments the `using` clause of a function declares. A closure has none.
fn clauseOf(q: anytype, b: *const g.Body) !u32 {
    if (b.owner == Def.none or (q.kind(b.owner) != .fn_ and q.kind(b.owner) != .assoc_fn)) return 0;
    const signature = try q.signature(b.owner);
    return @min(signature.implicit, b.args);
}

fn seedParameters(s: ProviderFlow, q: anytype) !void {
    const d = s.b.owner;
    if (d == Def.none or (q.kind(d) != .fn_ and q.kind(d) != .assoc_fn)) return;
    const ts = s.plan.ts;
    const list = ts.items(ts.get((try q.signature(d)).sig).sig.tys);
    const inputs = list[0 .. list.len - 1];
    if (inputs.len != s.b.args) return;
    for (inputs, 1..) |arg, i| {
        const t = s.b.locals[i].ty;
        if (!s.plan.facts.holds(t)) continue;
        const provider = sourceOf(ts, inputs, arg.term()) orelse continue;
        if (!s.fits(t, s.b.locals[provider + 1].ty, 0)) continue;
        const place: g.Place = .of(@fromBackingInt(@as(u32, @intCast(i))));
        var f = s.row.get(i);
        f.maker = s.row.get(provider + 1).identity;
        s.store(place, f, null);
    }
}

fn isEnd(q: anytype, d: Def) !bool {
    if (d == Def.none or q.kind(d) != .assoc_fn) return false;
    const parent = q.parent(d) orelse return false;
    const tr = if (q.kind(parent) == .impl)
        ((try q.impl(parent)).trait orelse return false).def
    else
        parent;
    return q.langOf(tr) == .drop_with or tr == q.lang(.end);
}

fn callResult(s: ProviderFlow, q: anytype, block: g.BlockInfo, result: *Fact, check: bool) !?Fault {
    const call = block.terminator.call;
    const ts = s.plan.ts;
    const args = s.b.operands[call.args.start..][0..call.args.len];
    const callee = ts.get(try g.operandType(ts, s.b.locals, s.b.projections, call.callee));
    const d = if (callee == .fn_def) callee.fn_def.def else Def.none;
    const t = try g.placeType(ts, s.b.locals, s.b.projections, call.dest);
    result.identity.first.root = call.dest.local;
    if (check and args.len == 2 and try isEnd(q, d)) {
        const given: Given = .{
            .from = s.operand(args[1]).identity,
            .count = 1,
            .alone = s.borrowsAlone(try g.operandType(ts, s.b.locals, s.b.projections, args[1])),
        };
        if (s.clash(s.operand(args[0]).maker, given)) |both| return s.issue(.wrong_provider, block, both);
    }
    if (s.plan.facts.holds(t)) {
        var given = try s.handed(args, t);
        for (args) |op| {
            const arg = try g.operandType(ts, s.b.locals, s.b.projections, op);
            const k = ts.get(arg);
            // `take(&mut list)` gives what was in the list, unless the call has a provider for a new one.
            const inside = given.count == 0 and k == .ref and s.plan.facts.holds(k.ref.ty);
            if (inside or s.plan.facts.holds(arg) and !s.fits(t, arg, 0)) result.maker.add(s.operand(op).maker);
        }
        if (given.count > 1) {
            // A lifetime in the signature says which one it is. Without it each of them may be the maker.
            if (try brand(ts, q, d)) |i| {
                if (i < args.len and s.fits(t, try g.operandType(ts, s.b.locals, s.b.projections, args[i]), 0)) {
                    given.from = s.operand(args[i]).identity;
                }
            }
        }
        result.maker.add(given.from);
    }
    // `list.push(x)` can get the first block of `list`, or a larger one. So whoever is handed in with `&mut list` makes
    // it too, and also when the call panics after that.
    for (args) |op| {
        const place = placeOf(op) orelse continue;
        if (place.path.len != 0 or s.plan.borrows.len == 0) continue;
        const to = s.plan.borrows[@backingInt(place.local)];
        if (to.node == math.maxInt(u32) or !to.mut) continue;
        const given = try s.handed(args, s.plan.types.nodes.items[s.plan.nodes[to.node].type].t);
        if (given.count == 0) continue;
        if (check) {
            if (s.clash(s.row.get(s.b.locals.len + to.node).maker, given)) |both| {
                return s.issue(.wrong_provider, block, both);
            }
        }
        s.tie(to.node, given.from);
    }
    return null;
}

/// Solve before selecting calls. A loop can contribute a second origin after
/// the first visit. Unwind edges see moved arguments but no return value.
pub fn resolve(a: A, ts: ty.Types, q: anytype, b: *g.Body, plan: *const Plan) !?Fault {
    if (plan.facts.ends.count() == 0 or plan.roots.len == 0) return null;
    const blocks = try a.dupe(g.BlockInfo, b.blocks);
    b.blocks = blocks;
    const rpo = try order.Order.init(a, b);
    var work = try order.Work.init(a, rpo.blocks.len, .forward);
    const width = b.locals.len + plan.nodes.len;
    const seen = try a.alloc(bool, rpo.blocks.len);
    @memset(seen, false);
    var row = try Rows.init(a, rpo.blocks.len, width);
    defer row.deinit();
    for (1..b.args + 1) |i| row.at(i).identity.first.root = @fromBackingInt(@as(u32, @intCast(i)));
    var faults: ArrayList(Fault) = .empty;
    var paths: Paths = .{ .a = a };
    const moved = try a.alloc(bool, b.locals.len);
    @memset(moved, false);
    const s: ProviderFlow = .{
        .b = b,
        .plan = plan,
        .row = &row,
        .paths = &paths,
        .faults = &faults,
        .moved = moved,
        .using = try clauseOf(q, b),
        .home = try homes(a, plan),
    };
    for (b.locals[1..][0..b.args], 1..) |info, i| {
        const k = ts.get(info.ty);
        if (!plan.facts.holds(if (k == .ref) k.ref.ty else info.ty)) continue;
        var f = row.get(i);
        f.maker.unseen = .yes;
        s.store(.of(@fromBackingInt(@as(u32, @intCast(i)))), f, null);
    }
    try seedParameters(s, q);
    var promised: Identity = Identity.none;
    const output = b.locals[0].ty;
    if (plan.facts.holds(output)) {
        for (b.locals[1..][0..b.args], 1..) |info, i| {
            if (!s.fits(output, info.ty, 0)) continue;
            if (promised != Identity.none) {
                promised = Identity.none;
                const j = try brand(ts, q, b.owner) orelse break;
                if (j < b.args and s.fits(output, b.locals[j + 1].ty, 0)) promised = row.get(j + 1).identity.first;
                break;
            }
            promised = row.get(i).identity.first;
        }
    }
    for ([_]bool{ false, true }) |check| {
        if (check) {
            for (seen, 0..) |reached, i| if (reached) work.put(i);
        } else try s.edge(&work, seen, 0);
        while (work.pop()) |pos| {
            const id = rpo.blocks[pos];
            const block = &blocks[@backingInt(id)];
            row.load(pos);
            for (b.statements[block.statements.start..][0..block.statements.len]) |st| switch (st) {
                .assign => |v| try s.assign(v.place, v.value),
                .storage_dead, .storage_live => |l| s.store(.of(l), .{}, null),
                .set_discriminant, .assume, .copy_nonoverlapping, .fake_read, .ascribe, .mention => {},
            };
            const term = block.terminator;
            var result: Fact = .{};
            if (term == .call) {
                if (try callResult(s, q, block.*, &result, check)) |f| return f;
                for (b.operands[term.call.args.start..][0..term.call.args.len]) |op| s.take(op);
            }
            if (check) {
                if (term == .drop) {
                    if (term.drop.with) |with| switch (with) {
                        .choices => |r| try s.choose(a, block, b.end_calls[r.start..][0..r.len]),
                        .call => |c| try s.choose(a, block, &.{c}),
                        .ambiguous, .rejected => {},
                    };
                }
                if (term == .return_ and row.get(0).maker.first != Identity.none) {
                    const sources = row.get(0).maker;
                    if (sources.sole() == null or !s.alone(sources.first)) continue;
                    if (!s.exclusive(output, b.locals[@backingInt(sources.first.root)].ty, 0)) continue;
                    if (@backingInt(sources.first.root) > b.args) return s.issue(.provider_gone, block.*, sources);
                    if (s.apart(sources.first, promised)) {
                        return s.issue(.wrong_provider, block.*, .{ .first = sources.first, .second = promised });
                    }
                }
                continue;
            }
            if (term == .drop) s.store(term.drop.place, .{}, null);
            if (term == .call) {
                if (unwindOf(term)) |to| try s.edge(&work, seen, rpo.at[@backingInt(to)]);
                if (term.call.target) |to| {
                    s.store(term.call.dest, result, null);
                    try s.edge(&work, seen, rpo.at[@backingInt(to)]);
                }
                continue;
            }
            var next = order.Next.of(b, id);
            while (next.next()) |to| {
                if (term == .false_edge and to != term.false_edge.real) continue;
                try s.edge(&work, seen, rpo.at[@backingInt(to)]);
            }
        }
    }
    b.end_faults = faults.items;
    return null;
}

/// Contextual drops that no owed value reaches are gone after initialization.
pub fn settle(a: A, b: *const g.Body, plan: @import("linear.zig").Plan) !g.Body {
    const reached = plan.reached;
    var out = b.*;
    out.end_calls = &.{};
    out.end_faults = &.{};
    if (reached.len == 0) return out;
    const blocks = try a.dupe(g.BlockInfo, b.blocks);
    for (blocks, reached, plan.glue) |*block, live, glue| {
        if (block.terminator != .drop or block.terminator.drop.with == null) continue;
        if (live) {
            // A consumer can join an already discharged input with a fresh value.
            // One initialization flag cannot distinguish those two live values.
            if (glue and plan.consumes) return error.GapTeardownPart;
            continue;
        }
        // In particular, end owns its receiver. Drop elaboration still has to
        // account for its remaining fields on both return and unwind.
        if (glue) {
            block.terminator.drop.with = null;
            continue;
        }
        const target = block.terminator.drop.target;
        block.terminator = .{ .goto = target };
    }
    out.blocks = blocks;
    return out;
}

pub fn unwindOf(t: g.Terminator) ?g.Block {
    return switch (t) {
        inline .drop, .call, .assert, .false_unwind => |v| if (v.unwind == .cleanup) v.unwind.cleanup else null,
        .goto,
        .switch_int,
        .tail_call,
        .yield,
        .false_edge,
        .return_,
        .unwind_resume,
        .unwind_terminate,
        .unreachable_,
        .canceled,
        => null,
    };
}

/// Calls that unwind to one cleanup can disagree about what their body still owes and which contexts
/// it still has. Joined, a context that moved after the value ended would look needed. So each state
/// gets a cleanup of its own, and calls that agree about the ends below a block share it.
pub const Ends = struct {
    a: A,
    of: *const g.Body,
    blocks: ArrayList(g.BlockInfo),
    /// The contextual ends in cleanup.
    drops: []const g.Block,
    /// What the drops meet on the way of the unwind at hand.
    key: []State,
    /// The drops below each block, a row of bits each. Only cleanup has any.
    below: std.DynamicBitSetUnmanaged,
    copies: std.StringHashMapUnmanaged(g.Block) = .empty,
    /// Blocks that stand for one state already.
    used: std.DynamicBitSetUnmanaged,

    const State = enum(u8) { free, owed, lost };

    /// Null for a body without such an end.
    pub fn init(a: A, b: *const g.Body) !?Ends {
        var drops: ArrayList(g.Block) = .empty;
        for (b.blocks, 0..) |block, i| {
            if (block.cleanup and block.terminator == .drop and block.terminator.drop.with != null) {
                try drops.append(a, @fromBackingInt(@as(u32, @intCast(i))));
            }
        }
        const n = drops.items.len;
        if (n == 0) return null;
        var out: Ends = .{
            .a = a,
            .of = b,
            .blocks = .empty,
            .drops = drops.items,
            .key = try a.alloc(State, n),
            .below = try .initEmpty(a, try math.mul(usize, b.blocks.len, n)),
            .used = try .initEmpty(a, b.blocks.len),
        };
        try out.blocks.appendSlice(a, b.blocks);
        const above = try a.alloc(ArrayList(g.Block), b.blocks.len);
        @memset(above, .empty);
        for (b.blocks, 0..) |block, i| {
            if (block.cleanup) {
                if (try next(block.terminator)) |to| {
                    try above[@backingInt(to)].append(a, @fromBackingInt(@as(u32, @intCast(i))));
                }
            }
        }
        var work: ArrayList(g.Block) = .empty;
        for (drops.items, 0..) |d, bit| {
            try work.append(a, d);
            while (work.pop()) |x| {
                const at = @as(usize, @backingInt(x)) * n + bit;
                if (out.below.isSet(at)) continue;
                out.below.set(at);
                try work.appendSlice(a, above[@backingInt(x)].items);
            }
        }
        return out;
    }

    /// Where a cleanup block goes: it is a chain of drops.
    fn next(t: g.Terminator) !?g.Block {
        return switch (t) {
            .goto => |to| to,
            .drop => |v| v.target,
            .unwind_resume, .unwind_terminate, .unreachable_ => null,
            .switch_int,
            .call,
            .tail_call,
            .assert,
            .yield,
            .false_edge,
            .false_unwind,
            .return_,
            .canceled,
            => error.InvalidCleanup,
        };
    }

    /// `from` unwinds to `head` with the state in `key`.
    pub fn enter(s: *Ends, from: g.Block, head: g.Block) !void {
        const n = s.drops.len;
        var link: ?g.Block = null;
        var at = head;
        while (true) {
            const name = try s.a.alloc(u8, 4 + n);
            std.mem.writeInt(u32, name[0..4], @backingInt(at), .little);
            var any = false;
            for (s.key, name[4..], 0..) |state, *to, bit| {
                const here = s.below.isSet(@as(usize, @backingInt(at)) * n + bit);
                any = any or here;
                to.* = @backingInt(if (here) state else .free);
            }
            // Nothing below looks at a context.
            if (!any) return s.point(link orelse from, link == null, at);
            const slot = try s.copies.getOrPut(s.a, name);
            if (!slot.found_existing) {
                slot.value_ptr.* = if (s.used.isSet(@backingInt(at))) copy: {
                    const id = math.cast(u32, s.blocks.items.len) orelse return error.TooManyBlocks;
                    try s.blocks.append(s.a, s.of.blocks[@backingInt(at)]);
                    break :copy @fromBackingInt(id);
                } else at;
                s.used.set(@backingInt(at));
            }
            const mine = slot.value_ptr.*;
            s.point(link orelse from, link == null, mine);
            if (slot.found_existing) return;
            link = mine;
            at = (try next(s.of.blocks[@backingInt(at)].terminator)) orelse return;
        }
    }

    fn point(s: *Ends, x: g.Block, unwinds: bool, to: g.Block) void {
        switch (s.blocks.items[@backingInt(x)].terminator) {
            inline .drop, .call, .assert, .false_unwind => |*v, tag| if (unwinds) {
                v.unwind = .{ .cleanup = to };
            } else if (tag == .drop) {
                v.target = to;
            } else unreachable,
            .goto => |*v| v.* = to,
            .switch_int,
            .tail_call,
            .yield,
            .false_edge,
            .return_,
            .unwind_resume,
            .unwind_terminate,
            .unreachable_,
            .canceled,
            => unreachable,
        }
    }

    pub fn body(s: *Ends) !g.Body {
        var out = s.of.*;
        out.blocks = s.blocks.items;
        return out;
    }
};

test "rust.flow calls that agree about contextual ends share a cleanup" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const origin: @FieldType(g.BlockInfo, "origin") = .{
        .place = .{ .buffer = @fromBackingInt(0), .node = .none },
        .token = @fromBackingInt(0),
    };
    const at = struct {
        fn at(i: u32) g.Block {
            return @fromBackingInt(i);
        }
    }.at;
    const place: g.Place = .of(@fromBackingInt(1));
    var blocks: [7]g.BlockInfo = @splat(.{ .origin = origin, .statements = .{}, .terminator = .return_ });
    for (blocks[0..3], 1..) |*b, i| {
        b.terminator = .{ .false_unwind = .{ .real = at(@intCast(i)), .unwind = .{ .cleanup = at(4) } } };
    }
    for (blocks[4..]) |*b| b.cleanup = true;
    blocks[4].terminator = .{ .drop = .{ .place = place, .target = at(5), .unwind = .terminate, .with = .ambiguous } };
    blocks[5].terminator = .{ .drop = .{ .place = place, .target = at(6), .unwind = .terminate } };
    blocks[6].terminator = .unwind_resume;
    const body: g.Body = .{
        .phase = .built,
        .owner = .none,
        .args = 1,
        .locals = &.{},
        .blocks = &blocks,
        .statements = &.{},
        .statement_origins = &.{},
        .targets = &.{},
        .operands = &.{},
        .projections = &.{},
        .promoted = &.{},
        .asms = &.{},
        .annotations = &.{},
    };
    var ends = (try Ends.init(arena.allocator(), &body)).?;
    for ([_]Ends.State{ .owed, .free, .owed }, 0..) |state, i| {
        ends.key[0] = state;
        try ends.enter(at(@intCast(i)), at(4));
    }
    const out = (try ends.body()).blocks;
    // One end more, and what comes after it stays shared.
    try t.expectEqual(8, out.len);
    for ([_]u32{ 4, 7, 4 }, out[0..3]) |want, b| try t.expectEqual(at(want), unwindOf(b.terminator).?);
    try t.expectEqual(at(5), out[7].terminator.drop.target);
    blocks[4].terminator.drop.with = null;
    try t.expectEqual(null, try Ends.init(arena.allocator(), &body));
}
