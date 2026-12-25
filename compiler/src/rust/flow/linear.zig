//! What a body still owes. Runs inside the initialization fixpoint: its words
//! sit behind the initialization words, with the same union and work queue, so
//! at a join a value may be both moved and still owed.
//!
//! A slot is one obligation that ends as a unit. Each local that holds one has
//! a tree of the paths its body names; `rest` covers what no path names.
//! Slots are numbered in preorder, so a subtree is a range.
const std = @import("std");
const IdMap = @import("../map.zig").Map;
const ids = @import("../ids.zig");
const ty = @import("../types/ty.zig");
const flow = @import("mod.zig");
const g = @import("graph.zig");
const holding = @import("../items/holding.zig");
const fold = @import("../types/fold.zig");
const teardown = @import("teardown.zig");
const contract = @import("../items/effects.zig").contract;
const effect = @import("../effect.zig");
const Masks = @import("states.zig").Masks;
const Def = ids.Def;
const Ty = ty.Ty;
const A = std.mem.Allocator;
const Code = @FieldType(@import("fault.zig").Fault, "code");
const Bits = holding.Bits;
const none = std.math.maxInt(u32);
const Build = @import("build/facts.zig").Facts;

/// Facts of one body family, found while `flow/build/facts.zig` has the queries.
pub const Facts = struct {
    types: ?*const holding.Holding = null,
    consumer: Def = Def.none,
    /// The type that this body ends, in a `Drop` or an `End`. What its fields carry is owed here, not by who holds it.
    receiver: ?Ty = null,
    /// The variant an error exit builds in the return place.
    failure: ?u32 = null,
    residual: ?Def = null,
    teardown: teardown.Ways = .empty,
    /// Types with an impl of the teardown.
    ends: IdMap(Ty, void) = .empty,
    /// What the body calls that says in its declaration that it cannot panic. Such a call has no way out by a panic,
    /// so nothing is owed there. Where the promise is only trusted and wrong, the values leak.
    calm: IdMap(Def, void) = .empty,

    pub fn marked(f: Facts, t: Ty) bool {
        return if (f.types) |h| h.marked(t) else false;
    }

    /// Ends as a whole, never field by field.
    pub fn unit(f: Facts, t: Ty) bool {
        return f.marked(t) or f.ends.contains(t);
    }

    pub fn holds(f: Facts, t: Ty) bool {
        return if (f.types) |h| h.find(t) != null else false;
    }

    /// The caller can drop a future before its first poll.
    pub fn deferred(f: Facts, captures: anytype) !void {
        const h = f.types orelse return;
        for (captures) |c| {
            if (h.find(c.ty)) |id| {
                if (h.nodes.items[id].bits().linear) return error.GapLinearCapture;
            }
        }
    }

    fn received(q: anytype, owner: Def, locals: []const Ty) !?Ty {
        const p = q.parent(owner) orelse return null;
        if (locals.len == 0 or q.kind(owner) != .assoc_fn or q.kind(p) != .impl) return null;
        const tr = (try q.impl(p)).trait orelse return null;
        if (tr.def != q.lang(.drop) and tr.def != q.lang(.end)) return null;
        const t = behind(q.types, locals[0]);
        return if (q.types.tag(t) == .adt) try fold.erase(q.types, t) else null;
    }

    pub fn collect(
        solver: anytype,
        build: *const Build,
        resolutions: anytype,
        owner: Def,
        output: Ty,
        locals: []const Ty,
    ) !Facts {
        const q = solver.q;
        if (!q.db.obligations and build.contexts.count() == 0) return .{};
        const h = if (build.contexts.count() == 0) &q.holding else local: {
            const graph = try solver.table.a.create(holding.Holding);
            graph.* = .{ .contexts = build.contexts };
            break :local graph;
        };
        const receiver = try received(q, owner, locals);
        try h.collect(solver, &build.behavior, receiver, @import("check/reach.zig"));
        var out: Facts = .{ .types = h, .receiver = receiver, .residual = q.lang(.from_residual) };
        var seen: IdMap(Def, void) = .empty;
        for (resolutions) |r| {
            if (r == .item) switch (q.kind(r.item.def)) {
                .fn_, .assoc_fn => {
                    const d = r.item.def;
                    try h.callee(q, d);
                    if ((try seen.getOrPut(q.a, d)).found_existing) continue;
                    // A method of a trait promises nothing here: which impl runs is known only for each instance.
                    if (q.parent(d)) |p| if (q.kind(p) == .trait) continue;
                    if ((try contract(q, d, true)).allowed & effect.bit(.panic) == 0) try out.calm.put(q.a, d, {});
                },
                else => {},
            };
        }
        if ((try q.marks(owner)).contains(.consumes)) out.consumer = owner;
        out.teardown = try teardown.collect(solver, build, h, locals, &out.ends);
        if (owner == build.end_receiver) out.consumer = owner;
        // The impl of the teardown is what ends its receiver.
        if (q.parent(owner)) |p| {
            if (q.kind(p) == .impl) {
                if ((try q.impl(p)).trait) |t| {
                    if (q.langOf(t.def) == .drop_with) {
                        out.consumer = owner;
                    }
                }
            }
        }
        if (solver.ts.tag(output) == .adt) {
            for ((try q.adt(solver.ts.get(output).adt.def)).variants, 0..) |v, i| {
                const lang = q.langOf(v.def) orelse continue;
                if (lang == .Err or lang == .None) out.failure = @intCast(i);
            }
        }
        return out;
    }
};

const Step = struct { variant: bool, index: u32 };
const Children = IdMap(struct { parent: u32, step: Step }, u32);
const Node = struct {
    type: u32,
    step: Step = .{ .variant = false, .index = 0 },
    /// Set below a downcast, where only this variant's fields exist.
    variant: ?u32 = null,
    first: u32 = none,
    next: u32 = none,
    lo: u32 = 0,
    hi: u32 = 0,
    self: u32 = none,
    rest: u32 = none,
    /// Below a field marked `#[blaze::consumes]`.
    carried: bool = false,
};
/// Where a local that is set once points.
const Borrow = struct {
    node: u32 = none,
    mut: bool = false,
    /// Unsafe code behind this borrow can empty the place: the type says so of its field, and of no other.
    empties: bool = false,
};

fn behind(ts: ty.Types, t: Ty) Ty {
    return switch (ts.get(t)) {
        .ref => |v| v.ty,
        else => t,
    };
}

const Slot = struct { bits: Bits };
const Target = union(enum) {
    node: u32,
    /// Holds nothing, or is the return place, which the caller owes.
    free,
    /// Behind a pointer or an index: no path of this body owns it.
    behind,
};

pub const Plan = struct {
    types: *const holding.Holding = undefined,
    facts: Facts = .{},
    /// Types whose own destructor forbids moving a field out.
    destructors: flow.Destructors = .empty,
    ts: ty.Types = undefined,
    body: *const g.Body = undefined,
    roots: []const u32 = &.{},
    nodes: []const Node = &.{},
    slots: []const Slot = &.{},
    children: Children = .empty,
    /// Whether each field of the aggregate being built is owed.
    fields: []bool = &.{},
    consumes: bool = false,
    /// The receiver of a body that ends it. Through a borrow its places are this body's.
    receiver: ?g.Local = null,
    borrows: []const Borrow = &.{},
    /// Blocks whose contextual drop can meet an owed value.
    reached: []bool = &.{},
    /// Contextual sites whose value also needs ordinary drop glue.
    glue: []const bool = &.{},

    pub fn width(p: *const Plan) usize {
        return (p.slots.len + 63) / 64;
    }

    fn fill(p: *const Plan, state: anytype, lo: u32, hi: u32, live: bool) void {
        const base = state.width - p.width();
        var it: Masks = .{ .at = lo, .end = hi };
        while (it.next()) |m| {
            const w = state.at(base + m.word);
            if (live) w.assigned |= m.bits else w.assigned &= ~m.bits;
        }
    }

    fn first(p: *const Plan, state: anytype, lo: u32, hi: u32) ?u32 {
        const base = state.width - p.width();
        var it: Masks = .{ .at = lo, .end = hi };
        while (it.next()) |m| {
            const live = state.get(base + m.word).assigned & m.bits;
            if (live != 0) return @intCast(m.word * 64 + @ctz(live));
        }
        return null;
    }

    fn ending(p: *const Plan, slot: ?u32) ?Code {
        const b = p.slots[slot orelse return null].bits;
        return if (b.linear) .linear_drop else .unhandled;
    }

    pub fn child(p: *const Plan, id: u32, step: Step) ?u32 {
        const c = p.children.get(.{ .parent = id, .step = step }) orelse return null;
        return if (c == none) null else c;
    }

    pub fn locate(p: *const Plan, place: g.Place) Target {
        var id = p.roots[@backingInt(place.local)];
        for (p.body.projection(place), 0..) |s, i| {
            if (i == 0 and s == .deref and p.receiver == place.local) continue;
            const step: Step = switch (s) {
                .downcast => |v| .{ .variant = true, .index = v },
                .field => |f| .{ .variant = false, .index = f.index },
                .deref, .index, .constant_index, .subslice => return .behind,
            };
            if (id != none) id = p.child(id, step) orelse none;
        }
        return if (id == none) .free else .{ .node = id };
    }

    fn typeAt(p: *const Plan, place: g.Place) ?Ty {
        const ts = p.ts;
        var t = p.body.locals[@backingInt(place.local)].ty;
        for (p.body.projection(place)) |s| switch (s) {
            .field => |f| t = f.ty,
            .deref => t = switch (ts.get(t)) {
                inline .ref, .ptr => |v| v.ty,
                else => return null,
            },
            .index, .constant_index => t = switch (ts.get(t)) {
                inline .array, .slice => |v| v.elem,
                else => return null,
            },
            .subslice => |v| t = @import("paths.zig").part(ts, t, v) catch return null,
            .downcast => {},
        };
        return t;
    }

    pub fn owed(p: *const Plan, state: anytype, op: g.Operand) bool {
        return switch (op) {
            .copy => false,
            // Each evaluation of a constant makes a new value.
            .constant => |c| p.types.find(c.ty) != null,
            .move => |place| switch (p.locate(place)) {
                .node => |id| p.first(state, p.nodes[id].lo, p.nodes[id].hi) != null,
                .free, .behind => false,
            },
        };
    }

    pub fn move(p: *const Plan, state: anytype, place: g.Place) void {
        if (p.slots.len == 0) return;
        const at = p.locate(place);
        if (at == .node) p.fill(state, p.nodes[at.node].lo, p.nodes[at.node].hi, false);
    }

    /// Storage ends, a destructor runs or an assignment replaces the value.
    pub fn discard(p: *const Plan, state: anytype, place: g.Place) ?Code {
        if (p.slots.len == 0) return null;
        const at = p.locate(place);
        if (at != .node) return null;
        const n = p.nodes[at.node];
        const slot = p.first(state, n.lo, n.hi);
        p.fill(state, n.lo, n.hi, false);
        return p.ending(slot);
    }

    /// What the operands owe moves to `dest`, which is judged after they left it.
    pub fn assign(p: *const Plan, state: anytype, dest: g.Place, value: g.Rvalue) ?Code {
        if (p.roots.len == 0) return null;
        switch (value) {
            .aggregate => |v| {
                const fields = p.body.operands[v.fields.start..][0..v.fields.len];
                const variant: u32 = if (v.kind == .adt) v.kind.adt.variant else 0;
                if (dest.local == .ret and dest.path.len == 0 and v.kind == .adt and p.facts.failure == variant) {
                    p.abandon(state);
                }
                var live = false;
                for (fields, p.fields[0..fields.len]) |op, *owes| {
                    owes.* = p.owed(state, op);
                    live = live or owes.*;
                }
                for (fields) |op| if (op == .move) p.move(state, op.move);
                // Constructing an owner hands its fields to its consuming destructor.
                if (live and v.kind == .adt) {
                    if (p.typeAt(dest)) |t| {
                        if (p.types.ids.get(t)) |id| {
                            const owner = p.types.nodes.items[id];
                            if ((owner.consumes_fields or owner.takes) and !owner.bits().any()) live = false;
                        }
                    }
                }
                const at = switch (p.store(state, dest, live)) {
                    .code => |c| return c,
                    .at => |id| id orelse return null,
                };
                const n = p.nodes[at];
                p.fill(state, n.lo, n.hi, false);
                if (n.self != none) p.fill(state, n.self, n.self + 1, true);
                const down = if (p.types.nodes.items[n.type].is_enum)
                    p.child(at, .{ .variant = true, .index = variant })
                else
                    at;
                for (p.fields[0..fields.len], 0..) |owes, i| {
                    if (!owes) continue;
                    if (down) |d| {
                        const index = if (v.kind == .adt)
                            v.kind.adt.active_field orelse @as(u32, @intCast(i))
                        else
                            @as(u32, @intCast(i));
                        if (p.child(d, .{ .variant = false, .index = index })) |c| {
                            p.fill(state, p.nodes[c].lo, p.nodes[c].hi, true);
                            continue;
                        }
                    }
                    const rest = if (down) |d| p.nodes[d].rest else n.rest;
                    // `store` checked the destination, so only a field whose declared type hides the value is left.
                    if (rest == none) return .linear_lost;
                    p.fill(state, rest, rest + 1, true);
                }
                return null;
            },
            .use => |op| return p.transfer(state, dest, op),
            inline .repeat, .cast => |v| return p.transfer(state, dest, v.value),
            .ref,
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
            => return p.whole(state, dest, false),
        }
    }

    fn transfer(p: *const Plan, state: anytype, dest: g.Place, op: g.Operand) ?Code {
        const live = p.owed(state, op);
        if (op == .move) p.move(state, op.move);
        return p.whole(state, dest, live);
    }

    const Stored = union(enum) { code: Code, at: ?u32 };

    fn store(p: *const Plan, state: anytype, dest: g.Place, live: bool) Stored {
        const at = p.locate(dest);
        const holds = if (p.typeAt(dest)) |t| p.types.find(t) != null else false;
        // A write into a destructor-owned field bypasses the destructor.
        if (holds and (at == .behind or (at == .free and dest.path.len != 0))) return .{ .code = .linear_overwrite };
        if (live and !holds) return .{ .code = .linear_lost };
        if (at != .node) return .{ .at = null };
        if (p.discard(state, dest)) |code| return .{ .code = code };
        return .{ .at = at.node };
    }

    fn whole(p: *const Plan, state: anytype, dest: g.Place, live: bool) ?Code {
        switch (p.store(state, dest, live)) {
            .code => |c| return c,
            .at => |at| if (at) |id| p.fill(state, p.nodes[id].lo, p.nodes[id].hi, live),
        }
        return null;
    }

    /// Before the arguments are consumed.
    pub fn give(p: *const Plan, state: anytype, callee: g.Operand, args: g.Range, dest: ?g.Place) ?Code {
        if (p.roots.len == 0 or callee != .constant) return null;
        const f = p.ts.get(callee.constant.ty);
        if (f != .fn_def) return null;
        const list = p.body.operands[args.start..][0..args.len];
        switch (p.types.sinks.get(f.fn_def.def) orelse .plain) {
            .plain => {},
            .sink => for (list) |op| if (p.owed(state, op)) return .linear_lost,
            // It takes out what a field carries. A shared borrow lets it only by giving the value back.
            .hazard => if (p.borrows.len != 0) for (list) |op| switch (op) {
                .copy, .move => |place| {
                    if (place.path.len != 0) continue;
                    const to = p.borrows[@backingInt(place.local)];
                    if (to.node == none or !to.empties) continue;
                    const gives = if (dest) |d| if (p.typeAt(d)) |t| p.types.find(t) != null else false else false;
                    if (to.mut or gives) p.fill(state, p.nodes[to.node].lo, p.nodes[to.node].hi, false);
                },
                .constant => {},
            },
        }
        return null;
    }

    pub fn returned(p: *const Plan, state: anytype, callee: g.Operand, dest: g.Place) ?Code {
        if (p.roots.len == 0) return null;
        if (dest.local == .ret and dest.path.len == 0 and callee == .constant) {
            const f = p.ts.get(callee.constant.ty);
            if (f == .fn_def and p.facts.residual == f.fn_def.def) p.abandon(state);
        }
        const holds = if (p.typeAt(dest)) |t| p.types.find(t) != null else false;
        return p.whole(state, dest, holds);
    }

    /// An error exit ends what a panic would end: values whose author wrote a `Drop`.
    fn abandon(p: *const Plan, state: anytype) void {
        for (p.roots) |id| {
            if (id == none) continue;
            const n = p.nodes[id];
            for (n.lo..n.hi) |i| {
                if (p.slots[i].bits.bound and p.first(state, @intCast(i), @intCast(i + 1)) != null) break;
            } else p.fill(state, n.lo, n.hi, false);
        }
    }

    pub fn arrive(p: *const Plan, state: anytype, arg: g.Local) void {
        if (p.slots.len == 0) return;
        const id = p.roots[@backingInt(arg)];
        if (id != none) p.fill(state, p.nodes[id].lo, p.nodes[id].hi, true);
    }

    pub fn exit(p: *const Plan, state: anytype) ?Code {
        return p.ending(p.first(state, 0, @intCast(p.slots.len)));
    }

    /// The future can be dropped here, and no code of this body would run.
    pub fn suspended(p: *const Plan, state: anytype) ?Code {
        for (p.slots, 0..) |s, i| {
            if (s.bits.linear and p.first(state, @intCast(i), @intCast(i + 1)) != null) return .linear_suspend;
        }
        return null;
    }

    /// A pattern named the variant or every field, so the mark itself ends.
    pub fn destructure(p: *const Plan, state: anytype, place: g.Place) void {
        if (p.slots.len == 0) return;
        const at = p.locate(place);
        if (at != .node) return;
        const slot = p.nodes[at.node].self;
        if (slot != none) p.fill(state, slot, slot + 1, false);
    }

    /// The enum whose tag this block switches on.
    pub fn subject(p: *const Plan, block: *const g.BlockInfo) ?u32 {
        if (p.slots.len == 0) return null;
        const at = p.locate(discriminant(p.body, block) orelse return null);
        return if (at == .node) at.node else null;
    }

    /// The edge on which `id` has this variant. No other payload exists there.
    pub fn is(p: *const Plan, state: anytype, id: u32, variant: u128) void {
        const n = p.nodes[id];
        var lo = n.lo;
        if (n.self != none) lo += 1;
        if (p.child(id, .{ .variant = true, .index = @intCast(variant) })) |c| {
            p.fill(state, lo, p.nodes[c].lo, false);
            lo = p.nodes[c].hi;
        }
        p.fill(state, lo, n.hi, false);
    }

    pub fn not(p: *const Plan, state: anytype, id: u32, variant: u128) void {
        const c = p.child(id, .{ .variant = true, .index = @intCast(variant) }) orelse return;
        p.fill(state, p.nodes[c].lo, p.nodes[c].hi, false);
    }
};

fn discriminant(b: *const g.Body, block: *const g.BlockInfo) ?g.Place {
    if (block.terminator != .switch_int or block.statements.len == 0) return null;
    const tag = switch (block.terminator.switch_int.value) {
        .copy, .move => |v| v,
        .constant => return null,
    };
    const last = b.statements[block.statements.start + block.statements.len - 1];
    if (last != .assign or last.assign.value != .discriminant or !std.meta.eql(last.assign.place, tag)) return null;
    return last.assign.value.discriminant;
}

const Builder = struct {
    a: A,
    b: *const g.Body,
    h: *const holding.Holding,
    roots: []u32,
    nodes: std.ArrayList(Node) = .empty,
    slots: std.ArrayList(Slot) = .empty,
    children: Children = .empty,
    receiver: ?g.Local = null,

    fn down(s: *Builder, id: u32, step: Step) !u32 {
        const known = try s.children.getOrPut(s.a, .{ .parent = id, .step = step });
        if (known.found_existing) return known.value_ptr.*;
        known.value_ptr.* = none;
        const n = s.nodes.items[id];
        var out: Node = .{ .type = n.type, .step = step, .next = n.first, .carried = n.carried };
        if (step.variant) {
            for (s.h.parts(n.type)) |p| {
                if (p.variant == step.index and s.h.nodes.items[p.node].bits().any()) break;
            } else return none;
            out.variant = step.index;
        } else {
            for (s.h.parts(n.type)) |p| {
                if (p.variant != n.variant orelse 0 or p.field != step.index) continue;
                const bits = p.bits(s.h.nodes.items[p.node].bits());
                if (!bits.any() or s.hides(id, bits)) return none;
                out.type = p.node;
                out.carried = n.carried or p.carried;
                break;
            } else return none;
        }
        const at: u32 = @intCast(s.nodes.items.len);
        try s.nodes.append(s.a, out);
        s.nodes.items[id].first = at;
        known.value_ptr.* = at;
        return at;
    }

    /// A receiver owes here what its fields carry. The rest its holder owes.
    fn hides(s: *Builder, id: u32, bits: Bits) bool {
        const root = s.roots[@backingInt(s.receiver orelse return false)];
        // One variant of an enum is the same value.
        const variant = s.nodes.items[id].step.variant and
            s.children.get(.{ .parent = root, .step = s.nodes.items[id].step }) == id;
        return bits.loose and (id == root or variant);
    }

    fn place(s: *Builder, p: g.Place) !u32 {
        var id = s.roots[@backingInt(p.local)];
        for (s.b.projection(p), 0..) |x, i| {
            if (id == none) return none;
            if (i == 0 and x == .deref and s.receiver == p.local) continue;
            id = switch (x) {
                .downcast => |v| try s.down(id, .{ .variant = true, .index = v }),
                .field => |f| try s.down(id, .{ .variant = false, .index = f.index }),
                .deref, .index, .constant_index, .subslice => return none,
            };
        }
        return id;
    }

    fn visit(s: *Builder, value: anytype) error{OutOfMemory}!void {
        const T = @TypeOf(value);
        if (T == g.Place) {
            _ = try s.place(value);
            return;
        }
        switch (@typeInfo(T)) {
            .@"union" => switch (value) {
                inline else => |payload| try s.visit(payload),
            },
            .@"struct" => inline for (comptime std.meta.fieldNames(T)) |name| try s.visit(@field(value, name)),
            else => {},
        }
    }

    /// The locals that hold a borrow of a place that can owe an end, through copies and reborrows.
    fn follow(s: *Builder) ![]const Borrow {
        if (s.nodes.items.len == 0) return &.{};
        const out = try s.a.alloc(Borrow, s.b.locals.len);
        @memset(out, .{});
        const set = try s.a.alloc(bool, s.b.locals.len);
        @memset(set, false);
        for (s.b.blocks) |block| {
            if (block.terminator == .call and block.terminator.call.dest.path.len == 0) {
                set[@backingInt(block.terminator.call.dest.local)] = true;
            }
        }
        for (s.b.statements) |st| {
            if (st != .assign or st.assign.place.path.len != 0) continue;
            const at = @backingInt(st.assign.place.local);
            // Set twice, it may point to either.
            defer set[at] = true;
            out[at] = if (set[at]) .{} else switch (st.assign.value) {
                inline .ref, .raw_ref => |v, tag| try s.borrow(
                    out,
                    v.place,
                    if (tag == .ref) v.kind == .mutable or v.kind == .two_phase else v.mutability == .mut,
                ),
                .use => |op| s.held(out, op),
                .cast => |v| s.held(out, v.value),
                else => .{},
            };
        }
        return out;
    }

    fn held(_: *Builder, known: []const Borrow, op: g.Operand) Borrow {
        return switch (op) {
            .copy, .move => |v| if (v.path.len == 0) known[@backingInt(v.local)] else .{},
            .constant => .{},
        };
    }

    fn borrow(s: *Builder, known: []const Borrow, p: g.Place, mut: bool) !Borrow {
        const path = s.b.projection(p);
        if (path.len == 1 and path[0] == .deref and s.receiver != p.local) {
            const from = known[@backingInt(p.local)];
            return .{ .node = from.node, .mut = from.mut and mut, .empties = from.empties };
        }
        const id = try s.place(p);
        if (id == none) return .{};
        const n = s.nodes.items[id];
        return .{ .node = id, .mut = mut, .empties = n.carried or !s.h.nodes.items[n.type].bits().loose };
    }

    fn slot(s: *Builder, bits: Bits) !u32 {
        try s.slots.append(s.a, .{ .bits = bits });
        return @intCast(s.slots.items.len - 1);
    }

    fn number(s: *Builder, id: u32) !void {
        const n = &s.nodes.items[id];
        const t = s.h.nodes.items[n.type];
        n.lo = @intCast(s.slots.items.len);
        if (n.variant == null and t.mark.any() and !s.hides(id, t.mark)) n.self = try s.slot(t.mark);
        var rest: Bits = .{};
        for (s.h.parts(n.type)) |p| {
            const step: Step = if (t.is_enum and n.variant == null)
                .{ .variant = true, .index = p.variant }
            else
                .{ .variant = false, .index = p.field };
            if (n.variant) |v| if (p.variant != v) continue;
            if ((s.children.get(.{ .parent = id, .step = step }) orelse none) == none) {
                const bits = p.bits(s.h.nodes.items[p.node].bits());
                if (!s.hides(id, bits)) rest = rest.join(bits);
            }
        }
        if (rest.any()) n.rest = try s.slot(rest);
        var c = n.first;
        while (c != none) : (c = s.nodes.items[c].next) try s.number(c);
        n.hi = @intCast(s.slots.items.len);
    }
};

/// Whether it surely owes nothing. The graph has tuples that the source does not, such as what checked arithmetic
/// gives, and whether another body has the same one says nothing about this one.
fn free(ts: ty.Types, h: *const holding.Holding, build: Build, t: Ty) bool {
    if (build.behavior.get(t) == .copy) return true;
    if (h.ids.contains(t)) return h.find(t) == null;
    return switch (ts.get(t)) {
        .tuple => |x| for (ts.items(x.elems)) |elem| {
            if (!free(ts, h, build, elem.term())) break false;
        } else true,
        .array => |x| free(ts, h, build, x.elem),
        .adt => false,
        else => true,
    };
}

pub fn plan(a: A, ts: ty.Types, b: *const g.Body, build: Build) !Plan {
    const facts = build.linear;
    const h = facts.types orelse return .{ .destructors = build.destructors };
    const roots = try a.alloc(u32, b.locals.len);
    var s: Builder = .{ .a = a, .b = b, .h = h, .roots = roots };
    for (b.locals, roots, 0..) |local, *root, i| {
        root.* = none;
        if (h.ids.get(local.ty) == null and !free(ts, h, build, local.ty)) return error.GapLinearType;
        if (i == 0) continue;
        const t = h.find(local.ty) orelse continue;
        root.* = @intCast(s.nodes.items.len);
        try s.nodes.append(a, .{ .type = t });
    }
    // A blanket impl ends what has another body of its own, so only a type that takes over is judged here.
    if (facts.receiver) |t| {
        if (b.args != 0 and roots[1] == none) {
            if (try fold.erase(ts, behind(ts, b.locals[1].ty)) == t) {
                if (h.ids.get(t)) |id| {
                    if (h.nodes.items[id].takes) {
                        s.receiver = @fromBackingInt(1);
                        roots[1] = @intCast(s.nodes.items.len);
                        try s.nodes.append(a, .{ .type = id });
                    }
                }
            }
        }
    }
    if (s.nodes.items.len != 0) {
        for (b.statements) |st| try s.visit(st);
        for (b.operands) |op| try s.visit(op);
        for (b.blocks) |*block| {
            try s.visit(block.terminator);
            const id = try s.place(discriminant(b, block) orelse continue);
            if (id == none) continue;
            const r = block.terminator.switch_int.targets;
            for (b.targets[r.start..][0..r.len]) |t| {
                _ = try s.down(id, .{
                    .variant = true,
                    .index = std.math.cast(u32, t.value) orelse return error.GapLinearDiscriminant,
                });
            }
        }
        for (roots) |id| if (id != none) try s.number(id);
    }
    const borrows = try s.follow();
    const reached: []bool = for (b.blocks) |block| {
        if (block.terminator == .drop and block.terminator.drop.with != null) {
            const list = try a.alloc(bool, b.blocks.len);
            @memset(list, false);
            break list;
        }
    } else &.{};
    const glue = try a.alloc(bool, reached.len);
    for (glue, 0..) |*needs, i| {
        needs.* = false;
        const term = b.blocks[i].terminator;
        if (term != .drop or term.drop.with == null) continue;
        const place = term.drop.place;
        needs.* = build.behavior.get(try g.placeType(ts, b.locals, b.projections, place)) == .drop;
        if (!needs.*) continue;
        // A residual exit must still call the contextual end even when the
        // value also has a destructor that could otherwise discharge it.
        const id = try s.place(place);
        if (id == none) return error.GapTeardownPart;
        const node = s.nodes.items[id];
        for (s.slots.items[node.lo..node.hi]) |*slot| slot.bits.bound = true;
    }
    var most: u32 = 0;
    for (b.statements) |st| {
        if (st == .assign and st.assign.value == .aggregate) most = @max(most, st.assign.value.aggregate.fields.len);
    }
    return .{
        .destructors = build.destructors,
        .reached = reached,
        .glue = glue,
        .children = s.children,
        .fields = try a.alloc(bool, most),
        .types = h,
        .facts = facts,
        .ts = ts,
        .body = b,
        .roots = roots,
        .receiver = s.receiver,
        .borrows = borrows,
        .nodes = s.nodes.items,
        .slots = s.slots.items,
        .consumes = facts.consumer != Def.none and facts.consumer == b.owner,
    };
}
