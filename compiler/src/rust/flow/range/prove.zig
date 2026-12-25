//! Proves that the arithmetic, division and indexing of one body cannot fail. It walks the flow graph with the value
//! each place holds and the facts of the conditions passed. A proved check disappears, so it costs nothing and has no
//! panic. One not proved stays and stops the program, or is a fault where the function promised not to panic.
//! Arithmetic that never fits is a fault everywhere.
const std = @import("std");
const IdMap = @import("../../map.zig").Map;
const g = @import("../graph.zig");
const ty = @import("../../types/ty.zig");
const ids = @import("../../ids.zig");
const layout = @import("../../layout/mod.zig");
const flow = @import("../fault.zig");
const terms = @import("terms.zig");
const A = std.mem.Allocator;
const T = ty.Ty;
const Id = terms.Id;
const N = terms.N;
const contracts = @import("../contracts.zig");
const ArrayList = std.ArrayList;
const math = std.math;
const mem = std.mem;
const none = math.maxInt(u32);

/// A place whose value is followed: a local, or a field or dereference of one.
const Node = struct {
    ty: T,
    parent: u32,
    /// The local it is a part of.
    root: u32,
    child: u32 = none,
    next: u32 = none,
    /// Column of the per-block state, or `none` when one definition reaches
    /// every use and `Walk.fixed` holds the value.
    column: u32 = none,
    /// A call or a write through a pointer may change it.
    loose: bool,
};
const Step = struct {
    parent: u32,
    kind: enum { deref, field, downcast },
    index: u32 = 0,

    const Context = struct {
        pub fn hash(_: Context, s: Step) u64 {
            const h = math.mulWide(
                u64,
                (@as(u64, s.parent) << 32 | s.index) ^ 0x9e37_79b9_7f4a_7c15,
                0xe703_7ed1_a0b4_28db +% @as(u64, @backingInt(s.kind)) * 2,
            );
            return @as(u64, @truncate(h)) ^ @as(u64, @truncate(h >> 64));
        }

        pub fn eql(_: Context, x: Step, y: Step) bool {
            return x.parent == y.parent and x.index == y.index and x.kind == y.kind;
        }
    };
};
pub const Observations = struct {
    const Origin = @FieldType(g.BlockInfo, "origin");
    const Interval = struct { at: Origin, lo: i128, hi: i128 };
    const Removed = struct { at: Origin, operation: []const u8, unreachable_path: bool };
    want_checks: bool,
    removed: ArrayList(Removed) = .empty,
    want_ranges: bool,
    ranges: ArrayList(Interval) = .empty,
    clauses: []Clause = &.{},
};

/// A condition on the result, as `build` wrote it: from the end of `from`, through `blocks`, to `yes` or `no`.
pub const Clause = struct {
    const Span = struct { start: u32, end: u32 = 0 };
    index: u32,
    from: g.Block,
    yes: g.Block = .entry,
    /// Where it fails. What `before(..)` runs on entry has a clause of its own that only has to be harmless.
    no: ?g.Block = null,
    blocks: Span,
    statements: Span,
    /// Those before it. What it writes is its own.
    locals: u32,
    /// Every return satisfies it, and nothing is lost if it is not evaluated.
    proved: bool = false,
};

const State = struct { cells: []Id, facts: terms.Facts };

pub fn primRange(p: ty.Prim, word: u8) ?struct { lo: i130, hi: i130 } {
    return switch (p) {
        .bool => .{ .lo = 0, .hi = 1 },
        .char => .{ .lo = 0, .hi = 0x10ffff },
        .u8, .u16, .u32, .u64, .u128, .usize => .{
            .lo = 0,
            .hi = (@as(i130, 1) << @intCast(layout.primitive(p, word).size * 8)) - 1,
        },
        .i8, .i16, .i32, .i64, .i128, .isize => blk: {
            const top = @as(i130, 1) << @intCast(layout.primitive(p, word).size * 8 - 1);
            break :blk .{ .lo = -top, .hi = top - 1 };
        },
        .str, .never, .f16, .f32, .f64, .f128 => null,
    };
}

fn Walk(comptime Q: type) type {
    return struct {
        const W = @This();
        const Equality = struct { first: u32, other: ?u32 };
        a: A,
        ts: ty.Types,
        q: Q,
        b: *const g.Body,
        t: terms.Terms,
        items: bool,
        nodes: ArrayList(Node) = .empty,
        steps: std.HashMapUnmanaged(Step, u32, Step.Context, std.hash_map.default_max_load_percentage) = .empty,
        fixed: []Id = &.{},
        loose: ArrayList(u32) = .empty,
        /// Type of the place in each column of the state.
        columns: ArrayList(T) = .empty,
        entry: []?State = &.{},
        visits: []u32 = &.{},
        /// Edges into each block.
        ways: []u32 = &.{},
        now: State = undefined,
        point: u32 = 0,
        observe: ?*Observations = null,
        output: A,
        changed: bool = false,
        /// Where a value that keeps growing may stop, see `stop`.
        stops: ArrayList(N) = .empty,
        slots: IdMap(ids.Def, []const contracts.Slot) = .empty,
        missing_input: bool = false,
        requirements: IdMap(ids.Def, []const Equality) = .empty,
        mismatch: ?[2]u32 = null,
        returned_length: ?Id = null,
        promised: ?u32 = null,
        entry_length: ?Id = null,
        /// `tmp = &mut x` whose only use steps the range in `x`.
        steppers: IdMap(g.Local, u32) = .empty,
        /// How each node hangs below its parent.
        labels: []Step = &.{},

        fn typeRange(w: *W, t: T) struct { lo: i130, hi: i130 } {
            if (w.ts.tag(t) == .prim) {
                if (primRange(w.ts.get(t).prim, w.ts.word())) |r| return .{ .lo = r.lo, .hi = r.hi };
            }
            // Pointers, records and floats have identity, not order.
            return .{ .lo = math.minInt(i130), .hi = math.maxInt(i130) };
        }

        fn integer(w: *W, t: T) bool {
            return w.ts.tag(t) == .prim and primRange(w.ts.get(t).prim, w.ts.word()) != null;
        }

        fn langIs(w: *W, d: ids.Def, item: anytype) bool {
            return if (w.q.lang(item)) |x| x == d else false;
        }

        fn deref(w: *W, t: T) ?struct { ty: T, unique: bool } {
            return switch (w.ts.get(t)) {
                .ref => |r| .{ .ty = r.ty, .unique = r.mutability == .mut },
                else => null,
            };
        }

        /// The node of a place, or of its longest followed prefix.
        fn node(w: *W, p: g.Place, add: bool) !struct { id: u32, whole: bool } {
            var at: u32 = @backingInt(p.local);
            for (w.b.projection(p)) |x| {
                const n = w.nodes.items[at];
                // Anyone may write what a cell holds, and a write to one field of a union is one to the others.
                if (w.ts.tag(n.ty) == .adt) {
                    const of = w.ts.get(n.ty).adt.def;
                    if (w.langIs(of, .unsafe_cell) or w.q.kind(of) == .union_) return .{ .id = at, .whole = false };
                }
                var loose = n.loose;
                const step: Step, const t: T = switch (x) {
                    .deref => blk: {
                        const to = w.deref(n.ty) orelse return .{ .id = at, .whole = false };
                        loose = loose or to.unique;
                        break :blk .{ .{ .parent = at, .kind = .deref }, to.ty };
                    },
                    .field => |f| .{ .{ .parent = at, .kind = .field, .index = f.index }, f.ty },
                    .downcast => |v| .{ .{ .parent = at, .kind = .downcast, .index = v }, n.ty },
                    .index, .constant_index, .subslice => return .{ .id = at, .whole = false },
                };
                at = w.steps.get(step) orelse blk: {
                    if (!add) return .{ .id = at, .whole = false };
                    const id: u32 = @intCast(w.nodes.items.len);
                    try w.nodes.append(w.a, .{
                        .ty = t,
                        .parent = at,
                        .root = w.nodes.items[at].root,
                        .next = n.child,
                        .loose = loose,
                    });
                    w.nodes.items[at].child = id;
                    try w.steps.put(w.a, step, id);
                    break :blk id;
                };
            }
            return .{ .id = at, .whole = true };
        }

        fn callee(w: *W, op: g.Operand) ?struct { def: ids.Def, args: []const ty.Arg } {
            if (op != .constant or w.ts.tag(op.constant.ty) != .fn_def) return null;
            const f = w.ts.get(op.constant.ty).fn_def;
            return .{ .def = f.def, .args = w.ts.items(f.args) };
        }

        fn rangeOver(w: *W, t: T) bool {
            if (w.ts.tag(t) != .adt) return false;
            const x = w.ts.get(t).adt;
            if (!w.langIs(x.def, .Range) and !w.langIs(x.def, .RangeInclusive)) return false;
            const args = w.ts.items(x.args);
            return args.len == 1 and w.integer(args[0].term());
        }

        fn stepCall(w: *W, op: g.Operand) bool {
            const f = w.callee(op) orelse return false;
            return w.langIs(f.def, .next) and f.args.len != 0 and w.rangeOver(f.args[0].term());
        }

        /// Check only direct functions with measured signatures. A method on a
        /// trait may dispatch elsewhere, and a pointer has erased the signature.
        fn namedLengths(w: *W, d: ids.Def) !void {
            if (w.requirements.contains(d)) return;
            if (w.q.kind(d) != .fn_ and w.q.kind(d) != .assoc_fn) return;
            // The signature says whether a length is named at all, so that most callers depend on no text of `d`.
            if (!(try w.q.signature(d)).named) return;
            const item = w.q.node(d);
            if (item != .item_fn or item.item_fn.body == .none) return;
            const tr = &w.q.source(d).tree;
            const f = item.item_fn;
            for (tr.list(f.params)) |n| {
                if (tr.tag(n) == .param and tr.lengthPath(tr.as(.param, n).ty) != null) break;
            } else return;
            const params = try w.q.active(d, f.params);
            var list: ArrayList(Equality) = .empty;
            for (0..params.len + 1) |i| {
                const result = i == params.len;
                // Only a crate of the blaze edition proves what its results promise.
                if (result and !@import("../../body/written.zig").stops(w.q, d)) continue;
                const ty_node = if (result)
                    f.ret
                else if (tr.tag(params[i]) == .param)
                    tr.as(.param, params[i]).ty
                else
                    continue;
                const path = (if (result) tr.resultLength(ty_node) else tr.lengthPath(ty_node)) orelse continue;
                const r = w.q.path(d, path) orelse continue;
                if (r.res != .local or r.res.local.node == path) continue;
                for (params, 0..) |n, j| {
                    if (tr.tag(n) != .param or tr.lengthPath(tr.as(.param, n).ty) != r.res.local.node) continue;
                    try list.append(w.a, .{ .first = @intCast(j), .other = if (result) null else @intCast(i) });
                    if (result and d == w.b.owner) w.promised = @intCast(j + 1);
                    break;
                }
            }
            if (list.items.len != 0) try w.requirements.put(w.a, d, list.items);
        }

        fn measuredCalls(w: *W) !void {
            if (comptime Q != *@import("../../items/mod.zig").CrateDatabase.Worker) return;
            try w.namedLengths(w.b.owner);
            for (w.b.blocks) |block| {
                if (block.terminator != .call) continue;
                const f = w.callee(block.terminator.call.callee) orelse continue;
                const d = f.def;
                if (d.isMade()) continue;
                try w.namedLengths(d);
                if (d.crate != w.b.owner.crate or w.q.kind(d) != .fn_ or w.slots.contains(d)) continue;
                if (!(try w.q.signature(d)).measured) continue;
                w.q.read(d, .body);
                const answer = try contracts.ask(w.q, d);
                try w.slots.put(w.a, d, answer.slots);
            }
        }

        fn prepare(w: *W) !void {
            const b = w.b;
            const Seen = struct {
                writes: u32 = 0,
                uses: u32 = 0,
                part: bool = false,
                shared: bool = false,
                stepped: bool = false,
            };
            const seen = try w.a.alloc(Seen, b.locals.len);
            @memset(seen, .{});
            for (seen[1..][0..b.args]) |*s| s.writes = 1;
            for (b.operands) |op| use(seen, op);
            for (b.statements) |st| {
                if (st == .assign) switch (st.assign.value) {
                    .use => |v| use(seen, v),
                    inline .repeat, .cast, .unary => |v| use(seen, v.value),
                    inline .binary, .checked, .unchecked => |v| {
                        use(seen, v.lhs);
                        use(seen, v.rhs);
                    },
                    inline .ref, .raw_ref => |v| seen[@backingInt(v.place.local)].uses += 1,
                    .discriminant => |p| seen[@backingInt(p.local)].uses += 1,
                    .thread_local, .aggregate, .size_of, .align_of, .runtime_check => {},
                };
            }
            for (b.blocks) |block| {
                if (block.terminator == .call) {
                    const c = block.terminator.call;
                    if (!w.stepCall(c.callee) or c.args.len != 1) continue;
                    const arg = b.operands[c.args.start];
                    if (arg == .constant) continue;
                    const p = if (arg == .copy) arg.copy else arg.move;
                    if (p.path.len == 0) try w.steppers.put(w.a, p.local, none);
                }
            }
            // `next(&mut *tmp)` with `tmp = &mut x`: both borrows only step `x`.
            for (0..2) |_| {
                for (b.statements) |st| {
                    if (st == .assign and st.assign.value == .ref) {
                        const x = st.assign;
                        if (x.place.path.len != 0 or
                            x.value.ref.kind == .shared or
                            !w.steppers.contains(x.place.local))
                        {
                            continue;
                        }
                        const p = x.value.ref.place;
                        const steps = b.projection(p);
                        const whole = steps.len == 0;
                        const again = steps.len == 1 and
                            steps[0] == .deref and
                            w.ts.tag(b.locals[@backingInt(p.local)].ty) == .ref;
                        if (whole or again) try w.steppers.put(w.a, x.place.local, @backingInt(p.local));
                        if (again and !w.steppers.contains(p.local)) try w.steppers.put(w.a, p.local, none);
                    }
                }
            }
            for (b.statements) |st| switch (st) {
                .assign => |x| {
                    const s = &seen[@backingInt(x.place.local)];
                    if (x.place.path.len == 0) s.writes += 1 else s.part = true;
                    const borrowed: ?g.Place = switch (x.value) {
                        .ref => |r| if (r.kind == .shared or r.kind == .fake) null else r.place,
                        .raw_ref => |r| r.place,
                        else => null,
                    };
                    if (borrowed) |p| {
                        const only = x.place.path.len == 0 and
                            w.steppers.get(x.place.local) == @backingInt(p.local) and
                            seen[@backingInt(x.place.local)].uses == 1;
                        if (only) {
                            seen[@backingInt(p.local)].stepped = true;
                        } else {
                            seen[@backingInt(p.local)].shared = true;
                        }
                    }
                },
                .set_discriminant => |x| seen[@backingInt(x.place.local)].part = true,
                else => {},
            };
            for (b.blocks) |block| switch (block.terminator) {
                .call => |c| {
                    const s = &seen[@backingInt(c.dest.local)];
                    if (c.dest.path.len == 0) s.writes += 1 else s.part = true;
                },
                .yield => |y| seen[@backingInt(y.resume_arg.local)].part = true,
                else => {},
            };
            for (b.locals, seen, 0..) |l, s, i| {
                try w.nodes.append(w.a, .{ .ty = l.ty, .parent = none, .root = @intCast(i), .loose = s.shared });
            }
            for (b.statements) |st| switch (st) {
                .assign => |x| {
                    _ = try w.node(x.place, true);
                    switch (x.value) {
                        .use => |v| try w.operandNode(v),
                        .repeat => |v| try w.operandNode(v.value),
                        .cast => |v| try w.operandNode(v.value),
                        .unary => |v| try w.operandNode(v.value),
                        inline .binary, .checked, .unchecked => |v| {
                            try w.operandNode(v.lhs);
                            try w.operandNode(v.rhs);
                        },
                        inline .ref, .raw_ref => |v| _ = try w.node(v.place, true),
                        .discriminant => |p| _ = try w.node(p, true),
                        .thread_local, .aggregate, .size_of, .align_of, .runtime_check => {},
                    }
                },
                else => {},
            };
            for (b.operands) |op| try w.operandNode(op);
            for (b.blocks) |block| switch (block.terminator) {
                .call => |c| _ = try w.node(c.dest, true),
                .switch_int => |x| try w.operandNode(x.value),
                .assert => |x| try w.operandNode(x.cond),
                else => {},
            };
            var width: u32 = 0;
            for (w.nodes.items, 0..) |*n, i| {
                const s = seen[n.root];
                if (n.loose or s.part or (s.stepped and n.parent != none) or s.writes > 1) {
                    n.column = width;
                    try w.columns.append(w.a, n.ty);
                    width += 1;
                }
                if (n.loose) try w.loose.append(w.a, @intCast(i));
            }
            // The state is one word per changing place and block.
            if (@as(u64, width) * b.blocks.len > 1 << 25) return error.GapRangeProofSize;
            w.fixed = try w.a.alloc(Id, w.nodes.items.len);
            w.entry = try w.a.alloc(?State, b.blocks.len);
            @memset(w.entry, null);
            w.visits = try w.a.alloc(u32, b.blocks.len);
            @memset(w.visits, 0);
            const cells = try w.a.alloc(Id, width);
            w.now = .{ .cells = cells, .facts = .{} };
            for (w.nodes.items, 0..) |n, i| {
                const v = try w.unknown(@intCast(i));
                if (n.column == none) w.fixed[i] = v else cells[n.column] = v;
            }
            if (w.promised) |n| w.entry_length = try w.length(w.get(n), w.b.locals[n].ty);
            w.entry[0] = .{ .cells = cells, .facts = .{} };
        }

        fn use(seen: anytype, op: g.Operand) void {
            if (op != .constant) seen[@backingInt((if (op == .copy) op.copy else op.move).local)].uses += 1;
        }

        fn operandNode(w: *W, op: g.Operand) !void {
            switch (op) {
                .copy, .move => |p| _ = try w.node(p, true),
                .constant => |k| if (w.integer(k.ty) and w.stops.items.len < 64) {
                    const v = w.t.get(try w.constant(k));
                    if (v.lo != v.hi) return;
                    for ([_]N{ v.lo - 1, v.lo, v.lo + 1 }) |n| {
                        if (mem.indexOfScalar(N, w.stops.items, n) == null) try w.stops.append(w.a, n);
                    }
                },
            }
        }

        /// The next number that the body mentions, or a neighbor of it, from `n` on in the direction of `end`.
        /// `while more && i < 16` leaves `i` at 16 or below, however the loop ends.
        fn stop(w: *W, n: N, end: N) N {
            var best = end;
            for (w.stops.items) |s| {
                if (end >= n and s >= n) best = @min(best, s);
                if (end < n and s <= n) best = @max(best, s);
            }
            return best;
        }

        fn unknown(w: *W, n: u32) !Id {
            const r = w.typeRange(w.nodes.items[n].ty);
            return w.t.make(.{ .kind = .free, .a = w.point, .b = n, .lo = r.lo, .hi = r.hi });
        }

        fn get(w: *W, n: u32) Id {
            const c = w.nodes.items[n].column;
            return if (c == none) w.fixed[n] else w.now.cells[c];
        }

        fn set(w: *W, n: u32, v: Id) void {
            const c = w.nodes.items[n].column;
            if (c != none) w.now.cells[c] = v else w.fixed[n] = v;
        }

        fn forget(w: *W, n: u32) anyerror!void {
            w.set(n, try w.unknown(n));
            var c = w.nodes.items[n].child;
            while (c != none) : (c = w.nodes.items[c].next) try w.forget(c);
        }

        fn escape(w: *W) !void {
            return w.escapeExcept(none);
        }

        /// A place written through the reference in `keep` is apart from every
        /// other place reached through the same reference.
        fn escapeExcept(w: *W, keep: u32) !void {
            for (w.loose.items) |n| if (w.nodes.items[n].root != keep) w.set(n, try w.unknown(n));
        }

        /// A write to `p` ends what was known of it, its parts and its owners.
        fn overwrite(w: *W, p: g.Place) !?u32 {
            const steps = w.b.projection(p);
            for (steps, 0..) |x, i| {
                if (x == .deref) {
                    var keep: u32 = @backingInt(p.local);
                    for (steps[i..], i..) |y, k| {
                        if (y == .deref) {
                            var base = p;
                            base.path.len = @intCast(k);
                            if (w.ts.tag(try w.typeOf(.{ .copy = base })) != .ref) keep = none;
                        }
                    }
                    try w.escapeExcept(keep);
                    break;
                }
            }
            const n = try w.node(p, false);
            var up = n.id;
            while (up != none) : (up = w.nodes.items[up].parent) {
                // A write behind a pointer does not change the pointer.
                if (up != n.id or !n.whole) if (w.ts.tag(w.nodes.items[up].ty) == .ref) break;
                w.set(up, try w.unknown(up));
            }
            if (!n.whole) return null;
            try w.forget(n.id);
            return n.id;
        }

        fn constant(w: *W, k: g.Constant) !Id {
            var term: ?ty.Term = switch (k.value) {
                .term => |t| t,
                .item => |x| blk: {
                    if (x.promoted != null) break :blk null;
                    const open = try w.ts.make(.{ .ct_unevaluated = .{ .def = x.def, .args = x.args } });
                    break :blk try @import("../../types/solve/constant.zig").value(w.q, open, w.ts) orelse open;
                },
                .zero_sized, .static, .bytes, .assembly => null,
            };
            const r = w.typeRange(k.ty);
            if (term) |v| {
                if (w.ts.tag(v) == .ct_unevaluated) {
                    term = try @import("../../types/solve/constant.zig").value(w.q, v, w.ts) orelse v;
                }
            }
            if (term) |v| {
                if (w.ts.tag(v) == .ct_int and w.integer(k.ty)) {
                    const c = w.ts.get(v).ct_int;
                    const bits = @as(u128, c.w0) |
                        @as(u128, c.w1) << 32 |
                        @as(u128, c.w2) << 64 |
                        @as(u128, c.w3) << 96;
                    return w.t.int(w.signed(k.ty, bits));
                }
                return w.t.make(.{ .kind = .constant, .a = @backingInt(v), .lo = r.lo, .hi = r.hi });
            }
            if (k.value == .bytes) {
                const len = w.q.text(k.value.bytes.text).len;
                return w.t.make(.{ .kind = .fat, .a = @backingInt(try w.t.int(len)), .lo = r.lo, .hi = r.hi });
            }
            return w.t.make(.{ .kind = .free, .a = w.point, .b = none, .lo = r.lo, .hi = r.hi });
        }

        fn signed(w: *W, t: T, bits: u128) i130 {
            const p = w.ts.get(t).prim;
            const r = primRange(p, w.ts.word()).?;
            if (r.lo == 0) return @min(@as(i130, bits), r.hi);
            const width: u8 = @intCast(layout.primitive(p, w.ts.word()).size * 8);
            const low = @as(i130, bits) & ((@as(i130, 1) << width) - 1);
            return if (low > r.hi) low - (@as(i130, 1) << width) else low;
        }

        fn typeOf(w: *W, op: g.Operand) !T {
            switch (op) {
                .constant => |k| return k.ty,
                .copy, .move => |p| {
                    var t = w.b.locals[@backingInt(p.local)].ty;
                    for (w.b.projection(p)) |x| switch (x) {
                        .deref => t = switch (w.ts.get(t)) {
                            inline .ref, .ptr => |r| r.ty,
                            // Only a box is left; its first argument is the content.
                            .adt => |x_| w.ts.items(x_.args)[0].term(),
                            else => return error.GapRangeDeref,
                        },
                        .field => |f| t = f.ty,
                        .index, .constant_index => t = switch (w.ts.get(t)) {
                            inline .array, .slice => |s| s.elem,
                            else => return error.GapRangeIndex,
                        },
                        .subslice => |v| t = try @import("../paths.zig").part(w.ts, t, v),
                        .downcast => {},
                    };
                    return t;
                },
            }
        }

        fn value(w: *W, op: g.Operand) !Id {
            switch (op) {
                .constant => |k| return w.constant(k),
                .copy, .move => |p| {
                    const n = try w.node(p, false);
                    if (n.whole) return w.get(n.id);
                    const r = w.typeRange(try w.typeOf(op));
                    // The end of a projection list names the place.
                    return w.t.make(.{
                        .kind = .free,
                        .a = w.point,
                        .b = 1 << 31 | (p.path.start + p.path.len),
                        .lo = r.lo,
                        .hi = r.hi,
                    });
                },
            }
        }

        const Copy = struct { to: u32, value: Id };

        fn gather(w: *W, to: u32, from: ?u32, out: *ArrayList(Copy), root: bool) anyerror!void {
            if (from) |f| if (root) try out.append(w.a, .{ .to = to, .value = w.get(f) });
            const f = from orelse return;
            var c = w.nodes.items[to].child;
            while (c != none) : (c = w.nodes.items[c].next) {
                var it = w.nodes.items[f].child;
                const step = w.stepOf(c);
                while (it != none) : (it = w.nodes.items[it].next) {
                    const other = w.stepOf(it);
                    if (other.kind == step.kind and other.index == step.index) try w.gather(c, it, out, true);
                }
            }
        }

        fn stepOf(w: *W, n: u32) Step {
            return w.labels[n];
        }

        fn child(w: *W, n: u32, step: Step) ?u32 {
            var s = step;
            s.parent = n;
            return w.steps.get(s);
        }

        fn arithmetic(w: *W, op: g.BinaryOp, x: Id, y: Id, t: T) !?Id {
            if (!w.integer(t)) return null;
            const r = w.typeRange(t);
            const kind: terms.Kind = switch (op) {
                .add => .add,
                .sub => .sub,
                .mul => .mul,
                .div => .div,
                .rem => .rem,
                .shr => .shr,
                .shl => .shl,
                .bit_and => .bit_and,
                .bit_or => .bit_or,
                .bit_xor => .bit_xor,
                .offset, .cmp, .eq, .ne, .lt, .le, .gt, .ge => return null,
            };
            return try w.t.op(kind, x, y, r.lo, r.hi);
        }

        /// The result when no assertion guards the operation: it may wrap.
        fn wrapping(w: *W, op: g.BinaryOp, x: Id, y: Id, t: T) !?Id {
            if (op == .shr) {
                // Where no check stands before it, the machine takes the distance modulo the width.
                w.t.ask();
                const by = w.t.range(&w.now.facts, y, terms.Terms.deep);
                if (by.lo < 0 or by.hi >= @as(N, layout.primitive(w.ts.get(t).prim, w.ts.word()).size) * 8) return null;
            }
            const v = try w.arithmetic(op, x, y, t) orelse return null;
            const k = w.t.get(v);
            switch (k.kind) {
                .add, .sub, .mul, .shl => {},
                else => return v,
            }
            w.t.ask();
            const real = w.t.result(&w.now.facts, k.kind, x, y, terms.Terms.deep) orelse return null;
            const r = w.typeRange(t);
            return if (real.lo >= r.lo and real.hi <= r.hi) v else null;
        }

        fn compare(w: *W, op: g.BinaryOp, x: Id, y: Id) !?Id {
            const t = &w.t;
            return switch (op) {
                .lt => try t.truth(.lt, x, y),
                .gt => try t.truth(.lt, y, x),
                .le => try t.truth(.le, x, y),
                .ge => try t.truth(.le, y, x),
                .eq => try t.truth(.eq, x, y),
                .ne => try t.truth(.not, try t.truth(.eq, x, y), try t.int(0)),
                else => null,
            };
        }

        fn assign(w: *W, target_place: g.Place, v: g.Rvalue) !void {
            const dest = try w.node(target_place, false);
            var copies: ArrayList(Copy) = .empty;
            var result: ?Id = null;
            switch (v) {
                .use => |operand| {
                    result = try w.value(operand);
                    if (operand != .constant and dest.whole) {
                        const src = try w.node(if (operand == .copy) operand.copy else operand.move, false);
                        if (src.whole) try w.gather(dest.id, src.id, &copies, false);
                    }
                },
                .ref => |r| result = try w.reference(target_place, dest.id, dest.whole, r.place, &copies),
                .raw_ref => {},
                .cast => |c| {
                    const from = try w.typeOf(c.value);
                    const x = try w.value(c.value);
                    if (c.kind == .int_to_int and w.integer(from) and w.integer(c.ty)) {
                        w.t.ask();
                        const has = w.t.range(&w.now.facts, x, terms.Terms.deep);
                        const r = w.typeRange(c.ty);
                        if (has.lo >= r.lo and has.hi <= r.hi) result = x;
                    } else if (c.kind == .unsize) {
                        if (w.deref(from)) |to| {
                            if (w.ts.tag(to.ty) == .array) {
                                const len = try w.constant(.{
                                    .ty = .usize,
                                    .value = .{ .term = w.ts.get(to.ty).array.len },
                                });
                                const r = w.typeRange(c.ty);
                                result = try w.t.make(.{ .kind = .fat, .a = @backingInt(len), .lo = r.lo, .hi = r.hi });
                            }
                        }
                    }
                },
                .binary => |x| {
                    const operand_type = try w.typeOf(x.lhs);
                    const l = try w.value(x.lhs);
                    const r = try w.value(x.rhs);
                    if (w.integer(operand_type)) {
                        if (operand_type == T.bool and x.op == .bit_and) {
                            result = try w.t.truth(.both, l, r);
                        } else {
                            result = try w.compare(x.op, l, r) orelse try w.wrapping(x.op, l, r, operand_type);
                        }
                    }
                },
                .checked => |x| {
                    const operand_type = try w.typeOf(x.lhs);
                    const l = try w.value(x.lhs);
                    const r = try w.value(x.rhs);
                    if (dest.whole and w.integer(operand_type)) {
                        const range = w.typeRange(operand_type);
                        const shifts = x.op == .shl or x.op == .shr;
                        const kind: terms.Kind = switch (x.op) {
                            .add => .overflow_add,
                            .sub => .overflow_sub,
                            .mul => .overflow_mul,
                            .shl => .overflow_shl,
                            .shr => .overflow_shr,
                            else => return error.InvalidCheckedOperation,
                        };
                        if (w.child(dest.id, .{ .parent = 0, .kind = .field, .index = 0 })) |n| {
                            // A shift may lose bits and still be right.
                            const exact = if (x.op == .shl)
                                try w.wrapping(x.op, l, r, operand_type)
                            else
                                try w.arithmetic(x.op, l, r, operand_type);
                            if (exact) |term_id| try copies.append(w.a, .{ .to = n, .value = term_id });
                        }
                        const flag = try w.t.make(.{
                            .kind = kind,
                            .a = @backingInt(l),
                            .b = @backingInt(r),
                            .lo = if (shifts) 0 else range.lo,
                            .hi = if (shifts)
                                layout.primitive(w.ts.get(operand_type).prim, w.ts.word()).size * 8 - 1
                            else
                                range.hi,
                        });
                        if (w.child(dest.id, .{ .parent = 0, .kind = .field, .index = 1 })) |n| {
                            try copies.append(w.a, .{ .to = n, .value = flag });
                        }
                    }
                },
                .unary => |x| {
                    const in = try w.value(x.value);
                    const operand_type = try w.typeOf(x.value);
                    switch (x.op) {
                        .not => if (operand_type == T.bool) {
                            result = try w.t.truth(.not, in, try w.t.int(0));
                        },
                        .neg => if (w.integer(operand_type)) {
                            // The check of `-x` comes before it, where there is one, and has said that `x` is not the
                            // least.
                            w.t.ask();
                            const least = w.typeRange(operand_type).lo;
                            const fits = w.t.range(&w.now.facts, in, terms.Terms.deep).lo > least or
                                w.t.misses(&w.now.facts, in, least);
                            if (fits) result = try w.arithmetic(.sub, try w.t.int(0), in, operand_type);
                        },
                        .ptr_metadata => result = try w.length(in, operand_type),
                    }
                },
                .discriminant => |of| {
                    const n = try w.node(of, false);
                    if (n.whole and w.t.get(w.get(n.id)).kind == .next)
                        result = try w.t.make(.{ .kind = .next_tag, .a = @backingInt(w.get(n.id)), .lo = 0, .hi = 1 })
                    else if (dest.whole) {
                        if (try w.variants(try w.typeOf(.{ .copy = of }))) |count| {
                            // An index into a table with one entry for each variant.
                            result = try w.t.make(.{
                                .kind = .free,
                                .a = w.point,
                                .b = dest.id,
                                .lo = 0,
                                .hi = @intCast(count - 1),
                            });
                        }
                    }
                },
                .aggregate => |x| if (dest.whole) {
                    const fields = w.b.operands[x.fields.start..][0..x.fields.len];
                    var base: ?u32 = dest.id;
                    switch (x.kind) {
                        .adt => |adt| {
                            if (w.rangeOver(w.nodes.items[dest.id].ty) and
                                w.langIs(adt.def, .Range) and
                                fields.len == 2)
                                result = try w.t.truth(.open, try w.value(fields[0]), try w.value(fields[1]));
                            if (w.child(dest.id, .{ .parent = 0, .kind = .downcast, .index = adt.variant })) |n| {
                                base = n;
                            }
                            if (adt.active_field != null) base = null;
                        },
                        .array, .raw_ptr => base = null,
                        .tuple, .closure, .coroutine => {},
                    }
                    if (base) |to| {
                        for (fields, 0..) |operand, i| {
                            const n = w.child(to, .{ .parent = 0, .kind = .field, .index = @intCast(i) }) orelse
                                continue;
                            try copies.append(w.a, .{ .to = n, .value = try w.value(operand) });
                            if (operand == .constant) continue;
                            const src = try w.node(if (operand == .copy) operand.copy else operand.move, false);
                            if (src.whole) try w.gather(n, src.id, &copies, false);
                        }
                    }
                },
                .repeat, .thread_local, .unchecked, .size_of, .align_of, .runtime_check => {},
            }
            const to = try w.overwrite(target_place) orelse return;
            if (result) |term_id| {
                w.set(to, term_id);
                if (w.observe) |out| {
                    if (w.integer(w.nodes.items[to].ty) and w.b.statement_origins.len != 0) {
                        // A query has its own fuel. It cannot affect a proof.
                        var reader = w.t;
                        reader.ask();
                        const r = reader.range(&w.now.facts, term_id, terms.Terms.deep);
                        if (r.lo <= r.hi and r.lo >= math.minInt(i128) and r.hi <= math.maxInt(i128)) {
                            try out.ranges.append(w.output, .{
                                .at = w.b.statement_origins[w.point - 1],
                                .lo = @intCast(r.lo),
                                .hi = @intCast(r.hi),
                            });
                        }
                    }
                }
            }
            for (copies.items) |c| w.set(c.to, c.value);
        }

        /// `&x`: reading through the new pointer reads what `x` holds now.
        fn reference(w: *W, _: g.Place, to: u32, whole: bool, of: g.Place, copies: *ArrayList(Copy)) !?Id {
            const src = try w.node(of, false);
            if (whole and src.whole) {
                if (w.child(to, .{ .parent = 0, .kind = .deref })) |n| try w.gather(n, src.id, copies, true);
            }
            // `&*p` is `p`.
            if (of.path.len == 0) {
                if (src.whole and w.ts.tag(w.nodes.items[src.id].ty) == .adt and
                    !w.nodes.items[src.id].loose and w.t.get(w.get(src.id)).kind == .fat) return w.get(src.id);
                return null;
            }
            const steps = w.b.projection(of);
            if (steps[steps.len - 1] != .deref) return null;
            var base = of;
            base.path.len -= 1;
            const n = try w.node(base, false);
            return if (n.whole and w.ts.tag(w.nodes.items[n.id].ty) == .ref) w.get(n.id) else null;
        }

        const Bound = @import("../../body/contracts.zig").Bound;

        fn postconditions(w: *W, d: ids.Def, dest: g.Place) ![]const Bound {
            if (comptime Q != *@import("../../items/mod.zig").CrateDatabase.Worker) return &.{};
            if (d.crate != w.b.owner.crate or d == w.b.owner) return &.{};
            const node_ = try w.node(dest, false);
            if (!node_.whole or !w.integer(w.nodes.items[node_.id].ty)) return &.{};
            return contracts.promised(w.q, d);
        }

        fn returned(w: *W, bounds: []const Bound, inputs: []const ?Id, lengths: []const ?Id, to: u32) !void {
            const r = w.typeRange(w.nodes.items[to].ty);
            var lo = r.lo;
            var hi = r.hi;
            for (bounds) |bound| {
                if (bound.input) |i| {
                    if (i >= inputs.len) continue;
                    const before = (if (bound.length) lengths[i] else inputs[i]) orelse continue;
                    const after = w.get(to);
                    if (bound.op == .ge or bound.op == .gt or bound.op == .eq)
                        try w.t.apart(&w.now.facts, before, after, if (bound.op == .gt) -1 else 0);
                    if (bound.op == .le or bound.op == .lt or bound.op == .eq)
                        try w.t.apart(&w.now.facts, after, before, if (bound.op == .lt) -1 else 0);
                    continue;
                }
                const n: i130 = bound.number;
                switch (bound.op) {
                    .lt => hi = @min(hi, n - 1),
                    .le => hi = @min(hi, n),
                    .gt => lo = @max(lo, n + 1),
                    .ge => lo = @max(lo, n),
                    .eq => {
                        lo = @max(lo, n);
                        hi = @min(hi, n);
                    },
                    .ne,
                    .and_,
                    .or_,
                    .add,
                    .sub,
                    .mul,
                    .div,
                    .rem,
                    .bit_and,
                    .bit_or,
                    .bit_xor,
                    .shl,
                    .shr,
                    => unreachable,
                }
            }
            if (lo <= hi) try w.t.bound(&w.now.facts, w.get(to), lo, hi);
        }

        fn length(w: *W, pointer: Id, t: T) !Id {
            const k = w.t.get(pointer);
            if (k.kind == .fat) return @fromBackingInt(k.a);
            // No object is larger than `isize::MAX` bytes, and a reference leads to one. A raw pointer need not, and
            // any number of elements without a size fit.
            const least: N = if (w.deref(t)) |to|
                if (w.ts.tag(to.ty) == .slice) try w.leastSize(w.ts.get(to.ty).slice.elem, 4) else 0
            else
                0;
            const hi = if (least == 0)
                primRange(.usize, w.ts.word()).?.hi
            else
                @divTrunc(primRange(.isize, w.ts.word()).?.hi, @as(i130, @intCast(least)));
            return w.t.make(.{ .kind = .len, .a = @backingInt(pointer), .lo = 0, .hi = hi });
        }

        /// Bytes that each value of `t` takes at least. Zero where that needs its arguments or its layout.
        fn leastSize(w: *W, t: T, deep: u8) anyerror!N {
            switch (w.ts.get(t)) {
                .prim => |x| return @intCast(layout.primitive(x, w.ts.word()).size),
                .ref, .ptr, .fn_ptr => return w.ts.word(),
                .tuple => |x| {
                    if (deep == 0) return 0;
                    var sum: N = 0;
                    for (w.ts.items(x.elems)) |e| sum += try w.leastSize(e.term(), deep - 1);
                    return sum;
                },
                .adt => |x| {
                    if (comptime Q != *@import("../../items/mod.zig").CrateDatabase.Worker) return 0;
                    if (deep == 0 or !w.items) return 0;
                    const adt = try w.q.adt(x.def);
                    if (adt.kind != .struct_) return 0;
                    // A field whose type names a parameter counts for nothing.
                    var sum: N = 0;
                    for (adt.variants[0].fields) |f| sum += try w.leastSize(try w.q.typeOf(f), deep - 1);
                    return sum;
                },
                else => return 0,
            }
        }

        /// How many variants the enum `t` has, if they count from zero.
        fn variants(w: *W, t: T) !?usize {
            if (comptime Q != *@import("../../items/mod.zig").CrateDatabase.Worker) return null;
            if (!w.items or w.ts.tag(t) != .adt) return null;
            const adt = try w.q.adt(w.ts.get(t).adt.def);
            if (adt.kind != .enum_ or adt.variants.len == 0) return null;
            // A written value may itself wait for this body.
            for (adt.variants) |v| if (v.discriminant == .explicit) return null;
            return adt.variants.len;
        }

        /// The remaining count is a property of this value. A mutable
        /// borrow that steps the iterator invalidates it like any other write.
        fn countOf(w: *W, arg: g.Operand) !?Id {
            const type_ = try w.typeOf(arg);
            const base = if (w.deref(type_)) |r| r.ty else type_;
            if (w.ts.tag(base) == .array)
                return try w.constant(.{ .ty = .usize, .value = .{ .term = w.ts.get(base).array.len } });
            const value_id = try w.value(arg);
            const k = w.t.get(value_id);
            if (w.ts.tag(base) == .slice or k.kind == .fat) return try w.length(value_id, type_);
            if (k.kind == .open and w.rangeOver(type_)) {
                const low: Id = @fromBackingInt(k.a);
                const high: Id = @fromBackingInt(k.b);
                w.t.ask();
                if (w.t.gap(&w.now.facts, low, high, terms.Terms.deep) <= 0)
                    return try w.t.op(.sub, high, low, 0, primRange(.usize, w.ts.word()).?.hi);
            }
            return null;
        }

        fn callBounds(w: *W, d: ids.Def, args: []const g.Operand) !?Id {
            const slots = w.slots.get(d) orelse return null;
            var output: ?Id = null;
            for (slots) |slot| {
                if (slot.slice >= args.len) continue;
                const arg = args[slot.slice];
                const ref = w.deref(try w.typeOf(arg)) orelse continue;
                if (ref.unique or w.ts.tag(ref.ty) != .slice) continue;
                const len = try w.length(try w.value(arg), try w.typeOf(arg));
                if (slot.input) |i| {
                    if (i >= args.len or try w.typeOf(args[i]) != T.usize) continue;
                    const index = try w.value(args[i]);
                    w.t.ask();
                    if (w.t.gap(&w.now.facts, index, len, terms.Terms.deep) >= 0) w.missing_input = true;
                } else output = len;
            }
            return output;
        }

        fn call(w: *W, c: @FieldType(g.Terminator, "call")) !void {
            w.missing_input = false;
            w.mismatch = null;
            w.returned_length = null;
            var output_limit: ?Id = null;
            var result: ?Id = null;
            const args = w.b.operands[c.args.start..][0..c.args.len];
            var bounds: []const Bound = &.{};
            var pure = false;
            if (w.callee(c.callee)) |f| {
                if (w.stepCall(c.callee) and args.len == 1 and args[0] != .constant) {
                    const p = if (args[0] == .copy) args[0].copy else args[0].move;
                    var source = w.steppers.get(p.local) orelse none;
                    if (source != none) source = w.steppers.get(@fromBackingInt(source)) orelse source;
                    if (source != none) {
                        const over = w.get(source);
                        const k = w.t.get(over).kind;
                        pure = !w.nodes.items[source].loose;
                        var part = w.nodes.items[source].child;
                        while (part != none) : (part = w.nodes.items[part].next) try w.forget(part);
                        // Stepping raises the start only, so every value
                        // stays inside the range as it was made.
                        if (pure and (k == .open or k == .closed)) {
                            result = try w.t.make(.{
                                .kind = .next,
                                .a = @backingInt(over),
                                .b = w.point,
                                .lo = 0,
                                .hi = 0,
                            });
                        }
                    }
                } else if (w.langIs(f.def, .into_iter) and args.len == 1 and w.rangeOver(try w.typeOf(args[0]))) {
                    result = try w.value(args[0]);
                } else if (w.langIs(f.def, .blaze_counted) and args.len >= 2 and try w.typeOf(args[1]) == T.usize) {
                    w.returned_length = try w.value(args[1]);
                } else if (w.langIs(f.def, .blaze_preserves_count) and args.len != 0) {
                    w.returned_length = try w.countOf(args[0]);
                } else if (w.langIs(f.def, .into_iter) and args.len == 1) {
                    const input = try w.typeOf(args[0]);
                    const base = if (w.deref(input)) |r| r.ty else input;
                    if (w.ts.tag(base) == .slice or
                        w.ts.tag(base) == .array or
                        input == try w.typeOf(.{ .copy = c.dest }))
                        w.returned_length = try w.countOf(args[0]);
                } else if (w.langIs(f.def, .range_inclusive_new) and
                    args.len == 2 and
                    w.integer(try w.typeOf(args[0])))
                {
                    result = try w.t.truth(.closed, try w.value(args[0]), try w.value(args[1]));
                } else if (w.langIs(f.def, .from) and args.len == 1) {
                    // Only primitive, lossless conversions preserve the mathematical value.
                    const src = try w.typeOf(args[0]);
                    const dst = try w.typeOf(.{ .copy = c.dest });
                    if (w.integer(src) and w.integer(dst)) {
                        const input = w.typeRange(src);
                        const output = w.typeRange(dst);
                        if (input.lo >= output.lo and input.hi <= output.hi) {
                            result = try w.value(args[0]);
                            pure = true;
                        }
                    }
                } else if (w.langIs(f.def, .slice_len_fn) and args.len == 1) {
                    result = try w.length(try w.value(args[0]), try w.typeOf(args[0]));
                    pure = true;
                }
                // A bound names integers and lengths only, so it holds for all arguments of the types.
                if (result == null) bounds = try w.postconditions(f.def, c.dest);
                if (w.slots.count() != 0) output_limit = try w.callBounds(f.def, args);
                if (w.requirements.get(f.def)) |pairs| {
                    for (pairs) |pair| {
                        if (pair.first >= args.len) continue;
                        const lhs = try w.length(try w.value(args[pair.first]), try w.typeOf(args[pair.first]));
                        const j = pair.other orelse {
                            w.returned_length = lhs;
                            continue;
                        };
                        if (j >= args.len) continue;
                        const rhs = try w.length(try w.value(args[j]), try w.typeOf(args[j]));
                        w.t.ask();
                        if (!(w.t.decide(&w.now.facts, try w.t.truth(.eq, lhs, rhs)) orelse false))
                            w.mismatch = .{ pair.first, j };
                    }
                }
            }
            // Save values, never their places. The destination may itself be an argument.
            var inputs: [8]?Id = @splat(null);
            var lengths: [8]?Id = @splat(null);
            for (bounds) |bound| {
                if (bound.input) |i| {
                    if (i < inputs.len and i < args.len and !bound.length and w.integer(try w.typeOf(args[i])))
                        inputs[i] = try w.value(args[i]);
                    if (i < lengths.len and i < args.len and bound.length)
                        lengths[i] = try w.length(try w.value(args[i]), try w.typeOf(args[i]));
                }
            }
            if (!pure) try w.escape();
            const to = try w.overwrite(c.dest) orelse return;
            const id = result orelse {
                if (output_limit) |len| {
                    if (w.nodes.items[to].ty == T.usize) try w.t.apart(&w.now.facts, w.get(to), len, -1);
                }
                if (w.returned_length) |len| {
                    const target = w.nodes.items[to].ty;
                    if (w.ts.tag(target) == .adt or w.ts.tag(target) == .ref) {
                        const r = w.typeRange(target);
                        w.set(to, try w.t.make(.{ .kind = .fat, .a = @backingInt(len), .lo = r.lo, .hi = r.hi }));
                    }
                }
                if (bounds.len != 0) try w.returned(bounds, &inputs, &lengths, to);
                return;
            };
            w.set(to, id);
            if (w.t.get(id).kind != .next) return;
            const some = w.child(to, .{ .parent = 0, .kind = .downcast, .index = 1 }) orelse return;
            const item = w.child(some, .{ .parent = 0, .kind = .field, .index = 0 }) orelse return;
            w.set(item, try w.t.nextItem(id));
        }

        /// Records `phi <= other`, or `<`, when it holds for both values that meet.
        fn relate(w: *W, old: *State, phi: Id, have: Id, from: *const State, come: Id, other: Id) !void {
            w.t.ask();
            const up = @max(
                w.t.gap(&old.facts, have, other, terms.Terms.deep),
                w.t.gap(&from.facts, come, other, terms.Terms.deep),
                -1,
            );
            w.t.ask();
            const down = @max(
                w.t.gap(&old.facts, other, have, terms.Terms.deep),
                w.t.gap(&from.facts, other, come, terms.Terms.deep),
                -1,
            );
            if (up <= 0) try w.t.apart(&old.facts, phi, other, up);
            if (down <= 0) try w.t.apart(&old.facts, other, phi, down);
        }

        /// Joins what holds at the end of an edge into the block it enters.
        fn enter(w: *W, to: g.Block, from: *const State) !void {
            const i: u32 = @backingInt(to);
            if (w.entry[i] == null) {
                w.entry[i] = .{ .cells = try w.a.dupe(Id, from.cells), .facts = try from.facts.clone(w.a) };
                w.changed = true;
                return;
            }
            const old = &w.entry[i].?;
            // One way in: its state is the state here.
            if (w.ways[i] == 1) {
                if (mem.eql(Id, old.cells, from.cells) and old.facts.same(from.facts)) return;
                @memcpy(old.cells, from.cells);
                old.facts = try from.facts.clone(w.a);
                w.changed = true;
                return;
            }
            const late = w.visits[i] > 3;
            const last = w.visits[i] > 11;
            const count = old.cells.len;
            for (0..count) |c| {
                const have = old.cells[c];
                const come = from.cells[c];
                if (have == come) continue;
                const k = w.t.get(have);
                if (k.kind == .phi and k.a == i and k.b == c) continue;
                const own = w.typeRange(w.columns.items[c]);
                const phi = try w.t.make(.{ .kind = .phi, .a = i, .b = @intCast(c), .lo = own.lo, .hi = own.hi });
                w.t.ask();
                const r = w.t.range(&old.facts, have, 3);
                try w.t.bound(&old.facts, phi, r.lo, r.hi);
                var tried: u32 = 0;
                for (old.cells, from.cells, 0..) |x, y, d| {
                    if (tried == 12) break;
                    const o = w.t.get(x);
                    if (d == c or o.lo < -(1 << 128)) continue;
                    tried += 1;
                    // Cells still equal, and cells that already met here.
                    if (x == y) try w.relate(old, phi, have, from, come, x);
                    if (o.kind == .phi and o.a == i) {
                        w.t.ask();
                        const up = @max(
                            w.t.gap(&from.facts, come, y, terms.Terms.deep),
                            w.t.gap(&old.facts, have, x, terms.Terms.deep),
                            -1,
                        );
                        const down = @max(
                            w.t.gap(&from.facts, y, come, terms.Terms.deep),
                            w.t.gap(&old.facts, x, have, terms.Terms.deep),
                            -1,
                        );
                        if (up <= 0) try w.t.apart(&old.facts, phi, x, up);
                        if (down <= 0) try w.t.apart(&old.facts, x, phi, down);
                    }
                }
                if (k.lo >= -(1 << 128)) {
                    for ([_]Id{ have, come }) |other| {
                        w.t.ask();
                        if (!w.t.mentions(other, i)) try w.relate(old, phi, have, from, come, other);
                    }
                }
                // Values that are in no changing place, as a length.
                for (from.facts.gaps.items) |e| {
                    for ([_]Id{ e.a, e.b }) |other| {
                        if (tried == 24) break;
                        tried += 1;
                        w.t.ask();
                        if (!w.t.mentions(other, i)) try w.relate(old, phi, have, from, come, other);
                    }
                }
                // The first way through `while i < n` compares a constant with `n`, which leaves a bound and no order.
                for (from.facts.bounds.items) |e| {
                    if (tried == 24) break;
                    if (e.t == have or e.t == come) continue;
                    tried += 1;
                    w.t.ask();
                    if (!w.t.mentions(e.t, i)) try w.relate(old, phi, have, from, come, e.t);
                }
                var j: usize = 0;
                const gaps = old.facts.gaps.items.len;
                while (j < gaps) : (j += 1) {
                    const e = old.facts.gaps.items[j];
                    if (e.a == have and e.b != phi) try w.t.apart(&old.facts, phi, e.b, e.k);
                    if (e.b == have and e.a != phi) try w.t.apart(&old.facts, e.a, phi, e.k);
                    if (old.facts.gaps.items.len < gaps) break;
                }
                old.cells[c] = phi;
                w.changed = true;
            }
            var n: usize = 0;
            for (old.facts.bounds.items) |b| {
                const id = w.onEdge(i, b.t, from) orelse {
                    w.changed = true;
                    continue;
                };
                w.t.ask();
                const r = w.t.range(&from.facts, id, terms.Terms.deep);
                var next = b;
                const own = w.t.get(b.t);
                const floor = if (r.lo >= 0 and own.lo <= 0) 0 else own.lo;
                if (r.lo < b.lo) next.lo = if (!late) r.lo else if (!last) w.stop(r.lo, floor) else floor;
                if (r.hi > b.hi) next.hi = if (!late) r.hi else if (!last) w.stop(r.hi, own.hi) else own.hi;
                if (next.lo != b.lo or next.hi != b.hi) w.changed = true;
                if (next.lo <= own.lo and next.hi >= own.hi) continue;
                old.facts.bounds.items[n] = next;
                n += 1;
            }
            old.facts.bounds.items.len = n;
            n = 0;
            for (old.facts.gaps.items) |e| {
                const k: ?N = blk: {
                    const x = w.onEdge(i, e.a, from) orelse break :blk null;
                    const y = w.onEdge(i, e.b, from) orelse break :blk null;
                    w.t.ask();
                    const has = w.t.gap(&from.facts, x, y, terms.Terms.deep);
                    // `<` may weaken to `<=` once, and then only be lost.
                    break :blk if (has <= e.k) e.k else if (has <= 0) 0 else null;
                };
                if (k != e.k) w.changed = true;
                old.facts.gaps.items[n] = .{ .a = e.a, .b = e.b, .k = k orelse continue };
                n += 1;
            }
            old.facts.gaps.items.len = n;
            n = 0;
            for (old.facts.holes.items) |x| {
                const id = w.onEdge(i, x.t, from) orelse continue;
                w.t.ask();
                if (!w.t.misses(&from.facts, id, x.v)) continue;
                old.facts.holes.items[n] = x;
                n += 1;
            }
            if (n != old.facts.holes.items.len) w.changed = true;
            old.facts.holes.items.len = n;
        }

        /// The value on this edge of a term of block `i`; null when the term
        /// names a value of an earlier pass through the block.
        fn onEdge(w: *W, i: u32, id: Id, from: *const State) ?Id {
            const t = w.t.get(id);
            if (t.kind == .phi and t.a == i) return from.cells[t.b];
            w.t.ask();
            return if (w.t.mentions(id, i)) null else id;
        }

        fn edge(w: *W, to: g.Block, cond: ?struct { id: Id, value: N, same: bool }) !void {
            if (w.b.blocks[@backingInt(to)].cleanup) return;
            const c = cond orelse return w.enter(to, &w.now);
            var out: State = .{ .cells = w.now.cells, .facts = try w.now.facts.clone(w.a) };
            w.t.ask();
            if (try w.t.assume(&out.facts, c.id, c.value, c.same)) try w.enter(to, &out);
        }

        /// Whether the assertion at the end of a block does, once the walk is stable. Null where neither is proved.
        fn holds(w: *W, i: u32) !?bool {
            if (w.entry[i] == null) return true;
            const x = w.b.blocks[i].terminator.assert;
            try w.walk(i);
            const v = try w.value(x.cond);
            w.t.ask();
            return (w.t.decide(&w.now.facts, v) orelse return null) == x.expected;
        }

        /// Whether no way leads to the failure of a condition. One that could stop the program in another way, or
        /// that does more than read, is not proved: it would be missed.
        fn settles(w: *W, c: Clause) !bool {
            if (c.no) |no| if (w.entry[@backingInt(no)] != null) return false;
            for (w.b.statements[c.statements.start..c.statements.end]) |st| switch (st) {
                .assign => |x| if (@backingInt(x.place.local) < c.locals or w.follows(x.place)) return false,
                .storage_live, .storage_dead, .fake_read, .ascribe, .mention => {},
                .set_discriminant, .assume, .copy_nonoverlapping => return false,
            };
            for (c.blocks.start..c.blocks.end + 1) |k| {
                const i: u32 = if (k == c.blocks.end) @backingInt(c.from) else @intCast(k);
                if (i == @backingInt(c.yes) or w.entry[i] == null) continue;
                switch (w.b.blocks[i].terminator) {
                    .goto, .switch_int, .false_edge, .false_unwind => {},
                    .assert => if (try w.holds(i) != true) return false,
                    .call => |x| if (!w.langIs((w.callee(x.callee) orelse return false).def, .slice_len_fn))
                        return false,
                    else => return false,
                }
            }
            return true;
        }

        fn follows(w: *W, p: g.Place) bool {
            for (w.b.projection(p)) |step| if (step == .deref) return true;
            return false;
        }

        fn walk(w: *W, i: u32) !void {
            const block = w.b.blocks[i];
            const in = &w.entry[i].?;
            w.visits[i] += 1;
            w.now = .{ .cells = try w.a.dupe(Id, in.cells), .facts = try in.facts.clone(w.a) };
            for (block.statements.start..block.statements.start + block.statements.len) |s| {
                w.point = @intCast(s + 1);
                switch (w.b.statements[s]) {
                    .assign => |x| try w.assign(x.place, x.value),
                    .set_discriminant => |x| _ = try w.overwrite(x.place),
                    .assume => |op| {
                        const v = try w.value(op);
                        w.t.ask();
                        _ = try w.t.assume(&w.now.facts, v, 0, false);
                    },
                    .copy_nonoverlapping => try w.escape(),
                    .storage_live, .storage_dead, .fake_read, .ascribe, .mention => {},
                }
            }
            w.point = @intCast(w.b.statements.len + 1 + i);
            switch (block.terminator) {
                .goto => |to| try w.edge(to, null),
                inline .false_edge, .false_unwind => |x| try w.edge(x.real, null),
                .drop => |x| {
                    try w.escape();
                    try w.edge(x.target, null);
                },
                .call => |c| {
                    try w.call(c);
                    if (c.target) |to| try w.edge(to, null);
                },
                .assert => |x| {
                    const v = try w.value(x.cond);
                    try w.edge(x.target, .{ .id = v, .value = 0, .same = !x.expected });
                },
                .switch_int => |x| {
                    const v = try w.value(x.value);
                    const list = w.b.targets[x.targets.start..][0..x.targets.len];
                    const number = w.integer(x.ty);
                    var rest: State = .{ .cells = w.now.cells, .facts = try w.now.facts.clone(w.a) };
                    var possible = true;
                    for (list) |to| {
                        const n: N = if (number) w.signed(x.ty, to.value) else @intCast(to.value);
                        try w.edge(to.block, .{ .id = v, .value = n, .same = true });
                        w.t.ask();
                        possible = try w.t.assume(&rest.facts, v, n, false) and possible;
                    }
                    if (x.otherwise) |to| if (possible) try w.enter(to, &rest);
                },
                .yield => |y| {
                    try w.escape();
                    _ = try w.overwrite(y.resume_arg);
                    try w.edge(y.resume_at, null);
                },
                .return_, .unwind_resume, .unwind_terminate, .unreachable_, .canceled, .tail_call => {},
            }
        }
    };
}

/// Reachable blocks, each before those it leads to except along loops.
fn order(a: A, b: *const g.Body, ways: []u32) ![]const u32 {
    const seen = try a.alloc(bool, b.blocks.len);
    @memset(seen, false);
    var out: ArrayList(u32) = .empty;
    var stack: ArrayList(struct { block: u32, next: u32 = 0 }) = .empty;
    seen[0] = true;
    try stack.append(a, .{ .block = 0 });
    while (stack.items.len != 0) {
        const top = &stack.items[stack.items.len - 1];
        const k = top.next;
        top.next += 1;
        const to: ?g.Block = switch (b.blocks[top.block].terminator) {
            .goto => |x| if (k == 0) x else null,
            inline .false_edge, .false_unwind => |x| if (k == 0) x.real else null,
            .drop => |x| if (k == 0) x.target else null,
            .assert => |x| if (k == 0) x.target else null,
            .call => |x| if (k == 0) x.target else null,
            .yield => |x| if (k == 0) x.resume_at else null,
            .switch_int => |x| if (k < x.targets.len)
                b.targets[x.targets.start + k].block
            else if (k == x.targets.len)
                x.otherwise
            else
                null,
            .return_, .unwind_resume, .unwind_terminate, .unreachable_, .canceled, .tail_call => null,
        };
        if (to) |x| {
            ways[@backingInt(x)] += 1;
            if (seen[@backingInt(x)]) continue;
            seen[@backingInt(x)] = true;
            try stack.append(a, .{ .block = @backingInt(x) });
        } else {
            try out.append(a, top.block);
            _ = stack.pop();
        }
    }
    mem.reverse(u32, out.items);
    return out.items;
}

pub const Result = union(enum) { body: g.Body, fault: flow.Fault };

/// Takes what computed the condition of a proved check out of its block, so the check costs nothing. Only the check
/// reads a condition. Beside the condition of an overflow check is the result, which the next block computes instead.
fn uncheck(blocks: []g.BlockInfo, statements: []g.Statement, i: u32, check: @FieldType(g.Terminator, "assert")) void {
    const flag = switch (check.cond) {
        .constant => return,
        .copy, .move => |p| p.local,
    };
    const own = &blocks[i].statements;
    if (own.len == 0) return;
    const last = &statements[own.start + own.len - 1];
    if (last.* != .assign or last.assign.place.local != flag or last.assign.place.path.len != 0) return;
    switch (last.assign.value) {
        .binary => {},
        .checked => |c| {
            const next = blocks[@backingInt(check.target)].statements;
            if (next.len == 0) return;
            const first = &statements[next.start];
            if (first.* != .assign or first.assign.value != .use) return;
            const from = switch (first.assign.value.use) {
                .constant => return,
                .copy, .move => |p| p,
            };
            if (from.local != flag or from.path.len != 1) return;
            first.assign.value = .{ .binary = .{ .op = c.op, .lhs = c.lhs, .rhs = c.rhs } };
        },
        .use,
        .repeat,
        .ref,
        .raw_ref,
        .thread_local,
        .cast,
        .unchecked,
        .unary,
        .discriminant,
        .aggregate,
        .size_of,
        .align_of,
        .runtime_check,
        => return,
    }
    // No block has it now, and the checks that read all statements see nothing in it.
    last.* = .{ .storage_live = flag };
    own.len -= 1;
}

/// The arithmetic of an overflow check. Null for a check of something else.
fn operation(message: @FieldType(@FieldType(g.Terminator, "assert"), "message")) !?flow.Operation {
    return switch (message) {
        .overflow => |op| switch (op) {
            inline .add, .sub, .mul, .div, .rem, .shl, .shr => |k| @field(flow.Operation, @tagName(k)),
            .bit_xor, .bit_and, .bit_or, .eq, .lt, .le, .ne, .ge, .gt, .cmp, .offset => error.InvalidOverflowCheck,
        },
        .overflow_neg => .neg,
        .bounds, .div_by_zero, .rem_by_zero, .misaligned, .null_pointer, .invalid_enum, .resumed => null,
    };
}

/// `strict` tells which sources follow the rules of the blaze edition. With
/// `panics` the function may panic, so what is not proved keeps its check.
pub fn prove(
    gpa: A,
    ts: ty.Types,
    q: anytype,
    b: *const g.Body,
    strict: anytype,
    panics: bool,
    observations: ?*Observations,
) !Result {
    const first = if (observations) |out| out.ranges.items.len else 0;
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    const W = Walk(@TypeOf(q));
    var w: W = .{
        .output = gpa,
        .a = a,
        .ts = ts,
        .q = q,
        .b = b,
        .t = .{ .a = a, .left = strict.work },
        .items = strict.items,
    };
    try w.measuredCalls();
    const clauses: []Clause = if (observations) |out| out.clauses else &.{};
    const measured = w.slots.count() != 0 or w.requirements.count() != 0;
    if (!measured and clauses.len == 0) {
        for (b.blocks) |block| {
            if (block.terminator == .assert) break;
        } else return .{ .body = b.* };
    }
    try w.prepare();
    w.labels = try a.alloc(Step, w.nodes.items.len);
    var it = w.steps.iterator();
    while (it.next()) |e| w.labels[e.value_ptr.*] = e.key_ptr.*;
    w.ways = try a.alloc(u32, b.blocks.len);
    @memset(w.ways, 0);
    w.ways[0] = 1;
    const blocks = try order(a, b, w.ways);
    var rounds: u32 = 0;
    while (true) : (rounds += 1) {
        // Widening ends every chain long before this.
        if (rounds == 64) return error.GapRangeProofRounds;
        if (observations) |out| {
            if (out.want_ranges) {
                // Only the last, stable round describes all paths.
                out.ranges.items.len = first;
                w.observe = out;
            }
        }
        w.changed = false;
        const before = try a.dupe(Id, w.fixed);
        for (blocks) |i| {
            if (w.entry[i] != null) {
                if (w.t.left == 0) return error.GapRangeProofWork;
                try w.walk(i);
            }
        }
        w.changed = w.changed or !mem.eql(Id, before, w.fixed);
        if (!w.changed) break;
    }
    w.observe = null;
    for (clauses) |*c| c.proved = try w.settles(c.*);
    const out = try gpa.dupe(g.BlockInfo, b.blocks);
    const statements = try gpa.dupe(g.Statement, b.statements);
    for (blocks) |i| {
        const x = b.blocks[i].terminator;
        if (x == .return_ and w.entry_length != null and w.entry[i] != null) {
            try w.walk(i);
            const eq = try w.t.truth(.eq, try w.length(w.get(0), w.b.locals[0].ty), w.entry_length.?);
            w.t.ask();
            if (!(w.t.decide(&w.now.facts, eq) orelse false))
                return .{ .fault = .{ .code = .length_mismatch, .origin = b.blocks[i].origin } };
        }
        if (x == .call and measured and w.entry[i] != null) {
            try w.walk(i);
            // The function called tests its lengths at its start as well, so an older caller goes on.
            if (w.mismatch) |pair| {
                if (strict.at(b.blocks[i].origin)) {
                    return .{ .fault = .{
                        .code = .length_mismatch,
                        .origin = b.blocks[i].origin,
                        .lengths = .{ .left = pair[0], .right = pair[1] },
                    } };
                }
            }
            if (w.missing_input and strict.at(b.blocks[i].origin))
                return .{ .fault = .{ .code = .index_may_be_outside, .origin = b.blocks[i].origin } };
        }
        if (x != .assert) continue;
        if (w.t.left == 0) return error.GapRangeProofWork;
        const holds = try w.holds(i);
        if (holds == true) {
            const root = @import("root");
            if (@hasDecl(root, "keep_bounds") and root.keep_bounds and x.assert.message == .bounds) continue;
            if (observations) |seen| {
                if (seen.want_checks) {
                    try seen.removed.append(gpa, .{
                        .at = b.blocks[i].origin,
                        .operation = if (x.assert.message == .overflow)
                            @tagName(x.assert.message.overflow)
                        else
                            @tagName(x.assert.message),
                        .unreachable_path = w.entry[i] == null,
                    });
                }
            }
            out[i].terminator = .{ .goto = x.assert.target };
            uncheck(out, statements, i, x.assert);
            continue;
        }
        const code: @FieldType(flow.Fault, "code") = switch (x.assert.message) {
            .overflow, .overflow_neg => if (holds == false)
                .arithmetic_always_overflows
            else if (panics)
                continue
            else
                .arithmetic_may_overflow,
            .div_by_zero, .rem_by_zero => if (panics) continue else .divisor_may_be_zero,
            .bounds => |bound| switch (bound.site) {
                // Keep an entry check even for callers without a typed signature.
                .input => continue,
                .subscript => if (panics and !strict.needsSlot(b.blocks[i].origin)) continue else .index_may_be_outside,
                .obligation => .index_may_be_outside,
            },
            .misaligned, .null_pointer, .invalid_enum, .resumed => continue,
        };
        if (strict.at(b.blocks[i].origin)) {
            return .{ .fault = .{
                .code = code,
                .origin = b.blocks[i].origin,
                .operation = try operation(x.assert.message),
            } };
        }
    }
    var done = b.*;
    done.blocks = out;
    done.statements = statements;
    return .{ .body = done };
}
