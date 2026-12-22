//! Proves that no access conflicts with a live loan. Every local gets the set
//! of loans it could hold anywhere in the body: `outer` in the region of a
//! reference itself, `inner` below it. Sets only grow, so a call, an aggregate
//! or a store through a reference is an inclusion between sets. A loan is live
//! while a local that could hold it is.
//!
//! The sets are too large where a local is reused, so a conflict here is no
//! fault. `borrow.zig` then decides with exact origins, or names the gap.
const std = @import("std");
const IdMap = @import("../../map.zig").Map;
const g = @import("../graph.zig");
const ids = @import("../../ids.zig");
const ty = @import("../../types/ty.zig");
const Shapes = @import("shapes.zig").Shapes;
const tokens = @import("tokens.zig");
const T = ty.Term;
const A = std.mem.Allocator;

pub const Verdict = enum {
    accepted,
    /// Two accesses could overlap.
    conflict,
    /// The same, and a call can store a loan in another argument, which exact
    /// origins do not follow.
    stored,
};

const Node = u32;
const none = std.math.maxInt(Node);
const Value = struct { outer: Node, inner: Node };
const Link = struct { to: u32, next: u32 };
const Loan = struct { path: u32, through: bool, kind: g.BorrowKind, dest: g.Local };
const Access = enum { read, move, shared, reserve, exclusive, write, live, dead, use, activate, returned };
const Event = struct { local: g.Local, access: Access, path: u32, kill: bool = false };

const Step = struct { parent: u32, reference: bool = false };
const Key = struct { parent: u32, step: u32 };
const deref_step = std.math.maxInt(u32);
const element_step = deref_step - 1;

const Counts = struct { total: u32 = 0, exclusive: u32 = 0, reserved: u32 = 0 };
const Totals = struct { exact: Counts = .{}, deep: Counts = .{}, shallow: Counts = .{} };
const Block = struct { pred: u32 = none, first: u32 = 0, end: u32 = 0, seen: bool = false, queued: bool = false };

fn Analysis(comptime Q: type) type {
    return struct {
        const S = @This();
        a: A,
        ts: ty.Types,
        q: Q,
        b: *const g.Body,
        shapes: Shapes,
        holds: []bool,
        blocks: []Block,
        steps: std.ArrayList(Step) = .empty,
        paths: IdMap(Key, u32) = .empty,
        loans: std.ArrayList(Loan) = .empty,
        origin: std.ArrayList(Node) = .empty,
        /// Set inclusions by source.
        heads: std.ArrayList(u32) = .empty,
        flows: std.ArrayList(Link) = .empty,
        /// Sources of stores by a callee, and arguments a callee keeps forever.
        stores: std.ArrayList(Node) = .empty,
        kept: std.ArrayList(Node) = .empty,
        edges: std.ArrayList(Link) = .empty,
        events: std.ArrayList(Event) = .empty,
        work: std.ArrayList(u32) = .empty,
        sets: []u64 = &.{},
        width: usize = 0,
        slots: []u32 = &.{},
        /// The two-phase loan each local was created with.
        reserved: []u32 = &.{},
        current: u32 = 0,
        pinned: ?bool = null,

        fn node(s: *S) !Node {
            try s.heads.append(s.a, none);
            return @intCast(s.heads.items.len - 1);
        }
        fn whole(s: *S, l: g.Local) Value {
            const i: Node = @backingInt(l);
            return .{ .outer = if (s.ts.tag(s.shapes.local(l)) == .ref) 2 * i else 2 * i + 1, .inner = 2 * i + 1 };
        }
        fn include(s: *S, from: Node, to: Node) !void {
            if (from == to) return;
            try s.flows.append(s.a, .{ .to = to, .next = s.heads.items[from] });
            s.heads.items[from] = @intCast(s.flows.items.len - 1);
        }
        fn flow(s: *S, from: Value, to: Value) !void {
            try s.include(from.outer, to.outer);
            try s.include(from.inner, to.inner);
        }

        /// What reading the place yields.
        fn value(s: *S, p: g.Place) Value {
            const v = s.whole(p.local);
            return if (p.path.len == 0) v else .{ .outer = v.inner, .inner = v.inner };
        }

        /// The new holder can be used to store more loans below the old one.
        fn store(s: *S, dest: g.Place, from: Value, t: T) !void {
            const to = s.value(dest);
            try s.flow(from, to);
            if (!try s.shapes.readonly(t)) try s.include(to.inner, from.inner);
        }

        fn child(s: *S, parent: u32, step: u32, reference: bool) !u32 {
            const entry = try s.paths.getOrPut(s.a, .{ .parent = parent, .step = step });
            if (!entry.found_existing) {
                entry.value_ptr.* = @intCast(s.steps.items.len);
                try s.steps.append(s.a, .{ .parent = parent, .reference = reference });
            }
            return entry.value_ptr.*;
        }

        /// The path of a place. Reads its indices on the way.
        fn path(s: *S, p: g.Place) !u32 {
            var at: u32 = @backingInt(p.local);
            var t = s.shapes.local(p.local);
            for (s.b.projection(p)) |x| {
                switch (x) {
                    .deref => at = try s.child(at, deref_step, s.ts.tag(t) != .adt),
                    .field => |f| {
                        const overlaps = switch (s.ts.get(t)) {
                            .adt => |v| (try s.q.adt(v.def)).kind == .union_,
                            else => false,
                        };
                        if (!overlaps) at = try s.child(at, f.index, false);
                    },
                    .index => |l| {
                        try s.event(l, .read);
                        at = try s.child(at, element_step, false);
                    },
                    .constant_index => |c| {
                        at = try s.child(at, element_step, false);
                        if (!c.from_end) at = try s.child(at, c.offset, false);
                    },
                    .subslice => at = try s.child(at, element_step, false),
                    .downcast => {},
                }
                t = try s.shapes.step(t, x);
            }
            return at;
        }

        fn event(s: *S, l: g.Local, access: Access) !void {
            const kill = switch (access) {
                .write, .live, .dead => true,
                else => false,
            };
            try s.events.append(s.a, .{ .local = l, .access = access, .path = @backingInt(l), .kill = kill });
        }
        fn touch(s: *S, p: g.Place, access: Access) !void {
            if (p.path.len == 0) return s.event(p.local, access);
            const at = try s.path(p);
            // A store into a field needs no loan the rest of the value holds.
            if (access == .write) for (s.b.projection(p)) |x| {
                if (x == .deref) try s.event(p.local, .use);
            };
            try s.events.append(s.a, .{ .local = p.local, .access = access, .path = at });
        }
        fn read(s: *S, op: g.Operand) !void {
            switch (op) {
                .constant => {},
                .copy => |p| try s.touch(p, .read),
                .move => |p| try s.touch(p, .move),
            }
        }

        fn put(s: *S, dest: g.Place, op: g.Operand, mix: bool) !void {
            const p = switch (op) {
                .constant => return,
                .copy, .move => |p| p,
            };
            const t = try s.shapes.place(p);
            if (!try s.shapes.holds(t)) return;
            var from = s.value(p);
            if (mix) {
                const to = s.value(dest);
                try s.flow(.{ .outer = from.inner, .inner = from.outer }, to);
                from = .{ .outer = from.outer, .inner = from.inner };
            }
            try s.store(dest, from, t);
        }

        fn borrow(s: *S, dest: g.Place, kind: g.BorrowKind, p: g.Place) !void {
            const at = try s.path(p);
            if ((kind == .mutable or kind == .two_phase) and !try s.shapes.mutable(p)) return error.Undecided;
            try s.events.append(s.a, .{ .local = p.local, .path = at, .access = switch (kind) {
                .shared, .fake => .shared,
                .two_phase => .reserve,
                .mutable, .unique_capture => .exclusive,
            } });
            const to = s.value(dest);
            const root = s.whole(p.local);
            const steps = s.b.projection(p);
            var tracked = true;
            var through = false;
            var types: [32]T = undefined;
            if (steps.len >= types.len) return error.Undecided;
            types[0] = s.shapes.local(p.local);
            for (steps, 0..) |x, i| types[i + 1] = try s.shapes.step(types[i], x);
            // Below a shared reference nothing can change, so its region is
            // all that the new one depends on. A raw pointer has none.
            var i = steps.len;
            while (i != 0) {
                i -= 1;
                if (steps[i] != .deref) continue;
                switch (s.ts.get(types[i])) {
                    .ref => |v| {
                        through = true;
                        try s.include(if (i == 0) root.outer else root.inner, to.outer);
                        if (v.mutability == .not) {
                            tracked = false;
                            break;
                        }
                    },
                    .ptr => {
                        tracked = false;
                        break;
                    },
                    else => {},
                }
            }
            if (tracked) {
                try s.loans.append(s.a, .{ .path = at, .through = through, .kind = kind, .dest = dest.local });
                try s.origin.append(s.a, to.outer);
            }
            const pointee = types[steps.len];
            if (!try s.shapes.holds(pointee)) return;
            const from = s.value(p);
            try s.include(from.outer, to.inner);
            try s.include(from.inner, to.inner);
            if (kind != .shared and kind != .fake or !try s.shapes.readonly(pointee)) {
                try s.include(to.inner, from.outer);
                try s.include(to.inner, from.inner);
            }
        }

        fn assign(s: *S, dest: g.Place, rv: g.Rvalue) !void {
            switch (rv) {
                .ref => |r| try s.borrow(dest, r.kind, r.place),
                .raw_ref => |r| try s.touch(r.place, if (r.mutability == .mut) .exclusive else .shared),
                .discriminant => |p| try s.touch(p, .read),
                .size_of, .align_of, .runtime_check, .thread_local => {},
                .use => |op| try s.copy(dest, op, false),
                .cast => |v| try s.copy(dest, v.value, v.kind == .transmute or v.kind == .dyn_star),
                .unary => |v| try s.copy(dest, v.value, false),
                .repeat => |v| try s.copy(dest, v.value, true),
                inline .binary, .checked, .unchecked => |v| {
                    try s.copy(dest, v.lhs, false);
                    try s.copy(dest, v.rhs, false);
                },
                .aggregate => |v| for (s.b.operands[v.fields.start..][0..v.fields.len]) |op| try s.copy(dest, op, true),
            }
            try s.touch(dest, .write);
        }
        fn copy(s: *S, dest: g.Place, op: g.Operand, mix: bool) !void {
            try s.read(op);
            if (try s.shapes.holds(try s.shapes.place(dest))) try s.put(dest, op, mix);
        }

        fn call(s: *S, callee: g.Operand, args: []const g.Operand, dest: g.Place) !void {
            try s.read(callee);
            for (args) |op| switch (op) {
                .copy, .move => |p| if (p.path.len == 0) try s.event(p.local, .activate),
                .constant => {},
            };
            for (args) |op| try s.read(op);
            var types: [32]T = undefined;
            if (args.len > types.len) return error.Undecided;
            var holding = false;
            for (args, 0..) |op, i| {
                types[i] = switch (op) {
                    .constant => T.unit,
                    .copy, .move => |p| try s.shapes.place(p),
                };
                holding = holding or try s.shapes.holds(types[i]);
            }
            if (!holding) return;
            const callee_ty = switch (callee) {
                .constant => |c| c.ty,
                .copy, .move => |p| try s.shapes.place(p),
            };
            var tk: tokens.Tokens = .{ .ts = s.ts, .shapes = &s.shapes, .args = &.{} };
            var closure = false;
            const sig = switch (s.ts.get(callee_ty)) {
                .fn_ptr => |v| v.sig,
                .fn_def => |v| blk: {
                    if (s.q.kind(v.def) == .closure) {
                        closure = true;
                        break :blk (try s.q.callable(v.def)).signature.sig;
                    }
                    tk.args = s.ts.items(v.args);
                    try tk.bounds(s.q, v.def);
                    if (s.q.parent(v.def)) |parent| {
                        if (s.q.kind(parent) == .trait and s.ts.flags(tk.args[0].term()).has_param) {
                            if (s.pinned == null) s.pinned = try tokens.pinned(s.ts, s.q, s.b.owner);
                            if (s.pinned.?) try tk.pin(s.q, parent);
                        }
                    }
                    const sig = try s.q.signature(v.def);
                    tk.any = sig.is_async;
                    break :blk sig.sig;
                },
                else => return error.Undecided,
            };
            const terms = s.ts.items(s.ts.get(sig).sig.tys);
            var parts: [32]tokens.Part = undefined;
            var result: tokens.Part = undefined;
            // A closure call can pass its arguments in one tuple, and what it
            // captured is in no type.
            const plain = !closure and terms.len == args.len + 1;
            if (plain) {
                for (terms[0..args.len], parts[0..args.len]) |term, *part| part.* = try tk.part(term.term());
                result = try tk.part(terms[args.len].term());
                tk.close();
            } else {
                @memset(parts[0..args.len], .{ .outer = 1, .inner = 1 });
                result = .{ .outer = 1, .inner = 1 };
                tk.edges[0] = 1;
                if (closure) parts[0].outer = 0;
            }
            if (tk.any) result = .{ .outer = std.math.maxInt(u64), .inner = std.math.maxInt(u64) };
            const returns = try s.shapes.holds(try s.shapes.place(dest));
            const to = s.value(dest);
            const static = tk.static();
            for (args, 0..) |op, i| {
                if (op == .constant or !try s.shapes.holds(types[i])) continue;
                const from = s.value(if (op == .copy) op.copy else op.move);
                // The very same declared type passes through unchanged.
                const same = plain and !tk.any and terms[i].term() == terms[args.len].term() and s.ts.tag(terms[i].term()) == .param;
                inline for (.{ "outer", "inner" }) |side| {
                    const source = @field(from, side);
                    const reach = tk.reach(@field(parts[i], side));
                    const all = tk.any and @field(parts[i], side) != 0;
                    // An associated type of arguments without loans has none.
                    const fixed = plain and @field(parts[i], side) == 0 and s.ts.flags(terms[i].term()).has_alias;
                    if (fixed or reach & static != 0) try s.kept.append(s.a, source);
                    if (returns) {
                        if (same) {
                            try s.include(source, @field(to, side));
                        } else {
                            if (all or reach & result.outer != 0) try s.include(source, to.outer);
                            if (all or reach & result.inner != 0) {
                                try s.include(source, to.inner);
                                if (!try s.shapes.readonly(types[i])) try s.include(to.inner, from.inner);
                            }
                        }
                    }
                    for (args, 0..) |other, j| {
                        if (other == .constant) continue;
                        // Only a reference can be stored below itself.
                        if (i == j and (!plain or s.ts.tag(terms[i].term()) != .ref)) continue;
                        if (reach & parts[j].inner == 0 or try s.shapes.readonly(types[j])) continue;
                        const target = s.value(if (other == .copy) other.copy else other.move).inner;
                        if (source == target) continue;
                        try s.include(source, target);
                        try s.stores.append(s.a, source);
                    }
                }
            }
        }

        fn edge(s: *S, to: g.Block) !void {
            const block = &s.blocks[@backingInt(to)];
            try s.edges.append(s.a, .{ .to = s.current, .next = block.pred });
            block.pred = @intCast(s.edges.items.len - 1);
            if (!block.seen) {
                block.seen = true;
                try s.work.append(s.a, @backingInt(to));
            }
        }
        fn unwind(s: *S, u: g.Unwind) !void {
            if (u == .cleanup) try s.edge(u.cleanup);
        }

        fn collect(s: *S, block: g.BlockInfo) !void {
            const r = block.statements;
            for (s.b.statements[r.start..][0..r.len]) |st| switch (st) {
                .assign => |v| try s.assign(v.place, v.value),
                .storage_live => |l| try s.event(l, .live),
                .storage_dead => |l| try s.event(l, .dead),
                .assume => |op| try s.read(op),
                .fake_read => |f| try s.touch(f.place, .read),
                .set_discriminant => |v| try s.touch(v.place, .write),
                .copy_nonoverlapping => |v| {
                    try s.read(v.from);
                    try s.read(v.to);
                    try s.read(v.count);
                },
                .ascribe, .mention => {},
            };
            switch (block.terminator) {
                .goto => |to| try s.edge(to),
                .switch_int => |v| {
                    try s.read(v.value);
                    for (s.b.targets[v.targets.start..][0..v.targets.len]) |to| try s.edge(to.block);
                    if (v.otherwise) |to| try s.edge(to);
                },
                .assert => |v| {
                    try s.read(v.cond);
                    try s.edge(v.target);
                    try s.unwind(v.unwind);
                },
                .call => |v| {
                    try s.call(v.callee, s.b.operands[v.args.start..][0..v.args.len], v.dest);
                    try s.touch(v.dest, .write);
                    if (v.target) |to| try s.edge(to);
                    try s.unwind(v.unwind);
                },
                .drop => |v| {
                    try s.touch(v.place, .move);
                    // Neither side holds a loan: `teardown.zig` refuses the rest.
                    if (v.with) |w| if (w == .call) try s.touch(w.call.context, if (w.call.by) |kind| (if (kind == .mutable) .exclusive else .shared) else .read);
                    try s.edge(v.target);
                    try s.unwind(v.unwind);
                },
                .false_edge => |v| {
                    try s.edge(v.real);
                    try s.edge(v.imaginary);
                },
                .false_unwind => |v| {
                    try s.edge(v.real);
                    try s.unwind(v.unwind);
                },
                .return_ => {
                    // What a caller can reach through an argument stays in use.
                    for (1..s.b.args + 1) |i| {
                        const l: g.Local = @fromBackingInt(@as(u32, @intCast(i)));
                        if (s.holds[i] and !try s.shapes.readonly(s.shapes.local(l))) try s.event(l, .use);
                    }
                    try s.event(.ret, .returned);
                },
                .unwind_resume, .unwind_terminate, .unreachable_ => {},
                // The transform stores live loans in the coroutine itself.
                .yield, .tail_call, .asm_ => return error.Undecided,
            }
        }

        fn set(s: *S, n: Node) []u64 {
            return s.sets[@as(usize, n) * s.width ..][0..s.width];
        }
        fn escapes(s: *S, n: Node) bool {
            for (s.set(n), 0..) |word, i| {
                var w = word;
                while (w != 0) : (w &= w - 1) if (!s.loans.items[64 * i + @ctz(w)].through) return true;
            }
            return false;
        }

        fn solve(s: *S) !void {
            s.width = (s.loans.items.len + 63) / 64;
            const size = try std.math.mul(usize, s.width, s.heads.items.len);
            // One loan per word of a large body: refuse before it turns quadratic.
            if (size > 1 << 23) return error.GapLoanCount;
            s.sets = try s.a.alloc(u64, size);
            @memset(s.sets, 0);
            const queued = try s.a.alloc(bool, s.heads.items.len);
            @memset(queued, false);
            for (s.origin.items, 0..) |n, i| {
                s.set(n)[i / 64] |= @as(u64, 1) << @truncate(i);
                if (!queued[n]) try s.work.append(s.a, n);
                queued[n] = true;
            }
            while (s.work.pop()) |n| {
                queued[n] = false;
                const from = s.set(n);
                var next = s.heads.items[n];
                while (next != none) {
                    const link = s.flows.items[next];
                    next = link.next;
                    var changed = false;
                    for (s.set(link.to), from) |*to, word| {
                        changed = changed or word & ~to.* != 0;
                        to.* |= word;
                    }
                    if (changed and !queued[link.to]) {
                        queued[link.to] = true;
                        try s.work.append(s.a, link.to);
                    }
                }
            }
        }

        fn count(c: *Counts, exclusive: bool, reserved: bool, add: bool) void {
            const d: u32 = if (add) 1 else std.math.maxInt(u32);
            c.total +%= d;
            if (reserved) c.reserved +%= d else if (exclusive) c.exclusive +%= d;
        }

        /// Both sides of a local count as one: it is live or it is not.
        fn toggle(s: *S, totals: []Totals, l: u32, add: bool) void {
            for (s.set(2 * l), 0..) |word, i| {
                var w = word;
                while (w != 0) : (w &= w - 1) {
                    const loan = s.loans.items[64 * i + @ctz(w)];
                    const exclusive = loan.kind != .shared and loan.kind != .fake;
                    // Until the temporary is used, a two-phase loan only reads.
                    const reserved = loan.kind == .two_phase and @backingInt(loan.dest) == l;
                    var at = loan.path;
                    var shallow = true;
                    count(&totals[at].exact, exclusive, reserved, add);
                    while (at != none) {
                        count(&totals[at].deep, exclusive, reserved, add);
                        if (shallow) count(&totals[at].shallow, exclusive, reserved, add);
                        if (s.steps.items[at].reference) shallow = false;
                        at = s.steps.items[at].parent;
                    }
                }
            }
        }

        fn overlap(s: *S, totals: []const Totals, at: u32, shallow: bool) Counts {
            var n = if (shallow) totals[at].shallow else totals[at].deep;
            var up = s.steps.items[at].parent;
            while (up != none) : (up = s.steps.items[up].parent) {
                const c = totals[up].exact;
                n.total += c.total;
                n.exclusive += c.exclusive;
                n.reserved += c.reserved;
            }
            return n;
        }

        /// Runs a block backwards. With counters it also checks each access.
        fn replay(s: *S, block: Block, live: []u64, counters: ?[]Totals) bool {
            var i = block.end;
            while (i != block.first) {
                i -= 1;
                const ev = s.events.items[i];
                const l = @backingInt(ev.local);
                const slot = s.slots[l];
                const uses = switch (ev.access) {
                    .write => false,
                    .live, .dead, .activate => false,
                    else => true,
                };
                if (slot != none and (uses or ev.kill)) {
                    const mask = @as(u64, 1) << @truncate(slot);
                    const word = &live[slot / 64];
                    if ((word.* & mask != 0) != uses) {
                        word.* ^= mask;
                        if (counters) |c| s.toggle(c, l, uses);
                    }
                }
                const totals = counters orelse continue;
                if (uses or ev.access == .activate) {
                    const id = s.reserved[l];
                    if (id != none and s.overlap(totals, s.loans.items[id].path, false).total > 1) return false;
                }
                const ok = switch (ev.access) {
                    .use, .activate => true,
                    .returned => !s.escapes(2 * l),
                    .read, .shared => s.overlap(totals, ev.path, false).exclusive == 0,
                    .reserve => blk: {
                        const n = s.overlap(totals, ev.path, false);
                        break :blk n.exclusive + n.reserved == 0;
                    },
                    .exclusive, .move => s.overlap(totals, ev.path, false).total == 0,
                    .write, .live, .dead => s.overlap(totals, ev.path, true).total == 0,
                };
                if (!ok) return false;
            }
            return true;
        }

        fn run(s: *S) !Verdict {
            for (s.b.locals, s.holds) |l, *h| {
                h.* = try s.shapes.holds(l.ty);
                try s.steps.append(s.a, .{ .parent = none });
                _ = try s.node();
                _ = try s.node();
            }
            s.blocks[0].seen = true;
            try s.work.append(s.a, 0);
            while (s.work.pop()) |i| {
                s.current = i;
                s.blocks[i].first = @intCast(s.events.items.len);
                try s.collect(s.b.blocks[i]);
                s.blocks[i].end = @intCast(s.events.items.len);
            }
            if (s.loans.items.len == 0) return .accepted;
            try s.solve();
            for (s.kept.items) |n| for (s.set(n)) |word| {
                if (word != 0) return .stored;
            };
            for (1..s.b.args + 1) |i| if (s.escapes(@intCast(2 * i + 1))) return .stored;
            s.slots = try s.a.alloc(u32, s.b.locals.len);
            s.reserved = try s.a.alloc(u32, s.b.locals.len);
            @memset(s.reserved, none);
            for (s.loans.items, 0..) |loan, i| if (loan.kind == .two_phase) {
                const slot = &s.reserved[@backingInt(loan.dest)];
                if (slot.* != none) return error.Undecided;
                slot.* = @intCast(i);
            };
            var carriers: std.ArrayList(u32) = .empty;
            for (s.slots, 0..) |*slot, i| {
                slot.* = none;
                const l: Node = @intCast(2 * i);
                var some = false;
                for (s.set(l), s.set(l + 1)) |*to, word| {
                    to.* |= word;
                    some = some or to.* != 0;
                }
                if (!some) continue;
                slot.* = @intCast(carriers.items.len);
                try carriers.append(s.a, @intCast(i));
            }
            return s.check(carriers.items);
        }

        fn check(s: *S, carriers: []const u32) !Verdict {
            const failed: Verdict = if (s.storing()) .stored else .conflict;
            const width = (carriers.len + 63) / 64;
            const out = try s.a.alloc(u64, try std.math.mul(usize, width, s.blocks.len));
            @memset(out, 0);
            const live = try s.a.alloc(u64, width);
            for (s.blocks, 0..) |*block, i| if (block.seen) {
                block.queued = true;
                try s.work.append(s.a, @intCast(i));
            };
            while (s.work.pop()) |i| {
                const block = &s.blocks[i];
                block.queued = false;
                @memcpy(live, out[i * width ..][0..width]);
                _ = s.replay(block.*, live, null);
                var next = block.pred;
                while (next != none) {
                    const link = s.edges.items[next];
                    next = link.next;
                    var changed = false;
                    for (out[link.to * width ..][0..width], live) |*to, word| {
                        changed = changed or word & ~to.* != 0;
                        to.* |= word;
                    }
                    if (changed and !s.blocks[link.to].queued) {
                        s.blocks[link.to].queued = true;
                        try s.work.append(s.a, link.to);
                    }
                }
            }
            const totals = try s.a.alloc(Totals, s.steps.items.len);
            @memset(totals, .{});
            for (s.blocks, 0..) |block, i| {
                if (!block.seen) continue;
                @memcpy(live, out[i * width ..][0..width]);
                s.seed(totals, carriers, live, true);
                if (!s.replay(block, live, totals)) return failed;
                s.seed(totals, carriers, live, false);
            }
            return .accepted;
        }
        fn storing(s: *S) bool {
            for (s.stores.items) |n| for (s.set(n)) |word| {
                if (word != 0) return true;
            };
            return false;
        }
        fn seed(s: *S, totals: []Totals, carriers: []const u32, live: []const u64, add: bool) void {
            for (live, 0..) |word, i| {
                var w = word;
                while (w != 0) : (w &= w - 1) s.toggle(totals, carriers[64 * i + @ctz(w)], add);
            }
        }
    };
}

pub fn prove(a: A, ts: ty.Types, q: anytype, b: *const g.Body) !Verdict {
    for (b.statements) |st| {
        if (st == .assign and st.assign.value == .ref) break;
    } else return .accepted;
    const blocks = try a.alloc(Block, b.blocks.len);
    @memset(blocks, .{});
    var s: Analysis(@TypeOf(q)) = .{
        .a = a,
        .ts = ts,
        .q = q,
        .b = b,
        .shapes = .{ .a = a, .ts = ts, .b = b },
        .holds = try a.alloc(bool, b.locals.len),
        .blocks = blocks,
    };
    return s.run() catch |e| if (e == error.Undecided) .conflict else e;
}
