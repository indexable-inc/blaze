//! A direct loan is live where a carrier can still be used before being
//! overwritten. Solve backwards, then replay with per-root counters so a
//! conflict test never scans the outstanding loans.
const std = @import("std");
const IdMap = @import("../../map.zig").Map;
const g = @import("../graph.zig");
const Fault = @import("../fault.zig").Fault;
const Origin = @import("../../body/hir.zig").Origin;
const Types = @import("../../types/ty.zig").Types;
const Calls = @import("regions.zig").Calls;
const Ty = @import("../../types/ty.zig").Ty;
const A = std.mem.Allocator;

pub const Loan = struct {
    root: g.Local,
    path: usize,
    indirect: bool,
    kind: g.BorrowKind,
};
const Counts = struct {
    total: usize = 0,
    exclusive: usize = 0,
    reserved: usize = 0,

    fn adjust(c: *Counts, kind: g.BorrowKind, add: bool) void {
        if (add) c.total += 1 else c.total -= 1;
        switch (kind) {
            .mutable, .unique_capture => if (add) {
                c.exclusive += 1;
            } else {
                c.exclusive -= 1;
            },
            .two_phase => if (add) {
                c.reserved += 1;
            } else {
                c.reserved -= 1;
            },
            .shared, .fake => {},
        }
    }
};
const Carrier = struct {
    loan: ?Loan = null,
    captures: ?[]const g.Operand = null,
    origins: u64 = 0,
    slot: usize = 0,
    next: ?usize = null,
    unknown_source: bool = false,
    stored: bool = false,
};
const Link = struct { to: usize, next: ?usize };
const Access = enum { read, move, write, live, dead, shared, unique, mutable, reserve, argument, activate, indirect_write };
const Event = struct { origin: Origin, local: g.Local, access: Access, path: usize, indirect: bool = false, nested_mut: ?bool = null, source: ?usize = null };
const Totals = struct { exact: Counts = .{}, subtree: Counts = .{} };
const Key = struct { prefix: usize, field: u32 };
const Block = struct {
    pred: ?usize = null,
    seen: bool = false,
    queued: bool = false,
    first: usize = 0,
    end: usize = 0,
    out: []u64 = &.{},
};

const Analysis = struct {
    a: A,
    b: *const g.Body,
    ts: ?Types,
    format_elem: ?Ty,
    pin: ?@import("../../ids.zig").Def,
    owned: @import("regions.zig").OwnedResults = .{},
    regions: bool,
    calls: Calls,
    locals: []Carrier,
    blocks: []Block,
    events: std.ArrayList(Event) = .empty,
    edges: std.ArrayList(Link) = .empty,
    aliases: std.ArrayList(Link) = .empty,
    carriers: std.ArrayList(g.Local) = .empty,
    work: std.ArrayList(usize) = .empty,
    paths: IdMap(Key, usize) = .empty,
    parents: std.ArrayList(usize) = .empty,
    mixed: bool = false,
    reaching: @import("origins.zig").State = .{},
    current: usize = 0,
    origin: Origin,

    fn group(s: *Analysis, local: g.Local, fields: []const g.Operand) !void {
        const c = &s.locals[@backingInt(local)];
        if (c.unknown_source or c.loan != null) return error.MixedLoanOrigins;
        if (c.captures) |old| {
            if (old.ptr != fields.ptr or old.len != fields.len) return error.MixedCaptureOrigins;
            return;
        }
        c.captures = fields;
        c.slot = s.carriers.items.len;
        try s.carriers.append(s.a, local);
    }
    fn adjustCarrier(s: *Analysis, totals: []Totals, c: Carrier, add: bool) void {
        if (s.mixed) {
            var set = c.origins;
            while (set != 0) : (set &= set - 1) s.adjust(totals, s.reaching.loans.items[@ctz(set)], add);
            return;
        }
        var fields = c.captures;
        if (c.loan) |l| {
            s.adjust(totals, l, add);
            fields = s.locals[@backingInt(l.root)].captures;
        }
        if (fields) |r| for (r) |op| switch (op) {
            .copy, .move => |p| if (p.path.len == 0) {
                if (s.locals[@backingInt(p.local)].loan) |l| s.adjust(totals, l, add);
            },
            .constant => {},
        };
    }
    fn propagate(s: *Analysis, local: g.Local, loan: Loan) !void {
        const c = &s.locals[@backingInt(local)];
        if (c.unknown_source or c.captures != null) return error.MixedLoanOrigins;
        if (c.loan) |old| {
            if (old.indirect != loan.indirect or old.kind != loan.kind) return error.MixedLoanOrigins;
            if (old.path != loan.path) s.mixed = true;
            return;
        }
        c.loan = loan;
        c.slot = s.carriers.items.len;
        try s.carriers.append(s.a, local);
    }

    fn event(s: *Analysis, local: g.Local, access: Access) !void {
        try s.events.append(s.a, .{ .origin = s.origin, .local = local, .access = access, .path = @backingInt(local) });
    }

    fn nestedMutable(s: *Analysis, p: g.Place) !bool {
        const ts = s.ts orelse return error.ExternalReborrow;
        var ty = s.b.locals[@backingInt(p.local)].ty;
        var mutable = true;
        for (s.b.projection(p)) |step| switch (step) {
            .deref => {
                const value = ts.get(ty);
                if (value != .ref) return error.GapRawReborrow;
                mutable = mutable and value.ref.mutability == .mut;
                ty = value.ref.ty;
            },
            .field => |field| ty = field.ty,
            .index, .constant_index => ty = switch (ts.get(ty)) {
                .array => |v| v.elem,
                .slice => |v| v.elem,
                else => return error.GapIndexBase,
            },
            .downcast => {},
            .subslice => return error.IndexedOrVariantLoan,
        };
        return mutable;
    }

    fn project(s: *Analysis, p: g.Place, access: Access) !Event {
        var e: Event = .{ .origin = s.origin, .local = p.local, .access = access, .path = @backingInt(p.local) };
        for (s.b.projection(p), 0..) |proj, index| switch (proj) {
            .deref => {
                if (s.ts) |ts| if (ts.tag(try g.placeType(ts, s.b.locals, s.b.projections, .{ .local = p.local, .path = .{ .start = p.path.start, .len = @intCast(index) } })) == .adt) continue;
                if (access == .move) return error.MoveThroughReference;
                if (index != 0 and e.nested_mut == null) e.nested_mut = try s.nestedMutable(p);
                e.indirect = true;
                if (access == .write) e.access = .indirect_write;
            },
            .field => |field| {
                const entry = try s.paths.getOrPut(s.a, .{ .prefix = e.path, .field = field.index });
                if (!entry.found_existing) {
                    entry.value_ptr.* = s.locals.len + s.parents.items.len;
                    try s.parents.append(s.a, e.path);
                }
                e.path = entry.value_ptr.*;
            },
            .index => |l| try s.event(l, .read),
            .downcast, .constant_index => {},
            .subslice => return error.IndexedOrVariantLoan,
        };
        return e;
    }

    fn place(s: *Analysis, p: g.Place, access: Access) !void {
        try s.events.append(s.a, try s.project(p, access));
    }

    // Descendant loans count once, ancestors count only their exact loans.
    fn conflicts(s: *Analysis, totals: []Totals, id: usize) Counts {
        var n = totals[id].subtree;
        var path = id;
        while (path >= s.locals.len) {
            path = s.parents.items[path - s.locals.len];
            const v = totals[path].exact;
            n.total += v.total;
            n.exclusive += v.exclusive;
            n.reserved += v.reserved;
        }
        return n;
    }

    fn adjust(s: *Analysis, totals: []Totals, loan: Loan, add: bool) void {
        var path = loan.path;
        totals[path].exact.adjust(loan.kind, add);
        while (true) {
            totals[path].subtree.adjust(loan.kind, add);
            if (path < s.locals.len) break;
            path = s.parents.items[path - s.locals.len];
        }
        // A live reborrow keeps the backing loan alive even after its
        // reference local goes out of storage.
        if (loan.indirect) {
            if (s.locals[@backingInt(loan.root)].loan) |parent| s.adjust(totals, parent, add);
        }
    }

    fn operand(s: *Analysis, op: g.Operand) !void {
        switch (op) {
            .constant => {},
            .copy => |p| try s.place(p, .read),
            .move => |p| try s.place(p, .move),
        }
    }

    fn assign(s: *Analysis, dest: g.Place, value: g.Rvalue) !void {
        const start = s.events.items.len;
        const local = dest.local;
        switch (value) {
            .ref => |r| {
                if (dest.path.len != 0) return error.ProjectedLoan;
                const access: Access = switch (r.kind) {
                    .mutable => .mutable,
                    .shared => .shared,
                    .two_phase => .reserve,
                    .unique_capture => .unique,
                    .fake => return error.GuardLoan,
                };
                const e = try s.project(r.place, access);
                try s.events.append(s.a, e);
                try s.propagate(local, .{ .root = r.place.local, .path = e.path, .indirect = e.indirect, .kind = r.kind });
            },
            .use => |op| {
                switch (op) {
                    .copy, .move => |p| if (p.path.len == 0) {
                        const c = &s.locals[@backingInt(p.local)];
                        if (dest.path.len != 0) c.stored = true else {
                            try s.aliases.append(s.a, .{ .to = @backingInt(local), .next = c.next });
                            c.next = s.aliases.items.len - 1;
                        }
                    },
                    .constant => if (dest.path.len == 0) {
                        s.locals[@backingInt(local)].unknown_source = true;
                    },
                }
                try s.operand(op);
            },
            inline .binary, .unchecked, .checked => |op| {
                try s.operand(op.lhs);
                try s.operand(op.rhs);
            },
            .unary => |op| try s.operand(op.value),
            .discriminant => |p| try s.place(p, .read),
            .size_of, .align_of, .runtime_check => {},
            .aggregate => |ag| {
                const grouped = ag.kind == .closure or (ag.kind == .adt and ag.kind.adt.def == s.pin) or (ag.kind == .array and ag.kind.array == s.format_elem);
                if (grouped) {
                    if (dest.path.len != 0) return error.GapProjectedClosure;
                    try s.group(local, s.b.operands[ag.fields.start..][0..ag.fields.len]);
                }
                for (s.b.operands[ag.fields.start..][0..ag.fields.len]) |op| {
                    switch (op) {
                        .copy, .move => |p| if (p.path.len == 0) {
                            if (!grouped) s.locals[@backingInt(p.local)].stored = true;
                        },
                        .constant => {},
                    }
                    try s.operand(op);
                }
            },
            .cast => |v| switch (v.kind) {
                .unsize, .witness => return s.assign(dest, .{ .use = v.value }),
                .transmute, .dyn_star => return error.IndirectLoan,
                .ptr_to_ptr, .fn_ptr_to_ptr, .expose_address, .with_exposed_provenance, .reify_fn, .unsafe_fn, .closure_fn, .int_to_float, .int_to_int, .float_to_float, .float_to_int => try s.operand(v.value),
            },
            .raw_ref => |v| try s.place(v.place, .read),
            .repeat => |r| {
                switch (r.value) {
                    .copy, .move => |p| s.locals[@backingInt(p.local)].stored = true,
                    .constant => {},
                }
                try s.operand(r.value);
            },
            .thread_local => return error.IndirectLoan,
        }
        try s.place(dest, .write);
        const last = s.events.items.len - 1;
        if (last > start and (value == .ref or value == .use)) s.events.items[last].source = last - 1;
    }

    fn edge(s: *Analysis, target: g.Block) !void {
        const index = @backingInt(target);
        const t = &s.blocks[index];
        try s.edges.append(s.a, .{ .to = s.current, .next = t.pred });
        t.pred = s.edges.items.len - 1;
        if (!t.seen) {
            try s.work.append(s.a, index);
            t.seen = true;
        }
    }

    fn unwind(s: *Analysis, u: g.Unwind) !void {
        if (u == .cleanup) try s.edge(u.cleanup);
    }

    fn collect(s: *Analysis, block: g.BlockInfo) !void {
        const r = block.statements;
        for (s.b.statements[r.start..][0..r.len], s.b.statement_origins[r.start..][0..r.len]) |stmt, origin| {
            s.origin = origin;
            switch (stmt) {
                .assign => |v| try s.assign(v.place, v.value),
                .storage_dead => |l| try s.event(l, .dead),
                .storage_live => |l| try s.event(l, .live),
                .assume => |op| try s.operand(op),
                .mention => {},
                .fake_read => |f| try s.place(f.place, .read),
                .ascribe => {},
                .copy_nonoverlapping, .set_discriminant => return error.IndirectLoan,
            }
        }
        s.origin = block.origin;
        switch (block.terminator) {
            .goto => |t| try s.edge(t),
            .switch_int => |sw| {
                try s.operand(sw.value);
                for (s.b.targets[sw.targets.start..][0..sw.targets.len]) |t| try s.edge(t.block);
                if (sw.otherwise) |t| try s.edge(t);
            },
            .assert => |v| {
                try s.operand(v.cond);
                try s.edge(v.target);
                try s.unwind(v.unwind);
            },
            .call => |v| {
                try s.operand(v.callee);
                const args = s.b.operands[v.args.start..][0..v.args.len];
                if (args.len != 0) switch (args[0]) {
                    .move, .copy => |p| try s.event(p.local, .activate),
                    .constant => {},
                };
                for (args, 0..) |op, index| switch (op) {
                    .move, .copy => |p| {
                        if (p.path.len != 0) return error.ProjectedLoanArgument;
                        if (index != 0) try s.event(p.local, .argument);
                        try s.operand(op);
                    },
                    .constant => {},
                };
                if (v.dest.path.len != 0) return error.ProjectedLoanWrite;
                const ty = s.b.locals[@backingInt(v.dest.local)].ty;
                if (s.calls.get(s.current)) |call| switch (call) {
                    .argument => |op| try s.assign(v.dest, .{ .use = op }),
                    .shared => |ops| {
                        try s.group(v.dest.local, ops);
                        try s.event(v.dest.local, .write);
                    },
                    .permanent => {
                        s.locals[@backingInt(v.dest.local)].unknown_source = true;
                        try s.event(v.dest.local, .write);
                    },
                } else {
                    if (v.target != null and @backingInt(ty) > @backingInt(Ty.unit))
                        try s.owned.require(s.a, s.ts orelse return error.CallResultRegions, ty, 0);
                    try s.event(v.dest.local, .write);
                }
                if (v.target) |t| try s.edge(t);
                try s.unwind(v.unwind);
            },
            .drop => |v| {
                try s.place(v.place, if (v.with == null and v.place.path.len != 0) .write else .move);
                if (v.with) |w| if (w == .call) try s.place(w.call.context, if (w.call.by) |kind| (if (kind == .mutable) .mutable else .shared) else .read);
                try s.edge(v.target);
                try s.unwind(v.unwind);
            },
            .false_edge => |e| {
                try s.edge(e.real);
                try s.edge(e.imaginary);
            },
            .false_unwind => |e| {
                try s.edge(e.real);
                try s.unwind(e.unwind);
            },
            .return_ => try s.event(.ret, .read),
            .unwind_resume, .unwind_terminate, .unreachable_ => {},
            .yield => |y| {
                // A scalar payload cannot itself transport a loan out of the frame.
                const ts = s.ts orelse return error.SuspendedLoan;
                const t = switch (y.value) {
                    .constant => |c| c.ty,
                    .move, .copy => |p| if (p.path.len == 0) s.b.locals[@backingInt(p.local)].ty else return error.GapYieldProjection,
                };
                if (t != Ty.unit and ts.tag(t) != .prim) return error.GapYieldBorrow;
                if (y.resume_arg.path.len != 0) return error.GapResumeProjection;
                try s.operand(y.value);
                try s.event(y.resume_arg.local, .write);
                try s.edge(y.resume_at);
                if (y.on_drop) |to| try s.edge(to);
            },
            .asm_, .tail_call => return error.SuspendedLoan,
        }
    }

    fn resolve(s: *Analysis) !void {
        var index: usize = 0;
        while (index < s.carriers.items.len) : (index += 1) {
            const c = s.locals[@backingInt(s.carriers.items[index])];
            var next = c.next;
            while (next) |i| {
                const link = s.aliases.items[i];
                const to: g.Local = @fromBackingInt(@as(u32, @intCast(link.to)));
                if (c.captures) |r| try s.group(to, r) else try s.propagate(to, c.loan.?);
                next = link.next;
            }
        }
        for (s.locals) |c| {
            if (c.captures) |fields| {
                if (c.stored or c.unknown_source) return error.MixedCaptureOrigins;
                // Only direct loans of the members are counted.
                for (fields) |op| switch (op) {
                    .copy, .move => |p| if (s.locals[@backingInt(p.local)].captures != null) return error.GapNestedCapture,
                    .constant => {},
                };
            }
            if (c.loan) |loan| {
                if (c.unknown_source) return error.MixedLoanOrigins;
                if (c.stored) return error.AggregateLoan;
                const parent = s.locals[@backingInt(loan.root)].loan;
                if (loan.indirect) {
                    var next = parent;
                    for (0..64) |_| {
                        const backing = next orelse break;
                        if (backing.kind == .two_phase) return error.ReservedReborrow;
                        if (!backing.indirect) break;
                        next = s.locals[@backingInt(backing.root)].loan;
                    } else return error.ReborrowDepth;
                } else if (parent != null) return error.NestedLoan;
            }
            var next = c.next;
            while (next) |i| {
                const link = s.aliases.items[i];
                if (c.loan == null and s.locals[link.to].loan != null) return error.MixedLoanOrigins;
                next = link.next;
            }
        }
    }

    fn transfer(s: *Analysis, events: []const Event, bits: []u64, counts: ?[]Totals) !?Fault {
        var i = events.len;
        while (i != 0) {
            i -= 1;
            const ev = events[i];
            const id = @backingInt(ev.local);
            const c = s.locals[id];
            if (c.loan != null or c.captures != null) {
                const add = switch (ev.access) {
                    .write, .live, .dead => false,
                    .read, .move, .mutable, .reserve, .unique, .shared, .argument, .activate, .indirect_write => true,
                };
                const mask = @as(u64, 1) << @as(u6, @truncate(c.slot));
                const word = &bits[c.slot / 64];
                if ((word.* & mask != 0) != add) {
                    word.* ^= mask;
                    if (counts) |cs| s.adjustCarrier(cs, c, add);
                }
            }
            const cs = counts orelse continue;
            if (s.mixed and c.loan != null) s.locals[id].origins = s.reaching.before[s.blocks[s.current].first + i];
            const n = s.conflicts(cs, ev.path);
            const mutable = ev.nested_mut orelse if (ev.indirect) (if (c.loan) |l| l.kind == .mutable else blk: {
                const ts = s.ts orelse return error.ExternalReborrow;
                const t = ts.get(s.b.locals[id].ty);
                if (t != .ref) return error.GapRawReborrow;
                break :blk t.ref.mutability == .mut;
            }) else s.b.locals[id].mutable;
            if (ev.access == .write and id == 0 and c.captures != null) {
                if (!s.regions or s.ts.?.tag(s.b.locals[0].ty) != .ref) return error.GapEscapingClosure;
            }
            const code: ?@FieldType(Fault, "code") = switch (ev.access) {
                .live, .dead => if (c.loan == null and n.total != 0) (if (s.returns(ev.local, bits)) .escape else .dangling) else null,
                .write => if (id == 0 and c.loan != null and (!c.loan.?.indirect or !s.regions)) .escape else if (n.total != 0) .borrowed_assign else null,
                .move => if (n.total != 0) .borrowed_move else null,
                .read => if (n.exclusive != 0) .borrowed_use else null,
                .shared => if (n.exclusive != 0) .conflict else null,
                .unique, .reserve, .mutable => if (!mutable and ev.access != .unique) .borrow_mut else if (n.exclusive + n.reserved != 0) .double_mut else if (ev.access != .reserve and n.total != 0) .conflict else null,
                .activate => if (c.loan) |l| (if (l.kind == .two_phase and s.conflicts(cs, l.path).total > 1) .conflict else null) else null,
                .indirect_write => if (!mutable) .readonly else if (n.total != 0) .borrowed_assign else null,
                .argument => if (c.loan != null and c.loan.?.kind == .two_phase) return error.NonReceiverReservation else null,
            };
            if (code) |v| return .{ .code = v, .origin = ev.origin };
        }
        return null;
    }

    /// Whether the return place still carries a loan of `dying`, itself or through a reborrow.
    fn returns(s: *const Analysis, dying: g.Local, bits: []const u64) bool {
        const ret = s.locals[@backingInt(g.Local.ret)];
        if (ret.loan == null or bits[ret.slot / 64] & @as(u64, 1) << @as(u6, @truncate(ret.slot)) == 0) return false;
        var next = ret.loan;
        for (0..64) |_| {
            const loan = next orelse return false;
            if (!loan.indirect) return loan.root == dying;
            next = s.locals[@backingInt(loan.root)].loan;
        }
        return false;
    }

    fn run(s: *Analysis) !?Fault {
        s.blocks[0].seen = true;
        try s.work.append(s.a, 0);
        while (s.work.pop()) |i| {
            s.current = i;
            const start = s.events.items.len;
            try s.collect(s.b.blocks[i]);
            s.blocks[i].first = start;
            s.blocks[i].end = s.events.items.len;
        }
        try s.resolve();
        if (s.mixed) try s.reaching.solve(s);
        const width = (s.carriers.items.len + 63) / 64;
        const words = try std.math.mul(usize, width, s.blocks.len);
        const sets = try s.a.alloc(u64, words);
        @memset(sets, 0);
        const bits = try s.a.alloc(u64, width);
        for (s.blocks, 0..) |*block, i| {
            if (!block.seen) continue;
            block.out = sets[i * width ..][0..width];
            block.queued = true;
            try s.work.append(s.a, i);
        }
        while (s.work.pop()) |i| {
            const block = &s.blocks[i];
            block.queued = false;
            @memcpy(bits, block.out);
            _ = try s.transfer(s.events.items[block.first..block.end], bits, null);
            var next = block.pred;
            while (next) |j| {
                const link = s.edges.items[j];
                const pred = &s.blocks[link.to];
                var changed = false;
                for (pred.out, bits) |*out, in| {
                    changed = changed or (in & ~out.* != 0);
                    out.* |= in;
                }
                if (changed and !pred.queued) {
                    pred.queued = true;
                    try s.work.append(s.a, link.to);
                }
                next = link.next;
            }
        }
        const counts = try s.a.alloc(Totals, s.locals.len + s.parents.items.len);
        @memset(counts, .{});
        for (s.blocks, 0..) |block, index| {
            if (!block.seen) continue;
            if (s.b.blocks[index].terminator == .yield) {
                for (block.out) |word| if (word != 0) return error.SuspendedLoan;
            }
            s.current = index;
            if (s.mixed) s.reaching.restore(s, index);
            @memcpy(bits, block.out);
            s.seed(bits, counts, true);
            if (try s.transfer(s.events.items[block.first..block.end], bits, counts)) |fault| return fault;
            s.seed(bits, counts, false);
        }
        return null;
    }

    fn seed(s: *Analysis, bits: []const u64, counts: []Totals, add: bool) void {
        for (bits, 0..) |word, i| {
            var w = word;
            while (w != 0) : (w &= w - 1) {
                const local = s.carriers.items[64 * i + @ctz(w)];
                s.adjustCarrier(counts, s.locals[@backingInt(local)], add);
            }
        }
    }
};

pub fn check(a: A, b: *const g.Body, ts: ?Types, regions: bool, calls: Calls, format_elem: ?Ty, pin: ?@import("../../ids.zig").Def) !?Fault {
    for (b.statements) |stmt| {
        if (stmt == .assign and stmt.assign.value == .ref) break;
    } else return null;

    const locals = try a.alloc(Carrier, b.locals.len);
    @memset(locals, .{});
    for (locals[1..][0..b.args]) |*c| c.unknown_source = true;
    const blocks = try a.alloc(Block, b.blocks.len);
    @memset(blocks, .{});
    var s: Analysis = .{ .format_elem = format_elem, .pin = pin, .ts = ts, .regions = regions, .calls = calls, .a = a, .b = b, .blocks = blocks, .locals = locals, .origin = b.blocks[0].origin };
    return s.run();
}
