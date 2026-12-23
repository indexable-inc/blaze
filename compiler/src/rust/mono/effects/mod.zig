const std = @import("std");
const code = @import("../../code/lower.zig");
const ends = @import("../../code/dispatch.zig");
const g = @import("../../flow/graph.zig");
const row = @import("../../effect.zig");
const graph = @import("graph.zig");
const items = @import("../../items/effects.zig");
const Def = @import("../../ids.zig").Def;
const Sink = struct {
    a: std.mem.Allocator,
    ids: *const code.calls.Instances,
    intrinsics: *const code.calls.intrinsics.Table,
    ts: @import("../../types/ty.zig").Types,
    drops: *const ends.Table,
    vtables: *const @import("../../code/virtual.zig").Registry,
    virtual: std.ArrayList(Def) = .empty,
    edges: std.ArrayList(u32) = .empty,
    jobs: u32,
    bits: row.Row = 0,
    fn of(queue: anytype) Sink {
        return .{ .a = queue.scratch, .ids = &queue.ids, .vtables = &queue.dispatch.vtables, .intrinsics = &queue.dispatch.intrinsics, .ts = queue.ts, .drops = &queue.drops, .jobs = @intCast(queue.jobs.items.len) };
    }
    fn body(self: *Sink, work: anytype) !void {
        try @import("flow.zig").scan(self.a, work.body.?, self);
        const hooks = work.assertions orelse return;
        var it = hooks.valueIterator();
        while (it.next()) |key| {
            const target = self.ids.get(key.*) orelse return error.GapAssertInstance;
            try self.edges.append(self.a, if (target.symbol() != null) self.jobs + target.id else target.id);
        }
    }
    pub fn seed(self: *Sink, e: row.Effect) void {
        self.bits |= row.bit(e);
    }
    pub fn unknown(self: *Sink) void {
        self.bits = row.all;
    }
    pub fn drop(self: *Sink, b: *const g.Body, d: @FieldType(g.Terminator, "drop")) !void {
        switch (try ends.resolve(self.drops, try g.placeType(self.ts, b.locals, b.projections, d.place), d)) {
            .trivial => {},
            .item => |t| try self.call(b, .{ .constant = .{ .ty = t, .value = .zero_sized } }),
        }
    }
    pub fn call(self: *Sink, b: *const g.Body, op: g.Operand) !void {
        const callee = self.ts.get(try g.operandType(self.ts, b.locals, b.projections, op));
        if (callee == .fn_ptr and self.ts.get(callee.fn_ptr.sig).sig.flags.is_pure) {
            // Each target is checked separately. An indirect edge may still close a cycle.
            self.bits |= row.cycle;
            return;
        }
        if (op != .constant) return self.unknown();
        if (self.intrinsics.native(op.constant.ty)) |intrinsic| return switch (intrinsic) {
            .simple => |simple| switch (simple) {
                .rotate_left, .rotate_right, .caller_location, .pointer_distance, .raw_equal, .value_size, .value_alignment, .vtable_size, .vtable_alignment => {},
                .volatile_load, .volatile_store, .unaligned_volatile_load, .unaligned_volatile_store => self.seed(.state),
                .catch_panic => self.unknown(),
                .va_arg, .widen_add_pairs, .byte_sign_mask => error.GapIntrinsicAbi,
            },
            .vector, .reflection => {},
            .atomic, .transfer, .barrier => self.seed(.state),
            .heap, .float => unreachable,
        };
        const target = self.ids.get(op.constant.ty) orelse {
            if (self.vtables.methods.contains(op.constant.ty)) return self.virtual.append(self.a, self.ts.get(op.constant.ty).fn_def.def);
            return self.unknown();
        };
        try self.edges.append(self.a, if (target.symbol() != null) self.jobs + target.id else target.id);
    }
};

/// What the declaration of a function says, the same for each of its instances.
const Declaration = struct { allowed: row.Row, trusted: row.Row, seeds: row.Row = 0 };
pub fn declaration(q: anytype, d: Def, foreign: bool) !Declaration {
    const contract = try items.contract(q, d, foreign);
    var out: Declaration = .{ .allowed = contract.allowed, .trusted = contract.trusted };
    if (q.langOf(d)) |lang| switch (lang) {
        .panic, .panic_fmt, .panic_nounwind, .panic_bounds_check, .panic_misaligned_pointer_dereference, .panic_null_pointer_dereference, .panic_const_add_overflow, .panic_const_sub_overflow, .panic_const_mul_overflow, .panic_const_div_overflow, .panic_const_rem_overflow, .panic_const_neg_overflow, .panic_const_shr_overflow, .panic_const_shl_overflow, .panic_const_div_by_zero, .panic_const_rem_by_zero, .panic_const_async_fn_resumed, .panic_const_async_fn_resumed_panic, .panic_const_gen_fn_none_panic, .panic_cannot_unwind, .panic_in_cleanup, .panic_impl => out.seeds |= row.bit(.panic),
        else => {},
    };
    inline for (.{ .rustc_allocator, .rustc_reallocator, .rustc_allocator_zeroed }) |name| {
        if (@import("../../items/data.zig").hasAttribute(q, d, name)) out.seeds |= row.bit(.alloc);
    }
    return out;
}

const Declarations = @import("../../map.zig").Map(Def, Declaration);
fn lookup(queue: anytype, cache: *Declarations, d: Def, foreign: bool) !Declaration {
    const slot = try cache.getOrPut(queue.scratch, d);
    if (!slot.found_existing) slot.value_ptr.* = try declaration(queue.q, d, foreign);
    return slot.value_ptr.*;
}

/// What the prepared body of job `i` calls and does by itself. An edge past the jobs is a foreign function.
pub fn own(queue: anytype, i: usize) !struct { edges: []const u32, virtual: []const Def, bits: row.Row } {
    var sink = Sink.of(queue);
    try sink.body(queue.workOf(i));
    return .{ .edges = sink.edges.items, .virtual = sink.virtual.items, .bits = sink.bits };
}

pub fn check(queue: anytype) !void {
    const jobs = queue.jobs.items;
    const a = queue.scratch;
    // Foreign functions follow the jobs.
    const n = jobs.len + queue.foreign.items.len;
    const allowed = try a.alloc(row.Row, n);
    var trusted: ?[]row.Row = null;
    const local = try a.alloc(row.Row, n);
    const starts = try a.alloc(usize, n + 1);
    const names = try a.alloc([]const u8, n);
    var sink = Sink.of(queue);
    var declarations: Declarations = .empty;
    for (jobs, 0..) |job, i| {
        starts[i] = sink.edges.items.len;
        sink.bits = 0;
        sink.virtual.clearRetainingCapacity();
        const d = queue.ts.get(job.key).fn_def.def;
        const made = queue.howOf(job);
        queue.out.at = d;
        if (made.bounds != null or made.machine != null or made.shim != null or (if (queue.workOf(i).linked) |l| l.code.?.made else queue.made.contains(job.key))) {
            names[i] = if (made.bounds != null) "<bounds>" else if (made.machine != null) "<assembly>" else if (made.shim != null) "<fn pointer>" else "<closure>";
            allowed[i] = row.all;
        } else {
            names[i] = queue.q.text(queue.q.name(d));
            const said = try lookup(queue, &declarations, d, made.external != null);
            allowed[i] = said.allowed;
            if (said.trusted != 0) {
                if (trusted == null) {
                    trusted = try a.alloc(row.Row, n);
                    @memset(trusted.?, 0);
                }
                trusted.?[i] = said.trusted;
            }
            sink.bits |= said.seeds;
        }
        if (made.forward) |to| {
            if (to) |target| try sink.edges.append(a, queue.ids.get(target).?.id);
        } else if (made.machine != null) {
            sink.unknown();
        } else if (made.external != null) {
            sink.bits |= allowed[i];
        } else if (made.bounds) |target| {
            sink.seed(.panic);
            try sink.edges.append(a, target);
        } else if (made.shim) |target| {
            try sink.edges.append(a, target);
        } else {
            if (queue.workOf(i).linked) |linked| {
                sink.bits |= linked.code.?.effects;
                try sink.virtual.appendSlice(a, linked.code.?.virtual);
                for (linked.code.?.calls) |need| {
                    const p = linked.numbers[need];
                    try sink.edges.append(a, if (p.foreign) sink.jobs + p.number else p.number);
                }
            } else try sink.body(queue.workOf(i));
        }
        // A cached body records the method, never the contract of an old revision.
        for (sink.virtual.items) |method| {
            const said = try lookup(queue, &declarations, method, false);
            sink.bits |= said.allowed;
        }
        local[i] = sink.bits;
    }
    for (queue.foreign.items, jobs.len..) |d, i| {
        queue.out.at = d;
        starts[i] = sink.edges.items.len;
        names[i] = queue.q.text(queue.q.name(d));
        allowed[i] = (try items.contract(queue.q, d, true)).allowed;
        local[i] = allowed[i];
    }
    // Every installed implementation, including methods reached by an upcast,
    // must satisfy the same promise that a call through the object relies on.
    const registry = &queue.dispatch.vtables;
    var tables = registry.tables.valueIterator();
    while (tables.next()) |table| {
        const shape = registry.interfaces.get(table.key.interface) orelse return error.GapVtable;
        for (shape.slots, table.entries) |slot, entry| {
            const method = queue.ts.get(slot).fn_def.def;
            const said = try lookup(queue, &declarations, method, false);
            const target = queue.ids.get(entry) orelse return error.GapInstance;
            allowed[target.id] &= said.allowed;
        }
    }
    starts[n] = sink.edges.items.len;
    const rows = try graph.solve(row.Row, a, starts, sink.edges.items, local, row.cycle, trusted);
    queue.out.effects = rows[0..jobs.len];
    const Group = struct { count: usize = 0, root: u32 = 0 };
    var groups: [@bitSizeOf(row.Row)]Group = @splat(.{});
    var failures: usize = 0;
    var first: u32 = 0;
    for (rows[0..jobs.len], allowed[0..jobs.len], 0..) |actual, limit, i| {
        var forbidden = actual & ~limit;
        if (forbidden == 0) continue;
        if (failures == 0) first = @intCast(i);
        failures += 1;
        while (forbidden != 0) : (forbidden &= forbidden - 1) {
            const group = &groups[@ctz(forbidden)];
            if (group.count == 0) group.root = @intCast(i);
            group.count += 1;
        }
    }
    if (failures == 0) return;
    queue.out.at = queue.ts.get(jobs[first].key).fn_def.def;
    var msg: std.ArrayList(u8) = .empty;
    if (failures == 1) {
        const forbidden = rows[first] & ~allowed[first];
        const mask = if (trusted == null) forbidden else forbidden & (0 -% forbidden);
        const path = try graph.witness(a, starts, sink.edges.items, local, first, mask, trusted);
        const effect: row.Effect = @fromBackingInt(@intCast(@ctz(local[path[path.len - 1]] & mask)));
        try msg.print(queue.a, "Forbidden effect {s} in {s}", .{ row.word(effect), names[first] });
        for (path[1..]) |v| try msg.print(queue.a, " -> {s}", .{names[v]});
    } else {
        try msg.print(queue.a, "Forbidden effects in {d} function instances", .{failures});
        for (groups, 0..) |group, i| {
            if (group.count == 0) continue;
            const effect: row.Effect = @fromBackingInt(@intCast(i));
            const path = try graph.witness(a, starts, sink.edges.items, local, group.root, row.bit(effect), trusted);
            try msg.print(queue.a, "\n    {s} in {d}, including {s}", .{ row.word(effect), group.count, names[group.root] });
            for (path[1..]) |v| try msg.print(queue.a, " -> {s}", .{names[v]});
        }
    }
    queue.out.fault = msg.items;
    return error.EffectViolation;
}
