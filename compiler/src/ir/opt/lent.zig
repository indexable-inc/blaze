//! A local that is lent to a call now and then stays in registers everywhere else.
//!
//! A parser that writes `read_length(&mut at)` on a rare path has `at` in memory in every turn of its loop, because that
//! one callee needs an address. Here each field of such a local gets a slot of its own. What is lent is still the old
//! slot: the field goes there before the call and comes back behind it. Nobody has the address of the new slot, so
//! `mem2reg` makes values of it.
//!
//! Why the program does the same: all that knows the old slot is this function and callees that keep no address of it
//! (`Attributes.lent`), so between the calls nobody else can read or write it. In front of a call its bytes are what they
//! were, and behind it, on both ways out, the new slot has what the callee left.
//!
//! It is worth it when the reads and writes outside the calls run more often than the copies. The copies are such reads
//! and writes themselves and just as many, so a second run finds nothing.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const Place = @import("memory_ssa.zig").Place;
const Plan = @import("rewrite.zig");
const mem2reg = @import("mem2reg.zig");
const frequency = @import("../ssa/frequency.zig");
const Allocator = std.mem.Allocator;
const Id = ssa.ValueId;
const NONE = ssa.NONE;

const Use = struct {
    slot: Id,
    offset: u32,
    width: u8,
    at: Id,

    fn before(_: void, a: Use, b: Use) bool {
        if (a.slot != b.slot) return a.slot < b.slot;
        if (a.offset != b.offset) return a.offset < b.offset;
        if (a.width != b.width) return a.width < b.width;
        return a.at < b.at;
    }
    fn same(a: Use, b: Use) bool {
        return a.slot == b.slot and a.offset == b.offset and a.width == b.width;
    }
};
const Loan = struct { slot: Id, call: Id };
/// A field that gets a slot of its own. `read` is one of its loads.
const Field = struct { slot: Id, offset: u32, width: u8, read: Id, own: Id = NONE };

const Lent = struct {
    f: *ssa.Function,
    callees: ssa.CalleeFacts,
    a: Allocator,
    uses: std.ArrayListUnmanaged(Use) = .empty,
    loans: std.ArrayListUnmanaged(Loan) = .empty,
    /// Slots of which somebody may keep the address, or that are used in a way that is not looked at here.
    kept: std.DynamicBitSetUnmanaged,

    fn slotOf(l: *const Lent, v: Id) ?Place {
        const ops = l.f.insts.items(.op);
        switch (ops[v]) {
            .stack_alloc, .add, .gep, .copy, .reinterpret => {},
            else => return null,
        }
        const place = Place.of(l.f, v, true);
        return if (ops[place.from] == .stack_alloc) place else null;
    }

    /// Every use of every slot, in one walk.
    fn find(l: *Lent) !void {
        const f = l.f;
        const ops = f.insts.items(.op);
        for (ops, 0..) |op, i| {
            const at: Id = @intCast(i);
            const width = op.accessWidth();
            const base = f.insts.items(.lhs)[i];
            if (width != 0) if (l.slotOf(base)) |place| {
                const offset = place.at +% if (op.isStore()) f.insts.items(.aux)[i] else f.insts.items(.rhs)[i];
                const size = f.insts.items(.lhs)[place.from];
                if (place.known and offset <= size and width <= size - offset) {
                    try l.uses.append(l.a, .{ .slot = place.from, .offset = @intCast(offset), .width = width, .at = at });
                } else l.kept.set(place.from);
            };
            var inputs = f.operands(i);
            var k: usize = 0;
            while (inputs.next()) |input| : (k += 1) {
                const place = l.slotOf(input.value) orelse continue;
                if (width != 0 and k == 0) continue;
                if (place.known and derived: {
                    const onward = if (op == .add or op == .gep or op == .copy or op == .reinterpret) l.slotOf(at) else null;
                    break :derived onward != null and onward.?.known and onward.?.from == place.from;
                }) continue;
                if (op == .call and l.borrows(at, k)) {
                    const last = l.loans.getLastOrNull();
                    if (last == null or last.?.call != at or last.?.slot != place.from) try l.loans.append(l.a, .{ .slot = place.from, .call = at });
                    continue;
                }
                l.kept.set(place.from);
            }
        }
    }

    /// Whether the callee keeps no address that it gets as argument `k` of the call, and the copies have a place.
    fn borrows(l: *const Lent, call: Id, k: usize) bool {
        const f = l.f;
        const target = f.insts.items(.aux)[call];
        if (target >= l.callees.len) return false;
        if (f.unwinds(call)) for (f.insts.get(call + 1).edges()) |to| {
            if (f.predsOf(to).len != 1) return false;
        };
        // The first operand of a call with two results is where they go.
        const pair = f.insts.items(.ty)[call].isPair();
        if (pair and k == 0) return true;
        const parameter = k - @intFromBool(pair);
        return parameter < 32 and l.callees[target].lent >> @intCast(parameter) & 1 != 0;
    }

    /// The first instruction behind a call, on the way that `to` names.
    fn behind(l: *const Lent, to: ssa.BlockId) Id {
        const ops = l.f.insts.items(.op);
        var at = l.f.blocks.items[to].inst_start + 1;
        while (ops[at] == .phi or ops[at] == .caught) at += 1;
        return at;
    }
};

/// Bits of one kind that `mem2reg` takes as one value: all loads alike, and stores of what they give back.
fn alike(f: *const ssa.Function, uses: []const Use) ?Id {
    var read: Id = NONE;
    for (uses) |use| {
        const x = f.insts.get(use.at);
        const ty = if (x.op.isStore()) f.insts.items(.ty)[x.rhs] else x.ty;
        if (ty == .i1 or ty.isFloat() or ty.isVector() or ty.isPair() or ty.byteWidth() != 8) return null;
        if (!x.op.isStore() and read == NONE) read = use.at;
    }
    return if (read == NONE) null else read;
}

pub fn run(a: Allocator, f: *ssa.Function, callees: ssa.CalleeFacts, scratch: Allocator) !bool {
    const ops = f.insts.items(.op);
    if (callees.len == 0) return false;
    if (std.mem.findScalar(ssa.Op, ops, .stack_alloc) == null or std.mem.findScalar(ssa.Op, ops, .call) == null) return false;
    var lent: Lent = .{ .f = f, .callees = callees, .a = scratch, .kept = try .initEmpty(scratch, ops.len) };
    try lent.find();
    if (lent.loans.items.len == 0 or lent.uses.items.len == 0) return false;
    const often = try frequency.run(scratch, f, ssa.Attributes, callees, ssa.Attributes.rare);
    const home = try scratch.alloc(ssa.BlockId, ops.len);
    for (f.blocks.items, 0..) |block, b| @memset(home[block.inst_start..block.inst_end], @intCast(b));
    const fields = try choose(scratch, &lent, often, home);
    if (fields.len == 0) return false;
    try rewrite(a, scratch, &lent, fields);
    return true;
}

fn choose(a: Allocator, l: *Lent, often: []const u32, home: []const ssa.BlockId) ![]Field {
    const f = l.f;
    var cost: std.array_hash_map.Auto(Id, u64) = .empty;
    for (l.loans.items) |loan| {
        const entry = try cost.getOrPutValue(a, loan.slot, 0);
        const b = home[loan.call];
        entry.value_ptr.* += often[b];
        if (f.unwinds(loan.call)) {
            for (f.insts.get(loan.call + 1).edges()) |to| entry.value_ptr.* += often[to];
        } else entry.value_ptr.* += often[b];
    }
    std.mem.sortUnstable(Use, l.uses.items, {}, Use.before);
    var fields: std.ArrayListUnmanaged(Field) = .empty;
    const uses = l.uses.items;
    var first: usize = 0;
    // The end of all that came before in the same slot. A field that another one overlaps is left alone, and so is that.
    var reach: struct { slot: Id = NONE, end: u32 = 0 } = .{};
    while (first < uses.len) {
        const x = uses[first];
        var end = first + 1;
        var gain: u64 = often[home[x.at]];
        while (end < uses.len and uses[end].same(x)) : (end += 1) gain += often[home[uses[end].at]];
        defer first = end;
        const overlaps = (reach.slot == x.slot and x.offset < reach.end) or
            (end < uses.len and uses[end].slot == x.slot and uses[end].offset < x.offset + x.width);
        reach = .{ .slot = x.slot, .end = @max(x.offset + x.width, if (reach.slot == x.slot) reach.end else 0) };
        if (overlaps or l.kept.isSet(x.slot)) continue;
        if (gain <= cost.get(x.slot) orelse continue) continue;
        const read = alike(f, uses[first..end]) orelse continue;
        try fields.append(a, .{ .slot = x.slot, .offset = x.offset, .width = x.width, .read = read });
    }
    return fields.items;
}

fn rewrite(a: Allocator, scratch: Allocator, l: *Lent, fields: []Field) !void {
    const f = l.f;
    const n = f.insts.len;
    var plan: Plan = .{ .a = scratch, .base = n };
    // By instruction: the call whose results have to be read there, and the field that it reads or writes.
    const returned = try scratch.alloc(Id, n);
    @memset(returned, NONE);
    for (l.loans.items) |loan| {
        if (f.unwinds(loan.call)) {
            for (f.insts.get(loan.call + 1).edges()) |to| returned[l.behind(to)] = loan.call;
        } else returned[loan.call + 1] = loan.call;
    }
    const field_of = try scratch.alloc(u32, n);
    @memset(field_of, NONE);
    for (l.uses.items) |use| {
        for (fields, 0..) |field, k| {
            if (field.slot == use.slot and field.offset == use.offset and field.width == use.width) field_of[use.at] = @intCast(k);
        }
    }
    // The slots go to the top, before anything that names them.
    var top = f.blocks.items[0].inst_start + 1;
    while (f.insts.items(.op)[top] == .param) top += 1;
    for (0..n) |i| {
        const at: Id = @intCast(i);
        const start = plan.code.items.len;
        if (at == top) for (fields) |*field| {
            field.own = try plan.emit(.{ .op = .stack_alloc, .ty = .ptr, .lhs = @max(8, field.width), .rhs = 8 });
        };
        if (returned[i] != NONE) try copy(&plan, l, fields, returned[i], .back);
        if (f.insts.items(.op)[i] == .call) try copy(&plan, l, fields, at, .out);
        if (plan.code.items.len != start) try plan.stage(at, .insert);
        if (field_of[i] == NONE) continue;
        var inst = f.insts.get(i);
        inst.lhs = fields[field_of[i]].own;
        if (inst.op.isStore()) inst.aux = 0 else inst.rhs = 0;
        _ = try plan.emit(inst);
        try plan.stage(at, .replace);
    }
    _ = try plan.commit(a, f);
}

/// The fields of what a call borrows, `out` to where it looks for them or `back` from there.
fn copy(plan: *Plan, l: *const Lent, fields: []const Field, call: Id, way: enum { out, back }) !void {
    const from = std.sort.lowerBound(Loan, l.loans.items, call, struct {
        fn order(at: Id, loan: Loan) std.math.Order {
            return std.math.order(at, loan.call);
        }
    }.order);
    for (l.loans.items[from..], from..) |loan, k| {
        if (loan.call != call) break;
        // One slot may be lent twice in a call.
        for (l.loans.items[from..k]) |other| {
            if (other.slot == loan.slot) break;
        } else for (fields) |field| {
            if (field.slot != loan.slot) continue;
            var read = l.f.insts.get(field.read);
            read.lhs = if (way == .out) field.own else field.slot;
            read.rhs = if (way == .out) 0 else field.offset;
            const word = try plan.emit(read);
            _ = try plan.emit(.{
                .op = mem2reg.storeOp(field.width),
                .ty = .void,
                .lhs = if (way == .out) field.slot else field.own,
                .rhs = word,
                .aux = if (way == .out) field.offset else 0,
            });
        }
    }
}

test "a position that a rare call moves on is a value in the loop, whichever way the call ends" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_]bool{ false, true }) |lands| {
        var b = try ssa.SsaBuilder.init(a, "parse", &.{ .ptr, .u64 }, .u64);
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const rare = try b.createBlock();
        const back = if (lands) try b.createBlock() else rare;
        const pad = if (lands) try b.createBlock() else undefined;
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const bytes = try b.param(0);
        const end = try b.param(1);
        const at = try b.stackAlloc(8, 8);
        try b.store64(at, try b.constU64(0), 0);
        try b.jump(head);
        b.switchToBlock(head);
        try b.branch(try b.cmp(.cmp_ult, try b.load64(at, 0), end), body, exit);
        b.switchToBlock(body);
        const now = try b.load64(at, 0);
        const byte = try b.load8(try b.add(bytes, now), 0);
        try b.store64(at, try b.add(now, try b.constU64(1)), 0);
        try b.branch(byte, head, rare);
        b.switchToBlock(rare);
        _ = try b.call(0, .void, &.{at});
        if (lands) {
            try b.unwind(back, pad);
            b.switchToBlock(pad);
            _ = try b.caught(.cleanup);
            try b.ret(try b.load64(at, 0));
            b.switchToBlock(back);
        }
        try b.jump(head);
        b.switchToBlock(exit);
        try b.ret(try b.load64(at, 0));
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var f = try b.finish();
        // Without the promise of the callee nothing moves.
        try t.expect(!try run(a, &f, &.{.{ .cold = true }}, a));
        const facts = [_]ssa.Attributes{.{ .cold = true, .lent = 1 }};
        try t.expect(try run(a, &f, &facts, a));
        try ssa.validateFunc(a, &f, null);
        try t.expect(!try run(a, &f, &facts, a));
        try t.expect(try @import("sroa.zig").runSroa(a, &f));
        try ssa.validateFunc(a, &f, null);
        // One store before the call and one load on each way out of it.
        const ops = f.insts.items(.op);
        try t.expectEqual(1, std.mem.countScalar(ssa.Op, ops, .store64));
        try t.expectEqual(@as(usize, 1) + @intFromBool(lands), std.mem.countScalar(ssa.Op, ops, .load64));
    }
}
