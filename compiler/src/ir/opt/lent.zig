//! A local that is lent to a call now and then stays in registers everywhere else.
//!
//! A parser that writes `read_length(&mut at)` on a rare path has `at` in memory in every turn of its loop, because
//! that one callee needs an address. Here each field of such a local gets a slot of its own. What is lent is still the
//! old slot: the field goes there before the call and comes back behind it. Nobody has the address of the new slot, so `mem2reg`
//! makes values of it.
//!
//! Why the program does the same: all that knows the old slot is this function and callees that keep no address of it
//! (`Attributes.lent`), so between the calls nobody else can read or write it. In front of a call its bytes are what
//! they were, and behind it, on both ways out, the new slot has what the callee left.
//!
//! What an exclusive input points to is the same with one difference: the caller has it when the function ends. A
//! cursor that is moved on in every turn would be read and written there each time. Here its fields are read once at
//! the top and again behind each call that may write them, and a store goes to both places, so the old place always has
//! what the program wrote and every way out finds it there. Nobody else can write there while the function runs,
//! because the input is exclusive, no address of it is kept, and each call that gets one is looked at. To read a field
//! where the program did not is no fault: the type of the input says that so many bytes are there.
//!
//! What a program only writes there is for the callee alone, such as the layout in front of each test of a vector for
//! room. It is written in front of the call then, and nowhere else.
//!
//! It is worth it when the reads and writes outside the calls run more often than the copies. The copies are such reads
//! and writes themselves and just as many, so a second run finds nothing. Stores to an input stay, so they do not
//! count.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const Place = @import("memory_ssa.zig").Place;
const Plan = @import("rewrite.zig");
const cfg = @import("cfg.zig");
const mem2reg = @import("mem2reg.zig");
const room = @import("loop_fields.zig").room;
const frequency = ssa.frequency;
const Allocator = std.mem.Allocator;
const Id = ssa.ValueId;
const NONE = ssa.NONE;
const heap = std.heap;
const mem = std.mem;
const math = std.math;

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
/// `writes`: the callee may write there. `written`: known sub-range of the slot that may be written (`end == 0`: all).
/// `made`: the bytes in which it makes its result, so nobody reads what was there.
const Loan = struct {
    slot: Id,
    call: Id,
    writes: bool,
    written: struct { first: u64 = 0, end: u64 = 0 } = .{},
    made: struct { first: u64 = 0, end: u64 = 0 } = .{},

    fn empties(loan: Loan, field: Field) bool {
        return loan.made.first <= field.offset and @as(u64, field.offset) + field.width <= loan.made.end;
    }

    fn writesField(loan: Loan, field: Field) bool {
        if (!loan.writes) return false;
        if (loan.written.end == 0) return true;
        const f_start: u64 = field.offset;
        const f_end: u64 = f_start + field.width;
        return f_start < loan.written.end and loan.written.first < f_end;
    }
};
/// A field that gets a slot of its own. `read` is one of its loads. `slot` is the local or the input that it is in.
/// `read` is a load of the field, from wherever.
const Field = struct { slot: Id, offset: u32, width: u8, read: ssa.Inst, own: Id = NONE };

const Lent = struct {
    f: *ssa.Function,
    callees: ssa.CalleeFacts,
    a: Allocator,
    uses: std.ArrayListUnmanaged(Use) = .empty,
    loans: std.ArrayListUnmanaged(Loan) = .empty,
    /// Slots of which somebody may keep the address, or that are used in a way that is not looked at here.
    kept: std.DynamicBitSetUnmanaged,
    /// Canonical ValueId for each parameter index so duplicate `.param` instructions share one root identity.
    param_root: [ssa.MAX_PARAMS]Id = @splat(NONE),
    param_room: [ssa.MAX_PARAMS]?u64 = @splat(null),

    fn indexParams(l: *Lent) void {
        const entry_end = l.f.blocks.items[0].inst_end;
        var count: [ssa.MAX_PARAMS]u32 = @splat(0);
        for (l.f.insts.items(.op), l.f.insts.items(.aux), 0..) |op, aux, i| {
            if (op != .param or aux >= ssa.MAX_PARAMS) continue;
            const id: Id = @intCast(i);
            count[aux] += 1;
            // Prefer an entry-block parameter so the canonical root dominates every use and reload.
            if (l.param_root[aux] == NONE or (l.param_root[aux] >= entry_end and i < entry_end)) {
                l.param_root[aux] = id;
            }
            if (room(l.f, id)) |bytes| {
                l.param_room[aux] = if (l.param_room[aux]) |old| @min(old, bytes) else bytes;
            }
        }
        // Multiple parameters without an entry-block root lack a dominating canonical slot: decline promotion.
        for (0..ssa.MAX_PARAMS) |aux| {
            if (count[aux] > 1 and l.param_root[aux] != NONE and l.param_root[aux] >= entry_end) {
                l.kept.set(l.param_root[aux]);
            }
        }
    }

    fn slotSize(l: *const Lent, root: Id) ?u64 {
        const x = l.f.insts.get(root);
        if (x.op == .param and x.aux < ssa.MAX_PARAMS) return l.param_room[x.aux];
        return room(l.f, root);
    }

    fn slotOf(l: *const Lent, v: Id) ?Place {
        const ops = l.f.insts.items(.op);
        switch (ops[v]) {
            .stack_alloc, .param, .add, .sub, .gep, .copy, .reinterpret => {},
            else => return null,
        }
        var place = Place.of(l.f, v, true);
        if (ops[place.from] == .param) {
            const aux = l.f.insts.items(.aux)[place.from];
            if (aux >= ssa.MAX_PARAMS or l.param_root[aux] == NONE) return null;
            place.from = l.param_root[aux];
        }
        return if (l.slotSize(place.from) != null) place else null;
    }

    /// The program reads it after this function.
    fn outlives(l: *const Lent, slot: Id) bool {
        return l.f.insts.items(.op)[slot] == .param;
    }

    /// Every use of every slot, in one walk.
    fn find(l: *Lent) !void {
        const f = l.f;
        const ops = f.insts.items(.op);
        for (ops, 0..) |op, i| {
            const at: Id = @intCast(i);
            const width = op.accessWidth();
            const base = f.insts.items(.lhs)[i];
            if (width != 0) {
                if (l.slotOf(base)) |place| {
                    const offset = place.at +% if (op.isStore()) f.insts.items(.aux)[i] else f.insts.items(.rhs)[i];
                    const size = l.slotSize(place.from).?;
                    if (place.known and offset <= size and width <= size - offset) {
                        try l.uses.append(l.a, .{
                            .slot = place.from,
                            .offset = @intCast(offset),
                            .width = width,
                            .at = at,
                        });
                    } else l.kept.set(place.from);
                }
            }
            var inputs = f.operands(i);
            var k: usize = 0;
            while (inputs.next()) |input| : (k += 1) {
                const place = l.slotOf(input.value) orelse continue;
                if (width != 0 and k == 0) continue;
                if (place.known and derived: {
                    const onward = if (op == .add or op == .sub or op == .gep or op == .copy or op == .reinterpret)
                        l.slotOf(at)
                    else
                        null;
                    break :derived onward != null and onward.?.known and onward.?.from == place.from;
                }) continue;
                if (op == .call and l.borrows(at, k)) {
                    const target = f.insts.items(.aux)[at];
                    const does = l.callees[target];
                    var loan: Loan = .{
                        .slot = place.from,
                        .call = at,
                        .writes = !ssa.Attributes.takes(l.callees, .unwritten, f, at, k),
                    };
                    // Where the call may unwind, the way out of it could still look at what was there.
                    if (k == 0 and !f.unwinds(at) and place.known) {
                        if (does.made != 0) {
                            if (math.add(u64, place.at, does.made)) |made_end| {
                                loan.made = .{ .first = place.at, .end = made_end };
                            } else |_| {}
                        }
                        if (loan.writes and !f.insts.items(.ty)[at].isPair() and
                            does.writes_only_arg0 and does.written_end > does.written_first)
                        {
                            // Translate callee offset using wrapping arithmetic; if the interval wraps u64,
                            // discard the narrow range and reload all fields conservatively.
                            const first = place.at +% does.written_first;
                            const span: u64 = does.written_end - does.written_first;
                            if (math.add(u64, first, span)) |end| {
                                loan.written = .{ .first = first, .end = end };
                            } else |_| {}
                        }
                    }
                    try l.lend(loan);
                    continue;
                }
                l.kept.set(place.from);
            }
        }
    }

    /// One loan for each slot that a call gets, in the order of the calls.
    fn lend(l: *Lent, loan: Loan) !void {
        var k = l.loans.items.len;
        while (k != 0 and l.loans.items[k - 1].call == loan.call) {
            k -= 1;
            if (l.loans.items[k].slot != loan.slot) continue;
            l.loans.items[k].writes = l.loans.items[k].writes or loan.writes;
            l.loans.items[k].written = .{};
            l.loans.items[k].made = .{};
            return;
        }
        try l.loans.append(l.a, loan);
    }

    /// Whether the callee keeps no address that it gets as argument `k` of the call, and the copies have a place.
    fn borrows(l: *const Lent, call: Id, k: usize) bool {
        const f = l.f;
        const target = f.insts.items(.aux)[call];
        if (target >= l.callees.len) return false;
        if (f.unwinds(call)) {
            const end = f.insts.get(call + 1);
            if (end.rhs == end.aux or f.predsOf(end.rhs).len != 1) return false;
        }
        return ssa.Attributes.takes(l.callees, .lent, f, call, k);
    }
};

/// Bits of one kind that `mem2reg` takes as one value: all loads alike, and stores of what they give back. Without a
/// load it is what the program stores for a callee.
fn alike(f: *const ssa.Function, uses: []const Use) ?ssa.Inst {
    var read: ?ssa.Inst = null;
    var stored: ssa.IrType = .void;
    for (uses) |use| {
        const x = f.insts.get(use.at);
        const ty = if (x.op.isStore()) f.insts.items(.ty)[x.rhs] else x.ty;
        if (ty == .i1 or ty.isFloat() or ty.isVector() or ty.isPair() or ty.byteWidth() != 8) return null;
        if (x.op.isStore()) stored = ty else if (read == null) read = x;
    }
    return read orelse .{ .op = mem2reg.loadOp(uses[0].width), .ty = if (uses[0].width == 8) stored else .u64 };
}

pub fn run(a: Allocator, f: *ssa.Function, callees: ssa.CalleeFacts, scratch: Allocator) !bool {
    const ops = f.insts.items(.op);
    const locals = callees.len != 0 and
        mem.findScalar(ssa.Op, ops, .stack_alloc) != null and
        mem.findScalar(ssa.Op, ops, .call) != null;
    if (f.param_noalias_mask == 0 and !locals) return false;
    var lent: Lent = .{ .f = f, .callees = callees, .a = scratch, .kept = try .initEmpty(scratch, ops.len) };
    lent.indexParams();
    try lent.find();
    if (lent.uses.items.len == 0) return false;
    const often = try frequency.run(scratch, f, ssa.Attributes, callees, ssa.Attributes.rare);
    const home = try scratch.alloc(ssa.BlockId, ops.len);
    for (f.blocks.items, 0..) |block, b| @memset(home[block.inst_start..block.inst_end], @intCast(b));
    const fields = try choose(scratch, &lent, often, home);
    if (fields.len == 0) return false;
    try rewrite(a, scratch, &lent, fields, home);
    return true;
}

fn choose(a: Allocator, l: *Lent, often: []const u32, home: []const ssa.BlockId) ![]Field {
    const f = l.f;
    var cost: std.array_hash_map.Auto(Id, u64) = .empty;
    for (l.loans.items) |loan| {
        const entry = try cost.getOrPutValue(a, loan.slot, 0);
        const b = home[loan.call];
        if (!l.outlives(loan.slot)) entry.value_ptr.* += often[b];
        if (!loan.writes) continue;
        if (f.unwinds(loan.call)) {
            for (f.insts.get(loan.call + 1).edges()) |to| entry.value_ptr.* += @min(often[b], often[to]);
        } else entry.value_ptr.* += often[b];
    }
    mem.sortUnstable(Use, l.uses.items, {}, Use.before);
    var fields: std.ArrayListUnmanaged(Field) = .empty;
    const uses = l.uses.items;
    var first: usize = 0;
    // The end of all that came before in the same slot. A field that another one overlaps is left alone, and so is
    // that.
    var reach: struct { slot: Id = NONE, end: u32 = 0 } = .{};
    while (first < uses.len) {
        const x = uses[first];
        var end = first + 1;
        const outlives = l.outlives(x.slot);
        while (end < uses.len and uses[end].same(x)) end += 1;
        var gain: u64 = 0;
        for (uses[first..end]) |use| {
            if (!outlives or !f.insts.items(.op)[use.at].isStore()) gain += often[home[use.at]];
        }
        defer first = end;
        const overlaps = (reach.slot == x.slot and x.offset < reach.end) or
            (end < uses.len and uses[end].slot == x.slot and uses[end].offset < x.offset + x.width);
        // The slot is written before the end is computed if both are in one literal.
        const before = if (reach.slot == x.slot) reach.end else 0;
        reach = .{ .slot = x.slot, .end = @max(x.offset + x.width, before) };
        if (overlaps or l.kept.isSet(x.slot)) continue;
        // A local that no call borrows is for `sroa` alone.
        const copies = cost.get(x.slot) orelse if (outlives) 0 else continue;
        if (gain <= copies + if (outlives) often[0] else 0) continue;
        const read = alike(f, uses[first..end]) orelse continue;
        try fields.append(a, .{ .slot = x.slot, .offset = x.offset, .width = x.width, .read = read });
    }
    return fields.items;
}

fn rewrite(a: Allocator, scratch: Allocator, l: *Lent, fields: []Field, home: []const ssa.BlockId) !void {
    const f = l.f;
    // Where the way back from a call meets others the copies need a block of their own.
    for (l.loans.items) |loan| {
        if (!loan.writes or !f.unwinds(loan.call) or for (fields) |field| {
            if (field.slot == loan.slot) break false;
        } else true) continue;
        const end = f.insts.get(loan.call + 1);
        if (f.predsOf(end.aux).len != 1) _ = try cfg.split(a, f, .{ .from = home[loan.call], .to = end.aux });
    }
    const n = f.insts.len;
    var plan: Plan = .{ .a = scratch, .base = n };
    // By instruction: the call whose results have to be read there, and the field that it reads or writes.
    const returned = try scratch.alloc(Id, n);
    @memset(returned, NONE);
    for (l.loans.items) |loan| {
        if (!loan.writes) continue;
        if (f.unwinds(loan.call)) {
            for (f.insts.get(loan.call + 1).edges()) |to| returned[f.bodyOf(to)] = loan.call;
        } else returned[loan.call + 1] = loan.call;
    }
    const field_of = try scratch.alloc(u32, n);
    @memset(field_of, NONE);
    for (l.uses.items) |use| {
        for (fields, 0..) |field, k| {
            if (field.slot == use.slot and field.offset == use.offset and field.width == use.width) {
                field_of[use.at] = @intCast(k);
            }
        }
    }
    // The slots go to the top, before anything that names them.
    const top = f.top();
    for (0..n) |i| {
        const at: Id = @intCast(i);
        const start = plan.code.items.len;
        if (at == top) {
            for (fields) |*field| {
                field.own = try plan.emit(.{ .op = .stack_alloc, .ty = .ptr, .lhs = @max(8, field.width), .rhs = 8 });
            }
        }
        // An input may stand behind the top once other passes have been here.
        for (fields) |field| {
            if (l.outlives(field.slot) and at == @max(top, field.slot + 1)) try fetch(&plan, field);
        }
        if (returned[i] != NONE) try copy(&plan, l, fields, returned[i], .back);
        if (f.insts.items(.op)[i] == .call) try copy(&plan, l, fields, at, .out);
        if (plan.code.items.len != start) try plan.stage(at, .insert);
        if (field_of[i] == NONE) continue;
        var inst = f.insts.get(i);
        if (inst.op.isStore() and l.outlives(fields[field_of[i]].slot)) _ = try plan.emit(inst);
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
        fn order(at: Id, loan: Loan) math.Order {
            return math.order(at, loan.call);
        }
    }.order);
    for (l.loans.items[from..]) |loan| {
        if (loan.call != call) break;
        // What an input points to always has the fields.
        if (if (way == .out) l.outlives(loan.slot) else !loan.writes) continue;
        for (fields) |field| {
            if (field.slot != loan.slot) continue;
            if (way == .out) {
                if (!loan.empties(field)) try move(plan, field, field.own, 0, field.slot, field.offset);
            } else if (loan.writesField(field)) try fetch(plan, field);
        }
    }
}

fn fetch(plan: *Plan, field: Field) !void {
    try move(plan, field, field.slot, field.offset, field.own, 0);
}

fn move(plan: *Plan, field: Field, from: Id, at: u32, to: Id, there: u32) !void {
    var read = field.read;
    read.lhs = from;
    read.rhs = at;
    const word = try plan.emit(read);
    _ = try plan.emit(.{ .op = mem2reg.storeOp(field.width), .ty = .void, .lhs = to, .rhs = word, .aux = there });
}

test "a position that a rare call moves on is a value in the loop, whichever way the call ends" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    // With `.at_once` the normal way back goes to the head of the loop, where the first turn arrives as well.
    for ([_]enum { returns, lands, at_once }{ .returns, .lands, .at_once }) |case| {
        const lands = case != .returns;
        var b = try ssa.SsaBuilder.init(a, "parse", &.{ .ptr, .u64 }, .u64);
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const rare = try b.createBlock();
        const back = if (case == .lands) try b.createBlock() else if (lands) head else rare;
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
        if (case != .at_once) try b.jump(head);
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
        try t.expectEqual(1, mem.countScalar(ssa.Op, ops, .store64));
        try t.expectEqual(@as(usize, 1) + @intFromBool(lands), mem.countScalar(ssa.Op, ops, .load64));
        const top = f.blocks.items[head];
        try t.expectEqual(null, mem.findScalar(ssa.Op, ops[top.inst_start..top.inst_end], .load64));
    }
}

test "what only a rare call reads is stored where that is" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_]bool{ false, true }) |often| {
        var b = try ssa.SsaBuilder.init(a, "push", &.{.u64}, .u64);
        const entry = try b.createBlock();
        const grow = try b.createBlock();
        const exit = try b.createBlock();
        // It has no value on the way past the call, so a constant stands before the parameter.
        try b.declareVar(0, .u64);
        b.switchToBlock(entry);
        const left = try b.param(0);
        const layout = try b.stackAlloc(24, 8);
        try b.store64(layout, left, 0);
        try b.store32(layout, left, 8);
        try b.store8(layout, left, 12);
        try b.branch(left, exit, grow);
        b.switchToBlock(grow);
        _ = try b.call(0, .void, &.{layout});
        try b.writeVar(0, grow, left);
        try b.jump(exit);
        b.switchToBlock(exit);
        if (often) _ = try b.call(0, .void, &.{layout});
        try b.ret(try b.readVar(0, exit));
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var f = try b.finish();
        try t.expectEqual(.const_u64, f.insts.items(.op)[f.blocks.items[entry].inst_start + 1]);
        const facts = [_]ssa.Attributes{.{ .cold = !often, .lent = 1, .unwritten = 1 }};
        try t.expectEqual(!often, try run(a, &f, &facts, a));
        if (often) continue;
        try ssa.validateFunc(a, &f, null);
        try t.expect(!try run(a, &f, &facts, a));
        try t.expect(try @import("sroa.zig").runSroa(a, &f));
        try ssa.validateFunc(a, &f, null);
        for (f.blocks.items, 0..) |block, k| {
            const ops = f.insts.items(.op)[block.inst_start..block.inst_end];
            for ([_]ssa.Op{ .store64, .store32, .store8 }) |op| {
                try t.expectEqual(@intFromBool(k == grow), mem.countScalar(ssa.Op, ops, op));
            }
        }
    }
}

test "what a call makes its result in gets no store before it, what lies behind the result does" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const Case = enum { made, behind, unwinds, twice };
    for (std.enums.values(Case)) |case| {
        // A loop looks at the slot in each turn, and a rare call makes its result there.
        var b = try ssa.SsaBuilder.init(a, "parse", &.{.u64}, .u64);
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const rare = try b.createBlock();
        const back = if (case == .unwinds) try b.createBlock() else rare;
        const pad = if (case == .unwinds) try b.createBlock() else undefined;
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const end = try b.param(0);
        const at = try b.stackAlloc(16, 8);
        try b.store64(at, try b.constU64(0), 8);
        try b.jump(head);
        b.switchToBlock(head);
        try b.branch(try b.cmp(.cmp_ult, try b.load64(at, 8), end), body, exit);
        b.switchToBlock(body);
        const now = try b.load64(at, 8);
        try b.store64(at, try b.add(now, try b.constU64(1)), 8);
        try b.branch(try b.bitAnd(now, try b.constU64(255)), head, rare);
        b.switchToBlock(rare);
        _ = try b.call(0, .void, if (case == .twice) &.{ at, at } else &.{at});
        if (case == .unwinds) {
            try b.unwind(back, pad);
            b.switchToBlock(pad);
            _ = try b.caught(.cleanup);
            try b.ret(try b.load64(at, 8));
            b.switchToBlock(back);
        }
        try b.jump(head);
        b.switchToBlock(exit);
        try b.ret(try b.load64(at, 8));
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var f = try b.finish();
        const facts = [_]ssa.Attributes{.{ .cold = true, .lent = 3, .made = if (case == .behind) 8 else 16 }};
        try t.expect(try run(a, &f, &facts, a));
        try ssa.validateFunc(a, &f, null);
        _ = try @import("sroa.zig").runSroa(a, &f);
        try ssa.validateFunc(a, &f, null);
        try t.expectEqual(@intFromBool(case != .made), mem.countScalar(ssa.Op, f.insts.items(.op), .store64));
    }
}

test "a field behind an exclusive input is read once and again where a call may have written it" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const Case = enum { writes, reads, twice, elsewhere, shared, short, kept, once };
    for (std.enums.values(Case)) |case| {
        // A loop moves the cursor behind the input on, and a rare call gets it as well.
        var b = try ssa.SsaBuilder.init(a, "parse", &.{ .ptr, .ptr, .u64 }, .void);
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const rare = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        // Its end is no end of the fields behind it.
        const other = try b.stackAlloc(64, 8);
        try b.store64(other, try b.constU64(0), 56);
        const cursor = try b.param(0);
        b.insts.items(.rhs)[cursor] = @bitCast(ssa.Borrow{
            .input = 0,
            .alignment = 8,
            .bytes = if (case == .short) 16 else 24,
        });
        const bytes = try b.param(1);
        const end = try b.param(2);
        try b.jump(if (case == .once) rare else head);
        b.switchToBlock(head);
        const now = try b.load64(cursor, 16);
        try b.branch(try b.cmp(.cmp_ult, now, end), body, exit);
        b.switchToBlock(body);
        const byte = try b.load8(try b.add(bytes, now), 0);
        const step = try b.load64(cursor, 8);
        try b.store64(cursor, try b.add(try b.load64(cursor, 16), step), 16);
        try b.branch(byte, head, rare);
        b.switchToBlock(rare);
        // It writes by way of the second address only.
        _ = try b.call(
            0,
            .void,
            &.{ if (case == .elsewhere) bytes else cursor, if (case == .twice) cursor else bytes },
        );
        try b.jump(if (case == .once) exit else head);
        b.switchToBlock(exit);
        try b.ret(null);
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var f = try b.finish();
        f.param_noalias_mask = @intFromBool(case != .shared);
        const facts = [_]ssa.Attributes{.{
            .cold = true,
            .lent = if (case == .kept) 2 else 3,
            .unwritten = if (case == .reads) 3 else if (case == .twice) 1 else 0,
        }};
        const moves = switch (case) {
            .writes, .reads, .twice, .elsewhere => true,
            .shared, .short, .kept, .once => false,
        };
        try t.expectEqual(moves, try run(a, &f, &facts, a));
        if (!moves) continue;
        try ssa.validateFunc(a, &f, null);
        try t.expect(!try run(a, &f, &facts, a));
        try t.expect(try @import("sroa.zig").runSroa(a, &f));
        try ssa.validateFunc(a, &f, null);
        const ops = f.insts.items(.op);
        // Two fields.
        try t.expectEqual(
            2 * (@as(usize, 1) + @intFromBool(case == .writes or case == .twice)),
            mem.countScalar(ssa.Op, ops, .load64),
        );
        // The caller finds it where it was.
        try t.expectEqual(1, mem.countScalar(ssa.Op, ops, .store64));
    }
}

test "lent skips reloading fields outside a callee's written arg0 byte range" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var b = try ssa.SsaBuilder.init(a, "partial_loan", &.{.u64}, .u64);
    const entry = try b.createBlock();
    const head = try b.createBlock();
    const body = try b.createBlock();
    const rare = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const end = try b.param(0);
    const state = try b.stackAlloc(16, 8);
    try b.store64(state, try b.constU64(1), 0);
    try b.store64(state, try b.constU64(0), 8);
    try b.jump(head);
    b.switchToBlock(head);
    try b.branch(try b.cmp(.cmp_ult, try b.load64(state, 8), end), body, exit);
    b.switchToBlock(body);
    const k = try b.load64(state, 0);
    const pos = try b.load64(state, 8);
    try b.store64(state, try b.add(pos, k), 8);
    try b.branch(try b.bitAnd(pos, try b.constU64(63)), head, rare);
    b.switchToBlock(rare);
    _ = try b.call(0, .void, &.{state});
    try b.jump(head);
    b.switchToBlock(exit);
    try b.ret(try b.add(try b.load64(state, 0), try b.load64(state, 8)));
    for (0..b.blocks.items.len) |idx| try b.sealBlock(@intCast(idx));
    var f = try b.finish();
    // Callee borrows arg0 and only writes bytes [8, 16), never [0, 8).
    const facts = [_]ssa.Attributes{.{
        .cold = true,
        .lent = 1,
        .writes_only_arg0 = true,
        .written_first = 8,
        .written_end = 16,
    }};
    try t.expect(try run(a, &f, &facts, a));
    try ssa.validateFunc(a, &f, null);
    try t.expect(try @import("sroa.zig").runSroa(a, &f));
    try ssa.validateFunc(a, &f, null);
    // Only field [8, 16) is reloaded after the call (1 load64 total, not 2!).
    try t.expectEqual(1, mem.countScalar(ssa.Op, f.insts.items(.op), .load64));
}

test "lent handles wrapping negative displacement and duplicate param instructions soundly" {
    const t = std.testing;
    // 1. Negative displacement `sub(s, 8)` + callee writes [8, 16) => actually writes s + [0, 8), MUST reload!
    {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "neg_disp", &.{.u64}, .u64);
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const rare = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const end = try b.param(0);
        const s = try b.stackAlloc(16, 8);
        try b.store64(s, try b.constU64(7), 0);
        const shifted = try b.sub(s, try b.constU64(8));
        try b.writeVar(0, entry, try b.constU64(0));
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        try b.branch(try b.cmp(.cmp_ult, i, end), body, exit);
        b.switchToBlock(body);
        const x = try b.load64(s, 0);
        try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
        try b.branch(x, head, rare);
        b.switchToBlock(rare);
        _ = try b.call(0, .void, &.{shifted});
        try b.jump(head);
        b.switchToBlock(exit);
        try b.ret(try b.load64(s, 0));
        for (0..b.blocks.items.len) |idx| try b.sealBlock(@intCast(idx));
        var f = try b.finish();
        const facts = [_]ssa.Attributes{.{
            .cold = true,
            .lent = 1,
            .writes_only_arg0 = true,
            .written_first = 8,
            .written_end = 16,
        }};
        try t.expect(try run(a, &f, &facts, a));
        try ssa.validateFunc(a, &f, null);
        _ = try @import("sroa.zig").runSroa(a, &f);
        try ssa.validateFunc(a, &f, null);
        // Field [0, 8) WAS written by `(s - 8) + [8, 16)`, so it MUST be reloaded after the call!
        try t.expectEqual(1, mem.countScalar(ssa.Op, f.insts.items(.op), .load64));
    }

    // 2. Duplicate `.param 0` instructions (`p` read in loop, `q` passed to mutating callee): MUST reload `p`!
    {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "dup_param", &.{ .ptr, .u64 }, .u64);
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const rare = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const p = try b.param(0);
        const q = try b.param(0);
        const borrow: u32 = @bitCast(ssa.Borrow{ .input = 0, .exclusive = true, .alignment = 8, .bytes = 8 });
        b.insts.items(.rhs)[p] = borrow;
        b.insts.items(.rhs)[q] = borrow;
        const end = try b.param(1);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        try b.branch(try b.cmp(.cmp_ult, i, end), body, exit);
        b.switchToBlock(body);
        const x = try b.load64(p, 0);
        try b.writeVar(0, body, try b.add(i, try b.constU64(1)));
        try b.branch(x, head, rare);
        b.switchToBlock(rare);
        _ = try b.call(0, .void, &.{q});
        try b.jump(head);
        b.switchToBlock(exit);
        try b.ret(try b.load64(p, 0));
        for (0..b.blocks.items.len) |idx| try b.sealBlock(@intCast(idx));
        var f = try b.finish();
        f.param_noalias_mask = 1;
        const facts = [_]ssa.Attributes{.{ .cold = true, .lent = 1 }};
        try t.expect(try run(a, &f, &facts, a));
        try ssa.validateFunc(a, &f, null);
        _ = try @import("sroa.zig").runSroa(a, &f);
        try ssa.validateFunc(a, &f, null);
        // One initial load at entry + one reload after the call to `q` = 2 loads!
        try t.expectEqual(2, mem.countScalar(ssa.Op, f.insts.items(.op), .load64));
    }

    // 3. Duplicate `.param 0` instructions in non-entry sibling branches: no dominating root, must decline cleanly!
    {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "sibling_param", &.{ .ptr, .u64 }, .u64);
        const entry = try b.createBlock();
        const left = try b.createBlock();
        const right = try b.createBlock();
        b.switchToBlock(entry);
        const cond = try b.param(1);
        try b.branch(cond, left, right);
        b.switchToBlock(left);
        const p = try b.param(0);
        const borrow: u32 = @bitCast(ssa.Borrow{ .input = 0, .exclusive = true, .alignment = 8, .bytes = 8 });
        b.insts.items(.rhs)[p] = borrow;
        try b.ret(try b.load64(p, 0));
        b.switchToBlock(right);
        const q = try b.param(0);
        b.insts.items(.rhs)[q] = borrow;
        const sum = try b.add(try b.load64(q, 0), try b.add(try b.load64(q, 0), try b.load64(q, 0)));
        try b.ret(sum);
        for (0..b.blocks.items.len) |idx| try b.sealBlock(@intCast(idx));
        var f = try b.finish();
        f.param_noalias_mask = 1;
        try t.expect(!try run(a, &f, &.{}, a));
        try ssa.validateFunc(a, &f, null);
    }
}
