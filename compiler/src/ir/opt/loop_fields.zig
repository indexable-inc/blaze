//! A field that a loop changes in every turn is a value while the loop runs.
//!
//! A hash keeps its state in a struct beside a buffer, and a parser its position in a struct that the caller lent it.
//! The object as a whole has to stay in memory: something writes the buffer at a place that only the running program
//! knows, or the caller reads the position in the end. But most loops do nothing of that kind. Here such a field is
//! read once in front of the loop, and written back on the ways out if the loop writes it. In between it has a slot of
//! its own, of which `mem2reg` makes a value.
//!
//! Why the program does the same: nobody keeps an address of the object (`derived.zig`), so only instructions of this
//! function that use an address made from it can reach its bytes. In the loop those are all known accesses of this
//! field or of bytes beside it. So between the way in and the ways out nobody sees what memory has there. The object is
//! there whether the loop runs or not, because it is a local or the type of an input says so. Writing back what was
//! read changes nothing, and no other thread can have the address. A panic of a callee can leave the function without a
//! way out in its graph, and the caller of an input would find the old bytes. So a loop with such a call writes to
//! none.
//!
//! It is worth it when the accesses in the loop run more often than those around it. No access is left in the loop, so
//! a second run finds nothing.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const derived = @import("derived.zig");
const mem2reg = @import("mem2reg.zig");
const frequency = ssa.frequency;
const cfg = @import("cfg.zig");
const Edge = cfg.Edge;
const Place = @import("memory_ssa.zig").Place;
const Plan = @import("rewrite.zig");
const Bitset = @import("../../fast/bitset.zig").Bitset;
const Allocator = std.mem.Allocator;
const Id = ssa.ValueId;
const Block = ssa.BlockId;
const Mask = derived.Mask;
const NONE = ssa.NONE;
const ArrayListUnmanaged = std.ArrayListUnmanaged;
const mem = std.mem;
const enums = std.enums;
const heap = std.heap;

const Object = struct { at: Id, outlives: bool };
const Use = struct {
    object: u32,
    offset: u32,
    width: u8,
    at: Id,

    fn before(_: void, a: Use, b: Use) bool {
        if (a.object != b.object) return a.object < b.object;
        if (a.offset != b.offset) return a.offset < b.offset;
        if (a.width != b.width) return a.width < b.width;
        return a.at < b.at;
    }

    fn same(a: Use, b: Use) bool {
        return a.object == b.object and a.offset == b.offset and a.width == b.width;
    }
};
/// A field in one loop, with the slot that it has there.
const Field = struct { object: Id, offset: u32, width: u8, ty: ssa.IrType, own: Id = NONE };
/// Where a field is read or written back. `split`: on this edge, which gets a block, instead of at `to`.
const Move = struct { field: u32, edge: Edge, way: enum { back, in }, split: bool, at: Id = NONE };

const Loops = struct {
    f: *ssa.Function,
    a: Allocator,
    tree: ssa.DomInfo,
    often: []const u32,
    home: []Block,
    from: []Mask,
    objects: []const Object,
    /// Objects that can be looked at here.
    ours: Mask,
    /// By block: the objects that it or something behind it uses.
    later: []Mask,
    inside: Bitset,
    members: []Block,
    count: usize = 0,
    exits: ArrayListUnmanaged(Edge) = .empty,
    uses: ArrayListUnmanaged(Use) = .empty,
    fields: ArrayListUnmanaged(Field) = .empty,
    moves: ArrayListUnmanaged(Move) = .empty,
    /// By instruction: the field that it reads or writes.
    field_of: []u32,
    callees: ssa.CalleeFacts,
    module: ?*const ssa.Module,
    /// A call in the loop may leave the function.
    leaves: bool = false,

    /// The blocks of the loop at `h` and its ways out. Null if it is none, or one with more than one way in.
    fn enter(l: *Loops, h: Block) !?Edge {
        for (l.members[0..l.count]) |b| l.inside.clear(b);
        l.members[0] = h;
        l.count = 1;
        l.inside.set(h);
        var in: Block = NONE;
        for (l.f.predsOf(h)) |p| {
            if (l.tree.dominates(h, p)) l.add(p) else if (in != NONE or l.tree.idom[p] == NONE) return null else in = p;
        }
        if (in == NONE or (l.count == 1 and mem.findScalar(Block, l.f.predsOf(h), h) == null)) return null;
        var k: usize = 1;
        while (k < l.count) : (k += 1) {
            for (l.f.predsOf(l.members[k])) |p| {
                if (l.tree.idom[p] != NONE) l.add(p);
            }
        }
        l.exits.clearRetainingCapacity();
        for (l.members[0..l.count]) |b| {
            for (l.f.terminator(b).edges()) |to| {
                if (to != NONE and !l.inside.get(to)) try l.exits.append(l.a, .{ .from = b, .to = to });
            }
        }
        return .{ .from = in, .to = h };
    }

    fn add(l: *Loops, b: Block) void {
        if (l.inside.testAndSet(b)) return;
        l.members[l.count] = b;
        l.count += 1;
    }

    /// The accesses in the loop, without those of objects that are also used in another way there.
    fn find(l: *Loops) !void {
        const ops = l.f.insts.items(.op);
        l.uses.clearRetainingCapacity();
        l.leaves = false;
        var other: Mask = ~l.ours;
        for (l.members[0..l.count]) |b| {
            for (l.f.blocks.items[b].inst_start + 1..l.f.blocks.items[b].inst_end) |i| {
                const op = ops[i];
                l.leaves = l.leaves or switch (op) {
                    .call => !l.f.unwinds(i) and
                        !(l.f.insts.items(.aux)[i] < l.callees.len and l.callees[l.f.insts.items(.aux)[i]].nounwind),
                    .call_indirect => !l.f.unwinds(i) and derived.library(l.module, l.f, i) == null,
                    else => false,
                };
                if (derived.forwards(op) or derived.compares(op)) continue;
                if (!derived.accesses(op)) {
                    var inputs = l.f.operands(i);
                    while (inputs.next()) |input| other |= l.from[input.value];
                    continue;
                }
                const base = l.f.insts.items(.lhs)[i];
                if (l.from[base] == 0 or l.field_of[i] != NONE) continue;
                if (l.placed(i)) |use| try l.uses.append(l.a, use) else other |= l.from[base];
            }
        }
        var kept: usize = 0;
        for (l.uses.items) |use| {
            if (other >> @intCast(use.object) & 1 != 0) continue;
            l.uses.items[kept] = use;
            kept += 1;
        }
        l.uses.shrinkRetainingCapacity(kept);
        mem.sortUnstable(Use, l.uses.items, {}, Use.before);
    }

    fn placed(l: *const Loops, i: usize) ?Use {
        const x = l.f.insts.get(i);
        const mask = l.from[x.lhs];
        const place = Place.of(l.f, x.lhs, true);
        const object: u32 = @ctz(mask);
        if (@popCount(mask) != 1 or !place.known or place.from != l.objects[object].at) return null;
        const offset = place.at +% if (x.op.isStore()) x.aux else x.rhs;
        const size = room(l.f, place.from).?;
        const width = x.op.accessWidth();
        if (offset > size or width > size - offset) return null;
        return .{ .object = object, .offset = @intCast(offset), .width = width, .at = @intCast(i) };
    }

    fn choose(l: *Loops, in: Edge) !void {
        const uses = l.uses.items;
        var first: usize = 0;
        // The end of all that came before in the same object. A field that another one overlaps stays, and so does
        // that.
        var end_before: u32 = 0;
        while (first < uses.len) {
            const x = uses[first];
            var end = first + 1;
            while (end < uses.len and uses[end].same(x)) end += 1;
            if (first == 0 or uses[first - 1].object != x.object) end_before = 0;
            const overlaps = x.offset < end_before or
                (end < uses.len and uses[end].object == x.object and uses[end].offset < x.offset + x.width);
            end_before = @max(end_before, x.offset + x.width);
            if (!overlaps) try l.consider(in, uses[first..end]);
            first = end;
        }
    }

    fn consider(l: *Loops, in: Edge, uses: []const Use) !void {
        const object = l.objects[uses[0].object];
        // An object that is made in the loop is another one in each turn.
        if (!l.tree.dominates(l.home[object.at], in.from)) return;
        const ty = wordOf(l.f, uses) orelse return;
        var gain: u64 = 0;
        var written = false;
        for (uses) |use| {
            gain += l.often[l.home[use.at]];
            written = written or l.f.insts.items(.op)[use.at].isStore();
        }
        if (written and object.outlives and l.leaves) return;
        const mark = l.moves.items.len;
        const field: u32 = @intCast(l.fields.items.len);
        var cost = l.passes(in);
        try l.moves.append(l.a, .{
            .field = field,
            .edge = in,
            .way = .in,
            .split = l.f.terminator(in.from).op != .jump,
        });
        if (written) {
            for (l.exits.items, 0..) |exit, k| {
                if (!object.outlives and l.later[exit.to] >> @intCast(uses[0].object) & 1 == 0) continue;
                const whole = for (l.f.predsOf(exit.to)) |p| {
                    if (!l.inside.get(p)) break false;
                } else true;
                // One place for all edges that end there.
                if (whole and for (l.exits.items[0..k]) |e| {
                    if (e.to == exit.to) break true;
                } else false) continue;
                cost += if (whole) l.often[exit.to] else l.passes(exit);
                try l.moves.append(l.a, .{ .field = field, .edge = exit, .way = .back, .split = !whole });
            }
        }
        const possible = for (l.moves.items[mark..]) |m| {
            if (m.split and !cfg.splits(l.f, m.edge)) break false;
        } else true;
        if (!possible or gain <= cost) return l.moves.shrinkRetainingCapacity(mark);
        try l.fields.append(l.a, .{ .object = object.at, .offset = uses[0].offset, .width = uses[0].width, .ty = ty });
        for (uses) |use| l.field_of[use.at] = field;
    }

    /// At most this often.
    fn passes(l: *const Loops, edge: Edge) u64 {
        return @min(l.often[edge.from], l.often[edge.to]);
    }
};

/// The bytes that are there for this function alone, if `v` is the address of such.
pub fn room(f: *const ssa.Function, v: Id) ?u64 {
    const x = f.insts.get(v);
    if (x.op == .stack_alloc) return x.lhs;
    if (x.op != .param) return null;
    const borrow = f.borrow(v) orelse return null;
    return if (borrow.exclusive and borrow.whole() != 0) borrow.whole() else null;
}

test "a loop carries a whole double even when the loads read bits" {
    const Case = enum { whole, mixed, narrow };
    for (enums.values(Case)) |case| {
        const t = std.testing;
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "bits", &.{ .u64, .u64 }, .u64);
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const input = try b.param(0);
        const count = try b.param(1);
        const data = try b.stackAlloc(32, 8);
        const one = try b.constU64(1);
        try b.store64(data, input, 0);
        try b.store64(try b.gep(data, count, 8), input, 0);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        try b.branch(try b.cmp(.cmp_ult, i, count), body, exit);
        b.switchToBlock(body);
        const old = if (case == .narrow) try b.load32(data, 0) else try b.load64(data, 0);
        const next = try b.bitXor(old, one);
        if (case == .mixed) try b.store64(data, next, 0);
        const floating = try b.reinterpret(next, .f64);
        if (case == .narrow) try b.store32(data, floating, 0) else try b.store64(data, floating, 0);
        try b.writeVar(0, body, try b.add(i, one));
        try b.jump(head);
        b.switchToBlock(exit);
        try b.ret(try b.load64(data, 0));
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var f = try b.finish();
        const m: ssa.Module = .{};
        try t.expectEqual(case == .whole, try run(a, &f, &.{}, &m, a));
        if (case != .whole) continue;
        try ssa.validateFunc(a, &f, null);
        _ = try @import("sroa.zig").runSroa(a, &f);
        try ssa.validateFunc(a, &f, null);
        for (f.insts.items(.op)[f.blocks.items[body].inst_start..f.blocks.items[body].inst_end]) |op| {
            try t.expectEqual(0, op.accessWidth());
        }
        for ([_]u64{ 0x8000000000000000, 0x7ff0000000000102 }) |value| {
            for (0..4) |n| {
                var interp = ssa.Interp.init(a, &m, .{});
                const result = try interp.run(&f, &.{ .{ .word = value }, .{ .word = n } });
                try t.expectEqual(value ^ (n & 1), try result.bits());
            }
        }
    }
}

test "a loop carries a 16-byte vector field in registers and writes it back on exit" {
    const Case = enum { input, overlap };
    for (enums.values(Case)) |case| {
        const t = std.testing;
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var b = try ssa.SsaBuilder.init(a, "vec_field", &.{ .ptr, .u64 }, .u64);
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const given = try b.param(0);
        b.insts.items(.rhs)[given] = @bitCast(ssa.Borrow{
            .input = 0,
            .exclusive = true,
            .alignment = 16,
            .bytes = 16,
        });
        const count = try b.param(1);
        const one = try b.constU64(1);
        const step = try b.v128(.vsplat64, one, NONE);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        try b.branch(try b.cmp(.cmp_ult, i, count), body, exit);
        b.switchToBlock(body);
        const old = try b.load128(.u64x2, given, 0);
        if (case == .overlap) _ = try b.load64(given, 8);
        try b.store128(given, try b.v128(.vadd_u64x2, old, step), 0);
        try b.writeVar(0, body, try b.add(i, one));
        try b.jump(head);
        b.switchToBlock(exit);
        try b.ret(try b.load64(given, 0));
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var f = try b.finish();
        f.param_noalias_mask = 1;
        const m: ssa.Module = .{};
        try t.expectEqual(case == .input, try run(a, &f, &.{}, &m, a));
        if (case != .input) continue;
        try ssa.validateFunc(a, &f, null);
        // Second run is idempotent.
        try t.expect(!try run(a, &f, &.{}, &m, a));
        _ = try @import("sroa.zig").runSroa(a, &f);
        try ssa.validateFunc(a, &f, null);
        for (f.insts.items(.op)[f.blocks.items[body].inst_start..f.blocks.items[body].inst_end]) |op| {
            try t.expectEqual(0, op.accessWidth());
        }
        var interp = ssa.Interp.init(a, &m, .{});
        const buf = try interp.allocate(16, 16);
        try interp.store(.{ .slot = buf }, 0, 16, .{ .packet = .{ 10, 20 } });
        const result = try interp.run(&f, &.{ .{ .slot = buf }, .{ .word = 5 } });
        try t.expectEqual(@as(u64, 15), try result.bits());
        try t.expectEqual([2]u64{ 15, 25 }, (try interp.load(.{ .slot = buf }, 0, 16)).packet);
    }
}

/// The type of a field that is one word or one 16-byte vector for `mem2reg`.
fn wordOf(f: *const ssa.Function, uses: []const Use) ?ssa.IrType {
    var word: ?ssa.IrType = null;
    var stored: ?ssa.IrType = null;
    for (uses) |use| {
        const x = f.insts.get(use.at);
        const ty = if (x.op.isStore()) f.insts.items(.ty)[x.rhs] else x.ty;
        if (use.width == 16) {
            if (!ty.isVector() or ty.byteWidth() != 16) return null;
        } else {
            if (use.width > 8 or ty == .i1 or ty.isVector() or ty.isPair() or ty.byteWidth() != 8) return null;
            if (ty.isFloat() and use.width != 8) return null;
        }
        if (x.op.isStore()) {
            if (stored) |prior| if (!prior.sameRegister(ty)) return null;
            stored = ty;
        }
        if (!x.op.isStore()) word = ty;
    }
    // The write on entry must agree with the others. A read can reinterpret the bits.
    return stored orelse word;
}

pub fn run(
    a: Allocator,
    f: *ssa.Function,
    callees: ssa.CalleeFacts,
    module: ?*const ssa.Module,
    scratch: Allocator,
) !bool {
    if (f.machine != null or f.blocks.items.len < 2) return false;
    var looped = false;
    for (f.blocks.items, 0..) |_, b| {
        for (f.predsOf(@intCast(b))) |p| {
            looped = looped or p >= b;
        }
    }
    if (!looped) return false;
    const n = f.insts.len;
    const from = try scratch.alloc(Mask, n);
    @memset(from, 0);
    const objects = try named(scratch, f, from);
    if (objects.len == 0) return false;
    derived.spread(f, module, from);
    const often = try frequency.run(scratch, f, ssa.Attributes, callees, ssa.Attributes.rare);
    const blocks = f.blocks.items.len;
    var l: Loops = .{
        .f = f,
        .a = scratch,
        .tree = try ssa.computeDominators(scratch, f),
        .often = often,
        .home = try scratch.alloc(Block, n),
        .from = from,
        .objects = objects,
        .ours = ~derived.fate(f, module, callees, from).kept,
        .later = try scratch.alloc(Mask, blocks),
        .inside = try .init(scratch, blocks),
        .members = try scratch.alloc(Block, blocks),
        .field_of = try scratch.alloc(u32, n),
        .callees = callees,
        .module = module,
    };
    @memset(l.field_of, NONE);
    for (f.blocks.items, 0..) |block, b| @memset(l.home[block.inst_start..block.inst_end], @intCast(b));
    l.ours &= usedLater(f, from, l.objects, l.later);
    if (l.ours == 0) return false;
    // Outer loops first: what a whole nest can keep is not read again for each inner one.
    for (l.tree.rpo_order[1..]) |h| {
        const in = try l.enter(h) orelse continue;
        try l.find();
        try l.choose(in);
    }
    if (l.fields.items.len == 0) return false;
    try rewrite(a, &l);
    return true;
}

/// The objects that some store names at a known place, with their bits in `from`.
fn named(a: Allocator, f: *const ssa.Function, from: []Mask) ![]const Object {
    var objects: ArrayListUnmanaged(Object) = .empty;
    for (f.insts.items(.op), 0..) |op, i| {
        if (!derived.accesses(op) or objects.items.len == @bitSizeOf(Mask)) continue;
        const v = Place.of(f, f.insts.items(.lhs)[i], true).from;
        if (from[v] != 0 or room(f, v) == null) continue;
        from[v] = @as(Mask, 1) << @intCast(objects.items.len);
        try objects.append(a, .{ .at = v, .outlives = f.insts.items(.op)[v] == .param });
    }
    return objects.items;
}

/// Fills `later`. Gives the objects that are used in another way than by accesses at known places: any other local is
/// for `sroa` as a whole.
fn usedLater(f: *const ssa.Function, from: []const Mask, objects: []const Object, later: []Mask) Mask {
    const ops = f.insts.items(.op);
    var other: Mask = 0;
    for (objects, 0..) |object, k| {
        if (object.outlives) other |= @as(Mask, 1) << @intCast(k);
    }
    for (f.blocks.items, later) |block, *mask| {
        mask.* = 0;
        for (block.inst_start + 1..block.inst_end) |i| {
            if (derived.forwards(ops[i]) or derived.compares(ops[i])) continue;
            var inputs = f.operands(i);
            while (inputs.next()) |input| mask.* |= from[input.value];
            if (!derived.accesses(ops[i])) {
                inputs = f.operands(i);
                while (inputs.next()) |input| other |= from[input.value];
            } else if (!Place.of(f, f.insts.items(.lhs)[i], true).known) other |= from[f.insts.items(.lhs)[i]];
        }
    }
    var changed = true;
    while (changed) {
        changed = false;
        var b = later.len;
        while (b != 0) {
            b -= 1;
            for (f.terminator(@intCast(b)).edges()) |to| {
                if (to != NONE and later[to] & ~later[b] != 0) {
                    later[b] |= later[to];
                    changed = true;
                }
            }
        }
    }
    return other;
}

fn rewrite(a: Allocator, l: *Loops) !void {
    const f = l.f;
    const n = f.insts.len;
    var made: std.array_hash_map.Auto(Edge, Block) = .empty;
    for (l.moves.items) |*move| {
        if (move.split) {
            const entry = try made.getOrPut(l.a, move.edge);
            if (!entry.found_existing) entry.value_ptr.* = try cfg.split(a, f, move.edge);
            move.at = f.blocks.items[entry.value_ptr.*].inst_end - 1;
        } else if (move.way == .in) {
            move.at = f.blocks.items[move.edge.from].inst_end - 1;
        } else move.at = f.bodyOf(move.edge.to);
    }
    mem.sort(Move, l.moves.items, {}, struct {
        // One loop may end where the next begins, and that one reads what this one leaves.
        fn before(_: void, x: Move, y: Move) bool {
            return if (x.at != y.at) x.at < y.at else x.way == .back and y.way == .in;
        }
    }.before);
    var plan: Plan = .{ .a = l.a, .base = f.insts.len };
    const top = f.top();
    var next: usize = 0;
    for (0..f.insts.len) |i| {
        const at: Id = @intCast(i);
        const start = plan.code.items.len;
        if (at == top) {
            for (l.fields.items) |*field| {
                const size: u32 = if (field.width == 16) 16 else 8;
                field.own = try plan.emit(.{ .op = .stack_alloc, .ty = .ptr, .lhs = size, .rhs = size });
            }
        }
        while (next < l.moves.items.len and l.moves.items[next].at == at) : (next += 1) {
            const move = l.moves.items[next];
            const field = l.fields.items[move.field];
            const back = move.way == .back;
            const word = try plan.emit(.{
                .op = mem2reg.loadOp(field.width),
                .ty = field.ty,
                .lhs = if (back) field.own else field.object,
                .rhs = if (back) 0 else field.offset,
            });
            _ = try plan.emit(.{
                .op = mem2reg.storeOp(field.width),
                .ty = .void,
                .lhs = if (back) field.object else field.own,
                .rhs = word,
                .aux = if (back) field.offset else 0,
            });
        }
        if (plan.code.items.len != start) try plan.stage(at, .insert);
        if (i >= n or l.field_of[i] == NONE) continue;
        var inst = f.insts.get(i);
        inst.lhs = l.fields.items[l.field_of[i]].own;
        if (inst.op.isStore()) inst.aux = 0 else inst.rhs = 0;
        _ = try plan.emit(inst);
        try plan.stage(at, .replace);
    }
    std.debug.assert(next == l.moves.items.len);
    _ = try plan.commit(a, f);
}

test "a field that a loop changes is a value there and in its place behind it, if nobody can look in between" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var module: ssa.Module = .{};
    const memcpy = try module.internExternSym(a, "memcpy");
    const Case = enum {
        local,
        input,
        shared,
        short,
        unread,
        elsewhere,
        both_ways,
        index,
        lent,
        kept,
        stored,
        overlap,
        returned,
        thrown,
        quiet,
        fresh,
    };
    for (enums.values(Case)) |case| {
        errdefer std.debug.print("case {t}\n", .{case});
        // A hash with a buffer at 0 and its state at 36, which takes in the words of `bytes`.
        var b = try ssa.SsaBuilder.init(a, "update", &.{ .ptr, .ptr, .u64 }, .u64);
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const given = try b.param(0);
        b.insts.items(.rhs)[given] = @bitCast(ssa.Borrow{
            .input = 0,
            .alignment = 8,
            .bytes = if (case == .short) 39 else 56,
        });
        const bytes = try b.param(1);
        const count = try b.param(2);
        const one = try b.constU64(1);
        const zero = try b.constU64(0);
        const input = switch (case) {
            .input, .shared, .short, .thrown, .quiet => true,
            else => false,
        };
        const hash = if (input) given else try b.stackAlloc(56, 8);
        try b.store32(hash, one, 36);
        const move = try b.externAddr(memcpy);
        const copied = try b.callIndirect(move, .ptr, &.{ try b.gep(hash, count, 1), bytes, one });
        if (case == .kept) _ = try b.call(1, .void, &.{hash});
        if (case == .stored) try b.store64(bytes, hash, 0);
        try b.writeVar(0, entry, zero);
        if (case == .both_ways) try b.branch(count, head, exit) else try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        try b.branch(try b.cmp(.cmp_ult, i, count), body, exit);
        b.switchToBlock(body);
        const word = try b.load32(try b.gep(bytes, i, 4), 0);
        // Each turn has another object.
        const state = if (case == .fresh) try b.stackAlloc(56, 8) else hash;
        if (case == .fresh) try b.store32(state, one, 36);
        try b.store32(state, try b.add(try b.load32(state, 36), word), 36);
        switch (case) {
            .index => try b.store8(try b.gep(hash, i, 1), word, 0),
            // What `memcpy` gives back is the address that it got.
            .returned => try b.store8(copied, word, 0),
            .lent => _ = try b.call(0, .void, &.{hash}),
            .elsewhere, .kept, .stored, .thrown => _ = try b.call(1, .void, &.{bytes}),
            .quiet => _ = try b.call(2, .void, &.{bytes}),
            .overlap => try b.store64(hash, word, 32),
            else => {},
        }
        try b.writeVar(0, body, try b.add(i, one));
        if (case == .fresh) {
            const out = try b.createBlock();
            try b.branch(word, head, out);
            b.switchToBlock(out);
            _ = try b.callIndirect(move, .ptr, &.{ try b.gep(state, count, 1), bytes, one });
            try b.ret(zero);
        } else try b.jump(head);
        b.switchToBlock(exit);
        try b.ret(if (case == .unread or case == .fresh or input) zero else try b.load32(hash, 36));
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var f = try b.finish();
        f.param_noalias_mask = @intFromBool(input and case != .shared);
        const facts = [_]ssa.Attributes{ .{ .lent = 1 }, .{}, .{ .nounwind = true } };
        const moves = switch (case) {
            .local, .input, .unread, .elsewhere, .both_ways, .quiet => true,
            .shared, .short, .index, .lent, .kept, .stored, .overlap, .returned, .thrown, .fresh => false,
        };
        try t.expectEqual(moves, try run(a, &f, &facts, &module, a));
        if (!moves) continue;
        try ssa.validateFunc(a, &f, null);
        try t.expect(!try run(a, &f, &facts, &module, a));
        _ = try @import("sroa.zig").runSroa(a, &f);
        try ssa.validateFunc(a, &f, null);
        const loop = f.insts.items(.op)[f.blocks.items[body].inst_start..f.blocks.items[body].inst_end];
        try t.expectEqual(1, mem.countScalar(ssa.Op, loop, .load32));
        try t.expectEqual(0, mem.countScalar(ssa.Op, loop, .store32));
        // In front of the loop, and behind it for whoever reads it there.
        try t.expectEqual(
            @as(usize, if (case == .unread) 1 else 2),
            mem.countScalar(ssa.Op, f.insts.items(.op), .store32),
        );
        // The way past the loop has nothing to read or write back, so both edges of the loop get a block.
        try t.expectEqual(@as(usize, if (case == .both_ways) 6 else 4), f.blocks.items.len);
    }
}

test "a loop keeps exclusive struct fields promoted across C-library call_indirect to a disjoint buffer" {
    const t = std.testing;
    const Case = enum {
        memcpy_disjoint,
        memmove_disjoint,
        memset_disjoint,
        memcmp_disjoint,
        memcpy_self,
        unknown_call,
    };
    for (enums.values(Case)) |case| {
        errdefer std.debug.print("case {t}\n", .{case});
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var module: ssa.Module = .{};
        const sym_name: []const u8 = switch (case) {
            .memcpy_disjoint, .memcpy_self => "memcpy",
            .memmove_disjoint => "memmove",
            .memset_disjoint => "memset",
            .memcmp_disjoint => "memcmp",
            .unknown_call => "custom_fn",
        };
        const sym = try module.internExternSym(a, sym_name);

        // `&mut Vec`-shaped struct: offset 0 = buf ptr, offset 16 = len.
        var b = try ssa.SsaBuilder.init(a, "vec_copy_loop", &.{ .ptr, .ptr, .u64 }, .u64);
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const vec = try b.param(0);
        b.insts.items(.rhs)[vec] = @bitCast(ssa.Borrow{
            .input = 0,
            .exclusive = true,
            .alignment = 8,
            .bytes = 24,
        });
        const src = try b.param(1);
        const count = try b.param(2);
        const one = try b.constU64(1);
        const eight = try b.constU64(8);
        const callee = try b.externAddr(sym);
        try b.writeVar(0, entry, try b.constU64(0));
        try b.jump(head);

        b.switchToBlock(head);
        const i = try b.readVar(0, head);
        try b.branch(try b.cmp(.cmp_ult, i, count), body, exit);

        b.switchToBlock(body);
        const buf = try b.load64(vec, 0);
        const len = try b.load64(vec, 16);
        const dst = if (case == .memcpy_self) vec else try b.add(buf, len);
        const arg1 = if (case == .memset_disjoint) try b.constU64(0) else src;
        _ = try b.callIndirect(callee, .void, &.{ dst, arg1, eight });
        try b.store64(vec, try b.add(len, eight), 16);
        try b.writeVar(0, body, try b.add(i, one));
        try b.jump(head);

        b.switchToBlock(exit);
        try b.ret(try b.load64(vec, 16));
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var f = try b.finish();
        f.param_noalias_mask = 1;

        const changed = try run(a, &f, &.{}, &module, a);
        try ssa.validateFunc(a, &f, null);
        if (case == .memcpy_self) {
            try t.expect(!changed);
            continue;
        }
        try t.expect(changed);
        _ = try @import("sroa.zig").runSroa(a, &f);
        try ssa.validateFunc(a, &f, null);
        const body_ops = f.insts.items(.op)[f.blocks.items[body].inst_start..f.blocks.items[body].inst_end];
        if (case == .unknown_call) {
            // Read-only `vec.buf` may still be hoisted, but mutated `vec.len` must stay in memory across unwinding
            // calls.
            try t.expectEqual(@as(usize, 1), mem.countScalar(ssa.Op, body_ops, .load64));
            try t.expectEqual(@as(usize, 1), mem.countScalar(ssa.Op, body_ops, .store64));
        } else {
            try t.expectEqual(@as(usize, 0), mem.countScalar(ssa.Op, body_ops, .load64));
            try t.expectEqual(@as(usize, 0), mem.countScalar(ssa.Op, body_ops, .store64));
        }
    }
}
