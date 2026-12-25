//! Jump threading. Where the way into a block decides the branch at its end, that way gets a copy of the block that
//! goes straight on.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const cost = @import("cost.zig");
const repair = @import("repair.zig");
const A = std.mem.Allocator;
const F = ssa.Function;
const Id = ssa.ValueId;
const Block = ssa.BlockId;
const NONE = ssa.NONE;
const ArrayList = std.ArrayList;
const mem = std.mem;

/// Whoever comes from `from` through `over` always leaves to `to`. Without it, the copy asks where to go.
pub const Way = struct { from: Block, over: Block, to: Block };

/// Whether `over` may be copied for one way in. No loop gets a second entry, and nothing is copied that calls. A store
/// may be: each way runs one of the two. Whoever knows the way asks as well what it leaves of the block
/// (`cost.threaded_insts`). A block that names a borrow is copied only `late`: the copy does not name it
/// (`ssa.repeats`), so what is reached through it is not known to be apart from anything any more.
pub fn fits(f: *const F, tree: *const ssa.DomInfo, over: Block, late: bool) bool {
    const info = f.blocks.items[over];
    const end = f.terminator(over);
    if (over == 0 or end.op != .branch or end.rhs == end.aux or end.rhs == over or end.aux == over) return false;
    if (header(f, tree, over)) return false;
    var body: usize = 0;
    for (info.inst_start + 1..info.inst_end - 1) |i| {
        const op = f.insts.items(.op)[i];
        if (ssa.repeats(f.insts.get(i)) or late and op == .copy) continue;
        if (!op.isPureValue() and !op.isLoad() and !op.isStore()) return false;
        body += 1;
    }
    return body <= cost.threaded_most;
}

pub fn header(f: *const F, tree: *const ssa.DomInfo, b: Block) bool {
    for (f.predsOf(b)) |from| {
        // A copy that this run made is a way back only to a header that had one before: `run` takes no other.
        if (from < tree.tin.len and tree.dominates(b, from)) return true;
    }
    return false;
}

/// `all` are in no order. Takes those that do not touch each other, as far as the function may grow. With `late`
/// nothing asks for the shape of a loop any more, so one may get another way back.
pub fn run(a: A, f: *F, tree: *const ssa.DomInfo, all: []Way, late: bool, scratch: A) !bool {
    // The way back to the top of a loop stays until then. When the other ways are gone from its block, the branch there
    // is decided. From outside its loop a way to the top would be one more entry.
    var len: usize = 0;
    for (all) |way| {
        if (way.to == NONE or !header(f, tree, way.to) or late and tree.dominates(way.to, way.over)) {
            all[len] = way;
            len += 1;
        }
    }
    const ways = all[0..len];
    var arena = std.heap.ArenaAllocator.init(scratch);
    defer arena.deinit();
    const s = arena.allocator();
    mem.sort(Way, ways, {}, struct {
        fn less(_: void, x: Way, y: Way) bool {
            if (x.over != y.over) return x.over < y.over;
            return if (x.to != y.to) x.to < y.to else x.from < y.from;
        }
    }.less);
    // A block that is copied is not an end of another way in the same run.
    const Role = enum { none, end, over };
    const roles = try s.alloc(Role, f.blocks.items.len);
    @memset(roles, .none);
    var copies: ArrayList(repair.Copy) = .empty;
    var budget = cost.threadGrowth(f.insts.len);
    const before = f.blocks.items.len;
    var first: usize = 0;
    while (first < ways.len) {
        const over = ways[first].over;
        var last = first;
        while (last < ways.len and ways[last].over == over) last += 1;
        const group = ways[first..last];
        first = last;
        const info = f.blocks.items[over];
        const size = info.inst_end - info.inst_start;
        if (roles[over] != .none or size * 2 > budget) continue;
        const free = free: for (group) |way| {
            if (roles[way.from] == .over) break false;
            for (ends(f, way)) |to| if (to != NONE and roles[to] == .over) break :free false;
        } else true;
        if (!free) continue;
        roles[over] = .over;
        budget -= size * 2;
        var start: usize = 0;
        for (group, 0..) |way, i| {
            roles[way.from] = .end;
            for (ends(f, way)) |to| {
                if (to != NONE) {
                    roles[to] = .end;
                }
            }
            // One copy that still asks would have no answer for the block behind it either.
            if (way.to != NONE and i + 1 != group.len and group[i + 1].to == way.to) continue;
            try copy(a, f, s, group[start .. i + 1], &copies);
            start = i + 1;
        }
    }
    // A block may hold its branch alone and ask what another block computed. Then no value has a second definition.
    if (f.blocks.items.len == before) return false;
    try settle(a, f, &copies, scratch);
    return true;
}

/// The blocks that the copy for `way` goes to.
fn ends(f: *const F, way: Way) [2]Block {
    const end = f.terminator(way.over);
    return if (way.to == NONE) .{ end.rhs, end.aux } else .{ way.to, NONE };
}

/// Copies `over` for `from` alone, with the branch at its end. No way touches a block of another.
pub fn whole(a: A, f: *F, ways: []const Way, scratch: A) !void {
    var arena = std.heap.ArenaAllocator.init(scratch);
    defer arena.deinit();
    var copies: ArrayList(repair.Copy) = .empty;
    for (ways) |way| {
        std.debug.assert(way.to == NONE and f.terminator(way.over).op == .branch);
        try copy(a, f, arena.allocator(), &.{way}, &copies);
    }
    try settle(a, f, &copies, scratch);
}

fn settle(a: A, f: *F, copies: *ArrayList(repair.Copy), scratch: A) !void {
    mem.sort(repair.Copy, copies.items, {}, struct {
        fn less(_: void, x: repair.Copy, y: repair.Copy) bool {
            return if (x.value != y.value) x.value < y.value else x.block < y.block;
        }
    }.less);
    try repair.run(a, f, copies.items, scratch);
}

/// One copy at the end of the function for all of `ways`, which go over one block to one block.
fn copy(a: A, f: *F, s: A, ways: []const Way, copies: *ArrayList(repair.Copy)) !void {
    const over = ways[0].over;
    const to = ways[0].to;
    const new: Block = @intCast(f.blocks.items.len);
    const info = f.blocks.items[over];
    const start: u32 = @intCast(f.insts.len);
    const map = try s.alloc(Id, info.inst_end - info.inst_start);
    try f.insts.append(a, .{ .op = .block, .ty = .void, .aux = new });
    for (info.inst_start + 1..info.inst_end - 1) |i| {
        var x = f.insts.get(i);
        if (x.op == .phi) {
            const at: u32 = @intCast(f.phi_incomings.items.len);
            for (ways) |way| try f.phi_incomings.append(a, .{ .block = way.from, .value = incoming(f, x, way.from) });
            x.lhs = at;
            x.rhs = @intCast(ways.len);
            x.aux = new;
        } else {
            var inputs = x.directOperands();
            while (inputs.next()) |input| {
                if (input.value > info.inst_start and input.value < info.inst_end) {
                    input.setDirect(&x, map[input.value - info.inst_start]);
                }
            }
        }
        if (x.op == .copy and !ssa.repeats(x)) x.rhs = NONE;
        const id: Id = @intCast(f.insts.len);
        map[i - info.inst_start] = id;
        try f.insts.append(a, x);
        try copies.append(s, .{ .value = @intCast(i), .block = new, .copy = id });
    }
    var end = f.terminator(over);
    if (to != NONE) end = .{ .op = .jump, .ty = .void, .aux = to };
    const asked = end.lhs;
    if (to == NONE and asked > info.inst_start and asked < info.inst_end) end.lhs = map[asked - info.inst_start];
    try f.insts.append(a, end);
    // The edges in, the edge out, and what the phis on both ends say of them.
    const preds: u32 = @intCast(f.block_preds.items.len);
    for (ways) |way| {
        try f.block_preds.append(a, way.from);
        retarget(f, way.from, over, new);
        leave(f, over, way.from);
    }
    try f.blocks.append(a, .{
        .inst_start = start,
        .inst_end = @intCast(f.insts.len),
        .preds_start = preds,
        .preds_len = @intCast(ways.len),
    });
    if (to == NONE) try arrive(a, f, end.rhs, over, new, map, info.inst_start);
    try arrive(a, f, end.aux, over, new, map, info.inst_start);
}

pub fn incoming(f: *const F, phi: ssa.Inst, from: Block) Id {
    for (f.phi_incomings.items[phi.lhs..][0..phi.rhs]) |inc| if (inc.block == from) return inc.value;
    unreachable;
}

pub fn retarget(f: *F, from: Block, old: Block, new: Block) void {
    const id = f.blocks.items[from].inst_end - 1;
    var x = f.insts.get(id);
    if (x.op == .jump) {
        std.debug.assert(x.aux == old);
        x.aux = new;
    } else {
        std.debug.assert(x.op == .branch and (x.rhs == old) != (x.aux == old));
        if (x.rhs == old) x.rhs = new else x.aux = new;
    }
    f.insts.set(id, x);
}

/// `b` has no edge from `from` any more.
pub fn leave(f: *F, b: Block, from: Block) void {
    const info = &f.blocks.items[b];
    const preds = f.block_preds.items[info.preds_start..][0..info.preds_len];
    preds[mem.findScalar(Block, preds, from).?] = preds[preds.len - 1];
    info.preds_len -= 1;
    var phi = info.inst_start + 1;
    while (f.insts.items(.op)[phi] == .phi) : (phi += 1) {
        const x = f.insts.get(phi);
        const inputs = f.phi_incomings.items[x.lhs..][0..x.rhs];
        const at = for (inputs, 0..) |input, i| {
            if (input.block == from) break i;
        } else unreachable;
        inputs[at] = inputs[inputs.len - 1];
        f.insts.items(.rhs)[phi] -= 1;
    }
}

/// `b` has an edge from `new`, on which its phis are what they are from `like`, whose copy `new` is. The copies of
/// the values from `base` on are in `map`.
pub fn arrive(a: A, f: *F, b: Block, like: Block, new: Block, map: []const Id, base: Id) !void {
    const info = f.blocks.items[b];
    const preds: u32 = @intCast(f.block_preds.items.len);
    try f.block_preds.ensureUnusedCapacity(a, info.preds_len + 1);
    f.block_preds.appendSliceAssumeCapacity(f.block_preds.items[info.preds_start..][0..info.preds_len]);
    f.block_preds.appendAssumeCapacity(new);
    f.blocks.items[b].preds_start = preds;
    f.blocks.items[b].preds_len += 1;
    var phi = info.inst_start + 1;
    while (f.insts.items(.op)[phi] == .phi) : (phi += 1) {
        const x = f.insts.get(phi);
        const v = incoming(f, x, like);
        const at: u32 = @intCast(f.phi_incomings.items.len);
        try f.phi_incomings.ensureUnusedCapacity(a, x.rhs + 1);
        f.phi_incomings.appendSliceAssumeCapacity(f.phi_incomings.items[x.lhs..][0..x.rhs]);
        const own = v >= base and v - base < map.len;
        f.phi_incomings.appendAssumeCapacity(.{ .block = new, .value = if (own) map[v - base] else v });
        f.insts.items(.lhs)[phi] = at;
        f.insts.items(.rhs)[phi] = x.rhs + 1;
    }
}

test "a tag that two arms make and a third block tests costs no branch" {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "tag", &.{ .u64, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const some = try b.createBlock();
    const none = try b.createBlock();
    const join = try b.createBlock();
    const yes = try b.createBlock();
    const no = try b.createBlock();
    b.switchToBlock(entry);
    const x = try b.param(0);
    const y = try b.param(1);
    try b.branch(try b.cmp(.cmp_ult, x, y), some, none);
    b.switchToBlock(some);
    try b.writeVar(0, some, try b.constU64(1));
    try b.writeVar(1, some, try b.call(0, .u64, &.{x}));
    try b.jump(join);
    b.switchToBlock(none);
    try b.writeVar(0, none, try b.constU64(0));
    try b.writeVar(1, none, try b.call(0, .u64, &.{y}));
    try b.jump(join);
    b.switchToBlock(join);
    const twice = try b.add(try b.readVar(1, join), x);
    try b.branch(try b.cmp(.cmp_eq, try b.readVar(0, join), try b.constU64(1)), yes, no);
    b.switchToBlock(yes);
    try b.ret(try b.mul(twice, y));
    b.switchToBlock(no);
    try b.ret(twice);
    var f = try b.finish();
    defer f.deinit(a);
    try t.expect(try @import("flow.zig").run(a, &f, a, false));
    try ssa.validateFunc(a, &f, null);
    try t.expectEqual(3, f.blocks.items.len);
    try t.expectEqual(null, mem.findScalar(ssa.Op, f.insts.items(.op), .phi));
}

test "a known way back to the top of a loop skips the block between only when the loops are done" {
    const t = std.testing;
    const a = t.allocator;
    for ([_]bool{ false, true }) |late| {
        var b = try ssa.SsaBuilder.init(a, "again", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const head = try b.createBlock();
        const known = try b.createBlock();
        const asked = try b.createBlock();
        const join = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        const x = try b.param(0);
        try b.jump(head);
        b.switchToBlock(head);
        try b.branch(try b.cmp(.cmp_ult, try b.call(0, .u64, &.{x}), x), known, asked);
        b.switchToBlock(known);
        try b.writeVar(0, known, try b.constU64(1));
        try b.jump(join);
        b.switchToBlock(asked);
        try b.writeVar(0, asked, try b.call(0, .u64, &.{x}));
        try b.jump(join);
        b.switchToBlock(join);
        try b.branch(try b.cmp(.cmp_ne, try b.readVar(0, join), try b.constU64(0)), head, exit);
        b.switchToBlock(exit);
        try b.ret(x);
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var f = try b.finish();
        defer f.deinit(a);
        try t.expectEqual(late, try @import("flow.zig").run(a, &f, a, late));
        try ssa.validateFunc(a, &f, null);
        // From the entry, from `join`, and then from `known` as well.
        try t.expectEqual(@as(usize, 2) + @intFromBool(late), f.predsOf(head).len);
    }
}

test "a block that names a borrow is copied late and without the name" {
    const t = std.testing;
    const a = t.allocator;
    for ([_]bool{ false, true }) |late| {
        for ([_]bool{ false, true }) |named| {
            var b = try ssa.SsaBuilder.init(a, "scope", &.{ .ptr, .u64 }, .u64);
            defer b.deinit();
            const entry = try b.createBlock();
            const other = try b.createBlock();
            const join = try b.createBlock();
            const yes = try b.createBlock();
            const no = try b.createBlock();
            b.switchToBlock(entry);
            const p = try b.param(0);
            const x = try b.param(1);
            try b.writeVar(0, entry, try b.constU64(1));
            try b.branch(x, other, join);
            b.switchToBlock(other);
            try b.writeVar(0, other, try b.load64(p, 8));
            try b.jump(join);
            b.switchToBlock(join);
            const tag = try b.readVar(0, join);
            const q = try b.know(p, .{ .nonzero = true });
            const claim: ssa.Borrow = .{ .input = 0, .exclusive = true };
            if (named) {
                b.insts.items(.rhs)[q] = @bitCast(claim);
                b.insts.items(.aux)[q] = 1;
            }
            const word = try b.load64(q, 0);
            try b.branch(tag, yes, no);
            b.switchToBlock(yes);
            try b.ret(word);
            b.switchToBlock(no);
            try b.ret(try b.add(word, x));
            var f = try b.finish();
            defer f.deinit(a);
            var tree = try ssa.computeDominators(a, &f);
            defer tree.deinit(a);
            try t.expectEqual(late or !named, fits(&f, &tree, join, late));
            // The copy has the word, and nothing is said of it.
            try t.expectEqual(late or !named, try @import("flow.zig").run(a, &f, a, late));
            try ssa.validateFunc(a, &f, null);
            var claims: usize = 0;
            for (0..f.insts.len) |i| claims += @intFromBool(ssa.Borrow.decode(f.insts.get(i)) != null);
            try t.expectEqual(@intFromBool(named), claims);
        }
    }
}

test "a search that says found or not to the block behind it asks once a turn" {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "position", &.{ .ptr, .u64 }, .u64);
    defer b.deinit();
    var blocks: [8]Block = undefined;
    for (&blocks) |*x| x.* = try b.createBlock();
    const entry, const top, const body, const found, const other, const join, const next, const out = blocks;
    b.switchToBlock(entry);
    const p = try b.param(0);
    const n = try b.param(1);
    try b.writeVar(0, entry, try b.constU64(0));
    try b.jump(top);
    b.switchToBlock(top);
    const i = try b.readVar(0, top);
    try b.writeVar(1, top, i);
    try b.branch(try b.cmp(.cmp_ult, i, n), body, out);
    b.switchToBlock(body);
    try b.branch(try b.cmp(.cmp_eq, try b.load8(try b.gep(p, i, 1), 0), try b.constU64(7)), found, other);
    for ([_]Block{ found, other }, [_]u64{ 1, 0 }) |arm, tag| {
        b.switchToBlock(arm);
        try b.writeVar(2, arm, try b.constU64(tag));
        try b.jump(join);
    }
    b.switchToBlock(join);
    // The front end says of a flag that it is 0 or 1.
    const flag = try b.know(try b.readVar(2, join), .{ .below = 2 });
    try b.branch(try b.cmp(.cmp_ne, flag, try b.constU64(0)), out, next);
    b.switchToBlock(next);
    try b.writeVar(0, next, try b.add(i, try b.constU64(1)));
    try b.jump(top);
    b.switchToBlock(out);
    try b.ret(try b.readVar(1, out));
    var f = try b.finish();
    defer f.deinit(a);
    for (0..4) |_| {
        _ = try @import("flow.zig").run(a, &f, a, false);
        try ssa.validateFunc(a, &f, null);
        _ = try @import("cfg.zig").simplify(a, &f, a, null);
    }
    try t.expectEqual(2, mem.countScalar(ssa.Op, f.insts.items(.op), .branch));
}

test "a loop with two entries loses both while a block is copied whose value it uses" {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "ring", &.{ .u64, .u64 }, .u64);
    defer b.deinit();
    var blocks: [11]Block = undefined;
    for (&blocks) |*x| x.* = try b.createBlock();
    const entry, const some, const none, const join, const yes, const first, const one, const second, const two, const no, const out = blocks;
    b.switchToBlock(entry);
    const x = try b.param(0);
    const y = try b.param(1);
    try b.branch(try b.cmp(.cmp_ult, x, y), some, none);
    for ([_]Block{ some, none }, [_]Id{ x, y }, 0..) |arm, value, tag| {
        b.switchToBlock(arm);
        try b.writeVar(0, arm, try b.constU64(tag));
        try b.writeVar(1, arm, value);
        try b.jump(join);
    }
    b.switchToBlock(join);
    const twice = try b.add(try b.readVar(1, join), x);
    try b.branch(try b.cmp(.cmp_eq, try b.readVar(0, join), try b.constU64(1)), yes, no);
    // Whoever comes from here finds a zero in `first` and in `second`, and never goes round.
    b.switchToBlock(yes);
    try b.writeVar(2, yes, try b.constU64(0));
    try b.branch(try b.cmp(.cmp_ult, twice, y), first, second);
    for ([_][3]Block{ .{ first, one, second }, .{ second, two, first } }) |half| {
        b.switchToBlock(half[0]);
        try b.branch(try b.cmp(.cmp_eq, try b.readVar(2, half[0]), try b.constU64(0)), out, half[1]);
        b.switchToBlock(half[1]);
        try b.writeVar(2, half[1], try b.call(0, .u64, &.{twice}));
        try b.jump(half[2]);
    }
    b.switchToBlock(no);
    try b.ret(twice);
    b.switchToBlock(out);
    try b.ret(y);
    var f = try b.finish();
    defer f.deinit(a);
    for (0..3) |_| {
        _ = try @import("flow.zig").run(a, &f, a, false);
        try ssa.validateFunc(a, &f, null);
    }
    // Nothing that runs calls any more.
    var tree = try ssa.computeDominators(a, &f);
    defer tree.deinit(a);
    for (f.blocks.items, tree.rpo_num) |info, live| {
        if (live != NONE) {
            try t.expectEqual(null, mem.findScalar(ssa.Op, f.insts.items(.op)[info.inst_start..info.inst_end], .call));
        }
    }
}

test "a store on the way to a decided branch goes with it" {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "write", &.{ .u64, .ptr }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const some = try b.createBlock();
    const none = try b.createBlock();
    const join = try b.createBlock();
    const yes = try b.createBlock();
    const no = try b.createBlock();
    b.switchToBlock(entry);
    const x = try b.param(0);
    const place = try b.param(1);
    try b.declareVar(0, .u64);
    try b.declareVar(1, .u64);
    try b.branch(try b.cmp(.cmp_ult, x, try b.constU64(9)), some, none);
    b.switchToBlock(some);
    try b.writeVar(0, some, try b.constU64(1));
    try b.writeVar(1, some, try b.call(0, .u64, &.{x}));
    try b.jump(join);
    b.switchToBlock(none);
    try b.writeVar(0, none, try b.constU64(0));
    try b.writeVar(1, none, try b.call(1, .u64, &.{x}));
    try b.jump(join);
    b.switchToBlock(join);
    try b.store64(place, try b.readVar(1, join), 8);
    try b.branch(try b.readVar(0, join), yes, no);
    b.switchToBlock(yes);
    try b.ret(try b.call(2, .u64, &.{}));
    b.switchToBlock(no);
    try b.ret(x);
    for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
    var f = try b.finish();
    defer f.deinit(a);
    try t.expect(try @import("flow.zig").run(a, &f, a, false));
    try ssa.validateFunc(a, &f, null);
    const ops = f.insts.items(.op);
    try t.expectEqual(1, mem.countScalar(ssa.Op, ops, .branch));
    try t.expectEqual(2, mem.countScalar(ssa.Op, ops, .store64));
}
