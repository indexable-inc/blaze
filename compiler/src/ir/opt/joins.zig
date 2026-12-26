//! Ways that meet twice in a row. A block that only gathers values and jumps on is one more place where they meet, and
//! behind it nobody sees which way came with which value: a flag that each way knows looks open. Here each way goes
//! straight to where all of them meet, and a `select` by such a flag is the value that each way brings.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const cfg = @import("cfg.zig");
const thread = @import("thread.zig");
const Plan = @import("rewrite.zig");
const Bitset = @import("../../fast/bitset.zig").Bitset;
const A = std.mem.Allocator;
const F = ssa.Function;
const Id = ssa.ValueId;
const Block = ssa.BlockId;

/// True: something changed, and a block that was skipped has no way in any more. `cfg.simplify` drops it.
pub fn run(a: A, f: *F, scratch: A) !bool {
    if (std.mem.findScalar(ssa.Op, f.insts.items(.op), .phi) == null) return false;
    const chosen = try choose(a, f, scratch);
    return try skip(a, f, scratch) or chosen;
}

fn skip(a: A, f: *F, scratch: A) !bool {
    const any = for (0..f.blocks.items.len) |b| {
        if (gathers(f, @intCast(b))) break true;
    } else false;
    if (!any) return false;
    var arena = std.heap.ArenaAllocator.init(scratch);
    defer arena.deinit();
    const s = arena.allocator();
    const tree = try ssa.computeDominators(s, f);
    const read = try elsewhere(f, s);
    const depth = try s.alloc(u32, f.blocks.items.len);
    try ssa.loopDepths(s, f, try s.alloc(u32, f.blocks.items.len), depth);
    var changed = false;
    for (0..f.blocks.items.len) |i| {
        const b: Block = @intCast(i);
        if (!gathers(f, b) or tree.idom[b] == ssa.NONE) continue;
        const to = f.terminator(b).aux;
        // The way into a loop stays one block, and so does the way back.
        if (thread.header(f, &tree, b) or thread.header(f, &tree, to)) continue;
        const info = f.blocks.items[b];
        const free = for (info.inst_start + 1..info.inst_end - 1) |v| {
            if (read.get(v)) break false;
        } else for (f.predsOf(b)) |from| {
            const end = f.terminator(from);
            if (end.op != .jump and (end.op != .branch or end.rhs == end.aux)) break false;
            if (std.mem.findScalar(Block, f.predsOf(to), from) != null) break false;
            // Whoever looks for a loop that searches wants its ways out to meet nobody else.
            if (depth[from] > depth[b]) break false;
        } else true;
        if (!free) continue;
        const map = try s.alloc(Id, info.inst_end - info.inst_start);
        @memset(map, ssa.NONE);
        for (try s.dupe(Block, f.predsOf(b))) |from| {
            for (info.inst_start + 1..info.inst_end - 1) |v| {
                map[v - info.inst_start] = thread.incoming(f, f.insts.get(v), from);
            }
            try thread.arrive(a, f, to, b, from, map, info.inst_start);
            cfg.retarget(f, from, b, to);
        }
        thread.leave(f, to, b);
        f.blocks.items[b].preds_len = 0;
        changed = true;
    }
    return changed;
}

/// Whether two or more ways meet in `b` only to go on to where others meet.
fn gathers(f: *const F, b: Block) bool {
    const info = f.blocks.items[b];
    const end = f.terminator(b);
    const ops = f.insts.items(.op);
    if (b == 0 or info.preds_len < 2 or end.op != .jump or end.aux == b) return false;
    if (info.inst_end < info.inst_start + 3 or ops[info.inst_end - 2] != .phi) return false;
    return ops[f.blocks.items[end.aux].inst_start + 1] == .phi;
}

/// The phis that somebody reads besides a phi on the way out of their own block.
fn elsewhere(f: *const F, s: A) !Bitset {
    const read = try Bitset.init(s, f.insts.len);
    const ops = f.insts.items(.op);
    const homes = f.insts.items(.aux);
    for (0..f.insts.len) |user| {
        if (ops[user] == .phi) {
            for (f.phiArgsOf(user)) |arg| {
                if (ops[arg.value] == .phi and homes[arg.value] != arg.block) read.set(arg.value);
            }
            continue;
        }
        var inputs = @constCast(f).operands(user);
        while (inputs.next()) |input| if (input.value < ops.len and ops[input.value] == .phi) read.set(input.value);
    }
    return read;
}

/// A `select` by a phi of its block, where every way in brings a constant.
fn choose(a: A, f: *F, scratch: A) !bool {
    var plan: Plan = .{ .a = scratch, .base = f.insts.len };
    defer plan.deinit();
    for (f.blocks.items) |info| {
        for (info.inst_start + 1..info.inst_end - 1) |i| {
            const x = f.insts.get(i);
            if (x.op != .select or x.ty.isVector() or !flag(f, info, x.lhs)) continue;
            if (own(f, info, x.rhs) or own(f, info, x.aux)) continue;
            const c = f.insts.get(x.lhs);
            const at: u32 = @intCast(f.phi_incomings.items.len);
            try f.phi_incomings.ensureUnusedCapacity(a, c.rhs);
            for (f.phi_incomings.items[c.lhs..][0..c.rhs]) |arg| {
                const taken = if (f.constValueAt(arg.value) != 0) x.rhs else x.aux;
                const inside = taken > info.inst_start and taken < info.inst_end;
                f.phi_incomings.appendAssumeCapacity(.{
                    .block = arg.block,
                    .value = if (inside) thread.incoming(f, f.insts.get(taken), arg.block) else taken,
                });
            }
            const phi = try plan.emit(.{ .op = .phi, .ty = x.ty, .lhs = at, .rhs = c.rhs, .aux = c.aux });
            try plan.stage(info.inst_start + 1, .insert);
            try plan.replace(@intCast(i), phi);
        }
    }
    if (plan.edits.items.len == 0) return false;
    _ = try plan.commit(a, f);
    return true;
}

fn flag(f: *const F, info: anytype, v: Id) bool {
    if (v <= info.inst_start or v >= info.inst_end or f.insts.items(.op)[v] != .phi) return false;
    for (f.phiArgsOf(v)) |arg| if (f.insts.items(.op)[arg.value] != .const_u64) return false;
    return true;
}

/// Computed in the block itself, so it is nothing yet on the ways in.
fn own(f: *const F, info: anytype, v: Id) bool {
    return v > info.inst_start and v < info.inst_end and f.insts.items(.op)[v] != .phi;
}

test "a flag that each way knows chooses on that way, and a block that only gathers is gone" {
    const t = std.testing;
    const a = t.allocator;
    for ([_]bool{ true, false }) |known| {
        var b = try ssa.SsaBuilder.init(a, "flag", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const some = try b.createBlock();
        const none = try b.createBlock();
        const gather = try b.createBlock();
        const other = try b.createBlock();
        const join = try b.createBlock();
        b.switchToBlock(entry);
        const x = try b.param(0);
        const y = try b.param(1);
        const inside = try b.createBlock();
        try b.branch(try b.cmp(.cmp_ult, x, y), inside, other);
        b.switchToBlock(inside);
        try b.branch(try b.cmp(.cmp_eq, x, try b.constU64(7)), some, none);
        b.switchToBlock(some);
        try b.writeVar(0, some, if (known) try b.constU64(1) else y);
        try b.writeVar(1, some, try b.call(0, .u64, &.{x}));
        try b.jump(gather);
        b.switchToBlock(none);
        try b.writeVar(0, none, try b.constU64(0));
        try b.writeVar(1, none, try b.call(0, .u64, &.{y}));
        try b.jump(gather);
        b.switchToBlock(gather);
        try b.jump(join);
        b.switchToBlock(other);
        try b.writeVar(0, other, try b.constU64(0));
        try b.writeVar(1, other, try b.call(0, .u64, &.{ x, y }));
        try b.jump(join);
        b.switchToBlock(join);
        try b.ret(try b.select(.u64, try b.readVar(0, join), try b.readVar(1, join), x));
        for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
        var f = try b.finish();
        defer f.deinit(a);
        try t.expect(try run(a, &f, a));
        _ = try cfg.simplify(a, &f, a, null);
        if (known) try t.expect(try run(a, &f, a));
        try ssa.validateFunc(a, &f, null);
        try t.expectEqual(!known, std.mem.findScalar(ssa.Op, f.insts.items(.op), .select) != null);
        for (0..f.blocks.items.len) |k| {
            if (f.terminator(@intCast(k)).op == .ret) try t.expectEqual(3, f.predsOf(@intCast(k)).len);
        }
    }
}

test "the way into a loop and the ways out of one keep their block" {
    const t = std.testing;
    const a = t.allocator;
    var b = try ssa.SsaBuilder.init(a, "ways", &.{ .u64, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const left = try b.createBlock();
    const before = try b.createBlock();
    const head = try b.createBlock();
    const on = try b.createBlock();
    const out = try b.createBlock();
    const join = try b.createBlock();
    const past = try b.createBlock();
    b.switchToBlock(entry);
    const x = try b.param(0);
    const y = try b.param(1);
    try b.writeVar(0, entry, x);
    try b.branch(try b.cmp(.cmp_ult, x, y), left, before);
    b.switchToBlock(left);
    try b.writeVar(0, left, try b.call(0, .u64, &.{x}));
    try b.jump(before);
    b.switchToBlock(before);
    try b.jump(head);
    b.switchToBlock(head);
    const i = try b.readVar(0, head);
    try b.writeVar(1, head, i);
    try b.branch(try b.cmp(.cmp_eq, i, y), out, on);
    b.switchToBlock(on);
    const next = try b.call(0, .u64, &.{i});
    try b.writeVar(0, on, next);
    try b.writeVar(1, on, next);
    try b.branch(try b.cmp(.cmp_eq, next, x), out, head);
    b.switchToBlock(out);
    try b.branch(try b.cmp(.cmp_ult, y, x), join, past);
    b.switchToBlock(past);
    try b.writeVar(1, past, x);
    try b.jump(join);
    b.switchToBlock(join);
    try b.ret(try b.readVar(1, join));
    for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
    var f = try b.finish();
    defer f.deinit(a);
    try t.expect(!try run(a, &f, a));
}
