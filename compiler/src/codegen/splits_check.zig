//! Whether a function whose lives were split still does the same. The check of the allocation compares the places with
//! the function that is compiled, so it cannot see that a split gave a read the wrong name.
//!
//! Every instruction must be the old one, once each name is replaced by the old value behind it. Every new instruction
//! is a copy or a phi of one old value. And what is read is made on every way before.
//!
//! That is enough. Say a new name of `v` is made in block `b`, and read at `p`. `b` dominates `p`, and `v` is made
//! before `b` on every way. Were there a way from the last time `v` is made to `p` that does not pass `b`, then so were
//! there one from the entry, as the first time `v` is made lies before any `b`. So the name holds what `v` was made
//! last.
const std = @import("std");
const Allocator = std.mem.Allocator;
const ssa = @import("../ir/ssa/mod.zig");
const Function = ssa.Function;
const Id = ssa.ValueId;
const NONE = ssa.NONE;

pub const Error = error{ WrongAllocation, OutOfMemory };

/// What is wrong, and at which instruction of the new function, NONE if at none.
pub const Fault = struct { what: []const u8 = "", at: Id = NONE };

/// `map` says where each instruction of `old` is in `new`.
pub fn prove(a: Allocator, old: *const Function, new: *const Function, map: []const Id) Error!void {
    var fault: Fault = .{};
    run(a, old, new, map, &fault) catch |err| {
        if (err == error.WrongAllocation) {
            std.debug.print("split of lives in {s}: {s}, at %{d} of {d}\n", .{
                old.name,                               fault.what,
                @as(i64, @as(i32, @bitCast(fault.at))), new.insts.len,
            });
            const from = @min(fault.at, new.insts.len) -| 8;
            for (from..@min(from + 16, new.insts.len)) |i| {
                const x = new.insts.get(i);
                std.debug.print("  %{d} {t} {t} {d} {d} {d}\n", .{
                    i,                         x.op,                      x.ty,
                    @as(i32, @bitCast(x.lhs)), @as(i32, @bitCast(x.rhs)), @as(i32, @bitCast(x.aux)),
                });
            }
        }
        return err;
    };
}

/// The same without a word.
pub fn run(a: Allocator, old: *const Function, new: *const Function, map: []const Id, fault: *Fault) Error!void {
    if (map.len != old.insts.len or map.len > new.insts.len) {
        return refuse(fault, "not every instruction has a place", NONE);
    }
    const origin = try a.alloc(Id, new.insts.len);
    @memset(origin, NONE);
    var next: u32 = 0;
    for (map, 0..) |to, i| {
        // In the old order, so no two are one, and nothing is moved.
        if (to < next or to >= new.insts.len) return refuse(fault, "an instruction was moved", to);
        next = to + 1;
        origin[to] = @intCast(i);
    }
    try blocks(old, new, map, fault);
    try added(new, origin, fault);
    try agree(new, origin, map, fault);
    for (map, 0..) |to, i| try same(old, new, origin, @intCast(i), to, fault);
    try defined(a, new, fault);
}

fn refuse(fault: *Fault, what: []const u8, at: Id) Error {
    fault.* = .{ .what = what, .at = at };
    return error.WrongAllocation;
}

/// Whether each value that is read was made on every way before. A block that no way leads to reads what it likes.
fn defined(a: Allocator, f: *const Function, fault: *Fault) Error!void {
    const home = try a.alloc(u32, f.insts.len);
    for (f.blocks.items, 0..) |block, b| @memset(home[block.inst_start..block.inst_end], @intCast(b));
    const tree = try ssa.computeDominators(a, f);
    for (home, 0..) |b, i| {
        if (tree.rpo_num[b] == NONE) continue;
        var inputs = f.operands(i);
        while (inputs.next()) |x| {
            // A phi reads at the end of the block that brings the value.
            const at = x.block orelse b;
            if (x.value >= home.len or at >= f.blocks.items.len) return refuse(fault, "a read of nothing", @intCast(i));
            if (tree.rpo_num[at] == NONE) continue;
            const from = home[x.value];
            if (x.block == null and from == at) {
                if (x.value >= i) return refuse(fault, "a read before it is made", @intCast(i));
            } else if (!tree.dominates(from, at)) {
                return refuse(fault, "a read that is not made on every way", @intCast(i));
            }
        }
    }
}

/// The graph is the old one, and each instruction is in its block.
fn blocks(old: *const Function, new: *const Function, map: []const Id, fault: *Fault) Error!void {
    if (old.blocks.items.len != new.blocks.items.len) return refuse(fault, "another number of blocks", NONE);
    for (old.blocks.items, new.blocks.items, 0..) |x, y, b| {
        if (x.inst_start == x.inst_end or map[x.inst_start] != y.inst_start or map[x.inst_end - 1] + 1 != y.inst_end) {
            return refuse(fault, "a block with other ends", y.inst_start);
        }
        if (!std.mem.eql(u32, old.predsOf(@intCast(b)), new.predsOf(@intCast(b)))) {
            return refuse(fault, "a block with other ways into it", y.inst_start);
        }
    }
}

/// Follows each new name to its old value. A phi may read one that stands behind it, so this goes on until none is
/// left. Each turn finds one or is the last.
fn added(new: *const Function, origin: []Id, fault: *Fault) Error!void {
    const ops = new.insts.items(.op);
    var found = true;
    while (found) {
        found = false;
        for (origin, 0..) |*from, i| {
            if (from.* != NONE) continue;
            if (ops[i] != .copy and ops[i] != .phi) {
                return refuse(fault, "a new instruction that is no copy or phi", @intCast(i));
            }
            var inputs = new.operands(i);
            while (inputs.next()) |x| {
                if (x.value >= origin.len) return refuse(fault, "a new name of nothing", @intCast(i));
                if (origin[x.value] == NONE) continue;
                from.* = origin[x.value];
                found = true;
                break;
            }
        }
    }
    if (std.mem.findScalar(Id, origin, NONE)) |i| return refuse(fault, "a new name of no old value", @intCast(i));
}

/// Every input of a new name, and not just the one that was found first.
fn agree(new: *const Function, origin: []const Id, map: []const Id, fault: *Fault) Error!void {
    const tys = new.insts.items(.ty);
    for (origin, 0..) |from, i| {
        if (map[from] == i) continue;
        if (tys[i] != tys[map[from]]) return refuse(fault, "a new name of another type", @intCast(i));
        var inputs = new.operands(i);
        while (inputs.next()) |x| {
            if (origin[x.value] != from) return refuse(fault, "a new name of two values", @intCast(i));
        }
    }
}

/// `to` in `new` is `i` in `old` but for the names of what it reads.
fn same(old: *const Function, new: *const Function, origin: []const Id, i: Id, to: Id, fault: *Fault) Error!void {
    const was = old.insts.get(i);
    var is = new.insts.get(to);
    var uses = is.directOperands();
    while (uses.next()) |use| {
        if (use.value == NONE) continue;
        if (use.value >= origin.len) return refuse(fault, "a read of nothing", to);
        use.setDirect(&is, origin[use.value]);
    }
    if (!std.meta.eql(was, is)) return refuse(fault, "another instruction or another value read", to);
    if (was.op == .phi) {
        for (old.phiArgsOf(i), new.phiArgsOf(to)) |x, y| {
            if (x.block != y.block or y.value >= origin.len or origin[y.value] != x.value) {
                return refuse(fault, "another value brought to a phi", to);
            }
        }
    } else switch (was.op.operands()) {
        .arguments, .indirect => for (old.callArgsOf(i), new.callArgsOf(to)) |x, y| {
            if (y >= origin.len or origin[y] != x) return refuse(fault, "another argument", to);
        },
        .none, .lhs, .pair, .triple => {},
    }
}
