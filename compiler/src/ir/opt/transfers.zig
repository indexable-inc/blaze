//! A copy or fill whose length has become a constant is loads and stores: calls of the C library say what they do.
//! The front end writes a call where only the running program knows the length, and inlining often finds it. So is a
//! comparison of which the program asks only whether it found a difference. For a longer comparison the same
//! question lets one loop compare many bytes at once without having to find the first difference.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const inliner = @import("inliner.zig");
const Allocator = std.mem.Allocator;
const Id = ssa.ValueId;
const assert = std.debug.assert;
const mem = std.mem;

/// More bytes than this are the library's: its call costs less than the code.
const most = 64;

/// The same for a comparison, which loads both sides.
const most_compared = 32;

const library = @import("derived.zig").library;
const Kind = @import("derived.zig").Library;
const Transfer = struct { kind: Kind, dest: Id, second: Id, size: u32 };

fn transferAt(m: *const ssa.Module, f: *const ssa.Function, i: usize) ?Transfer {
    const kind = library(m, f, i) orelse return null;
    if (kind == .bcmp or kind == .strlen or f.unwinds(i)) return null;
    const args = f.callArgsOf(i);
    const n = f.insts.get(args[2]);
    if (n.op != .const_u64 or n.constVal() > @as(u64, if (kind == .memcmp) most_compared else most)) return null;
    const ty = f.insts.items(.ty)[i];
    if (kind == .memcmp) {
        if (ty != .u64 or !onlyZero(f, @intCast(i), 3)) return null;
        return .{ .kind = kind, .dest = args[0], .second = args[1], .size = @intCast(n.constVal()) };
    }
    // The call returns its first argument.
    if (ty != .void and ty != f.insts.items(.ty)[args[0]]) return null;
    return .{ .kind = kind, .dest = args[0], .second = args[1], .size = @intCast(n.constVal()) };
}

/// Whether nothing depends on a 32-bit result but on whether it is zero.
/// Scans all instructions because layout passes can place a dominated consumer block before `id`.
fn onlyZero(f: *const ssa.Function, id: Id, depth: u32) bool {
    for (0..f.insts.len) |user| {
        if (user == id) continue;
        var inputs = f.operands(user);
        const reads = while (inputs.next()) |input| {
            if (input.value == id) break true;
        } else false;
        if (!reads) continue;
        const x = f.insts.get(user);
        const c: ?u64 = if (x.op.operands() == .pair and f.insts.items(.op)[x.rhs] == .const_u64)
            f.constValueAt(x.rhs)
        else
            null;
        const fine = switch (x.op) {
            .cmp_eq, .cmp_ne => c == 0,
            .bit_and => c == 0xffff_ffff,
            .shl => c == 32,
            // Only the second half of an extension keeps the zero test.
            .asr, .lsr => c == 32 and f.insts.items(.op)[id] == .shl,
            .copy => true,
            else => false,
        };
        if (!fine) return false;
        if (!x.op.isCompare() and (depth == 0 or !onlyZero(f, @intCast(user), depth - 1))) return false;
    }
    return true;
}

pub const ComparisonInfo = struct {
    chosen_sig: ?u8 = null,
    helper_id: u32 = ssa.NONE,
    witnesses: [4]u32 = @splat(ssa.NONE),
    witness_len: u8 = 0,
};

pub const comparison_signatures = [_][3]ssa.IrType{
    .{ .u64, .u64, .u64 },
    .{ .u64, .ptr, .u64 },
    .{ .ptr, .u64, .u64 },
    .{ .ptr, .ptr, .u64 },
};

/// Returns the comparison signature rank (0..3) if instruction `i` in `f` is an eligible dynamic `memcmp` site.
pub fn comparisonSiteRank(m: *const ssa.Module, f: *const ssa.Function, i: usize) ?u8 {
    if (f.insts.items(.op)[i] != .call_indirect or library(m, f, i) != .memcmp or f.unwinds(i)) return null;
    const args = f.callArgsOf(i);
    const size = args[2];
    if (f.insts.items(.op)[size] == .const_u64 and f.constValueAt(size) < group) return null;
    const types = f.insts.items(.ty);
    if (types[i] != .u64) return null;
    const actual = [3]ssa.IrType{ types[args[0]], types[args[1]], types[size] };
    const rank: u8 = for (comparison_signatures, 0..) |sig, r| {
        if (mem.eql(ssa.IrType, &actual, &sig)) break @intCast(r);
    } else return null;
    if (!onlyZero(f, @intCast(i), 3)) return null;
    return rank;
}

/// Rewrites all rank-`sig_rank` dynamic `memcmp` sites in function `caller` to call `helper_id`.
pub fn rewriteComparisonsInFunc(m: *ssa.Module, caller: usize, sig_rank: u8, helper_id: u32) !bool {
    const f = &m.functions.items[caller];
    var changed = false;
    const before = @import("honest.zig").Before.of(f);
    for (0..f.insts.len) |i| {
        if (comparisonSiteRank(m, f, i) == sig_rank) {
            f.insts.items(.op)[i] = .call;
            f.insts.items(.aux)[i] = helper_id;
            changed = true;
        }
    }
    if (changed) try before.check(f, "comparisons", true);
    return changed;
}

/// Once all known lengths have had their turn, give the remaining equality tests
/// one shared loop. Ordering still needs the first byte that differs.
pub fn comparisons(a: Allocator, m: *ssa.Module, changes: []bool) !void {
    return comparisonsTracked(a, m, changes, null);
}

pub fn comparisonsTracked(a: Allocator, m: *ssa.Module, changes: []bool, info: ?*ComparisonInfo) !void {
    var chosen: usize = comparison_signatures.len;
    var sites: std.ArrayList(struct { caller: ssa.FnId, call: Id }) = .empty;
    defer sites.deinit(a);
    for (m.functions.items, 0..) |*f, id| {
        for (0..f.insts.len) |i| {
            const rank = comparisonSiteRank(m, f, i) orelse continue;
            if (rank > chosen) continue;
            if (rank < chosen) sites.clearRetainingCapacity();
            chosen = rank;
            try sites.append(a, .{ .caller = @intCast(id), .call = @intCast(i) });
        }
    }
    if (sites.items.len == 0) return;
    try m.functions.ensureUnusedCapacity(a, 1);
    const helper = try m.addFunction(a, try compare(a, &comparison_signatures[chosen]));
    assert(helper < changes.len);
    changes[helper] = true;
    if (info) |out| {
        out.chosen_sig = @intCast(chosen);
        out.helper_id = helper;
        out.witness_len = 0;
    }
    var cursor: usize = 0;
    while (cursor < sites.items.len) {
        const caller = sites.items[cursor].caller;
        if (info) |out| {
            if (out.witness_len < out.witnesses.len) {
                out.witnesses[out.witness_len] = caller;
                out.witness_len += 1;
            }
        }
        const f = &m.functions.items[caller];
        const before = @import("honest.zig").Before.of(f);
        while (cursor < sites.items.len and sites.items[cursor].caller == caller) : (cursor += 1) {
            const call = sites.items[cursor].call;
            f.insts.items(.op)[call] = .call;
            f.insts.items(.aux)[call] = helper;
        }
        try before.check(f, "comparisons", true);
        changes[caller] = true;
    }
}

/// Eight pairs of vector loads per side amortize the horizontal sum and the back edge.
const group = 256;

fn compare(a: Allocator, params: []const ssa.IrType) !ssa.Function {
    var b = try ssa.SsaBuilder.init(a, "byte_difference", params, .u64);
    defer b.deinit();
    const start = try b.createBlock();
    const small = try b.createBlock();
    const bulk = try b.createBlock();
    const different = try b.createBlock();
    b.switchToBlock(start);
    const left = try b.param(0);
    const right = try b.param(1);
    const n = try b.param(2);
    const zero = try b.constU64(0);
    try b.branch(try b.cmp(.cmp_ult, n, try b.constU64(16)), small, bulk);
    b.switchToBlock(bulk);
    var first = zero;
    for ([_]u64{ group, 16 }, 0..) |width, i| {
        const head = try b.createBlock();
        const body = try b.createBlock();
        const done = try b.createBlock();
        const end = try b.bitAnd(n, try b.constU64(~(width - 1)));
        const v: ssa.VarId = @intCast(i);
        try b.declareVar(v, .u64);
        try b.writeVar(v, b.current_block, first);
        try b.jump(head);
        b.switchToBlock(head);
        const offset = try b.readVar(v, head);
        try b.branch(try b.cmp(.cmp_eq, offset, end), done, body);
        b.switchToBlock(body);
        const bits = try differences(&b, try b.gep(left, offset, 1), try b.gep(right, offset, 1), width);
        // Sixteen bytes summed into a halfword cannot wrap.
        const sum = try b.v128(.vsum_u8x16, bits, ssa.NONE);
        try b.writeVar(v, body, try b.add(offset, try b.constU64(width)));
        try b.branch(try b.cmp(.cmp_eq, sum, zero), head, different);
        b.switchToBlock(done);
        first = end;
    }
    // An incomplete tail fits the last vector. Its overlap with the loop
    // compared equal, and this way a small input needs no offset or mask.
    const same = try b.createBlock();
    const tail = try b.createBlock();
    try b.branch(try b.cmp(.cmp_eq, n, first), same, tail);
    b.switchToBlock(same);
    try b.ret(zero);
    b.switchToBlock(tail);
    const at = try b.sub(n, try b.constU64(16));
    const last = try differences(&b, try b.gep(left, at, 1), try b.gep(right, at, 1), 16);
    try b.ret(try b.cmp(.cmp_ne, try b.v128(.vsum_u8x16, last, ssa.NONE), zero));
    b.switchToBlock(different);
    try b.ret(try b.constU64(1));
    b.switchToBlock(small);
    try short(&b, left, right, n, zero, different);
    for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
    return b.finish();
}

/// When width <= n < 2 * width, the first and last words cover the range.
/// Read the overlapping last word only when the first pair agrees.
fn short(b: *ssa.SsaBuilder, x: Id, y: Id, n: Id, zero: Id, different: ssa.BlockId) !void {
    const B = ssa.SsaBuilder;
    inline for (.{ 8, 4, 2, 1 }, .{ B.load64, B.load32, B.load16, B.load8 }) |width, read| {
        const yes = try b.createBlock();
        const less = try b.createBlock();
        const size = try b.constU64(width);
        try b.branch(try b.cmp(.cmp_ult, n, size), less, yes);
        b.switchToBlock(yes);
        const mismatch = try b.cmp(.cmp_ne, try read(b, x, 0), try read(b, y, 0));
        if (width > 1) {
            const check = try b.createBlock();
            try b.branch(mismatch, different, check);
            b.switchToBlock(check);
            const last = try b.sub(n, size);
            const left = try read(b, try b.gep(x, last, 1), 0);
            const right = try read(b, try b.gep(y, last, 1), 0);
            try b.ret(try b.cmp(.cmp_ne, left, right));
        } else {
            try b.ret(mismatch);
        }
        b.switchToBlock(less);
    }
    try b.ret(zero);
}

fn differences(b: *ssa.SsaBuilder, x: Id, y: Id, width: u64) !Id {
    if (width == 16) return b.v128(.vxor128, try b.load128(.u8x16, x, 0), try b.load128(.u8x16, y, 0));
    assert(width == group);
    var bits: Id = ssa.NONE;
    for (0..group / 32) |j| {
        const at: u32 = @intCast(32 * j);
        // Adjacent loads on each side can issue as a pair.
        const xl = try b.load128(.u8x16, x, at);
        const xh = try b.load128(.u8x16, x, at + 16);
        const yl = try b.load128(.u8x16, y, at);
        const yh = try b.load128(.u8x16, y, at + 16);
        const lo = try b.v128(.vxor128, xl, yl);
        const hi = try b.v128(.vxor128, xh, yh);
        const pair = try b.v128(.vor128, lo, hi);
        bits = if (bits == ssa.NONE) pair else try b.v128(.vor128, bits, pair);
    }
    return bits;
}

const Part = struct { at: u32, load: ssa.Op, store: ssa.Op };

/// The words of the range from the front, and then the smaller ones.
fn parts(size: u32, buf: *[most / 8 + 3]Part) []const Part {
    var n: usize = 0;
    var at: u32 = 0;
    while (at < size) : (n += 1) {
        const left = size - at;
        buf[n] = if (left >= 8)
            .{ .at = at, .load = .load64, .store = .store64 }
        else if (left >= 4)
            .{ .at = at, .load = .load32, .store = .store32 }
        else if (left >= 2)
            .{ .at = at, .load = .load16, .store = .store16 }
        else
            .{ .at = at, .load = .load8, .store = .store8 };
        at += switch (buf[n].load) {
            .load64 => 8,
            .load32 => 4,
            .load16 => 2,
            else => 1,
        };
    }
    return buf[0..n];
}

/// How many calls of function `id` became loads and stores.
pub fn run(a: Allocator, m: *ssa.Module, id: usize) !u32 {
    const f = &m.functions.items[id];
    if (mem.findScalar(ssa.Op, f.insts.items(.op), .call_indirect) == null) return 0;
    var buf: [most / 8 + 3]Part = undefined;
    var count: u32 = 0;
    const map = try a.alloc(Id, f.insts.len);
    defer a.free(map);
    var next: u32 = 0;
    for (map, 0..) |*to, i| {
        if (transferAt(m, f, i)) |t| {
            count += 1;
            const n: u32 = @intCast(parts(t.size, &buf).len);
            next += switch (t.kind) {
                .memset => 4 + n,
                .memcpy, .memmove => 2 * n,
                // Two loads, what differs in them and in all so far. Zero before, and the answer behind.
                .memcmp => 4 * n + 2,
                .bcmp, .strlen => unreachable,
            };
        }
        // The copy of `dest` that stands last is what the call gave.
        to.* = next;
        next += 1;
    }
    if (count == 0) return 0;

    var out = f.*;
    out.insts = .{};
    out.blocks = .empty;
    out.call_args = .empty;
    out.phi_incomings = .empty;
    out.block_preds = .empty;
    errdefer out.deinit(a);
    try out.insts.ensureTotalCapacity(a, next);
    for (f.blocks.items) |b| {
        const start: u32 = @intCast(out.insts.len);
        for (b.inst_start..b.inst_end) |i| {
            if (transferAt(m, f, i)) |t| {
                const dest = map[t.dest];
                const second = map[t.second];
                const list = parts(t.size, &buf);
                const first: u32 = @intCast(out.insts.len);
                if (t.kind == .memcmp) {
                    out.insts.appendAssumeCapacity(.makeConst(.u64, 0));
                    var all = first;
                    for (list) |p| {
                        const at: u32 = @intCast(out.insts.len);
                        for ([_]Id{ dest, second }) |side| {
                            out.insts.appendAssumeCapacity(.{ .op = p.load, .ty = .u64, .lhs = side, .rhs = p.at });
                        }
                        out.insts.appendAssumeCapacity(.{ .op = .bit_xor, .ty = .u64, .lhs = at, .rhs = at + 1 });
                        out.insts.appendAssumeCapacity(.{ .op = .bit_or, .ty = .u64, .lhs = all, .rhs = at + 2 });
                        all = at + 3;
                    }
                    // The program may look at the low half alone, so this is 0 or 1 and not the bits that differ.
                    out.insts.appendAssumeCapacity(.{ .op = .cmp_ne, .ty = .i1, .lhs = all, .rhs = first });
                    assert(out.insts.len == map[i]);
                    out.insts.appendAssumeCapacity(.{ .op = .copy, .ty = .u64, .lhs = map[i] - 1 });
                    continue;
                }
                if (t.kind == .memset) {
                    // The library takes the low byte of an integer.
                    out.insts.appendAssumeCapacity(.makeConst(.u64, 0xff));
                    out.insts.appendAssumeCapacity(.{ .op = .bit_and, .ty = .u64, .lhs = second, .rhs = first });
                    out.insts.appendAssumeCapacity(.makeConst(.u64, 0x0101010101010101));
                    out.insts.appendAssumeCapacity(.{ .op = .mul, .ty = .u64, .lhs = first + 1, .rhs = first + 2 });
                } else for (list) |p| {
                    // Every load stands before the first store, because the ranges of a move can overlap.
                    out.insts.appendAssumeCapacity(.{ .op = p.load, .ty = .u64, .lhs = second, .rhs = p.at });
                }
                for (list, 0..) |p, k| {
                    const value = first + if (t.kind == .memset) 3 else @as(u32, @intCast(k));
                    out.insts.appendAssumeCapacity(.{
                        .op = p.store,
                        .ty = .void,
                        .lhs = dest,
                        .rhs = value,
                        .aux = p.at,
                    });
                }
                assert(out.insts.len == map[i]);
                out.insts.appendAssumeCapacity(.{ .op = .copy, .ty = f.insts.items(.ty)[t.dest], .lhs = dest });
                continue;
            }
            var inst = f.insts.get(i);
            try inliner.relocate(a, &out, f, i, &inst, map, .{});
            assert(out.insts.len == map[i]);
            out.insts.appendAssumeCapacity(inst);
        }
        try out.blocks.append(a, .{ .inst_start = start, .inst_end = @intCast(out.insts.len) });
    }
    try @import("cfg.zig").rebuildPreds(a, &out);
    f.deinit(a);
    f.* = out;
    return count;
}

test "transfers of a constant length are loads before stores, and others stay calls" {
    const t = std.testing;
    const a = t.allocator;
    for ([_][]const u8{ "memcpy", "memmove", "memset", "memchr" }) |name| {
        for ([_]u64{ 0, 1, 7, 8, 15, 64, 65, 1 << 32 }) |size| {
            var m: ssa.Module = .{};
            defer m.deinit(a);
            const sym = try m.internExternSym(a, name);
            var b = try ssa.SsaBuilder.init(a, "caller", &.{ .u64, .u64 }, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            const dest = try b.param(0);
            const second = try b.param(1);
            const given = try b.callIndirect(try b.externAddr(sym), .u64, &.{ dest, second, try b.constU64(size) });
            try b.ret(try b.add(given, second));
            const id = try m.addFunction(a, try b.finish());
            const known = size <= most and !mem.eql(u8, name, "memchr");
            try t.expectEqual(@intFromBool(known), try run(a, &m, id));
            try ssa.validateModule(a, &m);
            const f = &m.functions.items[id];
            try t.expectEqual(!known, mem.findScalar(ssa.Op, f.insts.items(.op), .call_indirect) != null);
            if (!known) continue;
            var stored: u64 = 0;
            var loaded: u64 = 0;
            for (f.insts.items(.op)) |op| switch (op) {
                .load8, .load16, .load32, .load64 => {
                    try t.expectEqual(0, stored);
                    loaded += switch (op) {
                        .load8 => 1,
                        .load16 => 2,
                        .load32 => 4,
                        else => 8,
                    };
                },
                .store8 => stored += 1,
                .store16 => stored += 2,
                .store32 => stored += 4,
                .store64 => stored += 8,
                else => {},
            };
            try t.expectEqual(size, stored);
            if (!mem.eql(u8, name, "memset")) try t.expectEqual(size, loaded);
        }
    }
}

test "a short comparison that is only asked for a difference is loads" {
    const t = std.testing;
    const a = t.allocator;
    for ([_]bool{ true, false }) |zero| {
        for ([_]u64{ 0, 1, 3, 8, 15, 32, 33 }) |size| {
            var m: ssa.Module = .{};
            defer m.deinit(a);
            const sym = try m.internExternSym(a, "memcmp");
            var b = try ssa.SsaBuilder.init(a, "caller", &.{ .ptr, .ptr }, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            const given = try b.callIndirect(
                try b.externAddr(sym),
                .u64,
                &.{ try b.param(0), try b.param(1), try b.constU64(size) },
            );
            const low = try b.bitAnd(given, try b.constU64(0xffff_ffff));
            try b.ret(if (zero) try b.cmp(.cmp_eq, low, try b.constU64(0)) else low);
            const id = try m.addFunction(a, try b.finish());
            const known = zero and size <= most_compared;
            try t.expectEqual(@intFromBool(known), try run(a, &m, id));
            try ssa.validateModule(a, &m);
            if (!known) continue;
            for (0..size + 1) |differ| {
                var i = ssa.Interp.init(a, &m, .{});
                const sides = [2]ssa.Interp.Value.Slot{ try i.allocate(40, 8), try i.allocate(40, 8) };
                for (sides) |side| {
                    for (0..5) |w| {
                        try i.store(.{ .slot = side }, @intCast(w * 8), 8, .{ .word = 0x8081_8283_8485_8687 +% w });
                    }
                }
                // The last one is behind what is compared.
                try i.store(.{ .slot = sides[1] }, @intCast(differ), 1, .{ .word = 0x11 });
                const same = try i.call(id, &.{ .{ .slot = sides[0] }, .{ .slot = sides[1] } });
                try t.expectEqual(@intFromBool(differ == size), try same.bits());
            }
        }
    }
}

test "dynamic byte equality shares one vector loop without losing ordering" {
    const t = std.testing;
    const a = t.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);
    const sym = try m.internExternSym(a, "memcmp");
    for ([_]ssa.Op{ .cmp_eq, .cmp_ne, .cmp_lt }) |op| {
        var b = try ssa.SsaBuilder.init(a, @tagName(op), &.{ .ptr, .ptr, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const result = try b.callIndirect(
            try b.externAddr(sym),
            .u64,
            &.{ try b.param(0), try b.param(1), try b.param(2) },
        );
        try b.ret(try b.cmp(op, result, try b.constU64(0)));
        _ = try m.addFunction(a, try b.finish());
    }
    var traces: [4]@import("../explain.zig").Trace = @splat(.{ .enabled = false });
    traces[0].enabled = true;
    defer traces[0].arena.deinit();
    m.traces = &traces;
    _ = try @import("../opt.zig").optimizeModule(a, &m);
    try ssa.validateModule(a, &m);
    try t.expectEqual(4, m.functions.items.len);
    for (traces[0].states.items) |state| {
        if (mem.eql(u8, state.pass, "comparisons")) break;
    } else return error.MissingComparisonTrace;
    for (m.functions.items[0..3], 0..) |f, id| {
        const op: ssa.Op = if (id < 2) .call else .call_indirect;
        try t.expect(mem.findScalar(ssa.Op, f.insts.items(.op), op) != null);
    }
    try t.expect(mem.findScalar(ssa.Op, m.functions.items[3].insts.items(.op), .load128) != null);
    try t.expect(mem.findScalar(ssa.Op, m.functions.items[3].insts.items(.op), .call_indirect) == null);
    // Both objects end at n, at different alignments. An extra load would trap.
    for (0..2 * group + 1) |len| {
        const n: u32 = @intCast(len);
        var run_bytes = ssa.Interp.init(a, &m, .{});
        var left = try run_bytes.allocate(n + 1, 16);
        var right = try run_bytes.allocate(n + 7, 16);
        left.off = 1;
        right.off = 7;
        const args = [_]ssa.Interp.Value{ .{ .slot = left }, .{ .slot = right }, .{ .word = n } };
        for (0..n) |i| for (args[0..2]) |side| try run_bytes.store(side, @intCast(i), 1, .{ .word = i % 251 });
        const before = run_bytes.fuel;
        try t.expectEqual(1, try (try run_bytes.call(0, &args)).bits());
        const equal_steps = before - run_bytes.fuel;
        for ([_]u32{ 0, 15, 16, group - 1, group, n / 2, n -| 1 }) |at| {
            if (at >= n) continue;
            try run_bytes.store(args[1], at, 1, .{ .word = 255 });
            // A mismatch in the first word of an overlapping pair skips the second.
            if (at == 0 and n > 1 and n < 16) {
                const start = run_bytes.fuel;
                try t.expectEqual(0, try (try run_bytes.call(0, &args)).bits());
                try t.expect(start - run_bytes.fuel < equal_steps);
            }
            try t.expectEqual(1, try (try run_bytes.call(1, &args)).bits());
            try run_bytes.store(args[1], at, 1, .{ .word = at % 251 });
        }
    }
}

test "byte equality keeps one exact signature and preserves shifted ordering" {
    const t = std.testing;
    const a = t.allocator;
    const word = [3]ssa.IrType{ .u64, .u64, .u64 };
    const Case = struct { args: [3]ssa.IrType, shift: ?u64 = null };
    const cases = [_]Case{
        .{ .args = .{ .ptr, .ptr, .u64 } },
        .{ .args = .{ .u64, .u64, .u32 } },
        .{ .args = .{ .f64, .u64, .u64 } },
        .{ .args = .{ .u64, .u32, .u64 } },
        .{ .args = word, .shift = 31 },
        .{ .args = word, .shift = 32 },
        .{ .args = word },
    };
    for ([_]bool{ false, true }) |reverse| {
        var m: ssa.Module = .{};
        defer m.deinit(a);
        const sym = try m.internExternSym(a, "memcmp");
        for (0..cases.len) |i| {
            const case = cases[if (reverse) cases.len - 1 - i else i];
            var b = try ssa.SsaBuilder.init(a, "caller", &case.args, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            const result = try b.callIndirect(
                try b.externAddr(sym),
                .u64,
                &.{ try b.param(0), try b.param(1), try b.param(2) },
            );
            const bits = if (case.shift) |by| try b.lsr(result, try b.constU64(by)) else result;
            try b.ret(try b.cmp(.cmp_ne, bits, try b.constU64(0)));
            _ = try m.addFunction(a, try b.finish());
        }
        var changed: [cases.len + 1]bool = @splat(false);
        try comparisons(a, &m, &changed);
        try ssa.validateModule(a, &m);
        const selected: usize = if (reverse) 0 else cases.len - 1;
        for (changed, 0..) |yes, i| try t.expectEqual(i == selected or i == cases.len, yes);
        try t.expectEqualSlices(ssa.IrType, &word, m.functions.items[cases.len].param_types[0..3]);
    }
}

test "onlyZero inspects consumers placed before memcmp by block layout" {
    const t = std.testing;
    const a = t.allocator;
    // Build a valid SSA CFG where block 2 (`call_block`, laid out after block 1) dominates block 1
    // (`use_block`, laid out before block 2): entry(0) -> call_block(2) -> use_block(1) | eq_ret(3).
    // `call_block` checks `sext(memcmp) == 0`; `use_block` checks `sext(memcmp) < 0` (ordering) or
    // `sext(memcmp) != 0` (equality-only). Both `run` (fixed 32 B) and `comparisons` (dynamic len)
    // must keep `memcmp` when `use_block` reads the sign, and still lower equality-only consumers.
    for ([_]bool{ false, true }) |dynamic| {
        for ([_]bool{ true, false }) |needs_order| {
            var m: ssa.Module = .{};
            defer m.deinit(a);
            const sym = try m.internExternSym(a, "memcmp");
            var b = try ssa.SsaBuilder.init(a, "reordered_memcmp", &.{ .ptr, .ptr, .u64 }, .u64);
            defer b.deinit();
            const entry = try b.createBlock();
            const use_blk = try b.createBlock();
            const call_blk = try b.createBlock();
            const eq_blk = try b.createBlock();

            b.switchToBlock(entry);
            const p0 = try b.param(0);
            const p1 = try b.param(1);
            const dyn_n = try b.param(2);
            const zero = try b.constU64(0);
            const s32 = try b.constU64(32);
            try b.jump(call_blk);

            b.switchToBlock(call_blk);
            const len = if (dynamic) dyn_n else s32;
            const raw = try b.callIndirect(try b.externAddr(sym), .u64, &.{ p0, p1, len });
            const sext = try b.asr(try b.shl(raw, s32), s32);
            try b.branch(try b.cmp(.cmp_eq, sext, zero), eq_blk, use_blk);

            // `use_blk` has block id 1 < `call_blk` id 2, so its instructions sit before `raw` in `f.insts`.
            b.switchToBlock(use_blk);
            const cond = try b.cmp(if (needs_order) .cmp_lt else .cmp_ne, sext, zero);
            try b.ret(cond);

            b.switchToBlock(eq_blk);
            try b.ret(zero);

            for (0..b.blocks.items.len) |k| try b.sealBlock(@intCast(k));
            const fn_id = try m.addFunction(a, try b.finish());
            const f = &m.functions.items[fn_id];
            try ssa.validateFunc(a, f, null);
            const call_pos = mem.findScalar(ssa.Op, f.insts.items(.op), .call_indirect).?;
            const use_pos = mem.findScalar(
                ssa.Op,
                f.insts.items(.op),
                if (needs_order) .cmp_lt else .cmp_ne,
            ).?;
            try t.expect(use_pos < call_pos);

            if (dynamic) {
                var changed = [_]bool{ false, false };
                try comparisons(a, &m, &changed);
                try ssa.validateModule(a, &m);
                try t.expectEqual(!needs_order, changed[fn_id]);
                const still_indirect = mem.findScalar(
                    ssa.Op,
                    m.functions.items[fn_id].insts.items(.op),
                    .call_indirect,
                );
                try t.expectEqual(needs_order, still_indirect != null);
            } else {
                const lowered = try run(a, &m, fn_id);
                try ssa.validateFunc(a, &m.functions.items[fn_id], null);
                try t.expectEqual(@as(u32, if (needs_order) 0 else 1), lowered);
                const still_indirect = mem.findScalar(
                    ssa.Op,
                    m.functions.items[fn_id].insts.items(.op),
                    .call_indirect,
                );
                try t.expectEqual(needs_order, still_indirect != null);
            }
        }
    }
}
