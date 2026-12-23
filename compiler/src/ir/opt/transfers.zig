//! A copy or fill whose length has become a constant is loads and stores: calls of the C library say what they do.
//! The front end writes a call where only the running program knows the length, and inlining often finds it.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const inliner = @import("inliner.zig");
const Allocator = std.mem.Allocator;
const Id = ssa.ValueId;

/// More bytes than this are the library's: its call costs less than the code.
const most = 64;

const Kind = enum { memcpy, memmove, memset };
const Transfer = struct { kind: Kind, dest: Id, second: Id, size: u32 };

fn transferAt(m: *const ssa.Module, f: *const ssa.Function, i: usize) ?Transfer {
    if (f.insts.items(.op)[i] != .call_indirect or f.unwinds(i)) return null;
    const callee = f.insts.items(.aux)[i];
    if (callee >= f.insts.len or f.insts.items(.op)[callee] != .extern_addr) return null;
    const kind = std.meta.stringToEnum(Kind, m.extern_syms.items[f.insts.items(.lhs)[callee]]) orelse return null;
    const args = f.callArgsOf(i);
    if (args.len != 3) return null;
    const n = f.insts.get(args[2]);
    if (n.op != .const_u64 or n.rhs != 0 or n.lhs > most) return null;
    // The call returns its first argument.
    const ty = f.insts.items(.ty)[i];
    if (ty != .void and ty != f.insts.items(.ty)[args[0]]) return null;
    return .{ .kind = kind, .dest = args[0], .second = args[1], .size = n.lhs };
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
    if (std.mem.findScalar(ssa.Op, f.insts.items(.op), .call_indirect) == null) return 0;
    var buf: [most / 8 + 3]Part = undefined;
    var count: u32 = 0;
    const map = try a.alloc(Id, f.insts.len);
    defer a.free(map);
    var next: u32 = 0;
    for (map, 0..) |*to, i| {
        if (transferAt(m, f, i)) |t| {
            count += 1;
            const n: u32 = @intCast(parts(t.size, &buf).len);
            next += if (t.kind == .memset) 4 + n else 2 * n;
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
                if (t.kind == .memset) {
                    // The library takes the low byte of an integer.
                    out.insts.appendAssumeCapacity(.{ .op = .const_u64, .ty = .u64, .lhs = 0xff, .rhs = 0 });
                    out.insts.appendAssumeCapacity(.{ .op = .bit_and, .ty = .u64, .lhs = second, .rhs = first });
                    out.insts.appendAssumeCapacity(.{ .op = .const_u64, .ty = .u64, .lhs = 0x01010101, .rhs = 0x01010101 });
                    out.insts.appendAssumeCapacity(.{ .op = .mul, .ty = .u64, .lhs = first + 1, .rhs = first + 2 });
                } else for (list) |p| {
                    // Every load stands before the first store, because the ranges of a move can overlap.
                    out.insts.appendAssumeCapacity(.{ .op = p.load, .ty = .u64, .lhs = second, .rhs = p.at });
                }
                for (list, 0..) |p, k| {
                    const value = first + if (t.kind == .memset) 3 else @as(u32, @intCast(k));
                    out.insts.appendAssumeCapacity(.{ .op = p.store, .ty = .void, .lhs = dest, .rhs = value, .aux = p.at });
                }
                std.debug.assert(out.insts.len == map[i]);
                out.insts.appendAssumeCapacity(.{ .op = .copy, .ty = f.insts.items(.ty)[t.dest], .lhs = dest });
                continue;
            }
            var inst = f.insts.get(i);
            try inliner.relocate(a, &out, f, i, &inst, map, .{});
            std.debug.assert(out.insts.len == map[i]);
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
    for ([_][]const u8{ "memcpy", "memmove", "memset", "memchr" }) |name| for ([_]u64{ 0, 1, 7, 8, 15, 64, 65, 1 << 32 }) |size| {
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
        const known = size <= most and !std.mem.eql(u8, name, "memchr");
        try t.expectEqual(@intFromBool(known), try run(a, &m, id));
        try @import("validate.zig").validateModule(a, &m);
        const f = &m.functions.items[id];
        try t.expectEqual(!known, std.mem.findScalar(ssa.Op, f.insts.items(.op), .call_indirect) != null);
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
        if (!std.mem.eql(u8, name, "memset")) try t.expectEqual(size, loaded);
    };
}
