//! Reads of memory that keeps what the image gave it: constants, and statics that nothing left in the program can
//! write. A flag that only one part of the program sets is a constant once `reach.zig` has taken that part away, and
//! then the code behind the flag goes as well. This needs `Module.entries`: without them any function may come back.
//!
//! A static can be written by whoever holds its address, so one counts as settled only if every use of the address is
//! a load. Its address in other data, in compiled C or in assembly is a use that nobody follows.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const A = std.mem.Allocator;
const Module = ssa.Module;
const Piece = Module.Piece;
const none = ssa.NONE;

/// What an instruction's value is the address of: `offset` bytes into a piece.
const Place = struct { piece: u32 = none, offset: u32 = 0 };

/// Replaces loads by constants. Returns how many.
pub fn run(m: *Module) !usize {
    if (m.entries == null or !@import("passes.zig").runs(.settled)) return 0;
    var arena = std.heap.ArenaAllocator.init(std.heap.smp_allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const pieces = try a.dupe(Piece, m.pieces.items);
    std.mem.sortUnstable(Piece, pieces, {}, before);
    var s: Settled = .{ .m = m, .pieces = pieces, .written = try a.alloc(bool, pieces.len) };
    for (pieces, s.written) |p, *w| w.* = p.kept;
    for (m.data_pointers.items) |p| if (p.target == .global) s.expose(if (p.object == none) p.target.global else p.object);
    for (m.definitions.items) |d| if (d.at == .global) s.expose(d.at.global);
    var longest: usize = 0;
    for (m.functions.items) |*f| {
        longest = @max(longest, f.insts.len);
        if (f.machine) |x| s.machine(x);
    }
    const places = try a.alloc(Place, longest);
    for (m.functions.items) |*f| if (names(f)) s.uses(f, places);
    var count: usize = 0;
    for (m.functions.items) |*f| {
        if (names(f)) count += s.fold(f, places);
    }
    return count;
}

/// Constants first. Of two that share bytes the longer one comes last, where `find` looks.
fn before(_: void, x: Piece, y: Piece) bool {
    if (x.global != y.global) return y.global;
    return if (x.at != y.at) x.at < y.at else x.len < y.len;
}

fn names(f: *const ssa.Function) bool {
    for (f.insts.items(.op)) |op| if (op == .str_ptr or op == .global_addr) return true;
    return false;
}

const Settled = struct {
    m: *const Module,
    pieces: []const Piece,
    /// Some code might write it.
    written: []bool,

    fn find(s: *const Settled, global: bool, at: u32) ?u32 {
        const Key = struct { global: bool, at: u32 };
        const i = std.sort.upperBound(Piece, s.pieces, Key{ .global = global, .at = at }, struct {
            fn order(key: Key, p: Piece) std.math.Order {
                if (key.global != p.global) return if (p.global) .lt else .gt;
                return std.math.order(key.at, p.at);
            }
        }.order);
        if (i == 0) return null;
        const p = s.pieces[i - 1];
        return if (p.global == global and at - p.at < p.len) @intCast(i - 1) else null;
    }

    fn expose(s: *Settled, at: u32) void {
        if (s.find(true, at)) |i| s.written[i] = true;
    }

    fn machine(s: *Settled, x: *const ssa.Machine) void {
        for (x.refs) |r| if (r.kind == .global) s.expose(r.kind.global);
        for (x.fields) |field| if (field.target == .global) s.expose(field.target.global);
    }

    /// The address that instruction `i` makes, if it is a fixed place in a piece. Definitions come before uses in
    /// `places`, except along the edge of a loop, which only a phi takes.
    fn place(s: *const Settled, f: *const ssa.Function, places: []const Place, i: usize) Place {
        const v = f.insts.get(i);
        const step: struct { u32, u64 } = switch (v.op) {
            .str_ptr, .global_addr => {
                const piece = s.find(v.op == .global_addr, v.lhs) orelse return .{};
                return .{ .piece = piece, .offset = v.lhs - s.pieces[piece].at };
            },
            .copy, .reinterpret => .{ v.lhs, 0 },
            .add => if (constant(f, v.rhs)) |n| .{ v.lhs, n } else if (constant(f, v.lhs)) |n| .{ v.rhs, n } else return .{},
            .gep => if (constant(f, v.rhs)) |n| .{ v.lhs, n *% v.aux } else return .{},
            else => return .{},
        };
        if (step[0] >= i) return .{};
        const from = places[step[0]];
        if (from.piece == none) return .{};
        const end = s.pieces[from.piece].len;
        if (step[1] > end or from.offset + step[1] > end) return .{};
        return .{ .piece = from.piece, .offset = from.offset + @as(u32, @intCast(step[1])) };
    }

    fn uses(s: *Settled, f: *const ssa.Function, places: []Place) void {
        for (0..f.insts.len) |i| places[i] = s.place(f, places, i);
        for (0..f.insts.len) |i| {
            const load = loads(f.insts.items(.op)[i]);
            var inputs = f.operands(i);
            while (inputs.next()) |use| {
                const from = places[use.value].piece;
                if (from == none or load or places[i].piece != none) continue;
                s.written[from] = true;
            }
        }
    }

    fn fold(s: *const Settled, f: *ssa.Function, places: []Place) usize {
        var count: usize = 0;
        for (0..f.insts.len) |i| {
            places[i] = s.place(f, places, i);
            const v = f.insts.get(i);
            if (!loads(v.op) or v.lhs >= i or !v.ty.isIntOrPtr()) continue;
            const from = places[v.lhs];
            if (from.piece == none) continue;
            const p = s.pieces[from.piece];
            if (p.global and p.writable and s.written[from.piece]) continue;
            const at = @as(u64, from.offset) + if (v.op == .atomic_load) 0 else v.rhs;
            const width: u32 = if (v.op == .atomic_load) v.ty.byteWidth() else v.op.accessWidth();
            if (width == 0 or width > 8 or at + width > p.len) continue;
            const value = s.read(p, @intCast(p.at + at), width) orelse continue;
            f.insts.set(i, .makeConst(v.ty, value));
            count += 1;
        }
        return count;
    }

    /// Null if the image does not know yet what will be there.
    fn read(s: *const Settled, p: Piece, at: u32, width: u32) ?u64 {
        const bytes = if (p.global) s.m.globals.items else s.m.rodata.items;
        if (p.global) {
            const list = s.m.data_pointers.items;
            const i = std.sort.partitionPoint(ssa.DataPointer, list, at, struct {
                fn ends(place_: u32, x: ssa.DataPointer) bool {
                    return x.at + 8 <= place_;
                }
            }.ends);
            if (i != list.len and list[i].at < at + width) return null;
        } else {
            const list = s.m.vtable_entries.items;
            const i = std.sort.partitionPoint(ssa.VtableEntry, list, at, struct {
                fn ends(place_: u32, x: ssa.VtableEntry) bool {
                    return x.rodata_offset + 4 <= place_;
                }
            }.ends);
            if (i != list.len and list[i].rodata_offset < at + width) return null;
        }
        var value: u64 = 0;
        for (bytes[at..][0..width], 0..) |byte, i| value |= @as(u64, byte) << @intCast(8 * i);
        return value;
    }
};

fn loads(op: ssa.Op) bool {
    return switch (op) {
        .load8, .load16, .load32, .load64, .atomic_load => true,
        else => false,
    };
}

fn constant(f: *const ssa.Function, id: u32) ?u64 {
    return if (id < f.insts.len and f.insts.items(.op)[id] == .const_u64) f.constValueAt(id) else null;
}

const testing = std.testing;

/// One function that reads the flag, and one that may do something else to it and that the first one, data or nobody
/// names.
fn testFlag(a: A, second: enum { nothing, write, pass }, reached: enum { call, address, data, exported, no }) !usize {
    var m: Module = .{};
    const flag = try m.addGlobal(a, &.{ 7, 0, 0, 0, 9, 0, 0, 0 }, 8);
    try m.pieces.append(a, .{ .at = flag, .len = 8, .alignment = 8, .global = true, .writable = true });
    const slot = try m.addGlobal(a, &@as([8]u8, @splat(0)), 8);
    try m.pieces.append(a, .{ .at = slot, .len = 8, .alignment = 8, .global = true, .writable = true });
    if (reached == .data) try m.addDataPointer(a, .{ .at = slot, .target = .{ .function = 1 } });
    var b = try ssa.SsaBuilder.init(a, "reads", &.{.u64}, .u32);
    b.switchToBlock(try b.createBlock());
    switch (reached) {
        .call => _ = try b.call(1, .u32, &.{}),
        // As a handler of signals or the start of a thread goes to the system.
        .address => _ = try b.callIndirect(try b.param(0), .u32, &.{try b.fnPtr(1)}),
        .data => _ = try b.callIndirect(try b.load64(try b.globalAddr(slot), 0), .u32, &.{}),
        .exported, .no => {},
    }
    const base = try b.globalAddr(flag);
    try b.ret(try b.add(try b.load32(base, 4), try b.atomicLoad(.u32, base)));
    _ = try m.addFunction(a, try b.finish());
    var c = try ssa.SsaBuilder.init(a, "other", &.{}, .u32);
    c.switchToBlock(try c.createBlock());
    const to = try c.gep(try c.globalAddr(flag), try c.constU64(1), 4);
    switch (second) {
        .nothing => {},
        .write => try c.store32(to, try c.constTyped(.u32, 1), 0),
        .pass => _ = try c.call(1, .u32, &.{to}),
    }
    try c.ret(try c.constTyped(.u32, 0));
    _ = try m.addFunction(a, try c.finish());
    m.entries = if (reached == .exported) &.{ 0, 1 } else &.{0};
    try @import("reach.zig").run(a, &m, .functions);
    const n = try run(&m);
    const ops = m.functions.items[0].insts;
    var sum: u64 = 0;
    for (ops.items(.op), 0..) |op, i| if (op == .const_u64) {
        sum += m.functions.items[0].constValueAt(i);
    };
    if (n != 0) try testing.expectEqual(16, sum);
    return n;
}

test "settled: a static is a constant once nothing in the program can write it" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try testing.expectEqual(2, try testFlag(a, .nothing, .call));
    inline for (.{ .call, .address, .data, .exported }) |how| try testing.expectEqual(0, try testFlag(a, .write, how));
    try testing.expectEqual(0, try testFlag(a, .pass, .call));
    try testing.expectEqual(2, try testFlag(a, .write, .no));
}

test "settled: addresses that the image fills in are not read as numbers" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: Module = .{};
    const table = try m.addVtable(a, &.{ 3, 0, 0, 0, 0, 0, 0, 0 }, &.{0});
    try m.pieces.append(a, .{ .at = table, .len = 12, .alignment = 8, .global = false });
    const slot = try m.addGlobal(a, &.{ 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0 }, 8);
    try m.pieces.append(a, .{ .at = slot, .len = 16, .alignment = 8, .global = true });
    try m.addDataPointer(a, .{ .at = slot, .target = .{ .rodata = table } });
    var b = try ssa.SsaBuilder.init(a, "reads", &.{}, .u64);
    b.switchToBlock(try b.createBlock());
    const constants = try b.strPtr(table, 12);
    const globals = try b.globalAddr(slot);
    var sum = try b.load64(constants, 0);
    for ([_]ssa.ValueId{ try b.load64(globals, 8), try b.load64(globals, 0), try b.load64(constants, 4), try b.load64(globals, 12) }) |v| sum = try b.add(sum, v);
    try b.ret(sum);
    _ = try m.addFunction(a, try b.finish());
    m.entries = &.{0};
    // The size in the table, and the word behind the address. The last one ends outside.
    try testing.expectEqual(2, try run(&m));
}
