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
const heap = std.heap;

/// What an instruction's value is the address of: `offset` bytes into a piece.
const Place = struct { piece: u32 = none, offset: u32 = 0 };

/// Replaces loads by constants. Returns how many.
pub fn run(m: *Module) !usize {
    if (m.entries == null or !@import("../passes.zig").runs(.settled)) return 0;
    var arena = heap.ArenaAllocator.init(heap.smp_allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const pieces = try a.dupe(Piece, m.pieces.items);
    std.mem.sortUnstable(Piece, pieces, {}, before);
    var s: Settled = .{ .m = m, .pieces = pieces, .written = try a.alloc(bool, pieces.len) };
    for (pieces, s.written) |p, *w| w.* = p.kept;
    // `find` gives the last of those that start at one place.
    if (pieces.len != 0) {
        for (pieces[1..], pieces[0 .. pieces.len - 1], s.written[1..], s.written[0 .. pieces.len - 1]) |p, q, *w, v| {
            if (p.global == q.global and p.at == q.at) w.* = w.* or v;
        }
    }
    for (m.data_pointers.items) |p| {
        if (p.target == .global) {
            if (p.object == none) s.expose(p.target.global) else s.write(p.object);
        }
    }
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

    fn write(s: *Settled, at: u32) void {
        if (s.find(true, at)) |i| s.written[i] = true;
    }

    /// For an address that does not say what it belongs to: also what ends there.
    fn expose(s: *Settled, at: u32) void {
        s.write(at);
        if (at != 0) s.write(at - 1);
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
            .add => if (constant(f, v.rhs)) |n|
                .{ v.lhs, n }
            else if (constant(f, v.lhs)) |n|
                .{ v.rhs, n }
            else
                return .{},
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
            const i = std.sort.partitionPoint(ssa.DataPointer, list, at + 8 - s.m.word, struct {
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
        .load8, .load16, .load32, .load64, .load128, .atomic_load => true,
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
    for (ops.items(.op), 0..) |op, i| {
        if (op == .const_u64) {
            sum += m.functions.items[0].constValueAt(i);
        }
    }
    if (n != 0) try testing.expectEqual(16, sum);
    return n;
}

test "settled: a static is a constant once nothing in the program can write it" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try testing.expectEqual(2, try testFlag(a, .nothing, .call));
    inline for (.{ .call, .address, .data, .exported }) |how| try testing.expectEqual(0, try testFlag(a, .write, how));
    try testing.expectEqual(0, try testFlag(a, .pass, .call));
    try testing.expectEqual(2, try testFlag(a, .write, .no));
}

test "settled: a static that is written only through its end is no constant, and stays" {
    for ([_]bool{ true, false }) |said| {
        var arena = heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var m: Module = .{};
        // `static mut LIST: [u64; 2]`, right in front of another static that is only read.
        const list = try m.addGlobal(a, &([_]u8{7} ++ @as([15]u8, @splat(0))), 8);
        try m.pieces.append(a, .{ .at = list, .len = 16, .alignment = 8, .global = true, .writable = true });
        const next = try m.addGlobal(a, &.{ 5, 0, 0, 0, 0, 0, 0, 0 }, 8);
        try m.pieces.append(a, .{ .at = next, .len = 8, .alignment = 8, .global = true, .writable = true });
        try testing.expectEqual(list + 16, next);
        // `static END: *mut u64 = (&raw mut LIST).add(1).cast()`
        const end = try m.addGlobal(a, &@as([8]u8, @splat(0)), 8);
        try m.pieces.append(a, .{ .at = end, .len = 8, .alignment = 8, .global = true });
        try m.fix(a, end, 8);
        try m.addDataPointer(a, .{ .at = end, .target = .{ .global = list + 16 }, .object = if (said) list else none });

        var w = try ssa.SsaBuilder.init(a, "writes", &.{.u64}, .u64);
        w.switchToBlock(try w.createBlock());
        const stop = try w.reinterpret(try w.load64(try w.globalAddr(end), 0), .u64);
        try w.store64(try w.reinterpret(try w.sub(stop, try w.param(0)), .ptr), try w.constU64(9), 0);
        try w.ret(try w.constU64(0));
        _ = try m.addFunction(a, try w.finish());
        m.entries = &.{0};
        // The load of a constant becomes its value, but not this one.
        _ = try @import("loads.zig").run(a, &m.functions.items[0], &.{}, &m, a);
        try testing.expectEqual(1, std.mem.countScalar(ssa.Op, m.functions.items[0].insts.items(.op), .global_addr));

        // Alone it keeps the list in the program, and the store is in it.
        var alone = m;
        alone.functions = try m.functions.clone(a);
        try @import("reach.zig").run(a, &alone, .all);
        const p = alone.data_pointers.items[0];
        try testing.expectEqualSlices(u8, &.{ 7, 0 }, alone.globals.items[p.target.global - 16 ..][0..2]);

        var r = try ssa.SsaBuilder.init(a, "reads", &.{}, .u64);
        r.switchToBlock(try r.createBlock());
        try r.ret(try r.load64(try r.globalAddr(list), 0));
        _ = try m.addFunction(a, try r.finish());
        var n = try ssa.SsaBuilder.init(a, "reads next", &.{}, .u64);
        n.switchToBlock(try n.createBlock());
        try n.ret(try n.load64(try n.globalAddr(next), 0));
        _ = try m.addFunction(a, try n.finish());
        m.entries = &.{ 0, 1, 2 };
        // Who says what the address belongs to leaves the neighbour settled.
        try testing.expectEqual(@as(usize, if (said) 1 else 0), try run(&m));
        try testing.expect(std.mem.findScalar(ssa.Op, m.functions.items[1].insts.items(.op), .load64) != null);
    }
}

test "settled: addresses that the image fills in are not read as numbers" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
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
    for ([_]ssa.ValueId{
        try b.load64(globals, 8),
        try b.load64(globals, 0),
        try b.load64(constants, 4),
        try b.load64(globals, 12),
    }) |v| {
        sum = try b.add(sum, v);
    }
    try b.ret(sum);
    _ = try m.addFunction(a, try b.finish());
    m.entries = &.{0};
    // The size in the table, and the word behind the address. The last one ends outside.
    try testing.expectEqual(2, try run(&m));
}
