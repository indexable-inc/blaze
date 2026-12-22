//! Planted faults: every one of them must be refused on both ISAs.
const std = @import("std");
const testing = std.testing;
const ssa = @import("../ir/ssa/mod.zig");
const check = @import("regalloc_check.zig");
const x86 = @import("x86_64.zig");
const arm = @import("aarch64.zig");
const Step = check.Step;

const Plant = enum { drop_move, drop_reload, drop_spill, exchange_operands, exchange_sources, reuse_slot, forget_clobber, unsaved_register, wrong_edge };

/// The decoded function with one fault in it.
fn Faulty(comptime Isa: type) type {
    return struct {
        const Self = @This();
        isa: Isa,
        sp_slots: ?[2]i64 = null,
        rename: ?[2]u8 = null,
        dropped: []const u32 = &.{},
        exchanged: ?u32 = null,
        /// Positions whose first source comes from the other one.
        crossed: ?[2]u32 = null,
        from: u32 = 0,

        pub fn decode(self: Self, pos: u32) ?Step {
            var s = self.isa.decode(pos) orelse return null;
            if (std.mem.findScalar(u32, self.dropped, pos) != null) return .{ .kind = .nop, .next = s.next };
            if (self.exchanged == pos) std.mem.swap(u8, &s.a, &s.b);
            if (self.crossed) |pair| if (pos == pair[0] or pos == pair[1]) {
                const other = self.isa.decode(if (pos == pair[0]) pair[1] else pair[0]).?;
                s.kind = other.kind;
                s.a = other.a;
                s.base = other.base;
                s.disp = other.disp;
            };
            if (self.sp_slots) |k| if (s.base == check.SP and s.disp == k[0]) {
                s.disp = k[1];
            };
            if (self.rename) |r| if (pos >= self.from) inline for (.{ "rd", "rd2", "a", "b", "c", "base", "index" }) |name| {
                if (@field(s, name) == r[0]) @field(s, name) = r[1];
            };
            return s;
        }
    };
}

/// Ten arguments, a pair result, a loop that exchanges two values and more
/// live values than either ISA has registers. Only subtraction joins them,
/// so exchanged operands always matter.
fn busy(a: std.mem.Allocator) !ssa.Module {
    var m = ssa.Module{};
    errdefer m.deinit(a);
    const types: [10]ssa.IrType = @splat(.u64);
    var b = try ssa.SsaBuilder.init(a, "busy", &types, .pair64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    try b.sealBlock(0);
    var p: [10]u32 = undefined;
    for (&p, 0..) |*v, i| v.* = try b.param(@intCast(i));
    const slot = try b.stackAlloc(16, 16);
    var v: [32]u32 = undefined;
    v[0] = try b.sub(p[0], p[1]);
    for (1..v.len) |i| v[i] = try b.sub(v[i - 1], p[(i + 1) % p.len]);
    _ = try b.call(0, .pair64, &([_]u32{slot} ++ v[0..10].*));
    try b.writeVar(0, 0, try b.load64(slot, 0));
    try b.writeVar(1, 0, try b.load64(slot, 8));
    try b.writeVar(2, 0, p[2]);
    const header = try b.createBlock();
    const body = try b.createBlock();
    const done = try b.createBlock();
    try b.jump(header);
    b.switchToBlock(header);
    const x = try b.readVar(0, header);
    const y = try b.readVar(1, header);
    const i = try b.readVar(2, header);
    try b.branch(try b.cmp(.cmp_ult, p[3], i), body, done);
    b.switchToBlock(body);
    try b.sealBlock(body);
    try b.writeVar(0, body, y);
    try b.writeVar(1, body, x);
    try b.writeVar(2, body, try b.sub(i, p[4]));
    try b.jump(header);
    try b.sealBlock(header);
    b.switchToBlock(done);
    try b.sealBlock(done);
    var sum = try b.sub(x, y);
    for (v) |one| sum = try b.sub(sum, one);
    try b.store64(slot, sum, 0);
    try b.store64(slot, try b.sub(x, sum), 8);
    try b.ret(slot);
    _ = try m.addFunction(a, try b.finish());
    return m;
}

fn Planter(comptime decode: type) type {
    return struct {
        const Self = @This();
        const Isa = decode.Decoder;
        witness: decode.Witness = .{ .see = see },
        a: std.mem.Allocator,
        tried: std.enums.EnumArray(Plant, u32) = .initFill(0),
        missed: u32 = 0,

        fn see(w: *decode.Witness, in: check.Input, isa: Isa) void {
            const self: *Self = @fieldParentPtr("witness", w);
            self.all(in, isa) catch |err| std.debug.panic("planting failed: {t}", .{err});
        }

        fn plant(self: *Self, kind: Plant, in: check.Input, isa: Faulty(Isa)) !void {
            self.tried.getPtr(kind).* += 1;
            var fault: check.Fault = .{};
            if (check.For(Faulty(Isa)).run(self.a, in, isa, &fault)) |_| {
                self.missed += 1;
                std.debug.print("missed {t}: {any} {any} {any} {any} {any}\n", .{ kind, isa.dropped, isa.exchanged, isa.crossed, isa.sp_slots, isa.rename });
            } else |err| if (err != error.WrongAllocation) return err;
        }

        fn all(self: *Self, in: check.Input, isa: Isa) !void {
            const a = self.a;
            const plain = Faulty(Isa){ .isa = isa };
            var fault: check.Fault = .{};
            try check.For(Faulty(Isa)).run(a, in, plain, &fault);
            var pos: u32 = 0;
            var last: ?struct { u32, Step } = null;
            var saves: std.AutoArrayHashMapUnmanaged(u8, void) = .empty;
            while (pos < in.end) {
                const s = isa.decode(pos).?;
                const frame = s.base == check.SP;
                const kind: ?Plant = switch (s.kind) {
                    .move => .drop_move,
                    .load => if (frame) .drop_reload else null,
                    .store => if (frame) .drop_spill else null,
                    else => null,
                };
                if (kind) |k| try self.plant(k, in, .{ .isa = isa, .dropped = &.{pos} });
                if (s.kind == .op and (s.order == .arith or s.order == .compare) and s.b != check.NO and s.a != s.b)
                    try self.plant(.exchange_operands, in, .{ .isa = isa, .exchanged = pos });
                if (s.kind == .move or (s.kind == .load and s.rd2 == check.NO and frame)) {
                    if (last) |l| if (l[0] >= in.starts[0]) try self.plant(.exchange_sources, in, .{ .isa = isa, .crossed = .{ l[0], pos } });
                    last = .{ pos, s };
                } else last = null;
                if (s.kind == .store and pos < in.starts[0]) for ([_]u8{ s.a, s.b }) |r| {
                    if (r < check.FP and in.abi.preserved >> @intCast(r) & 1 != 0) try saves.put(a, r, {});
                };
                pos = s.next;
            }
            for (saves.keys()) |r| {
                var dropped: std.ArrayListUnmanaged(u32) = .empty;
                pos = 0;
                while (pos < in.end) {
                    const s = isa.decode(pos).?;
                    if (s.base == check.SP and (if (pos < in.starts[0]) s.a == r or s.b == r else s.rd == r or s.rd2 == r) and
                        (pos < in.starts[0] or pos >= in.marks[in.marks.len - 1].pos)) try dropped.append(a, pos);
                    pos = s.next;
                }
                try self.plant(.unsaved_register, in, .{ .isa = isa, .dropped = dropped.items });
            }

            // A consistent renaming: the allocator itself chose wrong homes.
            const lost = in.abi.volatiles & ~in.abi.linker;
            var clobbered: u8 = 9;
            while (lost >> @intCast(clobbered) & 1 == 0) clobbered += 1;
            var homes: std.AutoArrayHashMapUnmanaged(u32, void) = .empty;
            for (in.locs) |loc| if (loc.tag == .reg and in.abi.preserved >> @intCast(loc.val) & 1 != 0) try homes.put(a, loc.val, {});
            for (homes.keys()) |r| {
                const locs = try a.dupe(@TypeOf(in.locs[0]), in.locs);
                for (locs) |*loc| if (loc.tag == .reg and loc.val == r) {
                    loc.val = clobbered;
                };
                var bad = in;
                bad.locs = locs;
                try self.plant(.forget_clobber, bad, .{ .isa = isa, .rename = .{ @intCast(r), clobbered } });
            }
            var spills: std.AutoArrayHashMapUnmanaged(u32, void) = .empty;
            for (in.locs) |loc| if (loc.tag == .spill) try spills.put(a, loc.val, {});
            for (spills.keys()[1..], spills.keys()[0 .. spills.count() - 1]) |x, y| {
                const locs = try a.dupe(@TypeOf(in.locs[0]), in.locs);
                for (locs) |*loc| if (loc.tag == .spill and loc.val == x) {
                    loc.val = y;
                };
                var bad = in;
                bad.locs = locs;
                try self.plant(.reuse_slot, bad, .{ .isa = isa, .sp_slots = .{ x, y } });
            }
            for (in.jumps, 0..) |j, k| {
                const jumps = try a.dupe(check.Jump, in.jumps);
                jumps[k].target = (j.target + 1) % @as(u32, @intCast(in.starts.len));
                var bad = in;
                bad.jumps = jumps;
                try self.plant(.wrong_edge, bad, plain);
            }
        }
    };
}

test "planted allocation faults are all refused" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m = try busy(testing.allocator);
    defer m.deinit(testing.allocator);
    inline for (.{ @import("aarch64/regalloc_decode.zig"), @import("x86_64/regalloc_decode.zig") }, 0..) |decode, isa| {
        const modes = if (isa == 0) .{arm.CodegenMode.native} else .{ x86.CodegenMode.native, x86.CodegenMode.native_win64 };
        inline for (modes) |mode| {
            var planter = Planter(decode){ .a = a };
            decode.witness = &planter.witness;
            defer decode.witness = null;
            var out = try if (isa == 0) arm.compileModule(a, &m, mode, .native()) else x86.compileModule(a, &m, mode);
            out.deinit(a);
            for (std.enums.values(Plant)) |kind| {
                errdefer std.debug.print("{t} {t}: nothing planted\n", .{ mode, kind });
                try testing.expect(planter.tried.get(kind) != 0);
            }
            try testing.expectEqual(0, planter.missed);
        }
    }
}

/// Flips each bit of each word that the peephole returned for a real module.
const Flipper = struct {
    const proof = @import("aarch64/peephole_check.zig");
    witness: proof.Witness = .{ .see = see },
    a: std.mem.Allocator,
    tried: u32 = 0,
    passed: u32 = 0,

    fn see(w: *proof.Witness, in: proof.Input) void {
        const self: *Flipper = @fieldParentPtr("witness", w);
        self.all(in) catch |err| std.debug.panic("flipping failed: {t}", .{err});
    }
    fn all(self: *Flipper, in: proof.Input) !void {
        const words = try self.a.dupe(u32, in.new.words);
        var bad = in;
        bad.new.words = words;
        for (words, 0..) |word, k| for (0..32) |bit| {
            words[k] = word ^ @as(u32, 1) << @intCast(bit);
            defer words[k] = word;
            self.tried += 1;
            var fault: proof.Fault = .{};
            if (proof.run(self.a, bad, &fault)) |_| {
                if (@import("aarch64/tests/peephole.zig").harmless(word, @intCast(bit))) continue;
                self.passed += 1;
                std.debug.print("word {d} 0x{x} passed as 0x{x}\n", .{ k, word, words[k] });
            } else |err| if (err != error.WrongPeephole) return err;
        };
    }
};

test "every flipped bit after the aarch64 peephole is refused in a busy module" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    var m = try busy(testing.allocator);
    defer m.deinit(testing.allocator);
    var flipper = Flipper{ .a = arena.allocator() };
    Flipper.proof.witness = &flipper.witness;
    defer Flipper.proof.witness = null;
    var out = try arm.compileModule(arena.allocator(), &m, .native, .native());
    out.deinit(arena.allocator());
    try testing.expect(flipper.tried > 5000);
    try testing.expectEqual(0, flipper.passed);
}

test "an incoming argument area survives a realigned stack on x86-64" {
    const a = testing.allocator;
    var m = ssa.Module{};
    defer m.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "area", &.{ .u64, .u64, .u64, .u64, .u64, .u64, .u64 }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    try b.sealBlock(0);
    const slot = try b.stackAlloc(64, 64);
    const area = try b.argumentArea(.incoming, 16);
    try b.store64(slot, try b.load64(area, 8), 0);
    try b.ret(try b.sub(try b.load64(slot, 0), try b.param(6)));
    _ = try m.addFunction(a, try b.finish());
    for ([_]x86.CodegenMode{ .native, .native_win64 }) |mode| {
        var out = try x86.compileModule(a, &m, mode);
        out.deinit(a);
    }
}

test "two equal constants from earlier blocks keep a register each" {
    const a = testing.allocator;
    var m = ssa.Module{};
    defer m.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "twins", &.{}, .u64);
    defer b.deinit();
    var at: [3]u32 = undefined;
    for (&at) |*x| x.* = try b.createBlock();
    var eight: [2]u32 = undefined;
    for (&eight, 0..) |*x, i| {
        b.switchToBlock(at[i]);
        x.* = try b.constU64(8);
        try b.jump(at[i + 1]);
        try b.sealBlock(at[i]);
    }
    b.switchToBlock(at[2]);
    try b.sealBlock(at[2]);
    try b.ret(try b.add(eight[0], eight[1]));
    _ = try m.addFunction(a, try b.finish());
    for ([_]x86.CodegenMode{ .native, .native_win64 }) |mode| {
        var out = try x86.compileModule(a, &m, mode);
        out.deinit(a);
    }
}
