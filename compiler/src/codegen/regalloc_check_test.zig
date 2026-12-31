//! Planted faults: every one of them must be refused on both ISAs.
const std = @import("std");
const testing = std.testing;
const ssa = @import("../ir/ssa/mod.zig");
const check = @import("regalloc_check.zig");
const x86 = @import("x86_64.zig");
const arm = @import("aarch64.zig");
const Step = check.Step;
const regalloc_decode = @import("aarch64/regalloc_decode.zig");
const debug = std.debug;
const enums = std.enums;
const heap = std.heap;
const mem = std.mem;
const Allocator = std.mem.Allocator;

const Plant = enum {
    drop_move,
    drop_reload,
    drop_spill,
    exchange_operands,
    exchange_sources,
    reuse_slot,
    forget_clobber,
    unsaved_register,
    wrong_edge,
    wrong_landing,
};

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
            return self.changed(pos, self.isa.decode(pos) orelse return null);
        }

        pub fn given(self: Self, pos: u32, code: ssa.Encoded, sources: u8, words: bool) ?Step {
            if (!@hasDecl(Isa, "given")) return null;
            return self.changed(pos, self.isa.given(pos, code, sources, words) orelse return null);
        }

        fn changed(self: Self, pos: u32, step: Step) Step {
            var s = step;
            if (mem.findScalar(u32, self.dropped, pos) != null) {
                if (s.kind == .push) return .{ .kind = .sp_set, .a = check.SP, .disp = -8, .next = s.next };
                if (s.kind == .pop) return .{ .kind = .sp_set, .a = check.SP, .disp = 8, .next = s.next };
                return .{ .kind = .nop, .next = s.next };
            }
            if (self.exchanged == pos) mem.swap(u8, &s.a, &s.b);
            if (self.crossed) |pair| {
                if (pos == pair[0] or pos == pair[1]) {
                    const other = self.isa.decode(if (pos == pair[0]) pair[1] else pair[0]).?;
                    s.kind = other.kind;
                    s.a = other.a;
                    s.base = other.base;
                    s.disp = other.disp;
                }
            }
            if (self.sp_slots) |k| {
                if (s.base == check.SP and s.disp == k[0]) {
                    s.disp = k[1];
                }
            }
            if (self.rename) |r| {
                if (pos >= self.from) {
                    inline for (.{ "rd", "rd2", "a", "b", "c", "base", "index" }) |name| {
                        if (@field(s, name) == r[0]) @field(s, name) = r[1];
                    }
                }
            }
            return s;
        }
    };
}

/// Ten arguments, a pair result, a loop that exchanges two values and more
/// live values than either ISA has registers. Only subtraction joins them,
/// so exchanged operands always matter.
fn busy(a: Allocator) !ssa.Module {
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

/// A call of itself with a landing pad. All but the result is live only into the pad, more of it
/// than there are callee-saved registers. Both blocks compute with what they receive: a value that
/// is only copied stays in two registers, and a fault that reads the other one is no fault.
fn cleanup(a: Allocator) !ssa.Module {
    var m = ssa.Module{};
    errdefer m.deinit(a);
    const types: [10]ssa.IrType = @splat(.u64);
    var b = try ssa.SsaBuilder.init(a, "cleanup", &types, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    try b.sealBlock(0);
    var p: [10]u32 = undefined;
    for (&p, 0..) |*v, i| v.* = try b.param(@intCast(i));
    var v: [32]u32 = undefined;
    v[0] = try b.sub(p[0], p[1]);
    for (1..v.len) |i| v[i] = try b.sub(v[i - 1], p[(i + 1) % p.len]);
    const result = try b.call(0, .u64, v[0..10]);
    const normal = try b.createBlock();
    const pad = try b.createBlock();
    try b.unwind(normal, pad);
    b.switchToBlock(normal);
    try b.sealBlock(normal);
    try b.ret(try b.sub(result, try b.constU64(7)));
    b.switchToBlock(pad);
    try b.sealBlock(pad);
    var sum = try b.sub(try b.caught(.cleanup), v[0]);
    for (v[1..]) |one| sum = try b.sub(sum, one);
    try b.ret(sum);
    _ = try m.addFunction(a, try b.finish());
    return m;
}

fn Planter(comptime decode: type) type {
    return struct {
        const Self = @This();
        const Isa = decode.Decoder;
        witness: decode.Witness = .{ .see = see },
        a: Allocator,
        tried: enums.EnumArray(Plant, u32) = .initFill(0),
        missed: u32 = 0,

        fn see(w: *decode.Witness, in: check.Input, isa: Isa) void {
            const self: *Self = @fieldParentPtr("witness", w);
            self.all(in, isa) catch |err| debug.panic("planting failed: {t}", .{err});
        }

        fn framed(in: check.Input, s: Step) bool {
            return s.base == check.SP or (s.base != check.NO and s.base == in.abi.frame);
        }

        /// The `stack_alloc` object containing `[s.disp, s.disp + s.width)`, if `s` is a direct SP load from one.
        fn stackObject(in: check.Input, s: Step) ?usize {
            if (s.kind != .load or s.base != check.SP) return null;
            for (in.f.insts.items(.op), in.locs, 0..) |op, loc, i| {
                if (op != .stack_alloc or loc.tag != .stack_obj) continue;
                const size = in.f.insts.items(.lhs)[i];
                if (s.disp >= loc.val and s.disp + s.width <= loc.val + size) return i;
            }
            return null;
        }

        fn plant(self: *Self, kind: Plant, in: check.Input, isa: Faulty(Isa)) !void {
            self.tried.getPtr(kind).* += 1;
            var fault: check.Fault = .{};
            if (check.For(Faulty(Isa)).run(self.a, in, isa, &fault)) |_| {
                self.missed += 1;
                debug.print("missed {t}: {any} {any} {any} {any} {any}\n", .{
                    kind,
                    isa.dropped,
                    isa.exchanged,
                    isa.crossed,
                    isa.sp_slots,
                    isa.rename,
                });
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
            var touched_spills: std.AutoHashMapUnmanaged(i64, void) = .empty;
            while (pos < in.end) {
                const s = isa.decode(pos).?;
                if (s.base == check.SP) try touched_spills.put(a, s.disp, {});
                const frame = framed(in, s);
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
                    if (last) |l| {
                        // Exchanging field offsets within the same stack object is not an allocation fault.
                        const same_object = if (stackObject(in, l[1])) |obj| stackObject(in, s) == obj else false;
                        if (l[0] >= in.starts[0] and !same_object) {
                            try self.plant(.exchange_sources, in, .{ .isa = isa, .crossed = .{ l[0], pos } });
                        }
                    }
                    last = .{ pos, s };
                } else last = null;
                if ((s.kind == .store or s.kind == .push) and pos < in.starts[0]) {
                    for ([_]u8{ s.a, s.b }) |r| {
                        if (r < 64 and r != in.abi.frame and in.abi.preserved >> @intCast(r) & 1 != 0) {
                            try saves.put(a, r, {});
                        }
                    }
                }
                pos = s.next;
            }
            for (saves.keys()) |r| {
                var dropped: std.ArrayListUnmanaged(u32) = .empty;
                pos = 0;
                while (pos < in.end) {
                    const s = isa.decode(pos).?;
                    const is_save_op = framed(in, s) or s.kind == .push or s.kind == .pop;
                    if (is_save_op and
                        (if (pos < in.starts[0]) s.a == r or s.b == r else s.rd == r or s.rd2 == r) and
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
            for (in.locs) |loc| {
                if (loc.tag == .reg and in.abi.preserved >> @intCast(loc.val) & 1 != 0) try homes.put(a, loc.val, {});
            }
            for (homes.keys()) |r| {
                const locs = try a.dupe(@TypeOf(in.locs[0]), in.locs);
                for (locs) |*loc| {
                    if (loc.tag == .reg and loc.val == r) {
                        loc.val = clobbered;
                    }
                }
                var bad = in;
                bad.locs = locs;
                try self.plant(.forget_clobber, bad, .{ .isa = isa, .rename = .{ @intCast(r), clobbered } });
            }
            var spills: std.AutoArrayHashMapUnmanaged(u32, void) = .empty;
            // Only alias spill slots actually accessed in machine code (folded compares/addresses emit no SP ops).
            for (in.locs) |loc| {
                if (loc.tag == .spill and touched_spills.contains(loc.val)) try spills.put(a, loc.val, {});
            }
            if (spills.count() != 0) {
                for (spills.keys()[1..], spills.keys()[0 .. spills.count() - 1]) |x, y| {
                    const locs = try a.dupe(@TypeOf(in.locs[0]), in.locs);
                    for (locs) |*loc| {
                        if (loc.tag == .spill and loc.val == x) {
                            loc.val = y;
                        }
                    }
                    var bad = in;
                    bad.locs = locs;
                    try self.plant(.reuse_slot, bad, .{ .isa = isa, .sp_slots = .{ x, y } });
                }
            }
            for (in.jumps, 0..) |j, k| {
                const jumps = try a.dupe(check.Jump, in.jumps);
                jumps[k].target = (j.target + 1) % @as(u32, @intCast(in.starts.len));
                var bad = in;
                bad.jumps = jumps;
                try self.plant(.wrong_edge, bad, plain);
            }
            for (in.landings, 0..) |l, k| {
                var bad = in;
                bad.landings = in.landings[0..k];
                try self.plant(.wrong_landing, bad, plain);
                for ([_]check.Landing{
                    .{ .returns = isa.decode(l.returns).?.next, .pad = l.pad, .catches = l.catches },
                    .{ .returns = l.returns, .pad = in.starts[0], .catches = l.catches },
                }) |wrong| {
                    const landings = try a.dupe(check.Landing, in.landings);
                    landings[k] = wrong;
                    bad.landings = landings;
                    try self.plant(.wrong_landing, bad, plain);
                }
            }
        }
    };
}

test "a call that leaves an argument or takes a result in another register than the callee is refused" {
    const a = testing.allocator;
    // The callee takes a word and gives one.
    for ([_]struct { args: []const ssa.IrType, result: ssa.IrType = .u64, right: bool = false }{
        .{ .args = &.{.u64}, .right = true },
        .{ .args = &.{.ptr}, .result = .ptr, .right = true },
        .{ .args = &.{.u64}, .result = .void, .right = true },
        .{ .args = &.{.f64} },
        .{ .args = &.{.u32} },
        .{ .args = &.{.f32} },
        .{ .args = &.{} },
        .{ .args = &.{ .u64, .u64 } },
        .{ .args = &.{.u64}, .result = .f64 },
        .{ .args = &.{.u64}, .result = .u32 },
    }) |row| {
        var m = ssa.Module{};
        defer m.deinit(a);
        for ([_]bool{ true, false }) |callee| {
            const params: []const ssa.IrType = if (callee) &.{.u64} else row.args;
            var b = try ssa.SsaBuilder.init(a, if (callee) "callee" else "caller", params, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            try b.sealBlock(0);
            var args: [2]u32 = undefined;
            for (params, 0..) |_, k| args[k] = try b.param(@intCast(k));
            if (!callee) _ = try b.call(0, row.result, args[0..params.len]);
            try b.ret(if (callee) args[0] else try b.constU64(0));
            _ = try m.addFunction(a, try b.finish());
        }
        try if (row.right) check.signatures(&m) else testing.expectError(error.WrongAllocation, check.signatures(&m));
    }
}

test "planted allocation faults are all refused" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_]bool{ false, true }) |pad| {
        var m = try if (pad) cleanup(testing.allocator) else busy(testing.allocator);
        defer m.deinit(testing.allocator);
        try plantAll(a, &m, pad);
    }
}

/// A loop over more vectors than calls leave registers for. Then it returns, or gives its place to itself with `become`.
fn wide(a: Allocator, become: bool) !ssa.Module {
    // Keep all saved registers busy even when the exit shares the backedge values.
    const count = 32;
    var m = ssa.Module{};
    errdefer m.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "wide", &.{ .ptr, .u64 }, .void);
    defer b.deinit();
    const entry = try b.createBlock();
    const loop = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    const p = try b.param(0);
    for (0..count) |v| try b.writeVar(@intCast(v), entry, try b.load128(.u8x16, p, @intCast(16 * v)));
    const n = try b.param(1);
    try b.jump(loop);
    b.switchToBlock(loop);
    for (0..count) |v| {
        const x = try b.readVar(@intCast(v), loop);
        const y = try b.readVar(@intCast((v + 1) % count), loop);
        // Exchanging the two reloads must change what the operation computes.
        try b.writeVar(@intCast(v), loop, try b.v128(.vsub_u32x4, x, y));
    }
    try b.branch(n, loop, exit);
    b.switchToBlock(exit);
    for (0..count) |v| try b.store128(p, try b.readVar(@intCast(v), exit), @intCast(16 * v));
    if (become) {
        _ = try b.call(0, .void, &.{ p, try b.constU64(0) });
        try b.tailRet(null);
    } else try b.ret(ssa.NONE);
    for ([_]ssa.BlockId{ entry, loop, exit }) |k| try b.sealBlock(k);
    _ = try m.addFunction(a, try b.finish());
    return m;
}

test "a vector register that the caller wants back and does not get is refused, at a return and at a tail call" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const decode = regalloc_decode;
    for ([_]bool{ false, true }) |become| {
        const m = try wide(a, become);
        var planter = Planter(decode){ .a = a };
        decode.witness = &planter.witness;
        defer decode.witness = null;
        var out = try arm.compileModule(a, &m, .native, .native());
        defer out.deinit(a);
        // v8 to v15, and with a call the two registers of the frame record.
        try testing.expectEqual(@as(u32, if (become) 10 else 8), planter.tried.get(.unsaved_register));
        try testing.expectEqual(0, planter.missed);
    }
}

fn plantAll(a: Allocator, m: *const ssa.Module, pad: bool) !void {
    inline for (.{ regalloc_decode, @import("x86_64/regalloc_decode.zig") }, 0..) |decode, isa| {
        const modes = if (isa == 0)
            .{arm.CodegenMode.native}
        else
            .{ x86.CodegenMode.native, x86.CodegenMode.native_windows };
        inline for (modes) |mode| {
            var planter = Planter(decode){ .a = a };
            decode.witness = &planter.witness;
            defer decode.witness = null;
            const compiled = if (isa == 0) arm.compileModule(a, m, mode, .native()) else x86.compileModule(a, m, mode);
            if (pad) try testing.expectError(error.NoUnwindTables, compiled) else {
                var out = try compiled;
                out.deinit(a);
            }
            for (enums.values(Plant)) |kind| {
                if (kind == @as(Plant, if (pad) .wrong_edge else .wrong_landing)) continue;
                errdefer debug.print("{t} {t}: nothing planted\n", .{ mode, kind });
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
    a: Allocator,
    tried: u32 = 0,
    passed: u32 = 0,
    landings: u32 = 0,

    fn see(w: *proof.Witness, in: proof.Input) void {
        const self: *Flipper = @fieldParentPtr("witness", w);
        self.all(in) catch |err| debug.panic("flipping failed: {t}", .{err});
    }

    /// True when flipping `bit` at `k` only swaps one source register for an earlier straight-line
    /// copy (`mov r_a, r_b`) whose two registers are both unmodified up to `k`.
    fn aliasFlip(words: []const u32, k: usize, bit: u5) bool {
        const dec = regalloc_decode.Decoder{ .words = words };
        const orig = dec.decode(@intCast(k)) orelse return false;
        var one = [_]u32{words[k] ^ (@as(u32, 1) << bit)};
        const alt = (regalloc_decode.Decoder{ .words = &one }).decode(0) orelse return false;
        if (orig.kind != alt.kind or orig.rd != alt.rd or orig.rd2 != alt.rd2 or
            orig.base != alt.base or orig.index != alt.index or orig.width != alt.width or
            orig.signed != alt.signed or orig.order != alt.order or orig.mem_arith != alt.mem_arith or
            orig.flags_in != alt.flags_in or orig.flags_out != alt.flags_out or
            orig.flags_clobber != alt.flags_clobber or orig.imm != alt.imm or
            orig.disp != alt.disp or orig.keep != alt.keep)
        {
            return false;
        }
        var r_old: u8 = check.NO;
        var r_new: u8 = check.NO;
        const pairs = [_][2]u8{ .{ orig.a, alt.a }, .{ orig.b, alt.b }, .{ orig.c, alt.c } };
        for (pairs) |pair| {
            if (pair[0] == pair[1]) continue;
            if (r_old != check.NO) return false;
            r_old = pair[0];
            r_new = pair[1];
        }
        if (r_old == check.NO or r_old >= check.FP or r_new >= check.FP) return false;
        var j = k;
        while (j > 0) {
            j -= 1;
            const s = dec.decode(@intCast(j)) orelse return false;
            switch (s.kind) {
                .jump, .jump_reg, .cond, .call, .call_reg, .ret, .trap, .syscall => return false,
                else => {},
            }
            if (s.kind == .move and s.width == 8 and
                ((s.rd == r_old and s.a == r_new) or (s.rd == r_new and s.a == r_old)))
            {
                return true;
            }
            if (s.rd == r_old or s.rd == r_new or s.rd2 == r_old or s.rd2 == r_new) return false;
        }
        return false;
    }

    fn all(self: *Flipper, in: proof.Input) !void {
        const words = try self.a.dupe(u32, in.new.words);
        var bad = in;
        bad.new.words = words;
        for (words, 0..) |word, k| {
            for (0..32) |bit| {
                words[k] = word ^ @as(u32, 1) << @intCast(bit);
                defer words[k] = word;
                self.tried += 1;
                var fault: proof.Fault = .{};
                if (proof.run(self.a, bad, &fault)) |_| {
                    if (@import("aarch64/tests/peephole_check.zig").harmless(word, @intCast(bit))) continue;
                    words[k] = word;
                    if (aliasFlip(words, k, @intCast(bit))) continue;
                    self.passed += 1;
                    debug.print("word {d} 0x{x} passed as 0x{x}\n", .{
                        k,                                     word,
                        word ^ (@as(u32, 1) << @intCast(bit)),
                    });
                } else |err| if (err != error.WrongPeephole) return err;
            }
        }
        for (in.new.landings, 0..) |l, k| {
            for ([_]check.Landing{
                .{ .returns = l.returns + 1, .pad = l.pad, .catches = l.catches },
                .{ .returns = l.returns, .pad = l.pad + 1, .catches = l.catches },
                .{ .returns = l.returns, .pad = l.pad, .catches = !l.catches },
            }) |wrong| {
                const landings = try self.a.dupe(check.Landing, in.new.landings);
                landings[k] = wrong;
                bad.new.landings = landings;
                var fault: proof.Fault = .{};
                try testing.expectError(error.WrongPeephole, proof.run(self.a, bad, &fault));
                self.landings += 1;
            }
        }
    }
};

test "every flipped bit after the aarch64 peephole is refused in a busy module" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    var m = try busy(testing.allocator);
    defer m.deinit(testing.allocator);
    var unwinds = try cleanup(testing.allocator);
    defer unwinds.deinit(testing.allocator);
    var flipper = Flipper{ .a = arena.allocator() };
    Flipper.proof.witness = &flipper.witness;
    defer Flipper.proof.witness = null;
    var out = try arm.compileModule(arena.allocator(), &m, .native, .native());
    out.deinit(arena.allocator());
    try testing.expectError(error.NoUnwindTables, arm.compileModule(arena.allocator(), &unwinds, .native, .native()));
    try testing.expect(flipper.landings != 0);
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
    const area = try b.argumentArea(.incoming, 16, .system);
    try b.store64(slot, try b.load64(area, 8), 0);
    try b.ret(try b.sub(try b.load64(slot, 0), try b.param(6)));
    _ = try m.addFunction(a, try b.finish());
    for ([_]x86.CodegenMode{ .native, .native_windows }) |mode| {
        var out = try x86.compileModule(a, &m, mode);
        out.deinit(a);
    }
}

/// The machine code of the function that calls another one, before the caller's address is known.
fn Caller(comptime decode: type) type {
    return struct {
        const Self = @This();
        witness: decode.Witness = .{ .see = see },
        a: Allocator,
        code: []const u8 = &.{},
        landings: usize = 0,
        lost: u64 = 0,
        volatiles: u64 = 0,

        fn see(w: *decode.Witness, in: check.Input, isa: decode.Decoder) void {
            const self: *Self = @fieldParentPtr("witness", w);
            const call: u32 = @intCast(mem.findScalar(ssa.Op, in.f.insts.items(.op), .call) orelse return);
            const bytes = if (@hasField(decode.Decoder, "words")) mem.sliceAsBytes(isa.words) else isa.code;
            self.code = self.a.dupe(u8, bytes) catch @panic("out of memory");
            self.landings = in.landings.len;
            self.lost = in.lost(call);
            self.volatiles = in.abi.volatiles;
        }
    };
}

test "a landing pad costs a returning call nothing, and the proof takes every volatile register for lost there" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    // Only a leaf has a summary of the registers it writes, which a call with a pad may not use.
    for ([_]ssa.FnId{ 0, 1 }) |callee| try callForms(arena.allocator(), callee);
}

fn callForms(a: Allocator, callee: ssa.FnId) !void {
    const Form = enum { plain, idle_pad, busy_pad };
    var modules: [3]ssa.Module = undefined;
    for (&modules, enums.values(Form)) |*m, form| {
        m.* = .{};
        var b = try ssa.SsaBuilder.init(a, "caller", &.{ .u64, .u64 }, .u64);
        b.switchToBlock(try b.createBlock());
        try b.sealBlock(0);
        const x = try b.param(0);
        const y = try b.param(1);
        const result = try b.call(callee, .u64, &.{ x, y });
        const pad = if (form == .plain) null else blk: {
            const normal = try b.createBlock();
            const pad = try b.createBlock();
            try b.unwind(normal, pad);
            try b.sealBlock(normal);
            try b.sealBlock(pad);
            b.switchToBlock(normal);
            break :blk pad;
        };
        try b.ret(try b.sub(result, y));
        if (pad) |block| {
            b.switchToBlock(block);
            const exception = try b.caught(.cleanup);
            if (form == .idle_pad) try b.trap() else try b.ret(try b.sub(try b.reinterpret(exception, .u64), x));
        }
        _ = try m.addFunction(a, try b.finish());
        var leaf = try ssa.SsaBuilder.init(a, "leaf", &.{ .u64, .u64 }, .u64);
        leaf.switchToBlock(try leaf.createBlock());
        try leaf.sealBlock(0);
        try leaf.ret(try leaf.sub(try leaf.param(0), try leaf.param(1)));
        _ = try m.addFunction(a, try leaf.finish());
    }
    try testing.expectEqualSlices(
        ssa.Op,
        &.{ .block, .param, .param, .call, .sub, .ret },
        modules[0].functions.items[0].insts.items(.op),
    );

    inline for (.{ regalloc_decode, @import("x86_64/regalloc_decode.zig") }, 0..) |decode, isa| {
        const modes = if (isa == 0)
            .{arm.CodegenMode.native}
        else
            .{ x86.CodegenMode.native, x86.CodegenMode.native_windows };
        inline for (modes) |mode| {
            var seen: [3]Caller(decode) = @splat(.{ .a = a });
            for (&modules, &seen, enums.values(Form)) |*m, *caller, form| {
                errdefer debug.print("{t} {t}\n", .{ mode, form });
                decode.witness = &caller.witness;
                defer decode.witness = null;
                const compiled = if (isa == 0)
                    arm.compileModule(a, m, mode, .native())
                else
                    x86.compileModule(a, m, mode);
                if (form == .plain) _ = try compiled else try testing.expectError(error.NoUnwindTables, compiled);
                try testing.expectEqual(@intFromBool(form != .plain), caller.landings);
                if (form != .plain) try testing.expectEqual(caller.volatiles, caller.lost);
            }
            if (callee == 1) try testing.expect(seen[0].lost & 0xffff != seen[0].volatiles & 0xffff);
            try testing.expect(seen[0].code.len != 0);
            if (callee == 0) try testing.expect(mem.startsWith(u8, seen[1].code, seen[0].code));
        }
    }
}

test "a reused floating divisor is still the same constant" {
    const a = testing.allocator;
    inline for (.{ f32, f64 }) |Float| {
        const ty: ssa.IrType = if (Float == f32) .f32 else .f64;
        const Bits = if (Float == f32) u32 else u64;
        for ([_]Float{ 10, 100.5 }) |number| {
            var m = ssa.Module{};
            defer m.deinit(a);
            var b = try ssa.SsaBuilder.init(a, "divide", &.{ ty, ty }, ty);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            const x = try b.param(0);
            const y = try b.param(1);
            const scale = try b.constTyped(ty, @as(Bits, @bitCast(number)));
            const left = try b.fdiv(x, scale);
            const right = try b.fdiv(y, scale);
            try b.ret(try b.fsub(left, right));
            _ = try m.addFunction(a, try b.finish());
            // A denominator in the bank must still be refused in the numerator's place.
            const decode = regalloc_decode;
            var scratch = heap.ArenaAllocator.init(a);
            defer scratch.deinit();
            var planter = Planter(decode){ .a = scratch.allocator() };
            decode.witness = &planter.witness;
            defer decode.witness = null;
            var image = try arm.compileModule(a, &m, .native, .native());
            defer image.deinit(a);
            try testing.expect(planter.tried.get(.exchange_operands) >= 2);
            try testing.expectEqual(0, planter.missed);
            if (@import("jit.zig").arm_host) {
                var arena = try @import("jit.zig").JitArena.load(a, &image);
                defer arena.deinit();
                const run = try arena.getFn(*const fn (Float, Float) callconv(.c) Float, 0);
                try testing.expectEqual(@as(Float, 2), run(number * 3, number));
            }
        }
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
    for ([_]x86.CodegenMode{ .native, .native_windows }) |mode| {
        var out = try x86.compileModule(a, &m, mode);
        out.deinit(a);
    }
}

test "a phi that nothing reads takes no register from the phis beside it" {
    const a = testing.allocator;
    // A graph with a loop goes to the general allocator, one without to the forward one.
    for ([_]bool{ false, true }) |loops| {
        var m = ssa.Module{};
        defer m.deinit(a);
        const types: [4]ssa.IrType = @splat(.u64);
        var b = try ssa.SsaBuilder.init(a, "unread", &types, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.sealBlock(0);
        var p: [4]u32 = undefined;
        for (&p, 0..) |*v, i| v.* = try b.param(@intCast(i));
        const sides = [_]u32{ try b.createBlock(), try b.createBlock() };
        const joined = try b.createBlock();
        try b.branch(p[0], sides[0], sides[1]);
        for (sides, 0..) |side, k| {
            b.switchToBlock(side);
            try b.sealBlock(side);
            for (0..6) |x| try b.writeVar(@intCast(x), side, try b.sub(p[(x + k) % 4], p[(x + k + 1) % 4]));
            try b.jump(joined);
        }
        b.switchToBlock(joined);
        if (!loops) try b.sealBlock(joined);
        var read: [6]u32 = undefined;
        for (&read, 0..) |*v, x| v.* = try b.readVar(@intCast(x), joined);
        // Every second one stays unread.
        const sum = try b.sub(try b.sub(read[1], read[3]), read[5]);
        if (loops) {
            const done = try b.createBlock();
            for (0..6) |x| try b.writeVar(@intCast(x), joined, try b.sub(sum, p[x % 4]));
            try b.branch(sum, joined, done);
            try b.sealBlock(joined);
            b.switchToBlock(done);
            try b.sealBlock(done);
        }
        try b.ret(sum);
        _ = try m.addFunction(a, try b.finish());
        const f = &m.functions.items[0];
        var unread: usize = 0;
        for (f.insts.items(.op), 0..) |op, i| {
            if (op == .phi) {
                for (f.insts.items(.op), f.insts.items(.lhs), f.insts.items(.rhs)) |user, l, r| {
                    if (user == .sub and (l == i or r == i)) break;
                } else unread += 1;
            }
        }
        try testing.expectEqual(3, unread);
        for ([_]x86.CodegenMode{ .native, .native_windows }) |mode| {
            var out = try x86.compileModule(a, &m, mode);
            out.deinit(a);
        }
        var out = try arm.compileModule(a, &m, .native, .native());
        out.deinit(a);
    }
}

test "one of two ways gives the address of a place in the frame" {
    const a = testing.allocator;
    var m = ssa.Module{};
    defer m.deinit(a);
    for ([_]bool{ false, true }) |second| {
        var b = try ssa.SsaBuilder.init(a, "place", &.{ .ptr, .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const given = try b.param(0);
        const place = try b.stackAlloc(16, 16);
        try b.store64(place, try b.param(2), 8);
        const asked = try b.cmp(.cmp_eq, try b.param(1), try b.param(2));
        const from = if (second) try b.select(.u64, asked, given, place) else try b.select(.u64, asked, place, given);
        // The question and the pointer have other readers, so neither is part of the choice.
        try b.ret(try b.add(try b.load64(from, 8), try b.add(asked, given)));
        _ = try m.addFunction(a, try b.finish());
    }
    for ([_]x86.CodegenMode{ .native, .native_windows }) |mode| {
        var out = try x86.compileModule(a, &m, mode);
        out.deinit(a);
    }
    var out = try arm.compileModule(a, &m, .native, .native());
    out.deinit(a);
}

test "a word whose halves change places is accepted with and without the pass for rotations" {
    const a = testing.allocator;
    const passes = @import("../ir/passes.zig");
    const before = passes.left_out;
    defer passes.left_out = before;
    // Without the pass the back end sees two shifts and what joins them.
    for ([_]bool{ false, true }) |turned| {
        for ([_]u64{ 32, 8 }) |up| {
            for ([_]bool{ false, true }) |left_first| {
                for ([_]bool{ false, true }) |stored| {
                    passes.left_out = before;
                    if (!turned) passes.left_out.insert(.rotations);
                    var m = ssa.Module{};
                    defer m.deinit(a);
                    var b = try ssa.SsaBuilder.init(a, "turned", &.{ .u64, .ptr }, .u64);
                    defer b.deinit();
                    b.switchToBlock(try b.createBlock());
                    try b.sealBlock(0);
                    // The word is of use to nobody else, so its register is free for the result.
                    const x = try b.mul(try b.param(0), try b.constU64(0x0123_4567_89ab_cdef));
                    const counts = [2]u32{ try b.constU64(up), try b.constU64(64 - up) };
                    const first = if (left_first) try b.shl(x, counts[0]) else try b.lsr(x, counts[1]);
                    const second = if (left_first) try b.lsr(x, counts[1]) else try b.shl(x, counts[0]);
                    const whole = try b.bitOr(first, second);
                    if (stored) try b.store64(try b.param(1), whole, 0);
                    try b.ret(if (stored)
                        try b.constU64(0)
                    else
                        try b.reinterpret(try b.fneg(try b.reinterpret(whole, .f64)), .u64));
                    _ = try m.addFunction(a, try b.finish());

                    for ([_]x86.CodegenMode{ .native, .native_windows }) |mode| {
                        var out = try x86.compileModule(a, &m, mode);
                        out.deinit(a);
                    }
                    var out = try arm.compileModule(a, &m, .native, .native());
                    out.deinit(a);

                    var code = @import("tests/calling.zig").publish(a, &m) catch |e|
                        if (e == error.SkipZigTest) continue else return e;
                    defer code.deinit();
                    const run = try code.getFn(*const fn (u64, *u64) callconv(.c) u64, 0);
                    var place: u64 = 0;
                    const input: u64 = 0x8000_0000_7000_0001;
                    const want = std.math.rotl(u64, input *% 0x0123_4567_89ab_cdef, up);
                    const got = run(input, &place);
                    try testing.expectEqual(if (stored) 0 else want ^ (1 << 63), got);
                    try testing.expectEqual(if (stored) want else 0, place);
                }
            }
        }
    }
}

/// Hands the check one `extr` of two words, and then a function that turns one word, for which the machine wrote only
/// the shift. The shift and the whole share a home there and depend on the same word.
const Forgotten = struct {
    const machine = regalloc_decode;
    const Shifted = struct {
        isa: machine.Decoder,
        at: u32,

        pub fn decode(self: @This(), pos: u32) ?Step {
            var s = self.isa.decode(pos) orelse return null;
            if (pos == self.at) s.b = check.NO;
            return s;
        }
    };
    witness: machine.Witness = .{ .see = see },
    a: Allocator,
    seen: bool = false,

    fn see(w: *machine.Witness, in: check.Input, isa: machine.Decoder) void {
        const self: *Forgotten = @fieldParentPtr("witness", w);
        self.plant(in, isa) catch |err| debug.panic("planting failed: {t}", .{err});
    }

    fn plant(self: *Forgotten, in: check.Input, isa: machine.Decoder) !void {
        const ops = in.f.insts.items(.op);
        const row = struct {
            fn of(all: []const ssa.Op, op: ssa.Op) !u32 {
                return @intCast(mem.findScalar(ssa.Op, all, op) orelse return error.NoSuchRow);
            }
        }.of;
        const shift = try row(ops, .shl);
        const other = try row(ops, .lsr);
        const whole = try row(ops, .bit_or);
        // The three are one group, and its one instruction reads two registers.
        for (in.marks) |m| try testing.expect(m.inst != other and m.inst != whole);
        const at = for (in.marks) |m| {
            if (m.inst == shift) break m.pos;
        } else return error.NoSuchRow;
        const s = isa.decode(at) orelse return error.NoSuchRow;
        try testing.expect(s.a != check.NO and s.b != check.NO and s.a != s.b);

        var fault: check.Fault = .{};
        try check.For(Shifted).run(self.a, in, .{ .isa = isa, .at = ssa.NONE }, &fault);

        var f = try in.f.clone(self.a);
        f.insts.items(.lhs)[other] = f.insts.items(.lhs)[shift];
        const locs = try self.a.dupe(@TypeOf(in.locs[0]), in.locs);
        locs[shift] = locs[whole];
        var bad = in;
        bad.f = &f;
        bad.locs = locs;
        try testing.expectError(
            error.WrongAllocation,
            check.For(Shifted).run(self.a, bad, .{ .isa = isa, .at = at }, &fault),
        );
        try testing.expect(fault.have.tag == .id);
        try testing.expectEqual(shift, fault.have.val);
        self.seen = true;
    }
};

test "an indexed stack load from an adjacent field is refused" {
    const machine = regalloc_decode;
    const Probe = struct {
        witness: machine.Witness = .{ .see = see },
        a: Allocator,
        seen: bool = false,

        fn see(w: *machine.Witness, in: check.Input, isa: machine.Decoder) void {
            const self: *@This() = @fieldParentPtr("witness", w);
            self.plant(in, isa) catch |err| debug.panic("checking stack displacement: {t}", .{err});
        }

        fn plant(self: *@This(), in: check.Input, isa: machine.Decoder) !void {
            var fault = check.Fault{};
            try check.For(machine.Decoder).run(self.a, in, isa, &fault);
            var f = try in.f.clone(self.a);
            const load = mem.findScalar(ssa.Op, f.insts.items(.op), .load64).?;
            f.insts.items(.rhs)[load] = 8;
            var changed = in;
            changed.f = &f;
            try testing.expectError(
                error.WrongAllocation,
                check.For(machine.Decoder).run(self.a, changed, isa, &fault),
            );
            try testing.expect(fault.have.tag == .addr);
            self.seen = true;
        }
    };
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m = ssa.Module{};
    var b = try ssa.SsaBuilder.init(a, "stack field", &.{.u64}, .u64);
    b.switchToBlock(try b.createBlock());
    try b.sealBlock(0);
    const i = try b.param(0);
    const tab = try b.stackAlloc(64, 8);
    try b.store64(tab, try b.constU64(19), 16);
    try b.ret(try b.load64(try b.gep(tab, i, 8), 16));
    _ = try m.addFunction(a, try b.finish());
    var probe = Probe{ .a = a };
    machine.witness = &probe.witness;
    defer machine.witness = null;
    _ = try arm.compileModule(a, &m, .native, .native());
    try testing.expect(probe.seen);
}

test "add and sub on rematerialized interior stack address pass exact offset and reject wrong offset or reversed sub" {
    const x_decode = @import("x86_64/regalloc_decode.zig");
    const regalloc = @import("regalloc.zig");
    const Probe = struct {
        witness: x_decode.Witness = .{ .see = see },
        a: Allocator,
        seen: bool = false,

        fn see(w: *x_decode.Witness, in: check.Input, isa: x_decode.Decoder) void {
            const self: *@This() = @fieldParentPtr("witness", w);
            self.verify(in, isa) catch |err| debug.panic("checking remat interior addr: {t}", .{err});
        }

        fn verify(self: *@This(), in: check.Input, isa: x_decode.Decoder) !void {
            const ops = in.f.insts.items(.op);
            const lhs = in.f.insts.items(.lhs);
            const rhs = in.f.insts.items(.rhs);
            var remat_idx: ?u32 = null;
            for (ops, 0..) |op, idx| {
                if (op == .add and ops[lhs[idx]] == .stack_alloc and ops[rhs[idx]] == .const_u64) {
                    remat_idx = @intCast(idx);
                    break;
                }
            }
            const p_idx = remat_idx orelse return;
            var add0_idx: ?u32 = null;
            var add_idx: ?u32 = null;
            var add_rev_idx: ?u32 = null;
            var sub_idx: ?u32 = null;
            for (ops, 0..) |op, idx| {
                if (op == .add and lhs[idx] == p_idx and ops[rhs[idx]] == .const_u64 and
                    in.f.constValueAt(rhs[idx]) == 0)
                {
                    add0_idx = @intCast(idx);
                } else if (op == .add and lhs[idx] == p_idx and ops[rhs[idx]] == .const_u64 and
                    in.f.constValueAt(rhs[idx]) == 16)
                {
                    add_idx = @intCast(idx);
                } else if (op == .add and rhs[idx] == p_idx and ops[lhs[idx]] == .const_u64 and
                    in.f.constValueAt(lhs[idx]) == 24)
                {
                    add_rev_idx = @intCast(idx);
                } else if (op == .sub and lhs[idx] == p_idx and ops[rhs[idx]] == .const_u64 and
                    in.f.constValueAt(rhs[idx]) == 8)
                {
                    sub_idx = @intCast(idx);
                }
            }
            const q_add0 = add0_idx orelse return error.TestUnexpectedResult;
            const q_add = add_idx orelse return error.TestUnexpectedResult;
            const q_add_rev = add_rev_idx orelse return error.TestUnexpectedResult;
            const q_sub = sub_idx orelse return error.TestUnexpectedResult;
            try testing.expectEqual(.remat, in.locs[p_idx].tag);
            try testing.expect(in.locs[q_add0].tag == .reg or in.locs[q_add0].tag == .spill);
            try testing.expectEqual(.reg, in.locs[q_add].tag);
            try testing.expect(in.locs[q_add_rev].tag == .reg or in.locs[q_add_rev].tag == .spill);
            try testing.expectEqual(.reg, in.locs[q_sub].tag);

            var fault: check.Fault = .{};
            try check.For(x_decode.Decoder).run(self.a, in, isa, &fault);

            // Wrong offset on `add(remat_addr, const)` must fail with `result_not_in_home`.
            var bad_add = try in.f.clone(self.a);
            const add_k = bad_add.insts.items(.rhs)[q_add];
            bad_add.insts.items(.lhs)[add_k] = 24;
            var add_in = in;
            add_in.f = &bad_add;
            try testing.expectError(
                error.WrongAllocation,
                check.For(x_decode.Decoder).run(self.a, add_in, isa, &fault),
            );
            try testing.expectEqual(.result_not_in_home, fault.kind);
            try testing.expectEqual(q_add, fault.inst);
            try testing.expectEqual(.addr, fault.have.tag);

            // Reversed `sub(const, remat_addr)` is not `base - const` and must fail.
            var bad_sub = try in.f.clone(self.a);
            const sub_lhs = bad_sub.insts.items(.lhs)[q_sub];
            const sub_rhs = bad_sub.insts.items(.rhs)[q_sub];
            bad_sub.insts.items(.lhs)[q_sub] = sub_rhs;
            bad_sub.insts.items(.rhs)[q_sub] = sub_lhs;
            var sub_in = in;
            sub_in.f = &bad_sub;
            try testing.expectError(
                error.WrongAllocation,
                check.For(x_decode.Decoder).run(self.a, sub_in, isa, &fault),
            );
            try testing.expectEqual(.result_not_in_home, fault.kind);
            try testing.expectEqual(q_sub, fault.inst);
            try testing.expectEqual(.addr, fault.have.tag);

            self.seen = true;
        }
    };

    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    var m: ssa.Module = .{};
    var b = try ssa.SsaBuilder.init(a, "remat_addr_arith", &.{ .u64, .u64, .u64 }, .u64);
    b.switchToBlock(try b.createBlock());
    try b.sealBlock(0);
    const a0 = try b.param(0);
    const a1 = try b.param(1);
    const a2 = try b.param(2);
    const slot = try b.stackAlloc(64, 8);
    try b.store64(slot, a0, 8);
    const p = try b.add(slot, try b.constU64(8));
    // Keep `a0`, `a1`, `a2` live past the interior address so tight GPR pressure forces `p` to rematerialize.
    const live = try b.add(try b.add(a0, a1), a2);
    const q0 = try b.add(p, try b.constU64(0));
    const q1 = try b.add(p, try b.constU64(16));
    const q2 = try b.add(try b.constU64(24), p);
    const q3 = try b.sub(p, try b.constU64(8));
    const sum = try b.add(try b.add(q0, q1), try b.add(q2, q3));
    try b.ret(try b.add(sum, live));
    _ = try m.addFunction(a, try b.finish());

    const prev_withheld = regalloc.withheld;
    defer regalloc.withheld = prev_withheld;
    regalloc.withheld = ~((@as(u32, 1) << 7) | (@as(u32, 1) << 6) | (@as(u32, 1) << 8));

    var probe: Probe = .{ .a = a };
    x_decode.witness = &probe.witness;
    defer x_decode.witness = null;
    var x_code = try x86.compileModule(a, &m, .native);
    defer x_code.deinit(a);
    try testing.expect(probe.seen);

    regalloc.withheld = prev_withheld;
    var arm_code = try arm.compileModule(a, &m, .native, .native());
    defer arm_code.deinit(a);
}

test "a shift that stands where the whole word should be is refused, though both depend on one word" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m = ssa.Module{};
    var b = try ssa.SsaBuilder.init(a, "two words", &.{ .u64, .u64 }, .u64);
    b.switchToBlock(try b.createBlock());
    try b.sealBlock(0);
    const words = [2]u32{ try b.param(0), try b.param(1) };
    const half = try b.constU64(32);
    const high = try b.shl(words[0], half);
    const low = try b.lsr(words[1], half);
    try b.ret(try b.bitOr(high, low));
    _ = try m.addFunction(a, try b.finish());
    var forgotten = Forgotten{ .a = a };
    Forgotten.machine.witness = &forgotten.witness;
    defer Forgotten.machine.witness = null;
    _ = try arm.compileModule(a, &m, .native, .native());
    try testing.expect(forgotten.seen);
}

test "out-of-bounds stack_alloc access accepts exact native offset and rejects SFI, wrong offset, or wrong width" {
    const x_decode = @import("x86_64/regalloc_decode.zig");
    const Probe = struct {
        witness: x_decode.Witness = .{ .see = see },
        a: Allocator,
        seen: bool = false,

        fn see(w: *x_decode.Witness, in: check.Input, isa: x_decode.Decoder) void {
            const self: *@This() = @fieldParentPtr("witness", w);
            self.verify(in, isa) catch |err| debug.panic("checking oob stack_alloc: {t}", .{err});
        }

        fn verify(self: *@This(), in: check.Input, isa: x_decode.Decoder) !void {
            var fault: check.Fault = .{};
            // 1. Exact native out-of-bounds store passes regalloc_check.
            try check.For(x_decode.Decoder).run(self.a, in, isa, &fault);
            // 2. SFI mode must still reject out-of-bounds stack_alloc stores.
            var sfi_in = in;
            sfi_in.sfi = true;
            try testing.expectError(
                error.WrongAllocation,
                check.For(x_decode.Decoder).run(self.a, sfi_in, isa, &fault),
            );
            // 3. Mismatched SSA offset must still fail with frame_overlap.
            var bad_off = try in.f.clone(self.a);
            const st = mem.findScalar(ssa.Op, bad_off.insts.items(.op), .store64).?;
            bad_off.insts.items(.aux)[st] = 24;
            var off_in = in;
            off_in.f = &bad_off;
            try testing.expectError(
                error.WrongAllocation,
                check.For(x_decode.Decoder).run(self.a, off_in, isa, &fault),
            );
            try testing.expectEqual(.frame_overlap, fault.kind);
            // 4. Mismatched SSA width (store32 vs 8-byte emitted store) must still fail.
            var bad_w = try in.f.clone(self.a);
            bad_w.insts.items(.op)[st] = .store32;
            var w_in = in;
            w_in.f = &bad_w;
            try testing.expectError(error.WrongAllocation, check.For(x_decode.Decoder).run(self.a, w_in, isa, &fault));
            try testing.expectEqual(.frame_overlap, fault.kind);
            self.seen = true;
        }
    };
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: ssa.Module = .{};
    var b = try ssa.SsaBuilder.init(a, "oob_check", &.{ .u64, .u64 }, .u64);
    const entry = try b.createBlock();
    const dead_blk = try b.createBlock();
    const done = try b.createBlock();
    b.switchToBlock(entry);
    try b.sealBlock(entry);
    const flag = try b.param(0);
    const val = try b.param(1);
    const slot = try b.stackAlloc(24, 8);
    try b.branch(try b.cmp(.cmp_ne, flag, try b.constU64(0)), dead_blk, done);
    b.switchToBlock(dead_blk);
    try b.sealBlock(dead_blk);
    try b.store64(slot, val, 20);
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
    try b.ret(val);
    _ = try m.addFunction(a, try b.finish());

    var probe: Probe = .{ .a = a };
    x_decode.witness = &probe.witness;
    defer x_decode.witness = null;
    var x_code = try x86.compileModule(a, &m, .native);
    defer x_code.deinit(a);
    try testing.expect(probe.seen);
    var arm_code = try arm.compileModule(a, &m, .native, .native());
    defer arm_code.deinit(a);
}

test "pruned dead zero-shift passes regalloc_check on x86-64 and aarch64 while unemitted live zero-shift fails" {
    const x_decode = @import("x86_64/regalloc_decode.zig");
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    // 1. Dead `lsr(p1, 0)` next to a u32 SWAR popcnt triggers `BitCount.prune` to mark the zero-shift `.dead`.
    {
        var m: ssa.Module = .{};
        var b = try ssa.SsaBuilder.init(a, "dead_zero_shift", &.{ .u64, .u64 }, .u64);
        b.switchToBlock(try b.createBlock());
        try b.sealBlock(0);
        const p0 = try b.param(0);
        const p1 = try b.param(1);
        _ = try b.lsr(p1, try b.constU64(0));
        const x = try b.bitAnd(p0, try b.constU64(0xffff_ffff));
        const sub = try b.sub(x, try b.bitAnd(try b.lsr(x, try b.constU64(1)), try b.constU64(0x5555_5555)));
        const pairs = try b.add(
            try b.bitAnd(sub, try b.constU64(0x3333_3333)),
            try b.bitAnd(try b.lsr(sub, try b.constU64(2)), try b.constU64(0x3333_3333)),
        );
        const sum = try b.bitAnd(
            try b.add(pairs, try b.lsr(pairs, try b.constU64(4))),
            try b.constU64(0x0f0f_0f0f),
        );
        const res = try b.lsr(try b.mul(sum, try b.constU64(0x0101_0101)), try b.constU64(24));
        try b.ret(res);
        _ = try m.addFunction(a, try b.finish());
        var x_code = try x86.compileModule(a, &m, .native);
        defer x_code.deinit(a);
        var arm_code = try arm.compileModule(a, &m, .native, .native());
        defer arm_code.deinit(a);
    }
    // 2. Negative control: a live `lsr(p1, 0)` assigned a different home register whose move is dropped must fail.
    {
        const DropShift = struct {
            witness: x_decode.Witness = .{ .see = see },
            a: Allocator,
            seen: bool = false,

            fn see(w: *x_decode.Witness, in: check.Input, isa: x_decode.Decoder) void {
                const self: *@This() = @fieldParentPtr("witness", w);
                self.verify(in, isa) catch |err| debug.panic("checking live zero-shift: {t}", .{err});
            }

            fn verify(self: *@This(), in: check.Input, isa: x_decode.Decoder) !void {
                const lsr_id = mem.findScalar(ssa.Op, in.f.insts.items(.op), .lsr).?;
                // Drop the move emitted for `lsr(p1, 0)` while keeping its distinct home register so the
                // successor block expects `lsr`'s home to hold `lsr` (and must fail with `WrongAllocation`).
                var dropped_pos: u32 = 0;
                var dropped_end: u32 = 0;
                for (in.marks, 0..) |mk, idx| {
                    if (mk.inst == lsr_id and idx + 1 < in.marks.len and in.marks[idx + 1].pos > mk.pos) {
                        dropped_pos = mk.pos;
                        dropped_end = in.marks[idx + 1].pos;
                        break;
                    }
                }
                if (dropped_end <= dropped_pos) return;
                const marks = try self.a.dupe(check.Mark, in.marks);
                for (marks) |*mk| {
                    if (mk.inst == lsr_id) mk.pos = dropped_end;
                }
                var bad = in;
                bad.marks = marks;
                const faulty = Faulty(x_decode.Decoder){ .isa = isa, .dropped = &.{dropped_pos} };
                var fault: check.Fault = .{};
                try testing.expectError(
                    error.WrongAllocation,
                    check.For(Faulty(x_decode.Decoder)).run(self.a, bad, faulty, &fault),
                );
                const add_exit = in.f.blocks.items[1].inst_start + 1;
                try testing.expectEqual(.wrong_value, fault.kind);
                try testing.expectEqual(add_exit, fault.inst);
                self.seen = true;
            }
        };
        var m: ssa.Module = .{};
        var b = try ssa.SsaBuilder.init(a, "live_zero_shift", &.{ .u64, .u64 }, .u64);
        const entry = try b.createBlock();
        const exit = try b.createBlock();
        b.switchToBlock(entry);
        try b.sealBlock(entry);
        const p0 = try b.param(0);
        const p1 = try b.param(1);
        const sum0 = try b.add(p0, p1);
        const s = try b.lsr(p1, try b.constU64(0));
        // Keep `p1` live alongside `s` across the jump so `s` gets its own register and emits a real move.
        try b.jump(exit);
        b.switchToBlock(exit);
        try b.sealBlock(exit);
        try b.ret(try b.add(try b.add(sum0, s), p1));
        _ = try m.addFunction(a, try b.finish());
        var probe: DropShift = .{ .a = a };
        x_decode.witness = &probe.witness;
        defer x_decode.witness = null;
        var x_code = try x86.compileModule(a, &m, .native);
        defer x_code.deinit(a);
        try testing.expect(probe.seen);
    }
}

test "regalloc_check rejects swapped halves, missing narrow mask, missing upper extract, and bogus slot elision in fused pairs" {
    const x_decode = @import("x86_64/regalloc_decode.zig");
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // Build a module with a fused pair64 callee and a fused caller using load8(0) + load64(8).
    var m: ssa.Module = .{};
    const callee_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "callee_pair", &.{ .u64, .u64 }, .pair64);
        b.switchToBlock(try b.createBlock());
        try b.sealBlock(0);
        const p0 = try b.param(0);
        const p1 = try b.param(1);
        const lo = try b.add(p0, try b.constU64(1));
        const hi = try b.sub(p1, try b.constU64(2));
        const slot = try b.stackAlloc(16, 16);
        try b.store64(slot, lo, 0);
        try b.store64(slot, hi, 8);
        try b.ret(slot);
        break :blk try m.addFunction(a, try b.finish());
    };
    const caller_id = blk: {
        var b = try ssa.SsaBuilder.init(a, "caller_pair", &.{ .u64, .u64 }, .u64);
        b.switchToBlock(try b.createBlock());
        try b.sealBlock(0);
        const p0 = try b.param(0);
        const p1 = try b.param(1);
        const slot = try b.stackAlloc(16, 16);
        _ = try b.call(callee_id, .pair64, &.{ slot, p0, p1 });
        const lo8 = try b.load8(slot, 0);
        const hi = try b.load64(slot, 8);
        const slot2 = try b.stackAlloc(16, 16);
        _ = try b.call(callee_id, .pair64, &.{ slot2, hi, lo8 });
        try b.ret(try b.load64(slot2, 0));
        break :blk try m.addFunction(a, try b.finish());
    };
    _ = caller_id;

    const Probe = struct {
        witness: x_decode.Witness = .{ .see = see },
        a: Allocator,
        checked_ret_swap: bool = false,
        checked_call_swap: bool = false,
        checked_unmasked: bool = false,
        checked_win_upper: bool = false,
        win_mode: bool = false,

        fn see(w: *x_decode.Witness, in: check.Input, isa: x_decode.Decoder) void {
            const self: *@This() = @fieldParentPtr("witness", w);
            self.verify(in, isa) catch |err| debug.panic("fused pair negative control failed: {t}", .{err});
        }

        fn verify(self: *@This(), in: check.Input, isa: x_decode.Decoder) !void {
            const ops = in.f.insts.items(.op);
            // Callee: swap the two moves writing rax and rdx before `ret` -> must fail with `.wrong_return`.
            if (in.f.ret_type == .pair64 and !self.win_mode) {
                var pos: u32 = in.starts[0];
                var mv_rax: ?u32 = null;
                var mv_rdx: ?u32 = null;
                while (pos < in.body_end) {
                    const s = isa.decode(pos).?;
                    if (s.kind == .move and s.rd == 0) mv_rax = pos;
                    if (s.kind == .move and s.rd == 2) mv_rdx = pos;
                    pos = s.next;
                }
                if (mv_rax != null) {
                    const SwapRet = struct {
                        isa: x_decode.Decoder,
                        p0: u32,
                        p1: ?u32,

                        pub fn decode(s: @This(), p: u32) ?Step {
                            var step = s.isa.decode(p) orelse return null;
                            if (s.p1) |p1| {
                                if (p == s.p0) step.rd = 2 else if (p == p1) step.rd = 0;
                            } else if (p == s.p0) {
                                // `hi` was computed directly in `rdx`; feed `rdx` into `rax` too -> `.wrong_return`.
                                step.a = 2;
                            }
                            return step;
                        }
                    };
                    var fault: check.Fault = .{};
                    try testing.expectError(
                        error.WrongAllocation,
                        check.For(SwapRet).run(self.a, in, .{ .isa = isa, .p0 = mv_rax.?, .p1 = mv_rdx }, &fault),
                    );
                    try testing.expectEqual(.wrong_return, fault.kind);
                    self.checked_ret_swap = true;
                }
                return;
            }
            // Caller: find the call mark and inspect post-call instructions.
            const call_id = mem.findScalar(ssa.Op, ops, .call) orelse return;
            var group_start: u32 = 0;
            var group_end: u32 = in.body_end;
            for (in.marks, 0..) |mk, idx| {
                if (mk.inst == call_id) {
                    group_start = mk.pos;
                    if (idx + 1 < in.marks.len) group_end = in.marks[idx + 1].pos;
                    break;
                }
            }
            var call_end: u32 = 0;
            var mask_pos: ?u32 = null;
            var upper_pos: ?u32 = null;
            var move_hi_pos: ?u32 = null;
            var pos = group_start;
            while (pos < group_end) {
                const s = isa.decode(pos).?;
                if (s.kind == .call) call_end = s.next;
                if (call_end != 0 and pos >= call_end) {
                    if (s.kind == .mask and s.keep == 0xff) mask_pos = pos;
                    if (s.kind == .op and s.upper) upper_pos = pos;
                    if (!self.win_mode and s.kind == .move and s.a == 2) move_hi_pos = pos;
                }
                pos = s.next;
            }
            // 1. Turning the `load8` zero-extending mask into an unmasked 64-bit move must fail `.result_not_in_home`.
            if (mask_pos) |mp| {
                const Unmask = struct {
                    isa: x_decode.Decoder,
                    at: u32,

                    pub fn decode(s: @This(), p: u32) ?Step {
                        var step = s.isa.decode(p) orelse return null;
                        if (p == s.at) {
                            step.kind = .move;
                            step.width = 8;
                            step.keep = 0;
                        }
                        return step;
                    }
                };
                var fault: check.Fault = .{};
                try testing.expectError(
                    error.WrongAllocation,
                    check.For(Unmask).run(self.a, in, .{ .isa = isa, .at = mp }, &fault),
                );
                try testing.expectEqual(.result_not_in_home, fault.kind);
                self.checked_unmasked = true;
            }
            // 2. SysV: feeding `rax` (half 0) into `load64(slot, 8)` instead of `rdx` (half 1) must fail.
            if (!self.win_mode) {
                if (move_hi_pos) |hp| {
                    const WrongHalf = struct {
                        isa: x_decode.Decoder,
                        at: u32,

                        pub fn decode(s: @This(), p: u32) ?Step {
                            var step = s.isa.decode(p) orelse return null;
                            if (p == s.at) step.a = 0;
                            return step;
                        }
                    };
                    var fault: check.Fault = .{};
                    try testing.expectError(
                        error.WrongAllocation,
                        check.For(WrongHalf).run(self.a, in, .{ .isa = isa, .at = hp }, &fault),
                    );
                    try testing.expectEqual(.result_not_in_home, fault.kind);
                    self.checked_call_swap = true;
                }
            }
            // 3. Win64: dropping `psrldq xmm0, 8` (`s.upper`) leaves half 0 (`res(8)`) in half 1's home -> must fail.
            if (self.win_mode) {
                if (upper_pos) |up| {
                    const faulty = Faulty(x_decode.Decoder){ .isa = isa, .dropped = &.{up} };
                    var fault: check.Fault = .{};
                    try testing.expectError(
                        error.WrongAllocation,
                        check.For(Faulty(x_decode.Decoder)).run(self.a, in, faulty, &fault),
                    );
                    try testing.expectEqual(.result_not_in_home, fault.kind);
                    self.checked_win_upper = true;
                }
            }
        }
    };

    var probe: Probe = .{ .a = a };
    x_decode.witness = &probe.witness;
    defer x_decode.witness = null;
    var sysv_code = try x86.compileModule(a, &m, .native);
    defer sysv_code.deinit(a);
    try testing.expect(probe.checked_ret_swap);
    try testing.expect(probe.checked_call_swap);
    try testing.expect(probe.checked_unmasked);

    probe.win_mode = true;
    var win_code = try x86.compileModule(a, &m, .native_windows);
    defer win_code.deinit(a);
    try testing.expect(probe.checked_win_upper);

    // 4. Negative control: bogus elision (`loc[slot] = .none`) of a stack_alloc still read by a non-fused load must
    //    fail.
    {
        var bm: ssa.Module = .{};
        var b = try ssa.SsaBuilder.init(a, "bogus_elide", &.{.u64}, .u64);
        b.switchToBlock(try b.createBlock());
        try b.sealBlock(0);
        const x = try b.param(0);
        const slot = try b.stackAlloc(16, 16);
        try b.store64(slot, x, 0);
        try b.ret(try b.load64(slot, 0));
        _ = try bm.addFunction(a, try b.finish());

        const ElideProbe = struct {
            witness: x_decode.Witness = .{ .see = see },
            a: Allocator,
            refused: bool = false,

            fn see(w: *x_decode.Witness, in: check.Input, isa: x_decode.Decoder) void {
                const self: *@This() = @fieldParentPtr("witness", w);
                const locs = self.a.dupe(@import("common.zig").Loc, in.locs) catch unreachable;
                for (in.f.insts.items(.op), locs) |op, *loc| {
                    if (op == .stack_alloc) loc.* = .{};
                }
                var bad = in;
                bad.locs = locs;
                var fault: check.Fault = .{};
                if (check.For(x_decode.Decoder).run(self.a, bad, isa, &fault)) |_| {
                    debug.panic("bogus elision unexpectedly passed", .{});
                } else |_| if (fault.kind == .frame_overlap) self.refused = true;
            }
        };
        var ep: ElideProbe = .{ .a = a };
        x_decode.witness = &ep.witness;
        defer x_decode.witness = null;
        var bcode = try x86.compileModule(a, &bm, .native);
        defer bcode.deinit(a);
        try testing.expect(ep.refused);
    }

    // 5. Negative controls on non-fused pair `storeHalf`: misaligned store (`base + 4`), partial-width
    //    store (`width = 4`), altered temporary before store, and non-contiguous elision MUST all fail.
    {
        var nm: ssa.Module = .{};
        const n_callee = blk: {
            var b = try ssa.SsaBuilder.init(a, "nf_callee", &.{.u64}, .pair64);
            b.switchToBlock(try b.createBlock());
            try b.sealBlock(0);
            const x = try b.param(0);
            const slot = try b.stackAlloc(16, 16);
            try b.store64(slot, x, 0);
            try b.store64(slot, x, 8);
            try b.ret(slot);
            break :blk try nm.addFunction(a, try b.finish());
        };
        const n_caller = blk: {
            var b = try ssa.SsaBuilder.init(a, "nf_caller", &.{ .u64, .ptr }, .u64);
            b.switchToBlock(try b.createBlock());
            try b.sealBlock(0);
            const x = try b.param(0);
            const p = try b.param(1);
            const slot = try b.stackAlloc(16, 16);
            _ = try b.call(n_callee, .pair64, &.{ slot, x });
            try b.store64(p, x, 0);
            try b.ret(try b.add(try b.load64(slot, 0), try b.load64(slot, 8)));
            break :blk try nm.addFunction(a, try b.finish());
        };
        _ = n_caller;

        const StoreHalfProbe = struct {
            witness: x_decode.Witness = .{ .see = see },
            a: Allocator,
            refused_misalign: bool = false,
            refused_narrow: bool = false,
            refused_temp: bool = false,
            refused_non_contig: bool = false,

            fn see(w: *x_decode.Witness, in: check.Input, isa: x_decode.Decoder) void {
                const self: *@This() = @fieldParentPtr("witness", w);
                const call_id = mem.findScalar(ssa.Op, in.f.insts.items(.op), .call) orelse return;
                var first_store: ?u32 = null;
                var second_store: ?u32 = null;
                var pos = in.starts[0];
                var seen_call = false;
                while (pos < in.body_end) {
                    const s = isa.decode(pos).?;
                    if (s.kind == .call) seen_call = true;
                    if (seen_call and s.kind == .store and s.base == check.SP) {
                        if (first_store == null) {
                            first_store = pos;
                        } else {
                            second_store = pos;
                            break;
                        }
                    }
                    pos = s.next;
                }
                if (first_store) |sp| {
                    const MutStore = struct {
                        isa: x_decode.Decoder,
                        at: u32,
                        add_disp: i64 = 0,
                        new_width: ?u8 = null,

                        pub fn decode(s: @This(), p: u32) ?Step {
                            var step = s.isa.decode(p) orelse return null;
                            if (p == s.at) {
                                step.disp += s.add_disp;
                                if (s.new_width) |nw| step.width = nw;
                            }
                            return step;
                        }
                    };
                    // (a) Misalign the first pair-half store by +4 bytes -> must fail `.wrong_argument`.
                    var fault: check.Fault = .{};
                    if (check.For(MutStore).run(self.a, in, .{ .isa = isa, .at = sp, .add_disp = 4 }, &fault)) |_| {
                        debug.panic("misaligned storeHalf unexpectedly passed", .{});
                    } else |_| if (fault.kind == .wrong_argument) self.refused_misalign = true;
                    // (b) Partial 4-byte store into half 0 -> must fail `.wrong_argument`.
                    var fault_w: check.Fault = .{};
                    if (check.For(MutStore).run(self.a, in, .{ .isa = isa, .at = sp, .new_width = 4 }, &fault_w)) |_| {
                        debug.panic("narrow storeHalf unexpectedly passed", .{});
                    } else |_| if (fault_w.kind == .wrong_argument) self.refused_narrow = true;
                    // (c) Overwrite `rdx` with a `.temp` op before storing half 1 -> must fail `.wrong_argument`.
                    if (second_store) |_| {
                        const AlterRdx = struct {
                            isa: x_decode.Decoder,
                            at_first: u32,

                            pub fn decode(s: @This(), p: u32) ?Step {
                                var step = s.isa.decode(p) orelse return null;
                                if (p == s.at_first) {
                                    step = .{ .kind = .op, .rd = 2, .a = 2, .b = 0, .next = step.next };
                                }
                                return step;
                            }
                        };
                        var fault_t: check.Fault = .{};
                        if (check.For(AlterRdx).run(self.a, in, .{ .isa = isa, .at_first = sp }, &fault_t)) |_| {
                            debug.panic("altered temp storeHalf unexpectedly passed", .{});
                        } else |_| if (fault_t.kind == .wrong_argument) self.refused_temp = true;
                    }
                }
                // (d) Clearing the non-contiguous pair slot to `.none` must fail in `layout` with `.frame_overlap`.
                const locs = self.a.dupe(@import("common.zig").Loc, in.locs) catch unreachable;
                locs[in.f.callArgsOf(call_id)[0]] = .{};
                var bad = in;
                bad.locs = locs;
                var fault2: check.Fault = .{};
                if (check.For(x_decode.Decoder).run(self.a, bad, isa, &fault2)) |_| {
                    debug.panic("non-contiguous elided pair slot unexpectedly passed", .{});
                } else |_| if (fault2.kind == .frame_overlap) self.refused_non_contig = true;
            }
        };
        var shp: StoreHalfProbe = .{ .a = a };
        x_decode.witness = &shp.witness;
        defer x_decode.witness = null;
        var ncode = try x86.compileModule(a, &nm, .native);
        defer ncode.deinit(a);
        try testing.expect(shp.refused_misalign);
        try testing.expect(shp.refused_narrow);
        try testing.expect(shp.refused_temp);
        try testing.expect(shp.refused_non_contig);
    }
}

test "parallel signatures check passes valid modules and deterministically rejects mismatched calls" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    var m: ssa.Module = .{};
    var leaf = try ssa.SsaBuilder.init(a, "callee", &.{.f64}, .f64);
    defer leaf.deinit();
    leaf.switchToBlock(try leaf.createBlock());
    try leaf.ret(try leaf.param(0));
    const callee_id = try m.addFunction(a, try leaf.finish());

    const total: usize = 700;
    for (0..total) |_| {
        var b = try ssa.SsaBuilder.init(a, "ok_caller", &.{.f64}, .f64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.ret(try b.call(callee_id, .f64, &.{try b.param(0)}));
        _ = try m.addFunction(a, try b.finish());
    }
    try check.signatures(&m);

    // Introduce mismatched argument register classes in two separate chunks and verify failure.
    for ([_]usize{ 600, 120 }) |bad_idx| {
        var bad = try ssa.SsaBuilder.init(a, "bad_caller", &.{.u64}, .f64);
        defer bad.deinit();
        bad.switchToBlock(try bad.createBlock());
        try bad.ret(try bad.call(callee_id, .f64, &.{try bad.param(0)}));
        const finished = try bad.finish();
        m.functions.items[bad_idx] = finished;
    }
    try testing.expectError(error.WrongAllocation, check.signatures(&m));
}
