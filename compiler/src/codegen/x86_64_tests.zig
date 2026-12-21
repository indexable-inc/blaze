//! Byte-level regression tests. Decode instruction boundaries so immediate
//! bytes and relative displacements cannot masquerade as forbidden opcodes.
const std = @import("std");
const ssa = @import("../ir/ssa/mod.zig");
const opt = @import("../ir/opt.zig");
const verify_packet = @import("../ir/verify_packet.zig");
const x = @import("x86_64.zig");
const elf = @import("elf64.zig");
const a = std.testing.allocator;
const expect = std.testing.expect;
const strict = x.CodegenMode.sfi_x86_64_v1_strict;
const Builder = ssa.SsaBuilder;

fn builder(name: []const u8) !Builder {
    var b = try Builder.init(a, name, &.{.u64}, .u64);
    errdefer b.deinit();
    b.switchToBlock(try b.createBlock());
    try b.sealBlock(0);
    return b;
}

fn compute() !ssa.Function {
    var b = try builder("compute");
    defer b.deinit();
    const product = try b.mul(try b.param(0), try b.constU64(3));
    try b.ret(try b.add(product, try b.constU64(7)));
    return b.finish();
}

fn sumTo() !ssa.Function {
    var b = try builder("sum_to");
    defer b.deinit();
    const head = try b.createBlock();
    const body = try b.createBlock();
    const done = try b.createBlock();
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    try b.writeVar(0, 0, try b.param(0));
    try b.writeVar(1, 0, zero);
    try b.jump(head);
    b.switchToBlock(head);
    const n = try b.readVar(0, head);
    const total = try b.readVar(1, head);
    try b.branch(try b.cmp(.cmp_ne, n, zero), body, done);
    try b.sealBlock(body);
    b.switchToBlock(body);
    try b.writeVar(0, body, try b.sub(n, one));
    try b.writeVar(1, body, try b.add(total, n));
    try b.jump(head);
    try b.sealBlock(head);
    try b.sealBlock(done);
    b.switchToBlock(done);
    try b.ret(total);
    return b.finish();
}

fn has(bytes: []const u8, pattern: []const u8) bool {
    return std.mem.indexOf(u8, bytes, pattern) != null;
}

fn gp(r: u8) !void {
    try expect(r <= 3 or (r >= 6 and r <= 12));
}

const Counts = struct {
    shifts: usize = 0,
    accesses: usize = 0,
    returns: usize = 0,
    guards: usize = 0,
    multiplies: usize = 0,
    adds: usize = 0,
};

fn inspect(code: []const u8, frame: u32) !Counts {
    try expect(frame % 16 == 0);
    var counts: Counts = .{};
    var pc: usize = 0;
    var zext: ?u8 = null;
    var restored = false;
    while (pc < code.len) {
        const start = pc;
        const prev = zext;
        zext = null;
        if (restored) try expect(code[pc] == 0xc3);
        const was_restored = restored;
        restored = false;
        const rex = if (code[pc] & 0xf0 == 0x40) code[pc] else 0;
        pc += @intFromBool(rex != 0);
        const op = code[pc];
        pc += 1;
        if (start == 0 and frame != 0) try expect(rex == 0x48 and (op == 0x83 or op == 0x81) and code[pc] == 0xec);
        switch (op) {
            0xc3 => {
                try expect(rex == 0 and (frame == 0 or was_restored));
                counts.returns += 1;
                continue;
            },
            0x70...0x7f, 0xeb => {
                try expect(rex == 0 and code[pc] < 128);
                pc += 1;
                continue;
            },
            0xe9 => {
                try expect(rex == 0);
                if (std.mem.readInt(i32, code[pc..][0..4], .little) < 0) {
                    try expect(start >= 10 and std.mem.eql(u8, code[start - 10 ..][0..6], "\x49\x83\xee\x01\x0f\x8c"));
                    const rel = std.mem.readInt(u32, code[start - 4 ..][0..4], .little);
                    const exit = start + rel;
                    try expect(exit + @as(usize, if (frame == 0) 1 else if (frame <= 127) 5 else 8) == code.len);
                    counts.guards += 1;
                }
                pc += 4;
                continue;
            },
            0xb8...0xbf => {
                try gp((op & 7) | ((rex & 1) << 3));
                pc += if (rex & 8 != 0) @as(usize, 8) else 4;
                continue;
            },
            0x0f => {
                const second = code[pc];
                pc += 1;
                if (second >= 0x80 and second <= 0x8f) {
                    try expect(rex == 0 and std.mem.readInt(i32, code[pc..][0..4], .little) >= 0);
                    pc += 4;
                    continue;
                }
                try expect(second == 0xaf);
                counts.multiplies += 1;
            },
            0x01 => counts.adds += 1,
            0x09, 0x21, 0x29, 0x31, 0x39, 0x81, 0x83, 0x85, 0x88...0x8b, 0xc1 => {},
            else => return error.ForbiddenOpcode,
        }
        const m = code[pc];
        pc += 1;
        const r = ((m >> 3) & 7) | ((rex & 4) << 1);
        const rm = (m & 7) | ((rex & 1) << 3);
        if (op == 0x81 or op == 0x83) {
            try expect(m >= 0xc0);
            const imm = if (op == 0x83) code[pc] else std.mem.readInt(u32, code[pc..][0..4], .little);
            pc += if (op == 0x83) @as(usize, 1) else 4;
            if (rm == 4) {
                try expect(rex == 0x48 and imm == frame and frame != 0);
                try expect((start == 0 and r == 5) or (start != 0 and r == 0));
                restored = r == 0;
            } else if (rm == 14) {
                try expect(rex == 0x49 and r == 5 and imm == 1);
            } else try gp(rm);
        } else if (op == 0xc1) {
            try gp(rm);
            try expect(m >= 0xc0 and code[pc] > 0 and code[pc] < 64);
            counts.shifts += 1;
            pc += 1;
        } else {
            try gp(r);
            if (m >= 0xc0) {
                try gp(rm);
                if (op == 0x89 and rex & 8 == 0 and r == rm) zext = r;
            } else {
                try expect(op >= 0x88 and op <= 0x8b and m & 7 == 4);
                const sib = code[pc];
                pc += 1;
                if (sib == 0x24 and rex & 3 == 0) {
                    const disp: usize = switch (m >> 6) {
                        0 => 0,
                        1 => code[pc],
                        2 => std.mem.readInt(u32, code[pc..][0..4], .little),
                        else => unreachable,
                    };
                    pc += if (m >> 6 == 2) @as(usize, 4) else m >> 6;
                    try expect(disp + @as(usize, if (rex & 8 != 0) 8 else if (op & 1 != 0) 4 else 1) <= frame);
                } else {
                    try expect(m < 64 and rex & 1 == 1 and sib & 0xc7 == 7);
                    try expect(prev == ((sib >> 3) & 7) | ((rex & 2) << 2));
                    counts.accesses += 1;
                }
            }
        }
    }
    try expect(pc == code.len and code[pc - 1] == 0xc3);
    return counts;
}

test "compute has integer multiply and add in both modes" {
    var m: ssa.Module = .{};
    defer m.deinit(a);
    _ = try m.addFunction(a, try compute());
    for ([_]x.CodegenMode{ .native, strict }) |mode| {
        var c = try x.compileModule(a, &m, mode);
        defer c.deinit(a);
        const bytes = c.functionBytes(0);
        try expect(bytes[bytes.len - 1] == 0xc3 and has(bytes, "\x0f\xaf"));
        if (mode.isSfi()) {
            const stats = try inspect(bytes, c.fn_frame_sizes.items[0]);
            try expect(stats.multiplies == 1 and stats.adds == 1);
        } else try expect(std.mem.startsWith(u8, bytes, "\x55\x48\x89\xe5"));
    }
}

test "optimized Braun loop guards backward edge and shares fuel return" {
    var m: ssa.Module = .{};
    defer m.deinit(a);
    _ = try m.addFunction(a, try sumTo());
    _ = try opt.optimizeFunc(a, &m.functions.items[0]);
    var c = try x.compileModule(a, &m, strict);
    defer c.deinit(a);
    const stats = try inspect(c.functionBytes(0), c.fn_frame_sizes.items[0]);
    try expect(stats.guards == 1 and stats.returns == 2);
}

test "sandbox indexed accesses require adjacent zero extension and forbidden ops fail closed" {
    var m: ssa.Module = .{};
    defer m.deinit(a);
    var b = try builder("sandbox");
    defer b.deinit();
    const i = try b.param(0);
    const v = try b.sfiLoad64(i);
    try b.sfiStore64(i, v);
    const byte = try b.sfiLoad8(i);
    try b.sfiStore8(i, byte);
    try b.ret(v);
    _ = try m.addFunction(a, try b.finish());
    var c = try x.compileModule(a, &m, strict);
    defer c.deinit(a);
    try expect((try inspect(c.functionBytes(0), c.fn_frame_sizes.items[0])).accesses == 4);
    for (0..6) |kind| {
        var bad: ssa.Module = .{};
        defer bad.deinit(a);
        var f = try builder("bad");
        defer f.deinit();
        const p = try f.param(0);
        const result = switch (kind) {
            0 => try f.load64(p, 0),
            1 => blk: {
                try f.store64(p, p, 0);
                break :blk p;
            },
            2 => try f.globalAddr(0),
            3 => try f.syscall(1, &.{}),
            4 => try f.call(0, .u64, &.{p}),
            else => try f.callIndirect(p, .u64, &.{p}),
        };
        try f.ret(result);
        _ = try bad.addFunction(a, try f.finish());
        const expected: x.CodegenError = switch (kind) {
            0...2 => error.UnconfinedMemForbiddenInSfi,
            3 => error.SyscallForbiddenInSfi,
            else => error.DirectCallForbiddenInSfi,
        };
        try std.testing.expectError(expected, x.compileModule(a, &bad, strict));
    }
}

test "strict diamond spills live values and uses six stages per variable shift" {
    var m: ssa.Module = .{};
    defer m.deinit(a);
    var b = try builder("pressure");
    defer b.deinit();
    const left = try b.createBlock();
    const right = try b.createBlock();
    const join = try b.createBlock();
    const n = try b.param(0);
    var live: [12]ssa.ValueId = undefined;
    for (&live, 1..) |*slot, k| slot.* = try b.add(n, try b.constU64(k));
    var v = try b.shl(n, try b.constU64(0));
    v = try b.asr(v, try b.constU64(64));
    v = try b.lsr(v, try b.constU64(5));
    v = try b.asr(try b.shl(try b.lsr(v, n), n), n);
    for ([_]ssa.Op{ .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule }, 0..) |op, k| {
        v = try b.select(.u64, try b.cmp(op, v, live[k]), live[k + 6], v);
    }
    try b.branch(try b.cmp(.cmp_lt, n, v), left, right);
    try b.sealBlock(left);
    b.switchToBlock(left);
    try b.writeVar(0, left, try b.bitXor(v, n));
    try b.jump(join);
    try b.sealBlock(right);
    b.switchToBlock(right);
    try b.writeVar(0, right, try b.bitOr(v, try b.bitAnd(n, live[0])));
    try b.jump(join);
    try b.sealBlock(join);
    b.switchToBlock(join);
    try b.ret(try b.readVar(0, join));
    _ = try m.addFunction(a, try b.finish());
    var c = try x.compileModule(a, &m, strict);
    defer c.deinit(a);
    const frame = c.fn_frame_sizes.items[0];
    try expect(frame != 0);
    const counts = try inspect(c.functionBytes(0), frame);
    try expect(counts.shifts == 19 and counts.guards == 0);
}

test "native call, indirect call, integer division, stack accesses and Linux write" {
    var m: ssa.Module = .{};
    defer m.deinit(a);
    const callee = try m.addFunction(a, try compute());
    var b = try builder("caller");
    defer b.deinit();
    const n = try b.param(0);
    const p = try b.stackAlloc(16, 8);
    const q = try b.call(callee, .u64, &.{n});
    try b.store64(p, q, 8);
    const d = try b.constU64(3);
    const t = try b.load64(p, 8);
    const div = try b.add(try b.udiv(t, d), try b.sdiv(t, d));
    const result = try b.callIndirect(try b.fnPtr(callee), .u64, &.{try b.urem(div, d)});
    const msg = try b.strPtr(try m.addRodata(a, "ok"), 2);
    _ = try b.syscall(elf.SYS_WRITE, &.{ try b.constU64(1), msg, try b.constU64(2) });
    try b.ret(result);
    const caller = try m.addFunction(a, try b.finish());
    var c = try x.compileModule(a, &m, .native);
    defer c.deinit(a);
    const bytes = c.functionBytes(caller);
    try expect(has(bytes, "\x41\xff\xd3") and has(bytes, "\x48\x99") and has(bytes, "\x0f\x05"));
    try expect(std.mem.eql(u8, c.asBytes()[c.code_len..], "ok"));
    var calls: usize = 0;
    for (bytes[0 .. bytes.len - 4], 0..) |op, pc| {
        if (op != 0xe8) continue;
        const delta = std.mem.readInt(i32, bytes[pc + 1 ..][0..4], .little);
        const next: i64 = @intCast(c.fn_byte_offsets.items[caller] + pc + 5);
        if (next + delta == c.fn_byte_offsets.items[callee]) calls += 1;
    }
    try expect(calls == 1);
}

test "deterministic ELF images have a single RX segment and Linux syscall stubs" {
    var m: ssa.Module = .{};
    defer m.deinit(a);
    var b = try Builder.init(a, "entry", &.{}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    try b.ret(try b.constU64(42));
    _ = try m.addFunction(a, try b.finish());
    var c = try x.compileModule(a, &m, .native);
    defer c.deinit(a);
    for ([_]bool{ false, true }) |standalone| {
        const img = if (standalone) try elf.emitWriteAndExitExecutable(a, "hello", 7) else try elf.emitExecutable(a, &c, 0);
        defer a.free(img);
        const again = if (standalone) try elf.emitWriteAndExitExecutable(a, "hello", 7) else try elf.emitExecutable(a, &c, 0);
        defer a.free(again);
        try expect(std.mem.eql(u8, img, again));
        const info = try elf.validateElf64(img);
        try expect(info.wx_clean and info.entry == 0x400078 and info.phnum == 1 and info.text_offset == 0x78);
        try expect(std.mem.readInt(u16, img[18..20], .little) == 62);
        try expect(std.mem.readInt(u32, img[68..72], .little) == 5);
        try expect(has(img, "\xb8\xe7\x00\x00\x00") and has(img, "\x0f\x05"));
        if (standalone) {
            try expect(has(img, "\xb8\x01\x00\x00\x00") and has(img, "hello"));
        } else try expect(std.mem.eql(u8, img[0x88..][0..c.code_len], c.asBytes()));
        img[68] |= 2;
        if (elf.validateElf64(img)) |_| return error.AcceptedWritableCode else |_| {}
    }
}

test "IXTV1 x86 leaf and optimized loop preserve code bytes and reject malformed packets" {
    for ([_]bool{ false, true }) |loop| {
        var m: ssa.Module = .{};
        defer m.deinit(a);
        _ = try m.addFunction(a, if (loop) try sumTo() else try compute());
        const post = &m.functions.items[0];
        var pre = try verify_packet.cloneFunction(a, post);
        defer pre.deinit(a);
        _ = try opt.optimizeFunc(a, post);
        var c = try x.compileModule(a, &m, strict);
        defer c.deinit(a);
        const code = c.functionBytes(0);
        const packet = try x.emitIxtv1Packet(a, &pre, post, code, c.fn_frame_sizes.items[0]);
        defer a.free(packet);
        const info = try x.verifyIxtv1Packet(packet);
        try expect(info.isa == 2 and info.version == 1 and info.flags == 1 and info.saved_count == 0);
        try expect(info.pre_blocks == pre.blocks.items.len and info.post_blocks == post.blocks.items.len);
        try expect(info.frame_size == c.fn_frame_sizes.items[0] and info.code_len == code.len and std.mem.endsWith(u8, packet, code));
        for (0..packet.len) |end| {
            if (x.verifyIxtv1Packet(packet[0..end])) |_| return error.AcceptedTruncation else |_| {}
        }
        for ([_]usize{ 5, 6, 7, 16, 21 }) |offset| {
            const saved = packet[offset];
            packet[offset] = 0xff;
            if (x.verifyIxtv1Packet(packet)) |_| return error.AcceptedDiscriminant else |_| {}
            packet[offset] = saved;
        }
    }
}

test "REX, SIB, zero displacements and extended fuel immediates" {
    var buf: std.ArrayListUnmanaged(u8) = .empty;
    defer buf.deinit(a);
    try x.enc.loadRsp8(&buf, a, .rsi, 0);
    try x.enc.storeBase64(&buf, a, .r9, .r13, 0);
    try x.enc.loadBase32(&buf, a, .rcx, .r12, -1);
    try x.enc.sfiLoad64(&buf, a, .r9, .r12);
    try x.enc.sfiSubFuel(&buf, a, 65535);
    try x.enc.sfiHostcall(&buf, a, 16);
    try std.testing.expectEqualSlices(u8, "\x40\x8a\x34\x24" ++
        "\x4d\x89\x4d\x00" ++
        "\x41\x8b\x4c\x24\xff" ++
        "\x45\x89\xe4\x4f\x8b\x0c\x27" ++
        "\x49\x81\xee\xff\xff\x00\x00" ++
        "\x41\xff\x55\x10", buf.items);
}

test "parallel moves preserve register and spill aliases across cycles and fanout" {
    const common = @import("common.zig");
    const Loc = common.Loc;
    const Model = struct {
        regs: [4]u8 = .{ 11, 22, 33, 0 },
        spill: u8 = 44,

        fn slot(self: *@This(), loc: Loc) *u8 {
            return switch (loc.tag) {
                .reg => &self.regs[loc.val],
                .spill => &self.spill,
                .none, .remat, .stack_obj => unreachable,
            };
        }

        pub fn emitMove(self: *@This(), dst: Loc, src: Loc) !void {
            self.slot(dst).* = self.slot(src).*;
        }
    };
    const first: Loc = .{ .tag = .reg, .val = 0 };
    const b: Loc = .{ .tag = .reg, .val = 1 };
    const c: Loc = .{ .tag = .reg, .val = 2 };
    const spill: Loc = .{ .tag = .spill, .val = 0 };
    var model = Model{};
    try common.emitParallelMoves(std.testing.allocator, &.{
        .{ .dst = first, .src = spill },
        .{ .dst = spill, .src = b },
        .{ .dst = b, .src = first },
        .{ .dst = c, .src = first },
    }, 3, &model);
    try std.testing.expectEqualSlices(u8, &.{ 44, 11, 11 }, model.regs[0..3]);
    try std.testing.expectEqual(@as(u8, 22), model.spill);
}

test "x86 native module covers every SSA opcode and rebases address patches" {
    var m: ssa.Module = .{};
    defer m.deinit(a);
    const callee = try m.addFunction(a, try sumTo());
    var b = try builder("all_ops");
    defer b.deinit();
    const n = try b.param(0);
    const d = try b.constU64(3);
    const ptr = try b.stackAlloc(32, 16);
    _ = try b.strPtr(try m.addRodata(a, "x"), 1);
    _ = try b.globalAddr(24);
    const sym = try m.internExternSym(a, "symbol");
    _ = try b.externAddr(sym);
    _ = try b.gep(ptr, d, 2);
    try b.store8(ptr, n, 0);
    try b.store32(ptr, n, 4);
    try b.store64(ptr, n, 8);
    _ = try b.load8(ptr, 0);
    _ = try b.load32(ptr, 4);
    _ = try b.load64(ptr, 8);
    try b.sfiStore8(n, d);
    try b.sfiStore64(n, d);
    _ = try b.sfiLoad8(n);
    _ = try b.sfiLoad64(n);
    _ = try b.call(callee, .u64, &.{n});
    _ = try b.callIndirect(try b.fnPtr(callee), .u64, &.{n});
    _ = try b.syscall(39, &.{});
    for (std.enums.values(ssa.Op)) |op| {
        if (op.isCompare()) {
            _ = try b.select(.u64, try b.cmp(op, n, d), d, n);
        } else switch (op) {
            .add, .sub, .mul, .udiv, .sdiv, .urem, .bit_and, .bit_or, .bit_xor, .shl, .lsr, .asr, .umulh, .adds_c, .subs_b, .fadd, .fsub, .fmul, .fdiv => _ = try b.binop(op, .u64, n, d),
            else => {},
        }
    }
    _ = try b.fneg(n);
    _ = try b.fsqrt(n);
    _ = try b.i64ToF64(n);
    _ = try b.u64ToF64(n);
    _ = try b.f64ToI64(n);
    _ = try b.f64ToU64(n);
    _ = try b.memchr(ptr, n, d);
    _ = try b.atomicLoad(.u64, ptr);
    try b.atomicStore(.u64, ptr, n);
    _ = try b.atomicRmwAdd(.u64, ptr, n);
    _ = try b.atomicRmwSub(.u64, ptr, n);
    _ = try b.atomicRmwXchg(.u64, ptr, n);
    _ = try b.atomicRmwAnd(.u64, ptr, n);
    _ = try b.atomicRmwOr(.u64, ptr, n);
    _ = try b.atomicRmwXor(.u64, ptr, n);
    _ = try b.atomicCas(.u64, ptr, d, n);
    try b.atomicFence();
    // finish strips nop and copy. Install them after linearization.
    _ = try b.add(n, d);
    try b.ret(try b.add(n, d));
    const id = try m.addFunction(a, try b.finish());
    const insts = &m.functions.items[id].insts;
    insts.set(insts.len - 3, .{ .op = .nop, .ty = .void });
    insts.items(.op)[insts.len - 2] = .copy;
    var covered: std.EnumSet(ssa.Op) = .{};
    for (m.functions.items) |f| for (f.insts.items(.op)) |op| covered.insert(op);
    try std.testing.expectEqual(std.EnumSet(ssa.Op).len, covered.count());
    var c = try x.compileModule(a, &m, .native);
    defer c.deinit(a);
    const code = c.functionBytes(id);
    for ([_]u8{ 0x58, 0x5c, 0x59, 0x5e, 0x51 }) |opcode| try expect(has(code, &.{ 0xf2, 0x0f, opcode }));
    try expect(std.mem.count(u8, code, "\x0f\x2e") >= 4);
    try expect(std.mem.count(u8, code, "\x0f\x2a") >= 2);
    try expect(std.mem.count(u8, code, "\x0f\x2c") >= 2);
    for ([_][]const u8{ "\x66\x0f\x74", "\x66\x0f\xd7", "\x0f\xbc", "\x49\xf7\xe2", "\x0f\xae\xf0" }) |bytes| try expect(has(code, bytes));
    try expect(std.mem.count(u8, code, "\xf0\x49\x0f\xc1") == 2);
    try expect(std.mem.count(u8, code, "\xf0\x49\x0f\xb1") == 4);
    try expect(std.mem.count(u8, code, "\x0f\x92\xc0\x0f\xb6\xc0") == 2);
    for ([_][]const u8{
        "\x0f\x94\xc0\x0f\x9b\xc4\x20\xe0", // ordered equality
        "\x0f\x95\xc0\x0f\x9a\xc4\x08\xe0", // unordered or unequal
        "\x0f\x97\xc0", "\x0f\x93\xc0", // reversed < and <=
        "\x4c\x31\xd0", // negate by toggling the sign bit
        "\x44\x38\x14\x01", // scalar memchr tail
        "\x49\x8b\x02",
        "\x49\x89\x02",
        "\x49\x87\x02",
        "\x48\xf7\xd8\xf0\x49\x0f\xc1", // neg then lock xadd
        "\x4c\x21\xd9", "\x4c\x09\xd9", "\x4c\x31\xd9", // CAS loop updates
    }) |pattern| try expect(has(code, pattern));
    for ([_][]const u8{
        "\x49\x8b\x02",                     "\x49\x89\x02",         "\x49\x87\x02",
        "\x48\xf7\xd8\xf0\x49\x0f\xc1\x02", "\x4c\x01\xd0\x0f\x92", "\x4c\x29\xd0\x0f\x92",
        "\x0f\x94\xc0\x0f\x9b",             "\x0f\x95\xc0\x0f\x9a", "\x2e\xc8\x0f\x97",
        "\x2e\xc8\x0f\x93",                 "\x48\x0f\xba\xe8\x3f", "\xf2\x0f\x58\xc0",
    }) |seq| try expect(has(code, seq));
    for ([_]u8{ 0x21, 0x09, 0x31 }) |opcode| try expect(has(code, &.{ 0x4c, opcode, 0xd9, 0xf0, 0x49, 0x0f, 0xb1, 0x0a, 0x75 }));
    try expect(c.global_patches.items.len == 1 and c.extern_patches.items.len == 1);
    const global = c.global_patches.items[0];
    const ext = c.extern_patches.items[0];
    try expect(global.offset == 24 and ext.sym_id == sym);
    for ([_]u32{ global.word_idx, ext.word_idx }) |at| {
        try expect(at >= c.fn_byte_offsets.items[id] + 3);
        try std.testing.expectEqualSlices(u8, "\x48\x8d\x05\x00\x00\x00\x00", c.asBytes()[at - 3 ..][0..7]);
    }
}

test "x86 strict rejects native addresses and unconfined memory operations" {
    for ([_]ssa.Op{ .global_addr, .extern_addr, .atomic_load, .memchr }) |op| {
        var m: ssa.Module = .{};
        defer m.deinit(a);
        var b = try builder("forbidden");
        defer b.deinit();
        const n = try b.param(0);
        try b.ret(switch (op) {
            .global_addr => try b.globalAddr(0),
            .extern_addr => try b.externAddr(try m.internExternSym(a, "sym")),
            .atomic_load => try b.atomicLoad(.u64, n),
            .memchr => try b.memchr(n, n, n),
            else => unreachable,
        });
        _ = try m.addFunction(a, try b.finish());
        try std.testing.expectError(error.UnconfinedMemForbiddenInSfi, x.compileModule(a, &m, strict));
    }
}

test "x86 eight arguments use aligned SysV and Win64 frames and home space" {
    var m: ssa.Module = .{};
    defer m.deinit(a);
    var leaf = try Builder.init(a, "last", &@as([8]ssa.IrType, @splat(.u64)), .u64);
    defer leaf.deinit();
    leaf.switchToBlock(try leaf.createBlock());
    try leaf.sealBlock(0);
    try leaf.ret(try leaf.param(7));
    const target = try m.addFunction(a, try leaf.finish());
    var b = try builder("caller");
    defer b.deinit();
    const v = try b.param(0);
    try b.ret(try b.call(target, .u64, &@as([8]ssa.ValueId, @splat(v))));
    const caller = try m.addFunction(a, try b.finish());
    for ([_]x.CodegenMode{ .native, .native_win64 }, [_]u8{ 8, 56 }) |mode, last| {
        var c = try x.compileModule(a, &m, mode);
        defer c.deinit(a);
        const frame = c.fn_frame_sizes.items[caller];
        try expect(frame >= last + 8 and frame % 16 == 0);
        const code = c.functionBytes(caller);
        try expect(std.mem.startsWith(u8, code, "\x55\x48\x89\xe5"));
        try expect(has(code, &.{ 0x24, last }));
        try expect(has(c.functionBytes(target), &.{ 0x24, @intCast(c.fn_frame_sizes.items[target] + 16 + last) }));
    }
}

test "x86 parallel layout preserves function order and fuses single-use comparisons" {
    var m: ssa.Module = .{};
    defer m.deinit(a);
    for (0..18) |i| {
        var b = try builder("patch");
        defer b.deinit();
        try b.ret(try b.globalAddr(@intCast(i * 8)));
        _ = try m.addFunction(a, try b.finish());
    }
    const loop = try m.addFunction(a, try sumTo());
    var c = try x.compileModule(a, &m, .native);
    defer c.deinit(a);
    try expect(c.global_patches.items.len == 18);
    for (c.global_patches.items, 0..) |p, i| {
        try expect(p.offset == i * 8);
        try expect(p.word_idx >= c.fn_byte_offsets.items[i]);
        try expect(p.word_idx + 4 <= c.fn_byte_offsets.items[i + 1]);
    }
    try expect(has(c.functionBytes(loop), "\x4c\x39\xd0\x0f\x84"));
}

const JitArena = @import("jit.zig").JitArena;
const live_x86 = @import("builtin").cpu.arch == .x86_64;

fn publish(m: *ssa.Module) !JitArena {
    var image = try x.compileModule(a, m, .native);
    defer image.deinit(a);
    return JitArena.load(a, &image);
}

test "x86 live SSE2 arithmetic comparisons sqrt and integer conversions" {
    if (comptime !live_x86) return error.SkipZigTest;
    var m: ssa.Module = .{};
    defer m.deinit(a);
    const cases = [_]struct { op: ssa.Op, input: u64, expected: u64 }{
        .{ .op = .fadd, .input = @bitCast(@as(f64, 4)), .expected = @bitCast(@as(f64, 6)) },
        .{ .op = .fsub, .input = @bitCast(@as(f64, 4)), .expected = @bitCast(@as(f64, 2)) },
        .{ .op = .fmul, .input = @bitCast(@as(f64, 4)), .expected = @bitCast(@as(f64, 8)) },
        .{ .op = .fdiv, .input = @bitCast(@as(f64, 4)), .expected = @bitCast(@as(f64, 2)) },
        .{ .op = .fcmp_eq, .input = @bitCast(@as(f64, 2)), .expected = 1 },
        .{ .op = .fcmp_ne, .input = @bitCast(@as(f64, 4)), .expected = 1 },
        .{ .op = .fcmp_lt, .input = @bitCast(@as(f64, -1)), .expected = 1 },
        .{ .op = .fcmp_le, .input = @bitCast(@as(f64, 4)), .expected = 0 },
        .{ .op = .fsqrt, .input = @bitCast(@as(f64, 4)), .expected = @bitCast(@as(f64, 2)) },
        .{ .op = .fneg, .input = @bitCast(@as(f64, 4)), .expected = @bitCast(@as(f64, -4)) },
        .{ .op = .i64_to_f64, .input = @bitCast(@as(i64, -4)), .expected = @bitCast(@as(f64, -4)) },
        .{ .op = .f64_to_i64, .input = @bitCast(@as(f64, -4.75)), .expected = @bitCast(@as(i64, -4)) },
        .{ .op = .u64_to_f64, .input = 0xc000000000000000, .expected = 0x43e8000000000000 },
        .{ .op = .f64_to_u64, .input = 0x43e8000000000000, .expected = 0xc000000000000000 },
    };
    for (cases) |case| {
        var b = try builder(@tagName(case.op));
        defer b.deinit();
        const v = try b.param(0);
        const two = try b.constU64(@bitCast(@as(f64, 2)));
        try b.ret(switch (case.op) {
            .fsqrt => try b.fsqrt(v),
            .fneg => try b.fneg(v),
            .i64_to_f64 => try b.i64ToF64(v),
            .f64_to_i64 => try b.f64ToI64(v),
            .u64_to_f64 => try b.u64ToF64(v),
            .f64_to_u64 => try b.f64ToU64(v),
            .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le => try b.cmp(case.op, v, two),
            .fadd, .fsub, .fmul, .fdiv => try b.binop(case.op, .u64, v, two),
            else => unreachable,
        });
        _ = try m.addFunction(a, try b.finish());
    }
    var arena = try publish(&m);
    defer arena.deinit();
    for (cases, 0..) |case, i| try std.testing.expectEqual(case.expected, try arena.call1(@intCast(i), case.input));
}

test "x86 live LOCK atomics return old values and update memory" {
    if (comptime !live_x86) return error.SkipZigTest;
    var m: ssa.Module = .{};
    defer m.deinit(a);
    const ops = [_]ssa.Op{ .atomic_store, .atomic_rmw_add, .atomic_rmw_sub, .atomic_rmw_xchg, .atomic_rmw_and, .atomic_rmw_or, .atomic_rmw_xor, .atomic_cas, .atomic_cas };
    for (ops) |op| {
        var b = try builder(@tagName(op));
        defer b.deinit();
        const p = try b.param(0);
        const k = try b.constU64(5);
        const old = switch (op) {
            .atomic_store => blk: {
                try b.atomicStore(.u64, p, k);
                try b.atomicFence();
                break :blk try b.atomicLoad(.u64, p);
            },
            .atomic_rmw_add => try b.atomicRmwAdd(.u64, p, k),
            .atomic_rmw_sub => try b.atomicRmwSub(.u64, p, try b.constU64(2)),
            .atomic_rmw_xchg => try b.atomicRmwXchg(.u64, p, try b.constU64(7)),
            .atomic_rmw_and => try b.atomicRmwAnd(.u64, p, k),
            .atomic_rmw_or => try b.atomicRmwOr(.u64, p, try b.constU64(2)),
            .atomic_rmw_xor => try b.atomicRmwXor(.u64, p, k),
            .atomic_cas => try b.atomicCas(.u64, p, try b.constU64(2), k),
            else => unreachable,
        };
        try b.ret(old);
        _ = try m.addFunction(a, try b.finish());
    }
    var arena = try publish(&m);
    defer arena.deinit();
    var cell: u64 = 0;
    for ([_]u64{ 5, 5, 10, 8, 7, 5, 7, 2, 5 }, [_]u64{ 5, 10, 8, 7, 5, 7, 2, 5, 5 }, 0..) |old, new, i| {
        try std.testing.expectEqual(old, try arena.call1(@intCast(i), @intFromPtr(&cell)));
        try std.testing.expectEqual(new, cell);
    }
}

test "x86 live SSE2 memchr vector boundaries scalar tail and miss" {
    if (comptime !live_x86) return error.SkipZigTest;
    var m: ssa.Module = .{};
    defer m.deinit(a);
    var b = try builder("scan");
    defer b.deinit();
    var bytes: [38]u8 = @splat(0);
    try b.ret(try b.memchr(try b.param(0), try b.constU64(255), try b.constU64(bytes.len)));
    const scan = try m.addFunction(a, try b.finish());
    var arena = try publish(&m);
    defer arena.deinit();
    for ([_]usize{ 0, 15, 16, 37 }) |i| {
        bytes[i] = 255;
        try std.testing.expectEqual(@as(u64, i), try arena.call1(scan, @intFromPtr(&bytes)));
        bytes[i] = 0;
    }
    try std.testing.expectEqual(@as(u64, std.math.maxInt(u64)), try arena.call1(scan, @intFromPtr(&bytes)));
}

test "x86 live eight arguments recursive call and fused cmp jcc" {
    if (comptime !live_x86) return error.SkipZigTest;
    var m: ssa.Module = .{};
    defer m.deinit(a);
    var leaf = try Builder.init(a, "decimal", &@as([8]ssa.IrType, @splat(.u64)), .u64);
    defer leaf.deinit();
    leaf.switchToBlock(try leaf.createBlock());
    try leaf.sealBlock(0);
    var value = try leaf.param(0);
    const ten = try leaf.constU64(10);
    for (1..8) |i| value = try leaf.add(try leaf.mul(value, ten), try leaf.param(@intCast(i)));
    const local = try leaf.stackAlloc(128, 128);
    try leaf.ret(try leaf.add(value, try leaf.bitAnd(local, try leaf.constU64(127))));
    const target = try m.addFunction(a, try leaf.finish());
    var b = try builder("recur");
    defer b.deinit();
    const n = try b.param(0);
    const step = try b.createBlock();
    const base = try b.createBlock();
    try b.branch(try b.cmp(.cmp_ne, n, try b.constU64(0)), step, base);
    try b.sealBlock(step);
    b.switchToBlock(step);
    const rec = try b.call(1, .u64, &.{try b.sub(n, try b.constU64(1))});
    try b.ret(try b.add(n, rec));
    try b.sealBlock(base);
    b.switchToBlock(base);
    var args: [8]ssa.ValueId = undefined;
    for (&args, 1..) |*arg, i| arg.* = try b.constU64(@intCast(i));
    try b.ret(try b.call(target, .u64, &args));
    const entry = try m.addFunction(a, try b.finish());
    var arena = try publish(&m);
    defer arena.deinit();
    try std.testing.expectEqual(@as(u64, 12345678), try arena.call1(entry, 0));
    try std.testing.expectEqual(@as(u64, 12345733), try arena.call1(entry, 10));
}

test "x86 native frames exceed IXTV1 capacity" {
    var m: ssa.Module = .{};
    defer m.deinit(a);
    var b = try builder("large");
    defer b.deinit();
    const ptr = try b.stackAlloc(65536, 16);
    try b.store64(ptr, try b.param(0), 65528);
    try b.ret(try b.load64(ptr, 65528));
    _ = try m.addFunction(a, try b.finish());
    for ([_]x.CodegenMode{ .native, .native_win64 }) |mode| {
        var image = try x.compileModule(a, &m, mode);
        defer image.deinit(a);
        try expect(image.fn_frame_sizes.items[0] >= 65536);
    }
    try std.testing.expectError(error.FrameTooLarge, x.compileModule(a, &m, .sfi_x86_64_v1_strict));
}
