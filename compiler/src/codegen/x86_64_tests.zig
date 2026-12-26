//! Byte-level regression tests. Decode instruction boundaries so immediate
//! bytes and relative displacements cannot masquerade as forbidden opcodes.
const std = @import("std");
const ssa = @import("../ir/ssa/mod.zig");
const opt = @import("../ir/opt.zig");
const x = @import("x86_64.zig");
const a = std.testing.allocator;
const Builder = ssa.SsaBuilder;
const expect = std.testing.expect;
const strict = x.CodegenMode.sfi_x86_64_v1_strict;
const fixtures = @import("x86_64_tests/fixtures.zig");
const builder = fixtures.builder;
const sumTo = fixtures.sumTo;
const has = fixtures.has;
const mem = std.mem;
const testing = std.testing;
comptime {
    _ = @import("x86_64_tests/native.zig");
}

fn compute() !ssa.Function {
    var b = try builder("compute");
    defer b.deinit();
    const product = try b.mul(try b.param(0), try b.constU64(3));
    try b.ret(try b.add(product, try b.constU64(7)));
    return b.finish();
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
                if (mem.readInt(i32, code[pc..][0..4], .little) < 0) {
                    try expect(start >= 10 and mem.eql(u8, code[start - 10 ..][0..6], "\x49\x83\xee\x01\x0f\x8c"));
                    const rel = mem.readInt(u32, code[start - 4 ..][0..4], .little);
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
                    try expect(rex == 0 and mem.readInt(i32, code[pc..][0..4], .little) >= 0);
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
            const imm = if (op == 0x83) code[pc] else mem.readInt(u32, code[pc..][0..4], .little);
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
                        2 => mem.readInt(u32, code[pc..][0..4], .little),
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
        try expect(bytes[bytes.len - 1] == 0xc3);
        if (mode.isSfi()) {
            try expect(has(bytes, "\x0f\xaf"));
            const stats = try inspect(bytes, c.fn_frame_sizes.items[0]);
            try expect(stats.multiplies == 1 and stats.adds == 1);
        } else {
            // Zero-frame native leaf omits push rbp and strength-reduces `* 3` into scaled LEA `[r + r*2]`.
            try expect(!mem.startsWith(u8, bytes, "\x55\x48\x89\xe5"));
            const dec = @import("x86_64/regalloc_decode.zig").Decoder{ .code = bytes };
            var scaled_lea: usize = 0;
            var pos: u32 = 0;
            while (pos < bytes.len) {
                const s = dec.decode(pos).?;
                const at = if (bytes[pos] & 0xf0 == 0x40) pos + 1 else pos;
                if (bytes[at] == 0x8d and s.kind == .op and s.a == s.b and s.order == .arith) scaled_lea += 1;
                pos = s.next;
            }
            try expect(scaled_lea == 1);
        }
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
    const Forbidden = enum { load, store, global, syscall, direct, indirect };
    for (std.enums.values(Forbidden)) |kind| {
        errdefer std.debug.print("forbidden {s}\n", .{@tagName(kind)});
        var bad: ssa.Module = .{};
        defer bad.deinit(a);
        var f = try builder("bad");
        defer f.deinit();
        const p = try f.param(0);
        const result = switch (kind) {
            .load => try f.load64(p, 0),
            .store => blk: {
                try f.store64(p, p, 0);
                break :blk p;
            },
            .global => try f.globalAddr(0),
            .syscall => try f.syscall(1, &.{}),
            .direct => try f.call(0, .u64, &.{p}),
            .indirect => try f.callIndirect(p, .u64, &.{p}),
        };
        try f.ret(result);
        _ = try bad.addFunction(a, try f.finish());
        const expected: x.CodegenError = switch (kind) {
            .load, .store, .global => error.UnconfinedMemForbiddenInSfi,
            .syscall => error.SyscallForbiddenInSfi,
            .direct, .indirect => error.DirectCallForbiddenInSfi,
        };
        try testing.expectError(expected, x.compileModule(a, &bad, strict));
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
    const cdiv = try b.add(try b.udiv(t, d), try b.sdiv(t, d));
    const div = try b.add(cdiv, try b.sdiv(t, n));
    const result = try b.callIndirect(try b.fnPtr(callee), .u64, &.{try b.urem(div, d)});
    const msg = try b.strPtr(try m.addRodata(a, "ok"), 2);
    _ = try b.syscall(1, &.{ try b.constU64(1), msg, try b.constU64(2) });
    try b.ret(result);
    const caller = try m.addFunction(a, try b.finish());
    var c = try x.compileModule(a, &m, .native);
    defer c.deinit(a);
    const bytes = c.functionBytes(caller);
    try expect(has(bytes, "\x41\xff\xd3") and has(bytes, "\x48\x99") and has(bytes, "\x0f\x05"));
    try expect(mem.eql(u8, c.asBytes()[c.code_len..], "ok"));
    var calls: usize = 0;
    for (bytes[0 .. bytes.len - 4], 0..) |op, pc| {
        if (op != 0xe8) continue;
        const delta = mem.readInt(i32, bytes[pc + 1 ..][0..4], .little);
        const next: i64 = @intCast(c.fn_byte_offsets.items[caller] + pc + 5);
        if (next + delta == c.fn_byte_offsets.items[callee]) calls += 1;
    }
    try expect(calls == 1);
}

test "IXTV1 x86 leaf and optimized loop preserve code bytes and reject malformed packets" {
    for ([_]bool{ false, true }) |loop| {
        var m: ssa.Module = .{};
        defer m.deinit(a);
        _ = try m.addFunction(a, if (loop) try sumTo() else try compute());
        const post = &m.functions.items[0];
        var pre = try post.clone(a);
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
        try expect(info.frame_size == c.fn_frame_sizes.items[0] and
            info.code_len == code.len and
            mem.endsWith(u8, packet, code));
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
    try testing.expectEqualSlices(u8, "\x40\x8a\x34\x24" ++
        "\x4d\x89\x4d\x00" ++
        "\x41\x8b\x4c\x24\xff" ++
        "\x45\x89\xe4\x4f\x8b\x0c\x27" ++
        "\x49\x81\xee\xff\xff\x00\x00" ++
        "\x41\xff\x55\x10", buf.items);
}

test "cmov, imul immediate, and scaled SIB encodings handle r12/r13/rbp edge cases" {
    var buf: std.ArrayListUnmanaged(u8) = .empty;
    defer buf.deinit(a);
    try x.enc.cmovReg64(&buf, a, .l, .rax, .r10);
    try x.enc.cmovReg64(&buf, a, .ae, .r12, .rdi);
    try x.enc.imulImm64(&buf, a, .rax, .rdi, -128);
    try x.enc.imulImm64(&buf, a, .r9, .r12, std.math.minInt(i32));
    try x.enc.leaIndexed64(&buf, a, .rax, .r13, .r12, .x8, 0);
    try x.enc.loadIndexed64(&buf, a, .r8, .rbp, .r12, .x4, 0);
    try x.enc.loadIndexed8Z(&buf, a, .rdi, .r12, .rsi, .x1, 7);
    try x.enc.storeIndexed16(&buf, a, .r11, .r13, .rbx, .x2, 300);
    try x.enc.storeIndexed8(&buf, a, .rsi, .rax, .rcx, .x1, 0);
    try testing.expectEqualSlices(
        u8,
        "\x49\x0f\x4c\xc2" ++ // cmovl rax, r10
            "\x4c\x0f\x43\xe7" ++ // cmovae r12, rdi
            "\x48\x6b\xc7\x80" ++ // imul rax, rdi, -128
            "\x4d\x69\xcc\x00\x00\x00\x80" ++ // imul r9, r12, minInt(i32)
            "\x4b\x8d\x44\xe5\x00" ++ // lea rax, [r13 + r12*8 + 0]
            "\x4e\x8b\x44\xa5\x00" ++ // mov r8, [rbp + r12*4 + 0]
            "\x41\x0f\xb6\x7c\x34\x07" ++ // movzx edi, byte [r12 + rsi*1 + 7]
            "\x66\x45\x89\x9c\x5d\x2c\x01\x00\x00" ++ // mov word [r13 + rbx*2 + 300], r11w
            "\x40\x88\x34\x08", // mov byte [rax + rcx*1], sil
        buf.items,
    );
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
    try common.emitParallelMoves(a, &.{
        .{ .dst = first, .src = spill },
        .{ .dst = spill, .src = b },
        .{ .dst = b, .src = first },
        .{ .dst = c, .src = first },
    }, 3, &model);
    try testing.expectEqualSlices(u8, &.{ 44, 11, 11 }, model.regs[0..3]);
    try testing.expectEqual(@as(u8, 22), model.spill);
}

test "x86 strict rejects native addresses and unconfined memory operations" {
    const Forbidden = enum { global_addr, extern_addr, atomic_load, memchr };
    for (std.enums.values(Forbidden)) |op| {
        errdefer std.debug.print("forbidden {s}\n", .{@tagName(op)});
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
        });
        _ = try m.addFunction(a, try b.finish());
        try testing.expectError(error.UnconfinedMemForbiddenInSfi, x.compileModule(a, &m, strict));
    }
}
