const std = @import("std");

pub const EmitMode = enum { native, sfi_aarch64_v1_strict };
pub const EmitOptions = struct {
    mode: EmitMode = .native,
    strict_zero_lr_ret: bool = false,
    slot_table_reg: u5 = 28,
};

pub const enc = @import("aarch64/enc.zig");

/// Both offsets must use the same 4 KiB-aligned origin.
pub fn emitAdrpAddWords(rd: u5, pc_byte_off: i64, target_byte_off: i64) ![2]u32 {
    const pages = @divFloor(target_byte_off, 4096) - @divFloor(pc_byte_off, 4096);
    const delta = std.math.cast(i21, pages) orelse return error.AdrpOutOfRange;
    return .{
        enc.adrp(rd, delta),
        enc.addImm(rd, rd, @intCast(@mod(target_byte_off, 4096)), false),
    };
}

const executable = @import("executable_memory.zig");

/// The caller owns the whole page-rounded mapping and releases it with os_fast.unmapPages.
pub fn mapJitSlab(size: usize) ![]align(std.heap.page_size_min) u8 {
    if (!executable.live) return error.UnsupportedPlatform;
    if (size == 0) return error.EmptyImage;
    const page = std.heap.pageSize();
    if (size > std.math.maxInt(usize) - (page - 1)) return error.Overflow;
    const padded = size + (page - 1);
    return executable.map(padded & ~(page - 1), .slots);
}

/// Caller owns dst and enters with JIT writes disabled. Publish the
/// copied range before making its entry pointer visible.
pub fn publishJitBytes(dst: []u8, bytes: []const u8) void {
    executable.publish(dst[0..bytes.len], bytes);
}

/// Return the populated range. munmap rounds up to the whole mapping.
pub fn loadJitBytes(bytes: []const u8) ![]align(std.heap.page_size_min) u8 {
    const mem = try mapJitSlab(bytes.len);
    publishJitBytes(mem, bytes);
    return mem[0..bytes.len];
}

/// Executes trusted code in-process. The entry must follow the C ABI, including
/// returning via LR. This does not install an SFI return gate or a slot table.
pub fn runJitRaw(code: []const u32, arg0: u64, arg1: u64, arg2: u64) !u64 {
    if (!executable.live) return error.UnsupportedPlatform;
    const bytes = std.mem.sliceAsBytes(code);
    const mem = try loadJitBytes(bytes);
    defer @import("../fast/os_fast.zig").unmapPages(mem);
    const entry: *const fn (u64, u64, u64) callconv(.c) u64 = @ptrCast(mem.ptr);
    return entry(arg0, arg1, arg2);
}

fn checkSfiReg(word: u32, comptime shift: u5) !void {
    const reg: u5 = @truncate(word >> shift);
    if (reg == 18 or (reg >= 26 and reg <= 30)) return error.SfiForbiddenRegister;
}

/// Enforces the Tier-0 opcode and register policy, including unreachable words.
/// This is not a proof of memory bounds or control-flow confinement.
pub fn verifySfiStrict(words: []const u32, allow_standard_ret: bool) !void {
    for (words) |word| {
        if (word == enc.NOP or word == enc.BTI_C) continue;
        if (allow_standard_ret and word == enc.RET) continue;
        if (word & 0xfc00_0000 == 0x1400_0000 or // B
            word & 0xff00_0010 == 0x5400_0000) continue; // B.cond

        switch (word & 0xffff_fc1f) {
            0xd61f_0000, 0xd65f_0000 => { // BR, RET
                try checkSfiReg(word, 5);
                continue;
            },
            else => {},
        }

        // Only inspect real operands. Immediate bits often look like reserved registers.
        if (word & 0x1f00_0000 == 0x1000_0000 or // ADR, ADRP
            word & 0x7e00_0000 == 0x3400_0000)
        { // CBZ, CBNZ
            try checkSfiReg(word, 0);
            continue;
        }
        switch (word & 0xff80_0000) {
            0x9280_0000, 0xd280_0000, 0xf280_0000 => { // MOVN, MOVZ, MOVK
                try checkSfiReg(word, 0);
                continue;
            },
            0x9100_0000,
            0xd100_0000, // ADD, SUB immediate
            0x3900_0000,
            0xb900_0000,
            0xf900_0000, // STR/LDR B, W, X
            => {},
            0xa980_0000, 0xa880_0000, 0xa900_0000 => { // STP/LDP pre, post, signed
                try checkSfiReg(word, 10);
            },
            else => {
                // All remaining allowed instructions have both Rn and Rm.
                if (word & 0xffe0_0000 == 0x9b00_0000) { // MADD, MSUB (including MUL)
                    try checkSfiReg(word, 10);
                } else if (word & 0xffe0_0c00 != 0x9a80_0400) { // CSINC (including CSET)
                    switch (word & 0xffe0_fc00) {
                        0x8b00_0000,
                        0xcb00_0000,
                        0xeb00_0000, // ADD, SUB, SUBS
                        0x8a00_0000,
                        0xaa00_0000,
                        0xca00_0000, // AND, ORR, EOR
                        0x9ac0_0800,
                        0x9ac0_0c00, // UDIV, SDIV
                        0x9ac0_2000,
                        0x9ac0_2400,
                        0x9ac0_2800, // LSLV, LSRV, ASRV
                        => {},
                        // Includes BL, BLR, exceptions and system instructions.
                        else => return error.SfiForbiddenInstruction,
                    }
                }
                try checkSfiReg(word, 16);
            },
        }
        try checkSfiReg(word, 0);
        try checkSfiReg(word, 5);
    }
}

const Writer = struct {
    buf: *std.ArrayList(u32),
    allocator: std.mem.Allocator,

    inline fn put(self: Writer, word: u32) !void {
        if (self.buf.items.len == self.buf.capacity)
            try self.buf.ensureUnusedCapacity(self.allocator, 1);
        self.buf.appendAssumeCapacity(word);
    }

    fn constant(self: Writer, rd: u5, bits: u64) !void {
        if (bits <= 0xffff) return self.put(enc.movz(rd, @truncate(bits), 0));
        if (~bits <= 0xffff) return self.put(enc.movn(rd, @truncate(~bits), 0));

        // MOVZ supplies every zero halfword for free, MOVN every all-ones
        // halfword. Seed one differing lane and patch only the other differences.
        var zeros: u3 = 0;
        var ones: u3 = 0;
        inline for (0..4) |hw| {
            const lane: u16 = @truncate(bits >> (16 * hw));
            zeros += @intFromBool(lane == 0);
            ones += @intFromBool(lane == 0xffff);
        }
        const invert = ones > zeros;
        const fill: u16 = if (invert) 0xffff else 0;
        var seeded = false;
        inline for (0..4) |hw| {
            const lane: u16 = @truncate(bits >> (16 * hw));
            if (lane != fill) {
                try self.put(if (seeded)
                    enc.movk(rd, lane, hw)
                else if (invert)
                    enc.movn(rd, ~lane, hw)
                else
                    enc.movz(rd, lane, hw));
                seeded = true;
            }
        }
    }

    fn adjust(self: Writer, size: u32, down: bool) !void {
        const high: u12 = @intCast(size >> 12);
        const low: u12 = @truncate(size);
        if (high != 0) try self.put(if (down)
            enc.subImm(31, 31, high, true)
        else
            enc.addImm(31, 31, high, true));
        if (low != 0) try self.put(if (down)
            enc.subImm(31, 31, low, false)
        else
            enc.addImm(31, 31, low, false));
    }

    fn memory(self: Writer, store: bool, rt: u5, base: u5, offset: i64) !void {
        var rn = base;
        var scaled: u12 = 0;
        if (offset >= 0 and offset <= 4095 * 8 and offset & 7 == 0) {
            scaled = @intCast(offset >> 3);
        } else {
            // SP is only used for aligned frame slots. Register ADD would
            // interpret register 31 as XZR, so use the shifted immediate form.
            rn = if (store and rt == 16) 17 else 16;
            if (base == 31) {
                try self.put(enc.addImm(rn, base, @intCast(offset >> 12), true));
                scaled = @intCast((offset & 4095) >> 3);
            } else {
                try self.constant(rn, @bitCast(offset));
                try self.put(enc.addReg(rn, base, rn));
            }
        }
        try self.put(if (store) enc.str64Imm(rt, rn, scaled) else enc.ldr64Imm(rt, rn, scaled));
    }
};

pub const Op = enum(u8) {
    const_i64,
    mov,
    add,
    sub,
    mul,
    sdiv,
    udiv,
    srem,
    urem,
    bit_and,
    bit_or,
    bit_xor,
    shl,
    lsr,
    asr,
    neg,
    cmp_eq,
    cmp_ne,
    cmp_slt,
    cmp_sle,
    cmp_sgt,
    cmp_sge,
    cmp_ult,
    cmp_ule,
    cmp_ugt,
    cmp_uge,
    load_local,
    store_local,
    load_arg,
    load_mem64,
    store_mem64,
    adrp_addr,
    label,
    jmp,
    br_if,
    br_if_not,
    call_slot,
    call_direct,
    ret,
};

/// imm holds constants, argument/local indices, labels, slots or byte offsets.
/// Memory uses [lhs + imm], with rhs as store data. store_local, conditional
/// branches and ret consume lhs. Calls take lhs arguments in x0..x7 and
/// clobber every vreg. load_arg reads the current register.
/// Direct calls use a signed word displacement from BL, except zero = self.
/// adrp_addr assumes a 4096-byte aligned function and a function-relative imm.
pub const BcInst = struct {
    op: Op,
    dst: u8 = 0,
    lhs: u8 = 0,
    rhs: u8 = 0,
    imm: i64 = 0,
};

pub const FunctionDesc = struct {
    name: []const u8 = "",
    param_count: u8 = 0,
    local_count: u16 = 0,
    has_calls: bool = false,
    insts: []const BcInst,
};

const Allocator = std.mem.Allocator;
const Words = std.ArrayList(u32);

pub const CompiledFn = struct {
    words: []u32,

    pub fn deinit(self: *CompiledFn, allocator: Allocator) void {
        allocator.free(self.words);
        self.* = undefined;
    }
};

const BranchFixup = struct {
    at: usize,
    id: u32,
    kind: union(enum) { b, cbz: u5, cbnz: u5 },

    fn resolve(f: BranchFixup, target: usize) !u32 {
        const delta = @as(i64, @intCast(target)) - @as(i64, @intCast(f.at));
        return switch (f.kind) {
            .b => enc.b(std.math.cast(i26, delta) orelse return error.BranchOutOfRange),
            .cbz => |rt| enc.cbz(rt, std.math.cast(i19, delta) orelse return error.BranchOutOfRange),
            .cbnz => |rt| enc.cbnz(rt, std.math.cast(i19, delta) orelse return error.BranchOutOfRange),
        };
    }
};

pub const Tier0Emitter = struct {
    pub fn compileFunction(allocator: Allocator, desc: FunctionDesc, opts: EmitOptions) !CompiledFn {
        var buf: Words = .empty;
        defer buf.deinit(allocator);
        try compileFunctionInto(&buf, allocator, desc, opts);
        return .{ .words = try buf.toOwnedSlice(allocator) };
    }

    /// Replaces the buffer contents. On failure no partial code is published.
    pub fn compileFunctionInto(buf: *Words, allocator: Allocator, desc: FunctionDesc, opts: EmitOptions) !void {
        buf.clearRetainingCapacity();
        errdefer buf.clearRetainingCapacity();
        const strict = opts.mode == .sfi_aarch64_v1_strict;
        if (strict and desc.has_calls) return error.ForbiddenInSfiStrict;
        if (desc.param_count > 8) return error.TooManyArguments;
        if (desc.insts.len > (std.math.maxInt(usize) - 16) / 3) return error.OutOfMemory;
        try buf.ensureTotalCapacity(allocator, desc.insts.len * 3 + 16);
        const w = Writer{ .buf = buf, .allocator = allocator };
        const save = !strict and (desc.has_calls or desc.local_count != 0);
        const start: u32 = if (save) 16 else 0;
        const size = (start + @as(u32, desc.local_count) * 8 + 15) & ~@as(u32, 15);
        try w.adjust(size, true);
        if (save) {
            try w.put(enc.stp64(29, 30, 31, 0));
            try w.put(enc.addImm(29, 31, 0, false));
        }

        var labels: [256]?usize = undefined;
        @memset(&labels, null);
        var extra: std.AutoHashMapUnmanaged(u32, usize) = .empty;
        defer extra.deinit(allocator);
        var fixes: [64]BranchFixup = undefined;
        var count: usize = 0;
        var overflow: std.ArrayList(BranchFixup) = .empty;
        defer overflow.deinit(allocator);
        for (desc.insts) |inst| {
            if (strict and (inst.op == .call_slot or inst.op == .call_direct)) return error.ForbiddenInSfiStrict;
            if ((inst.dst | inst.lhs | inst.rhs) >= 16) return error.InvalidRegister;
            const d: u5 = @intCast(inst.dst);
            const l: u5 = @intCast(inst.lhs);
            const r: u5 = @intCast(inst.rhs);
            const imm = inst.imm;
            switch (inst.op) {
                .const_i64 => try w.constant(d, @bitCast(imm)),
                .mov => if (d != l) try w.put(enc.movReg(d, l)),
                .add => try w.put(enc.addReg(d, l, r)),
                .sub => try w.put(enc.subReg(d, l, r)),
                .mul => try w.put(enc.mulReg(d, l, r)),
                .sdiv => try w.put(enc.sdivReg(d, l, r)),
                .udiv => try w.put(enc.udivReg(d, l, r)),
                .bit_and => try w.put(enc.andReg(d, l, r)),
                .bit_or => try w.put(enc.orrReg(d, l, r)),
                .bit_xor => try w.put(enc.eorReg(d, l, r)),
                .shl => try w.put(enc.lslvReg(d, l, r)),
                .lsr => try w.put(enc.lsrvReg(d, l, r)),
                .asr => try w.put(enc.asrvReg(d, l, r)),
                .neg => try w.put(enc.subReg(d, 31, l)),
                .srem, .urem => {
                    try w.put(if (inst.op == .srem) enc.sdivReg(16, l, r) else enc.udivReg(16, l, r));
                    try w.put(enc.msubReg(d, 16, r, l));
                },
                .cmp_eq, .cmp_ne, .cmp_slt, .cmp_sle, .cmp_sgt, .cmp_sge, .cmp_ult, .cmp_ule, .cmp_ugt, .cmp_uge => {
                    const conditions = [_]enc.Cond{ .eq, .ne, .lt, .le, .gt, .ge, .cc, .ls, .hi, .cs };
                    try w.put(enc.cmpReg(l, r));
                    try w.put(enc.cset(d, conditions[@backingInt(inst.op) - @backingInt(Op.cmp_eq)]));
                },
                .load_arg => {
                    if (imm < 0 or imm >= desc.param_count) return error.InvalidArgument;
                    if (d != imm) try w.put(enc.movReg(d, @intCast(imm)));
                },
                .load_local, .store_local => {
                    if (imm < 0 or imm >= desc.local_count) return error.InvalidLocal;
                    const store = inst.op == .store_local;
                    try w.memory(store, if (store) l else d, 31, @as(i64, start) + imm * 8);
                },
                .load_mem64 => try w.memory(false, d, l, imm),
                .store_mem64 => try w.memory(true, r, l, imm),
                .adrp_addr => {
                    const pair = try emitAdrpAddWords(d, @intCast(buf.items.len * 4), imm);
                    try w.put(pair[0]);
                    try w.put(pair[1]);
                },
                .label => {
                    const id = std.math.cast(u32, imm) orelse return error.InvalidLabel;
                    if (id < labels.len) {
                        if (labels[id] != null) return error.DuplicateLabel;
                        labels[id] = buf.items.len;
                    } else {
                        const entry = try extra.getOrPut(allocator, id);
                        if (entry.found_existing) return error.DuplicateLabel;
                        entry.value_ptr.* = buf.items.len;
                    }
                },
                .jmp, .br_if, .br_if_not => {
                    const fix = BranchFixup{
                        .at = buf.items.len,
                        .id = std.math.cast(u32, imm) orelse return error.InvalidLabel,
                        .kind = if (inst.op == .jmp) .b else if (inst.op == .br_if) .{ .cbnz = l } else .{ .cbz = l },
                    };
                    if (count < fixes.len) {
                        fixes[count] = fix;
                        count += 1;
                    } else try overflow.append(allocator, fix);
                    try w.put(0);
                },
                .call_direct, .call_slot => {
                    if (!desc.has_calls) return error.MissingCallFrame;
                    if (l > 8) return error.TooManyArguments;
                    if (inst.op == .call_direct) {
                        const delta = if (imm == 0) -@as(i64, @intCast(buf.items.len)) else imm;
                        try w.put(enc.bl(std.math.cast(i26, delta) orelse return error.BranchOutOfRange));
                    } else {
                        if (imm < 0 or imm > std.math.maxInt(i64) / 8) return error.InvalidSlot;
                        // The table must survive calls without overlapping FP or LR.
                        if (opts.slot_table_reg < 19 or opts.slot_table_reg > 28) return error.InvalidSlotTableRegister;
                        try w.memory(false, 16, opts.slot_table_reg, imm * 8);
                        try w.put(enc.blr(16));
                    }
                    if (d != 0) try w.put(enc.movReg(d, 0));
                },
                .ret => {
                    if (l != 0) try w.put(enc.movReg(0, l));
                    if (save) try w.put(enc.ldp64(29, 30, 31, 0));
                    try w.adjust(size, false);
                    try w.put(if (strict and opts.strict_zero_lr_ret) enc.retReg(17) else enc.RET);
                },
            }
        }
        for ([_][]const BranchFixup{ fixes[0..count], overflow.items }) |batch| {
            for (batch) |fix| {
                const target = (if (fix.id < labels.len) labels[fix.id] else extra.get(fix.id)) orelse
                    return error.UndefinedLabel;
                if (target == buf.items.len) return error.InvalidBranchTarget;
                const word = try fix.resolve(target);
                buf.items[fix.at] = word;
            }
        }
    }
};

test "ADRP rounds negative offsets down and checks both signed boundaries" {
    const t = std.testing;
    const pair = try emitAdrpAddWords(3, 0, -1);
    try t.expectEqual(@as(u32, 0xf0ff_ffe3), pair[0]);
    try t.expectEqual(@as(u32, 0x913f_fc63), pair[1]);
    try t.expectEqual(enc.adrp(0, 1), (try emitAdrpAddWords(0, -1, 0))[0]);
    _ = try emitAdrpAddWords(0, 0, -0x1_0000_0000);
    _ = try emitAdrpAddWords(0, 0, 0xffff_ffff);
    try t.expectError(error.AdrpOutOfRange, emitAdrpAddWords(0, 0, -0x1_0000_0001));
    try t.expectError(error.AdrpOutOfRange, emitAdrpAddWords(0, 0, 0x1_0000_0000));
}

test "branch offsets count emitted words and leaf frames cost nothing" {
    const a = std.testing.allocator;
    var result = try Tier0Emitter.compileFunction(a, .{ .insts = &.{
        .{ .op = .label },
        .{ .op = .br_if_not, .imm = 300 },
        .{ .op = .const_i64, .imm = -1 },
        .{ .op = .jmp },
        .{ .op = .label, .imm = 300 },
        .{ .op = .ret },
    } }, .{});
    defer result.deinit(a);
    try std.testing.expectEqualSlices(u32, &.{ 0xb400_0060, 0x9280_0000, 0x17ff_fffe, 0xd65f_03c0 }, result.words);
}

test "strict verifier distinguishes operands from immediate fields" {
    const t = std.testing;
    try verifySfiStrict(&.{ enc.movk(1, 0xffff, 3), enc.ldr64Imm(3, 31, 4095), enc.retReg(17) }, false);
    try verifySfiStrict(&.{enc.RET}, true);
    for ([_]u32{ enc.RET, enc.msubReg(1, 2, 3, 18), enc.stp64(0, 28, 31, 0), enc.addReg(0, 1, 26) }) |word| {
        try t.expectError(error.SfiForbiddenRegister, verifySfiStrict(&.{ enc.NOP, word }, false));
    }
    for ([_]u32{ enc.bl(0), enc.blr(0), enc.svc(0), 0xd53b_4200, 0xd420_0000 }) |word| {
        try t.expectError(error.SfiForbiddenInstruction, verifySfiStrict(&.{word}, true));
    }
}
