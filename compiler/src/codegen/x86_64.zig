pub const enc = @import("x86_64/enc.zig");
pub const Reg = enc.Reg;
pub const Cond = enc.Cond;
const sfi = @import("x86_64/sfi.zig");
pub const IXTV1_MAGIC = sfi.IXTV1_MAGIC;
pub const IXTV1_VERSION = sfi.IXTV1_VERSION;
pub const ISA_X86_64 = sfi.ISA_X86_64;
pub const FLAGS_STRICT_SFI = sfi.FLAGS_STRICT_SFI;
pub const Ixtv1Summary = sfi.Ixtv1Summary;
pub const emitIxtv1Packet = sfi.emitIxtv1Packet;
pub const verifyIxtv1Packet = sfi.verifyIxtv1Packet;
const std = @import("std");
const Allocator = std.mem.Allocator;
const ssa = @import("../ir/ssa.zig");

pub const CodegenMode = enum {
    native,
    sfi_x86_64_v1_strict,
    pub inline fn isSfi(self: CodegenMode) bool {
        return self == .sfi_x86_64_v1_strict;
    }
};
pub const CodegenError = error{ SyscallForbiddenInSfi, UnconfinedMemForbiddenInSfi, DirectCallForbiddenInSfi, BranchOutOfRange, RipOutOfRange, FrameTooLarge, TooManyCallArgs, UnsupportedOp, OutOfMemory };

pub const CompiledModule = struct {
    bytes: std.ArrayListUnmanaged(u8) = .empty,
    code_len: u32 = 0,
    fn_byte_offsets: std.ArrayListUnmanaged(u32) = .empty,
    fn_byte_lens: std.ArrayListUnmanaged(u32) = .empty,
    fn_frame_sizes: std.ArrayListUnmanaged(u16) = .empty,
    pub fn deinit(self: *CompiledModule, a: Allocator) void {
        self.bytes.deinit(a);
        self.fn_byte_offsets.deinit(a);
        self.fn_byte_lens.deinit(a);
        self.fn_frame_sizes.deinit(a);
        self.* = .{};
    }
    pub fn asBytes(self: *const CompiledModule) []const u8 {
        return self.bytes.items;
    }
    pub fn functionBytes(self: *const CompiledModule, id: ssa.FnId) []const u8 {
        return self.bytes.items[self.fn_byte_offsets.items[id]..][0..self.fn_byte_lens.items[id]];
    }
};

fn memoryOp(c: *Lower, x: ssa.Inst) CodegenError!void {
    const b = c.b;
    const a = c.a;
    switch (x.op) {
        .sfi_load8, .sfi_load64, .sfi_store8, .sfi_store64 => {
            // The index is always a scratch copy. Zero-extension must never
            // truncate an SSA value still live across the access.
            try c.read(x.lhs, .rax);
            if (x.op == .sfi_load64) return enc.sfiLoad64(b, a, .rax, .rax);
            if (x.op == .sfi_load8) {
                try enc.sfiLoad8(b, a, .r10, .rax);
                return enc.movReg64(b, a, .rax, .r10);
            }
            try c.read(x.rhs, .r10);
            if (x.op == .sfi_store8) return enc.sfiStore8(b, a, .rax, .r10);
            return enc.sfiStore64(b, a, .rax, .r10);
        },
        else => {},
    }
    const store = x.op == .store8 or x.op == .store32 or x.op == .store64;
    const off = if (store) x.aux else x.rhs;
    var base: Reg = .r10;
    var disp: i32 = 0;
    if (c.strict) {
        if (c.loc[x.lhs].tag != .stack_obj) return error.UnconfinedMemForbiddenInSfi;
        const obj: i32 = @intCast(c.loc[x.lhs].val);
        const width: u32 = switch (x.op) {
            .load8, .store8 => 1,
            .load32, .store32 => 4,
            .load64, .store64 => 8,
            else => return error.UnsupportedOp,
        };
        const size = c.f.insts.get(x.lhs).lhs;
        if (off > size or width > size - off) return error.UnconfinedMemForbiddenInSfi;
        base = .rsp;
        disp = obj + @as(i32, @intCast(off));
    } else {
        try c.read(x.lhs, base);
        // x86 sign-extends disp32, while SSA offsets are unsigned.
        if (off > std.math.maxInt(i32)) {
            try enc.movImm32(b, a, .r11, off);
            try enc.addReg64(b, a, base, .r11);
        } else disp = @intCast(off);
    }
    if (store) try c.read(x.rhs, .rax);
    switch (x.op) {
        .load8 => {
            try enc.xorReg32(b, a, .rax, .rax);
            try enc.loadBase8(b, a, .rax, base, disp);
        },
        .load32 => try enc.loadBase32(b, a, .rax, base, disp),
        .load64 => try enc.loadBase64(b, a, .rax, base, disp),
        .store8 => try enc.storeBase8(b, a, .rax, base, disp),
        .store32 => try enc.storeBase32(b, a, .rax, base, disp),
        .store64 => try enc.storeBase64(b, a, .rax, base, disp),
        else => return error.UnsupportedOp,
    }
}

// Stage operands outside the allocator's register set. This also handles
// a destination that reuses the last live occurrence of either input.
fn instruction(c: *Lower, i: usize, x: ssa.Inst) CodegenError!void {
    const a = c.a;
    const b = c.b;
    switch (x.op) {
        .const_u64 => return enc.movImmAuto(b, a, .rax, c.f.constValueAt(i)),
        .copy => return c.read(x.lhs, .rax),
        .add, .sub, .mul, .bit_and, .bit_or, .bit_xor, .shl, .lsr, .asr, .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule, .select, .gep => {},
        .udiv, .sdiv, .urem, .umulh => if (c.strict) return error.UnsupportedOp,
        else => return error.UnsupportedOp,
    }
    try c.read(x.lhs, .rax);
    if (x.op == .shl or x.op == .lsr or x.op == .asr) {
        if (c.f.insts.items(.op)[x.rhs] == .const_u64) {
            const k: u8 = @intCast(c.f.constValueAt(x.rhs) & 63);
            if (k == 0) return;
            return switch (x.op) {
                .shl => enc.shlImm64(b, a, .rax, k),
                .lsr => enc.shrImm64(b, a, .rax, k),
                .asr => enc.sarImm64(b, a, .rax, k),
                else => unreachable,
            };
        }
        if (!c.strict) {
            try c.read(x.rhs, .rcx);
            return switch (x.op) {
                .shl => enc.shlCl64(b, a, .rax),
                .lsr => enc.shrCl64(b, a, .rax),
                .asr => enc.sarCl64(b, a, .rax),
                else => unreachable,
            };
        }
        try c.read(x.rhs, .r10);
        // Each stage skips precisely one four-byte REX.W C1 instruction.
        for ([_]u8{ 1, 2, 4, 8, 16, 32 }) |bit| {
            try enc.movReg64(b, a, .r11, .r10);
            try enc.andImm64(b, a, .r11, bit);
            try enc.testReg64(b, a, .r11, .r11);
            try enc.jccRel8(b, a, .e, 4);
            switch (x.op) {
                .shl => try enc.shlImm64(b, a, .rax, bit),
                .lsr => try enc.shrImm64(b, a, .rax, bit),
                .asr => try enc.sarImm64(b, a, .rax, bit),
                else => unreachable,
            }
        }
        return;
    }
    try c.read(x.rhs, .r10);
    switch (x.op) {
        .add => try enc.addReg64(b, a, .rax, .r10),
        .sub => try enc.subReg64(b, a, .rax, .r10),
        .mul => try enc.imulReg64(b, a, .rax, .r10),
        .bit_and => try enc.andReg64(b, a, .rax, .r10),
        .bit_or => try enc.orReg64(b, a, .rax, .r10),
        .bit_xor => try enc.xorReg64(b, a, .rax, .r10),
        .gep => {
            if (x.aux != 1) {
                try enc.movImm32(b, a, .r11, x.aux);
                try enc.imulReg64(b, a, .r10, .r11);
            }
            try enc.addReg64(b, a, .rax, .r10);
        },
        .umulh => {
            try enc.mulReg64(b, a, .r10);
            try enc.movReg64(b, a, .rax, .rdx);
        },
        .udiv, .urem => {
            try enc.xorReg32(b, a, .rdx, .rdx);
            try enc.divReg64(b, a, .r10);
            if (x.op == .urem) try enc.movReg64(b, a, .rax, .rdx);
        },
        .sdiv => {
            try enc.cqo(b, a);
            try enc.idivReg64(b, a, .r10);
        },
        .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule => {
            const cc: Cond = switch (x.op) {
                .cmp_eq => .e,
                .cmp_ne => .ne,
                .cmp_lt => .l,
                .cmp_le => .le,
                .cmp_ult => .b,
                .cmp_ule => .be,
                else => unreachable,
            };
            try enc.cmpReg64(b, a, .rax, .r10);
            try enc.movImm32(b, a, .rax, 1);
            try enc.jccRel8(b, a, cc, 5);
            try enc.movImm32(b, a, .rax, 0);
        },
        .select => {
            try enc.testReg64(b, a, .rax, .rax);
            try enc.jccRel8(b, a, .ne, 5);
            try enc.movReg64(b, a, .rax, .r11);
            try enc.jmpRel8(b, a, 3);
            try enc.movReg64(b, a, .rax, .r10);
        },
        else => unreachable,
    }
}

const Bytes = std.ArrayListUnmanaged(u8);
// The patch index counts output elements (bytes here, u32 words on Arm).
// For rel32 it names the first byte of the displacement.
const Relocation = union(enum) { call: common.CallPatch, function: common.FnAddrPatch, data: common.RodataPatch };

// x86 measures rel32 from the end of the instruction, including its displacement.
fn patch(b: *Bytes, end: usize, target: usize) CodegenError!void {
    if (end < 4 or end > b.items.len) return error.BranchOutOfRange;
    const delta = @as(i128, target) - @as(i128, end);
    const rel = std.math.cast(i32, delta) orelse return error.BranchOutOfRange;
    std.mem.writeInt(i32, b.items[end - 4 ..][0..4], rel, .little);
}

pub fn compileModule(a: Allocator, m: *const ssa.Module, mode: CodegenMode) CodegenError!CompiledModule {
    var out: CompiledModule = .{};
    errdefer out.deinit(a);
    var refs: std.ArrayListUnmanaged(Relocation) = .empty;
    defer refs.deinit(a);
    const count = m.functions.items.len;
    try out.fn_byte_offsets.ensureTotalCapacity(a, count);
    try out.fn_byte_lens.ensureTotalCapacity(a, count);
    try out.fn_frame_sizes.ensureTotalCapacity(a, count);

    for (m.functions.items) |*f| {
        var arena = std.heap.ArenaAllocator.init(a);
        defer arena.deinit();
        const tmp = arena.allocator();
        var c = Lower{
            .a = a,
            .tmp = tmp,
            .b = &out.bytes,
            .f = f,
            .strict = mode.isSfi(),
            .refs = &refs,
        };
        const start = out.code_len;
        try c.run();
        out.code_len = std.math.cast(u32, out.bytes.items.len) orelse return error.BranchOutOfRange;
        out.fn_byte_offsets.appendAssumeCapacity(start);
        out.fn_byte_lens.appendAssumeCapacity(out.code_len - start);
        out.fn_frame_sizes.appendAssumeCapacity(std.math.cast(u16, c.frame) orelse return error.FrameTooLarge);
    }

    const data_start = std.mem.alignForward(usize, out.bytes.items.len, m.rodata_alignment);
    while (out.bytes.items.len < data_start) try out.bytes.append(a, 0x90); // NOP
    out.code_len = std.math.cast(u32, data_start) orelse return error.BranchOutOfRange;
    if (m.rodata.items.len > std.math.maxInt(usize) - out.bytes.items.len) return error.RipOutOfRange;
    try out.bytes.appendSlice(a, m.rodata.items);
    for (refs.items) |ref| switch (ref) {
        .call => |p| {
            if (p.callee >= count) return error.UnsupportedOp;
            try patch(&out.bytes, p.word_idx + 4, out.fn_byte_offsets.items[p.callee]);
        },
        .function => |p| {
            if (p.target_fn >= count) return error.UnsupportedOp;
            patch(&out.bytes, p.word_idx + 4, out.fn_byte_offsets.items[p.target_fn]) catch return error.RipOutOfRange;
        },
        .data => |p| {
            if (p.rodata_offset > m.rodata.items.len) return error.RipOutOfRange;
            patch(&out.bytes, p.word_idx + 4, @as(usize, out.code_len) + p.rodata_offset) catch return error.RipOutOfRange;
        },
    };

    // Vtable entries hold signed offsets relative to the slot itself.
    const rodata = out.bytes.items[out.code_len..];
    for (m.vtable_entries.items) |slot| {
        if (slot.callee >= count or slot.rodata_offset > rodata.len or rodata.len - slot.rodata_offset < 4) return error.UnsupportedOp;
        const delta = @as(i64, out.fn_byte_offsets.items[slot.callee]) - out.code_len - slot.rodata_offset;
        std.mem.writeInt(i32, rodata[slot.rodata_offset..][0..4], std.math.cast(i32, delta) orelse return error.RipOutOfRange, .little);
    }
    return out;
}

const common = @import("common.zig");
const Loc = common.Loc;
const Config = struct {
    pub const CodegenMode = @import("x86_64.zig").CodegenMode;
    pub const CodegenError = @import("x86_64.zig").CodegenError;
    pub const MAX_PARAMS = ARG_REGS.len;
    pub const ABI_GPR = 0xfc7;
    pub const ABI_FPR = 0xffff;
    pub const LINK_REGISTER = false;
    pub const REMAT_CONSTANTS = false;
    pub const NATIVE_CALLER_REGS = CALLER_REGS;
    pub const MAX_FRAME = std.math.maxInt(u16);
    pub fn guardedFrame(_: @This().CodegenMode) bool {
        return false;
    }
    pub fn validAlignment(al: u32) bool {
        return al <= 16 and std.math.isPowerOfTwo(al);
    }

    pub const MAX_REGS = 16;
    pub const ARG_REGS: []const u5 = &.{ 7, 6, 2, 1, 8, 9 };
    // rax, r10, r11 are scratch. Shifts and division own rcx and rdx.
    pub const CALLER_REGS: []const u5 = &.{ 7, 6, 8, 9 };
    // Indexed sandbox accesses use r15 even in native mode.
    pub const CALLEE_REGS_NATIVE: []const u5 = &.{ 3, 12, 13, 14 };
    pub const CALLEE_REGS_SFI: []const u5 = &.{};
};
const ra = @import("regalloc.zig").For(Config);
fn register(r: Reg) Loc {
    return .{ .tag = .reg, .val = @backingInt(r) };
}
fn reg(loc: Loc) Reg {
    return @fromBackingInt(@intCast(loc.val));
}
fn argument(index: usize) Loc {
    return .{ .tag = .reg, .val = Config.ARG_REGS[index] };
}
const Edge = struct { end: usize, block: ?u32 };
const Lower = struct {
    a: Allocator,
    tmp: Allocator,
    b: *Bytes,
    f: *const ssa.Function,
    strict: bool,
    refs: *std.ArrayListUnmanaged(Relocation),
    loc: []const Loc = &.{},
    edges: std.ArrayListUnmanaged(Edge) = .empty,
    frame: i32 = 0,
    saves: []const u5 = &.{},
    fuel: bool = false,
    fn plan(c: *Lower) !void {
        for (c.f.insts.items(.op), 0..) |op, i| switch (op) {
            .param => if (c.f.insts.items(.aux)[i] >= Config.ARG_REGS.len) return error.TooManyCallArgs,
            .call, .call_indirect => if (c.strict) return error.DirectCallForbiddenInSfi,
            .syscall => if (c.strict) return error.SyscallForbiddenInSfi,
            .global_addr, .extern_addr => return if (c.strict) error.UnconfinedMemForbiddenInSfi else error.UnsupportedOp,
            else => {},
        };
        const allocation = try c.tmp.create(ra.Allocation);
        allocation.* = try ra.allocate(c.tmp, c.f, if (c.strict) .sfi_x86_64_v1_strict else .native, &.{});
        c.loc = allocation.locs;
        c.saves = allocation.saved_callee[0..allocation.saved_callee_len];
        c.frame = @intCast(allocation.frame_size);
    }
    fn read(c: *Lower, v: u32, r: Reg) !void {
        try c.emitMove(register(r), c.loc[v]);
    }
    pub fn emitMove(c: *Lower, dst: Loc, src: Loc) CodegenError!void {
        if (dst.tag == src.tag and dst.val == src.val) return;
        const r: Reg = if (dst.tag == .reg) reg(dst) else if (src.tag == .reg) reg(src) else .r10;
        switch (src.tag) {
            .reg => if (reg(src) != r) try enc.movReg64(c.b, c.a, r, reg(src)),
            .spill => try enc.loadRsp64(c.b, c.a, r, @intCast(src.val)),
            .stack_obj => {
                if (c.strict) return error.UnconfinedMemForbiddenInSfi;
                try enc.leaRspDisp(c.b, c.a, r, @intCast(src.val));
            },
            .remat, .none => return error.UnsupportedOp,
        }
        if (dst.tag == .spill) try enc.storeRsp64(c.b, c.a, r, @intCast(dst.val));
    }
    fn parallel(c: *Lower, moves: []const common.Move) !void {
        // r11 may hold an indirect target throughout argument shuffling.
        try common.emitParallelMoves(c.tmp, moves, @backingInt(Reg.rax), c);
    }
    fn finish(c: *Lower) !void {
        for (c.saves, 0..) |r, j| try enc.loadRsp64(c.b, c.a, @fromBackingInt(@intCast(r)), @intCast(j * 8));
        if (c.frame != 0) try enc.addImm64(c.b, c.a, .rsp, c.frame);
        if (!c.strict) try enc.popReg(c.b, c.a, .rbp);
        try enc.ret(c.b, c.a);
    }
    fn edge(c: *Lower, from: usize, to: u32) !void {
        var moves: std.ArrayListUnmanaged(common.Move) = .empty;
        try common.collectPhiMoves(c.tmp, c.f, @intCast(from), to, c.loc, &moves);
        try c.parallel(moves.items);
        if (c.strict and to <= from) {
            c.fuel = true;
            try enc.sfiSubFuel(c.b, c.a, 1);
            try enc.jccRel32(c.b, c.a, .l, 0);
            try c.edges.append(c.tmp, .{ .end = c.b.items.len, .block = null });
        }
        try enc.jmpRel32(c.b, c.a, 0);
        try c.edges.append(c.tmp, .{ .end = c.b.items.len, .block = to });
    }

    fn run(c: *Lower) !void {
        try c.plan();
        const b = c.b;
        const a = c.a;
        if (!c.strict) {
            try enc.pushReg(b, a, .rbp);
            try enc.movReg64(b, a, .rbp, .rsp);
        }
        if (c.frame != 0) try enc.subImm64(b, a, .rsp, c.frame);
        for (c.saves, 0..) |r, j| try enc.storeRsp64(b, a, @fromBackingInt(@intCast(r)), @intCast(j * 8));
        var params: std.ArrayListUnmanaged(common.Move) = .empty;
        for (c.f.insts.items(.op), 0..) |op, i| if (op == .param and c.loc[i].tag != .none) {
            try params.append(c.tmp, .{ .dst = c.loc[i], .src = argument(c.f.insts.items(.aux)[i]) });
        };
        try c.parallel(params.items);
        const starts = try c.tmp.alloc(usize, c.f.blocks.items.len);
        for (c.f.blocks.items, 0..) |blk, id| {
            starts[id] = b.items.len;
            for (blk.inst_start..blk.inst_end) |i| {
                const x = c.f.insts.get(i);
                switch (x.op) {
                    .block, .param, .nop, .stack_alloc, .phi => continue,
                    .jump => try c.edge(id, x.aux),
                    .branch => {
                        try c.read(x.lhs, .rax);
                        try enc.testReg64(b, a, .rax, .rax);
                        try enc.jccRel32(b, a, .e, 0);
                        const end = b.items.len;
                        try c.edge(id, x.rhs);
                        try patch(b, end, b.items.len);
                        try c.edge(id, x.aux);
                    },
                    .ret => {
                        if (x.lhs != ssa.NONE) try c.read(x.lhs, .rax);
                        try c.finish();
                    },
                    .load8, .load32, .load64, .store8, .store32, .store64, .sfi_load8, .sfi_load64, .sfi_store8, .sfi_store64 => try memoryOp(c, x),
                    .fn_ptr, .str_ptr => {
                        if (c.strict) return error.UnsupportedOp;
                        try enc.leaRipRel32(b, a, .rax, 0);
                        const at = std.math.cast(u32, b.items.len) orelse return error.RipOutOfRange;
                        try c.refs.append(a, if (x.op == .str_ptr) .{ .data = .{ .word_idx = at - 4, .rodata_offset = x.lhs, .rd = @backingInt(Reg.rax) } } else .{ .function = .{ .word_idx = at - 4, .target_fn = x.aux, .rd = @backingInt(Reg.rax) } });
                    },
                    .call, .call_indirect, .syscall => {
                        const args = c.f.callArgsOf(i);
                        if (args.len > 6) return error.TooManyCallArgs;
                        if (x.op == .call_indirect) try c.read(x.aux, .r11);
                        var moves: [Config.ARG_REGS.len]common.Move = undefined;
                        for (args, 0..) |v, j| moves[j] = .{ .dst = if (x.op == .syscall and j == 3) register(.r10) else argument(j), .src = c.loc[v] };
                        try c.parallel(moves[0..args.len]);
                        if (x.op == .syscall) {
                            try enc.movImm32(b, a, .rax, x.aux);
                            try enc.syscall(b, a);
                        } else if (x.op == .call_indirect) {
                            try c.read(x.aux, .r11);
                            try enc.callReg64(b, a, .r11);
                        } else {
                            try enc.callRel32(b, a, 0);
                            const at = std.math.cast(u32, b.items.len) orelse return error.BranchOutOfRange;
                            try c.refs.append(a, .{ .call = .{ .word_idx = at - 4, .callee = x.aux } });
                        }
                    },
                    else => try instruction(c, i, x),
                }
                if (x.op.producesValue()) try c.emitMove(c.loc[i], register(.rax));
            }
        }
        const exit = b.items.len;
        if (c.fuel) try c.finish();
        for (c.edges.items) |e| try patch(b, e.end, if (e.block) |id| starts[id] else exit);
    }
};
