/// Vectors of 16 bytes are values here: `v128`, `load128` and `store128`.
pub const VECTOR_VALUES = false;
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
const ssa = @import("../ir/ssa/mod.zig");
const regalloc_check = @import("regalloc_check.zig");
const ArrayListUnmanaged = std.ArrayListUnmanaged;
const math = std.math;
const mem = std.mem;
const testing = std.testing;

/// The system the code is for: what C means there, and how its stack grows. A function or a call can
/// name another convention.
pub const CodegenMode = enum {
    native,
    native_windows,
    sfi_x86_64_v1_strict,

    pub inline fn isSfi(self: CodegenMode) bool {
        return self == .sfi_x86_64_v1_strict;
    }
};
pub const CodegenError = error{
    TailCallLost,
    WorkerPoolUnavailable,
    SyscallForbiddenInSfi,
    UnconfinedMemForbiddenInSfi,
    DirectCallForbiddenInSfi,
    BranchOutOfRange,
    RipOutOfRange,
    FrameTooLarge,
    TooManyCallArgs,
    UnsupportedOp,
    WrongAllocation,
    NoUnwindTables,
    AdrOutOfRange,
    OutOfMemory,
};

const image = @import("x86_64/module.zig");
pub const CompiledModule = image.CompiledModule;
pub const GlobalPatch = common.GlobalPatch;
pub const ExternPatch = common.ExternPatch;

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
    const store = x.op == .store8 or x.op == .store16 or x.op == .store32 or x.op == .store64;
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
        if (off > math.maxInt(i32)) {
            try enc.movImm32(b, a, .r11, off);
            try enc.addReg64(b, a, base, .r11);
        } else disp = @intCast(off);
    }
    if (store) {
        if (!c.strict and (x.op == .store32 or (x.op == .store64 and c.f.insts.items(.ty)[x.rhs] != .f32))) {
            if (floats.xmmHome(c.loc[x.rhs])) |src| {
                return floats.storeXmmMem(b, a, src, base, disp, x.op == .store32);
            }
        }
        try c.read(x.rhs, .rax);
    }
    switch (x.op) {
        .load8 => {
            try enc.xorReg32(b, a, .rax, .rax);
            try enc.loadBase8(b, a, .rax, base, disp);
        },
        .load16 => try enc.loadBase16(b, a, .rax, base, disp),
        .load32 => try enc.loadBase32(b, a, .rax, base, disp),
        .load64 => try enc.loadBase64(b, a, .rax, base, disp),
        .store8 => try enc.storeBase8(b, a, .rax, base, disp),
        .store16 => try enc.storeBase16(b, a, .rax, base, disp),
        .store32 => try enc.storeBase32(b, a, .rax, base, disp),
        .store64 => try enc.storeBase64(b, a, .rax, base, disp),
        else => return error.UnsupportedOp,
    }
}

fn loadFloatMem(c: *Lower, x: ssa.Inst, dst: u4, single: bool) CodegenError!void {
    const b = c.b;
    const a = c.a;
    const off = x.rhs;
    const base: Reg = .r10;
    var disp: i32 = 0;
    try c.read(x.lhs, base);
    if (off > math.maxInt(i32)) {
        try enc.movImm32(b, a, .r11, off);
        try enc.addReg64(b, a, base, .r11);
    } else disp = @intCast(off);
    try floats.loadXmmMem(b, a, dst, base, disp, single);
}

const scalar = @import("x86_64/scalar.zig");
const mir = @import("mfunc.zig");
const selection = @import("selection.zig");

fn arithmetic(f: *const ssa.Function, i: u32) ?mir.Inst {
    if (selection.alu(f.insts.items(.op)[i])) |op| {
        return .{ .op = op, .lhs = .of(f.insts.items(.lhs)[i]), .rhs = .of(f.insts.items(.rhs)[i]) };
    }
    return selection.float(f, i);
}

fn selectScalar(
    a: Allocator,
    f: *const ssa.Function,
    locs: []const Loc,
    use_count: []const u32,
    single_user: []const u32,
    last_use: []const u32,
) !mir.MFunc {
    var m = try mir.MFunc.init(a, f.blocks.items);
    m.begin(0, @intCast(f.insts.len));
    for (f.blocks.items) |block| {
        var i = block.inst_start + 1;
        while (i < block.inst_end) : (i += 1) {
            if (arithmetic(f, i)) |row| m.set(i, row);
        }
        // Chain adjacent same-bank FP ops through xmm0 when the producer has no other uses.
        // Cap chain length and require distinct allocated homes in a chain so regalloc_check
        // never confuses the final result with an earlier intermediate sharing its home.
        const fps = m.rows.items(.fp);
        const lhss = m.rows.items(.lhs);
        const rhss = m.rows.items(.rhs);
        var chain_homes: [6]Loc = undefined;
        var chain_len: u8 = 0;
        i = block.inst_start + 1;
        while (i + 1 < block.inst_end) : (i += 1) {
            if (m.op(i) != .fp or m.op(i + 1) != .fp) {
                chain_len = 0;
                continue;
            }
            const next = i + 1;
            const prod = mir.VReg.of(i);
            const sole = (use_count[i] == 1 and single_user[i] == next) or
                (use_count[i] == 2 and last_use[i] == next and lhss[next] == prod and rhss[next] == prod);
            if (chain_len == 0) chain_homes[0] = locs[i];
            const next_loc = locs[next];
            const collides = for (chain_homes[0 .. chain_len + 1]) |prev| {
                if (prev.tag != .none and prev.tag == next_loc.tag and prev.val == next_loc.val) break true;
            } else false;
            // Do not forward into .neg: regalloc_check only grants own_consts when the group starts with .fneg.
            if (chain_len < 5 and sole and !collides and fps[i].bank == fps[next].bank and fps[next].op != .neg and
                (lhss[next] == prod or rhss[next] == prod))
            {
                fps[i].forward = true;
                chain_len += 1;
                chain_homes[chain_len] = next_loc;
            } else {
                chain_len = 0;
            }
        }
    }
    return m;
}

fn emitAlu(c: *Lower, row: mir.Inst) CodegenError!void {
    const lhs = row.lhs.id();
    const rhs = row.rhs.id();
    try c.read(lhs, .rax);
    // Native group-1 arithmetic sign extends its immediate. Keep SFI's
    // existing register-only encoding and explicit stack addresses.
    const imm = if (!c.strict and c.loc[lhs].tag != .stack_obj and c.f.insts.items(.op)[rhs] == .const_u64)
        math.cast(i32, @as(i64, @bitCast(c.f.constValueAt(rhs))))
    else
        null;
    switch (row.op) {
        inline .add, .sub, .and_, .orr, .eor => |op| {
            const prefix = comptime switch (op) {
                .add => "add",
                .sub => "sub",
                .and_ => "and",
                .orr => "or",
                .eor => "xor",
                else => unreachable,
            };
            if (imm) |v| return @field(enc, prefix ++ "Imm64")(c.b, c.a, .rax, v);
            try c.read(rhs, .r10);
            try @field(enc, prefix ++ "Reg64")(c.b, c.a, .rax, .r10);
        },
        else => unreachable,
    }
}

const floats = @import("x86_64/enc_sse.zig");
const ops = @import("x86_64/ops.zig");

fn condition(op: ssa.Op) ?Cond {
    return switch (op) {
        .cmp_eq => .e,
        .cmp_ne => .ne,
        .cmp_lt => .l,
        .cmp_le => .le,
        .cmp_ult => .b,
        .cmp_ule => .be,
        else => null,
    };
}

// Stage operands outside the allocator's register set. This also handles
// a destination that reuses the last live occurrence of either input.
fn instruction(c: *Lower, i: usize, x: ssa.Inst) CodegenError!void {
    const a = c.a;
    const b = c.b;
    switch (x.op) {
        .const_u64 => return enc.movImmAuto(b, a, .rax, c.f.constValueAt(i)),
        .copy => return c.read(x.lhs, .rax),
        .mul, .shl, .lsr, .asr, .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule, .select, .gep => {},
        .udiv, .sdiv, .urem, .umulh, .smulh, .ror, .ror32 => if (c.strict) return error.UnsupportedOp,
        else => return error.UnsupportedOp,
    }
    try c.read(x.lhs, .rax);
    if (x.op == .shl or x.op == .lsr or x.op == .asr or x.op == .ror or x.op == .ror32) {
        if (x.op == .asr) try scalar.signed(c, x);
        const mask: u8 = if (x.ty == .u16) 15 else 63;
        std.debug.assert(x.op != .ror32 or x.ty == .u64);
        if (c.f.insts.items(.op)[x.rhs] == .const_u64) {
            const k: u8 = @intCast(c.f.constValueAt(x.rhs) & mask);
            // A rotation of the low half still clears the other.
            if (k == 0 and x.op != .ror32) return;
            return switch (x.op) {
                .shl => enc.shlImm64(b, a, .rax, k),
                .lsr => enc.shrImm64(b, a, .rax, k),
                .asr => enc.sarImm64(b, a, .rax, k),
                .ror => enc.rorImm64(b, a, .rax, k),
                .ror32 => enc.rorImm32(b, a, .rax, k),
                else => unreachable,
            };
        }
        if (!c.strict) {
            try c.read(x.rhs, .rcx);
            if (mask == 15) try enc.andImm64(b, a, .rcx, 15);
            return switch (x.op) {
                .shl => enc.shlCl64(b, a, .rax),
                .lsr => enc.shrCl64(b, a, .rax),
                .asr => enc.sarCl64(b, a, .rax),
                .ror => enc.rorCl64(b, a, .rax),
                .ror32 => enc.rorCl32(b, a, .rax),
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
    try scalar.signed(c, x);
    switch (x.op) {
        .mul => try enc.imulReg64(b, a, .rax, .r10),

        .gep => {
            if (x.aux != 1) {
                try enc.movImm32(b, a, .r11, x.aux);
                try enc.imulReg64(b, a, .r10, .r11);
            }
            try enc.addReg64(b, a, .rax, .r10);
        },
        .smulh => {
            try enc.imulWideReg64(b, a, .r10);
            try enc.movReg64(b, a, .rax, .rdx);
        },
        .umulh => {
            if (x.ty == .u16) {
                try enc.imulReg64(b, a, .rax, .r10);
                return enc.shrImm64(b, a, .rax, 16);
            }
            try enc.mulReg64(b, a, .r10);
            try enc.movReg64(b, a, .rax, .rdx);
        },
        .udiv, .urem => {
            try enc.xorReg32(b, a, .rdx, .rdx);
            try enc.divReg64(b, a, .r10);
            if (x.op == .urem) try enc.movReg64(b, a, .rax, .rdx);
        },
        .sdiv => {
            // Arm SDIV wraps MIN / -1. IDIV would fault on that pair.
            try enc.movImmAuto(b, a, .r11, math.maxInt(u64));
            try enc.cmpReg64(b, a, .r10, .r11);
            try enc.jccRel32(b, a, .ne, 0);
            const divide = b.items.len;
            try enc.neg64(b, a, .rax);
            try enc.jmpRel32(b, a, 0);
            const done = b.items.len;
            try patch(b, divide, done);
            try enc.cqo(b, a);
            try enc.idivReg64(b, a, .r10);
            try patch(b, done, b.items.len);
        },
        .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule => {
            const cc = condition(x.op).?;
            try enc.cmpReg64(b, a, .rax, .r10);
            try enc.movImm32(b, a, .rax, 1);
            try enc.jccRel8(b, a, cc, 5);
            try enc.movImm32(b, a, .rax, 0);
        },
        .select => {
            try c.read(x.aux, .r11);
            try enc.testReg64(b, a, .rax, .rax);
            try enc.jccRel8(b, a, .ne, 5);
            try enc.movReg64(b, a, .rax, .r11);
            try enc.jmpRel8(b, a, 3);
            try enc.movReg64(b, a, .rax, .r10);
        },
        else => unreachable,
    }
}

/// Whether the instruction that ends with the disp32 after `before` reads eight bytes there: a `mov` into any
/// register, a call or a jump. Another would take the slot of an import for the import.
pub fn readsSlot(before: []const u8) bool {
    if (before.len < 3) return false;
    const last = before[before.len - 3 ..];
    if (last[1] == 0xFF) return last[2] == 0x15 or last[2] == 0x25;
    return last[0] & 0xF8 == 0x48 and last[1] == 0x8B and last[2] & 0xC7 == 0x05;
}

const BitCount = @import("../ir/opt.zig").BitCount;
/// What an instruction becomes that is not what its operation says.
const Scan = union(enum) { ordinary, dead, count: BitCount.Count, swap: struct { wide: bool, src: u32 } };

/// Finds the counts of zeros that BSF and BSR answer. They read `src` in place of the sum of bits, and every
/// x86-64 has them. POPCNT is not in all, so a count of ones stays as it is written. The order of bytes is BSWAP.
fn countBits(a: Allocator, original: *const ssa.Function, lowered: *?ssa.Function) ![]Scan {
    const p = BitCount.init(original);
    var scans: []Scan = &.{};
    for (p.ops, 0..) |op, i| {
        const scan: Scan = switch (op) {
            .lsr => if (p.count(@intCast(i))) |found|
                if (found.kind == .ones) continue else .{ .count = found }
            else
                continue,
            .bit_or, .bit_and => if (p.reverseBytes(@intCast(i), u64)) |src|
                .{ .swap = .{ .wide = true, .src = src } }
            else if (p.reverseBytes(@intCast(i), u32)) |src|
                .{ .swap = .{ .wide = false, .src = src } }
            else
                continue,
            else => continue,
        };
        // A mask of the low word around a swap of it has nothing to add.
        if (op == .bit_and and scans.len != 0 and (scans[p.l[i]] == .swap or scans[p.r[i]] == .swap)) continue;
        if (scans.len == 0) {
            scans = try a.alloc(Scan, p.ops.len);
            @memset(scans, .ordinary);
            lowered.* = try original.clone(a);
        }
        scans[i] = scan;
        const src = switch (scan) {
            .count => |x| x.src,
            .swap => |x| x.src,
            .ordinary, .dead => unreachable,
        };
        lowered.*.?.insts.set(i, .{ .op = .copy, .ty = original.insts.items(.ty)[i], .lhs = src });
    }
    return scans;
}

/// What stands for the count of zero before the last step. BSR gives the place of the first one: `width - 1 - place` is `place
/// ^ (width - 1)`, and so is `width` from `2 * width - 1`.
fn countOfZero(x: BitCount.Count) u32 {
    const width: u32 = if (x.wide) 64 else 32;
    return if (x.kind == .trailing) width else 2 * width - 1;
}

/// Leaves the count in rax. Both scans set ZF for zero and then leave no defined result, so that case is chosen after.
fn emitCount(c: *Lower, x: BitCount.Count) CodegenError!void {
    const b = c.b;
    const a = c.a;
    const width: u8 = if (x.wide) 64 else 32;
    const last = x.kind == .trailing;
    try c.read(x.src, .rax);
    try enc.movImm32(b, a, .r10, countOfZero(x));
    if (x.wide) try b.append(a, 0x48);
    try b.appendSlice(a, &.{ 0x0f, if (last) 0xbc else 0xbd, 0xc0 }); // bsf/bsr rax,rax
    try b.appendSlice(a, &.{ if (x.wide) 0x49 else 0x41, 0x0f, 0x44, 0xc2 }); // cmove rax,r10
    if (!last) try enc.xorImm64(b, a, .rax, width - 1);
}

const Bytes = ArrayListUnmanaged(u8);
const Relocation = image.Relocation;
const patch = image.patch;

fn compileFunction(
    a: Allocator,
    f: *const ssa.Function,
    mode: CodegenMode,
    result: *image.FunctionCode,
    trace: ?*@import("../ir/explain.zig").Trace,
) CodegenError!u32 {
    if (f.machine) |m| {
        if (mode.isSfi()) return error.UnsupportedOp;
        try result.bytes.appendSlice(a, m.code);
        for (m.refs) |r| try result.refs.append(a, switch (r.kind) {
            .call => |id| .{ .call = .{ .word_idx = r.at, .callee = id } },
            .function => |id| .{ .function = .{ .word_idx = r.at, .target_fn = id, .rd = 0 } },
            .rodata => |at| .{ .data = .{ .word_idx = r.at, .rodata_offset = at, .rd = 0 } },
            .global => |at| .{ .global = .{ .word_idx = r.at, .target = .{ .global = at }, .rd = 0 } },
            .external => |id| .{ .external = .{ .word_idx = r.at, .sym_id = id, .rd = 0 } },
            // `Machine.fields` has them.
            .thread => return error.UnsupportedOp,
        });
        return m.frame;
    }
    var scratch = std.heap.ArenaAllocator.init(a);
    defer scratch.deinit();
    var homes = try @import("vector_homes.zig").lower(scratch.allocator(), f);
    var c = Lower{
        .a = a,
        .tmp = scratch.allocator(),
        .b = &result.bytes,
        .f = if (homes) |*h| h else f,
        .mode = mode,
        .strict = mode.isSfi(),
        .refs = &result.refs,
        .landings = &result.landings,
    };
    var lowered: ?ssa.Function = null;
    if (!c.strict) {
        try @import("rotations.zig").lower(c.tmp, c.f, &lowered);
        try @import("low_parts.zig").lower(c.tmp, c.f, &lowered);
        c.counts = try countBits(c.tmp, c.f, &lowered);
    }
    if (lowered) |*l| c.f = l;
    if (trace) |t| if (homes != null or lowered != null) try t.lower(c.f);
    try c.run(trace);
    if (!c.strict) result.unwinding = c.unwinding();
    return @intCast(c.frame);
}

pub fn compileModule(a: Allocator, m: *const ssa.Module, mode: CodegenMode) CodegenError!CompiledModule {
    return compileStored(a, m, mode, null);
}

pub fn compileStored(
    a: Allocator,
    m: *const ssa.Module,
    mode: CodegenMode,
    store: ?*@import("native_store.zig").Store,
) CodegenError!CompiledModule {
    try regalloc_check.signatures(m);
    return image.compile(a, m, mode, compileFunction, store);
}

const common = @import("common.zig");
const Loc = common.Loc;
const tables = @import("unwind_tables.zig");

fn ArchConfig(comptime win: bool) type {
    return struct {
        pub const CodegenMode = @import("x86_64.zig").CodegenMode;
        pub const CodegenError = @import("x86_64.zig").CodegenError;
        pub const MAX_PARAMS = math.maxInt(u8);
        pub const row = ssa.convention.of(if (win) .win64 else .sysv);
        pub const LINK_REGISTER = false;
        pub const THREAD_LOST: ?u16 = null;

        pub fn vectorKeepsWords(_: ?ssa.VectorOp) bool {
            return false;
        }

        pub const REMAT_CONSTANTS = false;

        pub fn canRepeat(_: ssa.VectorOp, _: u64) bool {
            return false;
        }

        /// The code around a call does not do it yet.
        pub const SAVES = false;
        pub const NATIVE_CALLER_REGS = CALLER_REGS;
        pub const MAX_FRAME = math.maxInt(u24);

        pub fn guardedFrame(_: @This().CodegenMode) bool {
            return false;
        }

        pub fn validAlignment(al: u32) bool {
            return al <= 4096 and math.isPowerOfTwo(al);
        }

        pub const MAX_REGS = 16;
        pub const ARG_REGS: []const u5 = row.gp;
        // rax, r10, r11 are scratch. Shifts and division own rcx and rdx.
        pub const CALLER_REGS: []const u5 = if (win) &.{ 8, 9 } else &.{ 7, 6, 8, 9 };
        // Indexed sandbox accesses use r15 even in native mode.
        pub const CALLEE_REGS_NATIVE: []const u5 = &.{ 3, 12, 13, 14 };
        pub const CALLEE_REGS_SFI: []const u5 = &.{};
        // xmm0 and xmm1 are scalar scratch; xmm8 is scratch for SysV quad_lo/quad_hi shuffles.
        pub const FP_CALLER_REGS: []const u5 = if (win)
            &.{ 2, 3, 4, 5 }
        else
            &.{ 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15 };
        pub const FP_CALLEE_REGS_NATIVE: []const u5 = if (win) &.{ 6, 7, 8, 9, 10, 11, 12, 13, 14, 15 } else &.{};

        pub fn fpClobbers(f: *const ssa.Function, i: usize) u16 {
            const sysv_fp: u16 = @intCast(ssa.convention.of(.sysv).clobbers.fp);
            const win_fp: u16 = @intCast(ssa.convention.of(.win64).clobbers.fp);
            return switch (f.insts.items(.op)[i]) {
                .call, .call_indirect => switch (f.callConvention(i)) {
                    .sysv => sysv_fp,
                    .win64 => win_fp,
                    .system => if (win and f.convention == .system) win_fp else sysv_fp,
                },
                .syscall => sysv_fp,
                .vector => 0x000f,
                .memchr => 0x0003,
                else => 0,
            };
        }

        comptime {
            const saved = ssa.convention.set(CALLEE_REGS_NATIVE);
            if (saved & row.clobbers.gp != 0 or ssa.convention.set(CALLER_REGS) & ~row.clobbers.gp != 0) {
                @compileError("allocator register sets disagree with the calling convention");
            }
            const fp_saved = ssa.convention.set(FP_CALLEE_REGS_NATIVE);
            if (fp_saved & row.clobbers.fp != 0 or ssa.convention.set(FP_CALLER_REGS) & ~row.clobbers.fp != 0) {
                @compileError("allocator FP register sets disagree with the calling convention");
            }
        }
    };
}

const Config = ArchConfig(false);
const Win = ArchConfig(true);

fn register(r: Reg) Loc {
    return .{ .tag = .reg, .val = @backingInt(r) };
}

fn reg(loc: Loc) Reg {
    return @fromBackingInt(@intCast(loc.val));
}

const check = @import("x86_64/regalloc_decode.zig");
const Edge = check.Emitted.Edge;
const Lower = struct {
    a: Allocator,
    tmp: Allocator,
    b: *Bytes,
    f: *const ssa.Function,
    strict: bool,
    mode: CodegenMode,
    use_count: []const u32 = &.{},
    single_user: []const u32 = &.{},
    last_use: []const u32 = &.{},
    counts: []Scan = &.{},
    /// Of the first saved register from RBP, which realigning SP leaves where the unwinder finds it.
    save_base: i32 = 0,
    vector_base: u32 = 0,
    register_save: ?usize = null,
    has_syscall: bool = false,
    refs: *ArrayListUnmanaged(Relocation),
    landings: *ArrayListUnmanaged(common.Landing),
    loc: []const Loc = &.{},
    edges: ArrayListUnmanaged(Edge) = .empty,
    frame: i32 = 0,
    alignment: u32 = 16,
    saves: []const u5 = &.{},
    /// Vector registers that the caller keeps and that some call here may change.
    vector_saves: u16 = 0,
    fuel: bool = false,

    fn system(c: *const Lower) ssa.convention.Target {
        return if (c.mode == .native_windows) .win64 else .sysv;
    }

    fn target(c: *const Lower) ssa.convention.Target {
        return c.f.convention.target(c.system());
    }

    fn callRow(c: *const Lower, i: usize) *const ssa.convention.Convention {
        return ssa.convention.of(c.f.callConvention(i).target(c.system()));
    }

    fn row(c: *const Lower) *const ssa.convention.Convention {
        return ssa.convention.of(c.target());
    }

    /// Only a count reads a constant that is no operand of its value.
    fn ownConstant(c: *const Lower, i: usize) ?u64 {
        return if (c.counts.len != 0 and c.counts[i] == .count) countOfZero(c.counts[i].count) else null;
    }

    fn plan(c: *Lower) !void {
        for (c.f.insts.items(.op), 0..) |op, i| switch (op) {
            .stack_alloc => {
                if (c.f.insts.items(.aux)[i] != ssa.NONE) {
                    const x = c.f.insts.get(i);
                    if (c.strict or
                        x.aux != @backingInt(c.target()) or
                        c.register_save != null or
                        x.ty != .ptr or
                        x.lhs != c.row().saved() or
                        x.rhs != 16)
                    {
                        return error.UnsupportedOp;
                    }
                    c.register_save = i;
                }
                if (c.strict and c.f.insts.items(.rhs)[i] > 16) return error.FrameTooLarge;
                c.alignment = @max(c.alignment, c.f.insts.items(.rhs)[i]);
            },
            .param => if (c.f.insts.items(.aux)[i] >= (if (c.strict)
                @as(u32, Config.ARG_REGS.len)
            else
                Config.MAX_PARAMS)) return error.TooManyCallArgs,
            .call, .call_indirect => if (c.strict) return error.DirectCallForbiddenInSfi,
            .syscall => {
                if (c.strict) return error.SyscallForbiddenInSfi;
                const aux = c.f.insts.items(.aux)[i];
                if (aux != ssa.SMULH and ssa.Neon.decode(aux) == null) c.has_syscall = true;
            },
            .global_addr, .extern_addr, .thread_addr, .vector => if (c.strict) return error.UnconfinedMemForbiddenInSfi,
            else => {},
        };
        return if (c.target() == .win64) c.allocate(Win) else c.allocate(Config);
    }

    fn allocate(c: *Lower, comptime Arch: type) !void {
        const ra = @import("regalloc.zig").For(Arch);
        const allocation = try c.tmp.create(ra.Allocation);
        const kind: CodegenMode = if (c.strict) .sfi_x86_64_v1_strict else .native;
        const split = try @import("splits.zig").For(ra).run(c.tmp, c.f, kind, &.{});
        if (split.map.len != 0) try c.follow(split.plan.func, split.map);
        allocation.* = try ra.settle(c.tmp, split.plan, kind);
        // Home space precedes outgoing stack arguments. A SysV call or a syscall may change
        // registers that a Win64 function keeps for its caller.
        var home: u32 = 0;
        var lost: struct { gp: u32, fp: u32 } = if (c.has_syscall)
            .{ .gp = ssa.convention.of(.sysv).clobbers.gp, .fp = 0 }
        else
            .{ .gp = 0, .fp = 0 };
        for (c.f.insts.items(.op), 0..) |op, i| {
            if (op == .call or op == .call_indirect) {
                const callee = c.callRow(i);
                home = @max(home, callee.shadow);
                lost.gp |= callee.clobbers.gp;
                lost.fp |= callee.clobbers.fp;
            }
        }
        lost.gp &= ~c.row().clobbers.gp;
        lost.fp |= allocation.saved_fp;
        lost.fp &= ~c.row().clobbers.fp;
        var extra = home;
        while (lost.gp != 0) : (lost.gp &= lost.gp - 1) {
            allocation.saved_callee[allocation.saved_callee_len] = @intCast(@ctz(lost.gp));
            allocation.saved_callee_len += 1;
            extra += 8;
        }
        extra = mem.alignForward(u32, extra, 16) + @as(u32, @popCount(lost.fp)) * 16;
        c.vector_saves = @intCast(lost.fp);
        // The allocator aligns objects relative to the first local. Align
        // that origin too, after outgoing arguments and saved registers.
        if (c.alignment > 16) {
            for (allocation.locs) |loc| {
                if (loc.tag == .stack_obj) {
                    const origin = loc.val + extra;
                    extra += mem.alignForward(u32, origin, c.alignment) - origin;
                    break;
                }
            }
        }
        // Only the top of the frame lies at a known distance from RBP once SP is realigned.
        const saves = @as(u32, @intCast(allocation.saved_callee_len)) * 8;
        const top: u32 = if (c.alignment > 16) mem.alignForward(u32, saves, 16) else 0;
        const frame = allocation.frame_size + extra + top;
        if (frame > Config.MAX_FRAME) return error.FrameTooLarge;
        if (extra != 0) {
            for (allocation.locs) |*loc| {
                if (loc.tag == .spill or loc.tag == .stack_obj) loc.val += extra;
            }
        }
        for (c.f.insts.items(.op), 0..) |op, i| {
            if (op != .argument_area) continue;
            allocation.locs[i].val = switch (@as(ssa.Area, @fromBackingInt(@intCast(c.f.insts.items(.aux)[i])))) {
                .incoming => c.row().shadow + frame + 16,
                .outgoing => ssa.convention.of(@as(
                    ssa.convention.Choice,
                    @fromBackingInt(@intCast(c.f.insts.items(.rhs)[i])),
                ).target(c.system())).shadow,
            };
        }
        c.save_base = @as(
            i32,
            @intCast(if (top != 0) frame - top else home + allocation.outgoing_bytes),
        ) - @as(i32, @intCast(frame));
        c.vector_base = home + allocation.outgoing_bytes + saves;
        c.use_count = allocation.use_count;
        c.single_user = allocation.single_user;
        c.last_use = allocation.alive.last;
        c.loc = allocation.locs;
        c.saves = allocation.saved_callee[0..allocation.saved_callee_len];
        c.frame = @intCast(frame);
    }

    /// Goes on with `f`, where instruction `i` of the old function is `map[i]`.
    fn follow(c: *Lower, f: *const ssa.Function, map: []const u32) !void {
        if (c.register_save) |i| c.register_save = map[i];
        c.f = f;
        if (c.counts.len == 0) return;
        const counts = try c.tmp.alloc(Scan, f.insts.len);
        @memset(counts, .ordinary);
        for (c.counts, map) |scan, to| {
            counts[to] = scan;
            // The copy that stands there reads the same word.
            const src = f.insts.items(.lhs)[to];
            switch (counts[to]) {
                .count => |*x| x.src = src,
                .swap => |*x| x.src = src,
                .ordinary, .dead => {},
            }
        }
        c.counts = counts;
    }

    fn saved(c: *const Lower, j: usize) i32 {
        return c.save_base + @as(i32, @intCast(j * 8));
    }

    /// Where the prologue leaves what the caller needs back. The system's unwinder keeps no vector registers.
    fn unwinding(c: *const Lower) ?tables.Frame {
        for (c.f.insts.items(.op)) |op| {
            if (op == .call or op == .call_indirect) break;
        } else return null;
        const link = 16;
        const numbers = [16]u8{ 0, 2, 1, 3, 7, 6, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15 };
        var f: tables.Frame = .{ .base = numbers[@backingInt(Reg.rbp)], .size = link };
        f.save(f.base, 0);
        for (c.saves, 0..) |r, j| f.keep(numbers[r], @intCast(link - c.saved(j)));
        return f;
    }

    fn spillAddr(c: *const Lower, offset: u32) struct { base: Reg, disp: i32 } {
        // Realigning SP leaves the caller's frame at a fixed distance from RBP only.
        const caller = c.alignment > 16 and offset >= @as(u32, @intCast(c.frame));
        return .{
            .base = if (caller) .rbp else .rsp,
            .disp = @as(i32, @intCast(offset)) - if (caller) c.frame else 0,
        };
    }

    pub fn loadXmm(c: *Lower, v: u32, scratch: u4, single: bool) CodegenError!u4 {
        const src = c.loc[v];
        if (floats.xmmHome(src)) |r| return r;
        try c.readXmm(v, scratch, single);
        return scratch;
    }

    pub fn readXmm(c: *Lower, v: u32, dst: u4, single: bool) CodegenError!void {
        const src = c.loc[v];
        switch (src.tag) {
            .reg => {
                if (floats.xmmHome(src)) |r| return floats.movaps(c.b, c.a, dst, r);
                return floats.movGprToXmm(c.b, c.a, dst, reg(src), single);
            },
            .spill => {
                const addr = c.spillAddr(src.val);
                // Spill slots are always eight bytes wide, so reload all eight bytes even for f32.
                return floats.loadXmmMem(c.b, c.a, dst, addr.base, addr.disp, false);
            },
            .stack_obj => {
                try c.read(v, .rax);
                return floats.movGprToXmm(c.b, c.a, dst, .rax, single);
            },
            .remat, .none => return error.UnsupportedOp,
        }
    }

    pub fn read(c: *Lower, v: u32, r: Reg) !void {
        if (floats.xmmHome(c.loc[v])) |s| {
            return floats.movXmmToGpr(c.b, c.a, r, s, c.f.insts.items(.ty)[v] == .f32);
        }
        try c.emitMove(register(r), c.loc[v]);
    }

    pub fn emitMove(c: *Lower, dst: Loc, src: Loc) CodegenError!void {
        return c.emitMoveKind(dst, src, false);
    }

    pub fn emitMoveKind(c: *Lower, dst: Loc, src: Loc, narrow32: bool) CodegenError!void {
        if (dst.tag == .none or (dst.tag == src.tag and dst.val == src.val)) return;
        if (floats.xmmHome(dst)) |d| {
            switch (src.tag) {
                .reg => {
                    if (floats.xmmHome(src)) |s| return floats.movaps(c.b, c.a, d, s);
                    return floats.movGprToXmm(c.b, c.a, d, reg(src), narrow32);
                },
                .spill => {
                    const addr = c.spillAddr(src.val);
                    return floats.loadXmmMem(c.b, c.a, d, addr.base, addr.disp, false);
                },
                .stack_obj => {
                    try c.emitMove(register(.r10), src);
                    return floats.movGprToXmm(c.b, c.a, d, .r10, narrow32);
                },
                .remat, .none => return error.UnsupportedOp,
            }
        }
        if (floats.xmmHome(src)) |s| {
            switch (dst.tag) {
                .reg => return floats.movXmmToGpr(c.b, c.a, reg(dst), s, narrow32),
                .spill => {
                    if (narrow32) {
                        try floats.movXmmToGpr(c.b, c.a, .r10, s, true);
                        return enc.storeRsp64(c.b, c.a, .r10, @intCast(dst.val));
                    }
                    return floats.storeXmmMem(c.b, c.a, s, .rsp, @intCast(dst.val), false);
                },
                else => return error.UnsupportedOp,
            }
        }
        const r: Reg = if (dst.tag == .reg) reg(dst) else if (src.tag == .reg) reg(src) else .r10;
        switch (src.tag) {
            .reg => if (reg(src) != r) try enc.movReg64(c.b, c.a, r, reg(src)),
            .spill, .stack_obj => {
                const addr = c.spillAddr(src.val);
                if (src.tag == .spill) {
                    try enc.loadBase64(c.b, c.a, r, addr.base, addr.disp);
                } else {
                    if (c.strict) return error.UnconfinedMemForbiddenInSfi;
                    try enc.leaBase64(c.b, c.a, r, addr.base, addr.disp);
                }
            },
            .remat, .none => return error.UnsupportedOp,
        }
        if (dst.tag == .spill) try enc.storeRsp64(c.b, c.a, r, @intCast(dst.val));
    }

    pub fn parallel(c: *Lower, moves: []const common.Move) !void {
        // r11 may hold an indirect target throughout argument shuffling.
        try common.emitParallelMoves(c.tmp, moves, @backingInt(Reg.rax), c);
    }

    fn finish(c: *Lower) !void {
        try c.undo();
        try enc.ret(c.b, c.a);
    }

    /// What a return takes back of the prologue, before its `ret` or the jump of a tail call.
    fn undo(c: *Lower) !void {
        for (c.saves, 0..) |r, j| try enc.loadBase64(c.b, c.a, @fromBackingInt(@intCast(r)), .rbp, c.saved(j));
        try c.vectors(enc.loadRspXmm);
        if (c.alignment > 16) {
            try enc.movReg64(c.b, c.a, .rsp, .rbp);
        } else if (c.frame != 0) {
            try enc.addImm64(c.b, c.a, .rsp, c.frame);
        }
        if (!c.strict) try enc.popReg(c.b, c.a, .rbp);
    }

    fn vectors(c: *Lower, comptime move: anytype) !void {
        var at = c.vector_base;
        var left = c.vector_saves;
        while (left != 0) : (left &= left - 1) {
            try move(c.b, c.a, @intCast(@ctz(left)), @intCast(at));
            at += 16;
        }
    }

    fn carry(c: *Lower, from: usize, to: u32) !void {
        var moves: ArrayListUnmanaged(common.Move) = .empty;
        try common.collectPhiMoves(c.tmp, c.f, @intCast(from), to, c.loc, &moves);
        try c.parallel(moves.items);
    }

    fn hop(c: *Lower, to: u32) !void {
        try enc.jmpRel32(c.b, c.a, 0);
        try c.edges.append(c.tmp, .{ .end = c.b.items.len, .block = to });
    }

    fn edge(c: *Lower, from: usize, to: u32) !void {
        try c.carry(from, to);
        if (c.strict and to <= from) {
            c.fuel = true;
            try enc.sfiSubFuel(c.b, c.a, 1);
            try enc.jccRel32(c.b, c.a, .l, 0);
            try c.edges.append(c.tmp, .{ .end = c.b.items.len, .block = null });
        }
        try c.hop(to);
    }

    fn run(lowering: *Lower, trace: ?*@import("../ir/explain.zig").Trace) !void {
        const whole = lowering.f;
        try lowering.plan();
        if (trace) |t| if (t.enabled and lowering.f != whole) try t.lower(lowering.f);
        const machine: mir.MFunc = if (lowering.strict)
            .{}
        else
            try selectScalar(
                lowering.tmp,
                lowering.f,
                lowering.loc,
                lowering.use_count,
                lowering.single_user,
                lowering.last_use,
            );
        try BitCount.prune(lowering.tmp, lowering.f, lowering.counts, lowering.use_count);
        const machine_code = lowering.b;
        const a = lowering.a;
        if (!lowering.strict) {
            try enc.pushReg(machine_code, a, .rbp);
            try enc.movReg64(machine_code, a, .rbp, .rsp);
        }
        // Grow the Win64 stack one guard page at a time without __chkstk.
        var remaining = lowering.frame;
        if (lowering.mode == .native_windows) {
            while (remaining >= 4096) : (remaining -= 4096) {
                try enc.subImm64(machine_code, a, .rsp, 4096);
                try enc.loadRsp64(machine_code, a, .r11, 0);
            }
        }
        if (remaining != 0) try enc.subImm64(machine_code, a, .rsp, remaining);
        if (lowering.alignment > 16) {
            if (lowering.mode == .native_windows and remaining != 0) try enc.loadRsp64(machine_code, a, .r11, 0);
            try enc.andImm64(machine_code, a, .rsp, -@as(i32, @intCast(lowering.alignment)));
        }
        for (lowering.saves, 0..) |r, j| {
            try enc.storeBase64(machine_code, a, @fromBackingInt(@intCast(r)), .rbp, lowering.saved(j));
        }
        try lowering.vectors(enc.storeRspXmm);
        // Parameter moves can overwrite unnamed arguments before va_start.
        if (lowering.register_save) |inst_index| {
            const slot = lowering.loc[inst_index];
            if (slot.tag != .stack_obj or
                slot.val % 16 != 0 or
                slot.val + lowering.f.insts.items(.lhs)[inst_index] > lowering.frame)
            {
                return error.UnsupportedOp;
            }
            for (lowering.row().gp, 0..) |r, j| {
                try enc.storeRsp64(machine_code, a, @fromBackingInt(@intCast(r)), @intCast(slot.val + j * 8));
            }
            if (!lowering.row().positional) {
                for (lowering.row().fp, 0..) |r, j| {
                    try enc.storeRspXmm(
                        machine_code,
                        a,
                        @intCast(r),
                        @intCast(slot.val + lowering.row().savedGp() + j * 16),
                    );
                }
            }
        }
        try scalar.parameters(lowering, lowering.row());
        if (lowering.f.ret_type.isVector() or (lowering.strict and lowering.f.ret_type.isFloat())) {
            return error.UnsupportedOp;
        }
        const starts = try lowering.tmp.alloc(usize, lowering.f.blocks.items.len);
        var marks: ArrayListUnmanaged(check.Mark) = .empty;
        for (lowering.f.blocks.items, 0..) |blk, block_id| {
            starts[block_id] = machine_code.items.len;
            var fused: ?Cond = null;
            var held: mir.VReg = .zero;
            var skip_next = false;
            for (blk.inst_start..blk.inst_end) |inst_index| {
                if (skip_next) {
                    skip_next = false;
                    continue;
                }
                const ssa_inst = lowering.f.insts.get(inst_index);
                // The `ret` of a tail call is the jump of its call, and the check reads both as one.
                if (check.on and
                    fused == null and
                    held == .zero and
                    ssa_inst.op != .block and
                    !(ssa_inst.op == .ret and ssa_inst.rhs == ssa.TAIL))
                {
                    try marks.append(lowering.tmp, .{
                        .inst = @intCast(inst_index),
                        .pos = @intCast(machine_code.items.len),
                        .own = lowering.ownConstant(inst_index),
                    });
                }
                if (lowering.counts.len != 0) switch (lowering.counts[inst_index]) {
                    .ordinary => {},
                    .dead => continue,
                    .count => |scan| {
                        try emitCount(lowering, scan);
                        try lowering.emitMove(lowering.loc[inst_index], register(.rax));
                        continue;
                    },
                    .swap => |word| {
                        try lowering.read(word.src, .rax);
                        try machine_code.appendSlice(a, if (word.wide) "\x48\x0f\xc8" else "\x0f\xc8"); // bswap
                        try lowering.emitMove(lowering.loc[inst_index], register(.rax));
                        continue;
                    },
                };
                if (ssa_inst.ty.isVector() or (lowering.strict and (ssa_inst.ty == .u16 or ssa_inst.ty.isFloat()))) {
                    return error.UnsupportedOp;
                }
                if (!lowering.strict and
                    lowering.use_count[inst_index] == 1 and
                    inst_index + 1 < blk.inst_end and
                    lowering.f.insts.items(.op)[inst_index + 1] == .branch and
                    lowering.f.insts.items(.lhs)[inst_index + 1] == inst_index)
                {
                    fused = condition(ssa_inst.op);
                    if (fused != null) {
                        try lowering.read(ssa_inst.lhs, .rax);
                        try lowering.read(ssa_inst.rhs, .r10);
                        try scalar.signed(lowering, ssa_inst);
                        try enc.cmpReg64(machine_code, a, .rax, .r10);
                        continue;
                    }
                    fused = try floats.compare(lowering, ssa_inst);
                    if (fused != null) continue;
                }
                // Fuse a single-use load followed immediately by reinterpret into a float XMM home.
                if (!lowering.strict and
                    (ssa_inst.op == .load64 or ssa_inst.op == .load32) and
                    lowering.use_count[inst_index] == 1 and
                    inst_index + 1 < blk.inst_end and
                    (lowering.counts.len == 0 or
                        (lowering.counts[inst_index] == .ordinary and lowering.counts[inst_index + 1] == .ordinary)))
                {
                    const next_inst = lowering.f.insts.get(inst_index + 1);
                    const want_ty: ssa.IrType = if (ssa_inst.op == .load32) .f32 else .f64;
                    if (next_inst.op == .reinterpret and next_inst.lhs == inst_index and next_inst.ty == want_ty) {
                        if (floats.xmmHome(lowering.loc[inst_index + 1])) |dst_xmm| {
                            try loadFloatMem(lowering, ssa_inst, dst_xmm, want_ty == .f32);
                            skip_next = true;
                            continue;
                        }
                    }
                }
                if (ssa_inst.op == .const_u64) {
                    if (floats.xmmHome(lowering.loc[inst_index])) |dst_xmm| {
                        const val = lowering.f.constValueAt(inst_index);
                        if (val == 0) {
                            try floats.pxorZero(machine_code, a, dst_xmm);
                        } else {
                            try enc.movImmAuto(machine_code, a, .rax, val);
                            try floats.movGprToXmm(machine_code, a, dst_xmm, .rax, ssa_inst.ty == .f32);
                        }
                        continue;
                    }
                }
                // From a slot into its register, and not by way of rax. A copy of 16 bits may have to cut.
                if (ssa_inst.op == .copy and ssa_inst.ty != .u16) {
                    if (lowering.loc[inst_index].tag != .none) {
                        try lowering.emitMoveKind(
                            lowering.loc[inst_index],
                            lowering.loc[ssa_inst.lhs],
                            ssa_inst.ty == .f32,
                        );
                    }
                    continue;
                }
                const selected = if (lowering.strict)
                    arithmetic(lowering.f, @intCast(inst_index)) orelse mir.Inst{ .op = .expand }
                else
                    machine.get(@intCast(inst_index));
                if (selected.op == .fp) {
                    if (lowering.strict) return error.UnsupportedOp;
                    try floats.arithmetic(lowering, inst_index, selected, held);
                    held = if (selected.fp.forward) mir.VReg.of(@intCast(inst_index)) else .zero;
                    continue;
                } else if (selected.op != .expand) {
                    try emitAlu(lowering, selected);
                } else switch (ssa_inst.op) {
                    .block, .param, .nop, .argument_area, .stack_alloc, .phi => continue,
                    .jump => try lowering.edge(block_id, ssa_inst.aux),
                    .unwind => {
                        if (lowering.strict) return error.UnsupportedOp;
                        try lowering.carry(block_id, ssa_inst.aux);
                        // A landing pad costs a returning call nothing.
                        if (ssa_inst.aux != block_id + 1) try lowering.hop(ssa_inst.aux);
                    },
                    // The unwinder put it in rax, where a result is stored from below.
                    .caught => {},
                    .branch => {
                        var unordered_false: ?usize = null;
                        if (fused) |cc| {
                            // UCOMISD sets parity on unordered. NaN != x
                            // skips JE, while NaN == x takes the false edge.
                            switch (lowering.f.insts.items(.op)[ssa_inst.lhs]) {
                                .fcmp_eq => {
                                    try enc.jccRel32(machine_code, a, .p, 0);
                                    unordered_false = machine_code.items.len;
                                },
                                .fcmp_ne => try enc.jccRel8(machine_code, a, .p, 6),
                                else => {},
                            }
                            try enc.jccRel32(machine_code, a, @fromBackingInt(@backingInt(cc) ^ 1), 0);
                            fused = null;
                        } else {
                            try lowering.read(ssa_inst.lhs, .rax);
                            try enc.testReg64(machine_code, a, .rax, .rax);
                            try enc.jccRel32(machine_code, a, .e, 0);
                        }
                        const end = machine_code.items.len;
                        try lowering.edge(block_id, ssa_inst.rhs);
                        try patch(machine_code, end, machine_code.items.len);
                        if (unordered_false) |site| try patch(machine_code, site, machine_code.items.len);
                        try lowering.edge(block_id, ssa_inst.aux);
                    },
                    .trap => try machine_code.appendSlice(a, "\x0f\x0b"),
                    .ret => {
                        // Its call jumped already. Without the call right before it, the frame would grow.
                        if (ssa_inst.rhs == ssa.TAIL) {
                            if (inst_index == 0 or !lowering.f.tailCall(inst_index - 1)) return error.TailCallLost;
                            continue;
                        }
                        if (lowering.f.ret_type.isPair()) {
                            if (lowering.strict or
                                lowering.f.ret_type.parts() != 2 or
                                !lowering.f.pairSlot(ssa_inst.lhs, lowering.f.ret_type))
                            {
                                return error.UnsupportedOp;
                            }
                            const slot = lowering.loc[ssa_inst.lhs];
                            if (slot.tag != .stack_obj) return error.UnsupportedOp;
                            if (lowering.f.ret_type != .pair64) {
                                if (lowering.row().records == .integer) return error.UnsupportedOp;
                                try scalar.returnPair(lowering, lowering.f.ret_type, slot.val);
                            } else {
                                try enc.loadRsp64(machine_code, a, .rax, @intCast(slot.val));
                                try enc.loadRsp64(machine_code, a, .rdx, @intCast(slot.val + 8));
                                if (lowering.row().wide_result == .vector) {
                                    try scalar.toXmm(lowering, 0, .f64);
                                    try machine_code.appendSlice(a, "\x66\x48\x0f\x6e\xca\x66\x0f\x6c\xc1");
                                }
                            }
                        } else if (ssa_inst.lhs != ssa.NONE) {
                            if (lowering.f.ret_type.isFloat()) {
                                try lowering.readXmm(ssa_inst.lhs, 0, lowering.f.ret_type == .f32);
                            } else {
                                try lowering.read(ssa_inst.lhs, .rax);
                            }
                        }
                        try lowering.finish();
                    },
                    .load8,
                    .load16,
                    .load32,
                    .load64,
                    .store8,
                    .store16,
                    .store32,
                    .store64,
                    .sfi_load8,
                    .sfi_load64,
                    .sfi_store8,
                    .sfi_store64,
                    => try memoryOp(lowering, ssa_inst),
                    .fcmp_eq,
                    .fcmp_ne,
                    .fcmp_lt,
                    .fcmp_le,
                    .reinterpret,
                    .float_resize,
                    .u64_to_f64,
                    .i64_to_f64,
                    .f64_to_u64,
                    .f64_to_i64,
                    => {
                        if (lowering.strict) return error.UnsupportedOp;
                        try floats.emit(lowering, inst_index, ssa_inst);
                        continue;
                    },
                    .adds_c, .subs_b, .atomic_fence => if (lowering.strict)
                        return error.UnsupportedOp
                    else
                        try ops.emit(lowering, ssa_inst),
                    .atomic_load,
                    .atomic_store,
                    .atomic_rmw_add,
                    .atomic_rmw_sub,
                    .atomic_rmw_xchg,
                    .atomic_rmw_and,
                    .atomic_rmw_or,
                    .atomic_rmw_xor,
                    .atomic_cas,
                    .memchr,
                    => if (lowering.strict)
                        return error.UnconfinedMemForbiddenInSfi
                    else
                        try ops.emit(lowering, ssa_inst),
                    .fn_ptr, .str_ptr, .global_addr, .extern_addr => {
                        if (lowering.strict) return error.UnsupportedOp;
                        // The address of an import is in a slot that the loader or the JIT fills.
                        if (ssa_inst.op == .extern_addr) {
                            try enc.loadRipRel32(machine_code, a, .rax, 0);
                        } else {
                            try enc.leaRipRel32(machine_code, a, .rax, 0);
                        }
                        const code_offset = math.cast(u32, machine_code.items.len) orelse return error.RipOutOfRange;
                        try lowering.refs.append(a, switch (ssa_inst.op) {
                            .global_addr => .{ .global = .{
                                .word_idx = code_offset - 4,
                                .target = .{ .global = ssa_inst.lhs },
                                .rd = 0,
                            } },
                            .extern_addr => .{ .external = .{
                                .word_idx = code_offset - 4,
                                .sym_id = ssa_inst.lhs,
                                .rd = 0,
                            } },
                            .str_ptr => .{ .data = .{
                                .word_idx = code_offset - 4,
                                .rodata_offset = ssa_inst.lhs,
                                .rd = 0,
                            } },
                            .fn_ptr => .{ .function = .{
                                .word_idx = code_offset - 4,
                                .target_fn = ssa_inst.aux,
                                .rd = 0,
                            } },
                            else => unreachable,
                        });
                    },
                    .thread_addr => {
                        if (lowering.strict) return error.UnsupportedOp;
                        const code_offset = math.cast(u32, machine_code.items.len) orelse return error.RipOutOfRange;
                        try machine_code.appendNTimes(a, 0x90, image.thread_site); // NOP
                        try lowering.refs.append(a, .{ .global = .{
                            .word_idx = code_offset,
                            .target = .{ .thread = ssa_inst.lhs },
                            .rd = 0,
                        } });
                    },
                    .v128, .encoded, .load128, .peek128, .store128 => return error.UnsupportedOp,
                    .call, .call_indirect, .syscall, .vector => {
                        const all = lowering.f.callArgsOf(inst_index);
                        const pair = ssa_inst.ty.isPair();
                        if (pair and
                            (ssa_inst.op == .syscall or
                                ssa_inst.ty.parts() != 2 or
                                all.len == 0 or
                                !lowering.f.pairSlot(all[0], ssa_inst.ty)))
                        {
                            return error.UnsupportedOp;
                        }
                        const args = all[@intFromBool(pair)..];
                        if (ssa_inst.op == .syscall or ssa_inst.op == .vector) {
                            if (ssa_inst.op == .syscall and ssa_inst.aux == ssa.SMULH) {
                                if (args.len != 2) return error.UnsupportedOp;
                                try lowering.read(args[0], .rax);
                                try lowering.read(args[1], .r10);
                                try enc.imulWideReg64(machine_code, a, .r10);
                                try lowering.emitMove(lowering.loc[inst_index], register(.rdx));
                                continue;
                            }
                            if (ssa.Neon.decode(ssa_inst.aux)) |op| {
                                try floats.vector(lowering, op, ssa_inst.aux, args);
                                if (ssa_inst.ty != .void) {
                                    try lowering.emitMove(lowering.loc[inst_index], register(.rax));
                                }
                                continue;
                            }
                            if (ssa_inst.op == .vector) return error.UnsupportedOp;
                        }
                        if (ssa_inst.op == .call_indirect) try lowering.read(ssa_inst.aux, .r11);
                        const called = lowering.callRow(inst_index);
                        // A callee type names the convention or that there are unnamed arguments, not both.
                        const variadic = ssa_inst.op == .call_indirect and
                            (lowering.f.insts.items(.ty)[ssa_inst.aux] == .variadic_ptr or
                                lowering.f.callConvention(inst_index) != .system);
                        try scalar.arguments(
                            lowering,
                            args,
                            if (ssa_inst.op == .syscall) ssa.convention.of(.sysv) else called,
                            ssa_inst.op == .syscall,
                            variadic,
                        );
                        if (ssa_inst.op != .syscall and lowering.f.tailCall(inst_index)) {
                            // `become`: the frame is undone, and the callee returns to this function's caller. An
                            // argument on the stack would lie in the frame.
                            if (pair or variadic or lowering.strict or scalar.stacked(lowering, args, called)) {
                                return error.TailCallLost;
                            }
                            try lowering.undo();
                            if (ssa_inst.op == .call_indirect) {
                                try enc.jmpReg64(machine_code, a, .r11);
                            } else {
                                try enc.jmpRel32(machine_code, a, 0);
                                const code_offset = math.cast(u32, machine_code.items.len) orelse
                                    return error.BranchOutOfRange;
                                try lowering.refs.append(a, .{ .call = .{
                                    .word_idx = code_offset - 4,
                                    .callee = ssa_inst.aux,
                                } });
                            }
                            continue;
                        }
                        if (ssa_inst.op == .syscall) {
                            try enc.movImm32(machine_code, a, .rax, ssa_inst.aux);
                            try enc.syscall(machine_code, a);
                        } else if (ssa_inst.op == .call_indirect) {
                            try enc.callReg64(machine_code, a, .r11);
                        } else {
                            try enc.callRel32(machine_code, a, 0);
                            const code_offset = math.cast(u32, machine_code.items.len) orelse
                                return error.BranchOutOfRange;
                            try lowering.refs.append(a, .{ .call = .{
                                .word_idx = code_offset - 4,
                                .callee = ssa_inst.aux,
                                .site = @intCast(inst_index),
                            } });
                        }
                        if (lowering.f.unwinds(inst_index)) {
                            try lowering.landings.append(
                                a,
                                .of(
                                    lowering.f,
                                    inst_index,
                                    math.cast(u32, machine_code.items.len) orelse return error.BranchOutOfRange,
                                ),
                            );
                        }
                        if (pair) {
                            const slot = lowering.loc[all[0]];
                            if (slot.tag != .stack_obj) return error.UnsupportedOp;
                            if (ssa_inst.ty != .pair64) {
                                if (called.records == .integer) return error.UnsupportedOp;
                                try scalar.receivePair(lowering, ssa_inst.ty, slot.val);
                                continue;
                            }
                            if (called.wide_result == .vector) {
                                try scalar.fromXmm(lowering, 0, .f64);
                                try machine_code.appendSlice(a, "\x66\x0f\x73\xd8\x08\x66\x48\x0f\x7e\xc2");
                            }
                            try enc.storeRsp64(machine_code, a, .rax, @intCast(slot.val));
                            try enc.storeRsp64(machine_code, a, .rdx, @intCast(slot.val + 8));
                            continue;
                        }
                        if (ssa_inst.ty.isFloat()) {
                            const dst = lowering.loc[inst_index];
                            if (dst.tag == .none) continue;
                            if (floats.xmmHome(dst) != null or (dst.tag == .spill and ssa_inst.ty == .f64)) {
                                try lowering.emitMove(dst, .{ .tag = .reg, .val = regalloc_check.FP });
                                continue;
                            }
                            try scalar.fromXmm(lowering, 0, ssa_inst.ty);
                        }
                    },
                    else => try instruction(lowering, inst_index, ssa_inst),
                }
                if (ssa_inst.op.producesValue()) {
                    if (ssa_inst.ty == .u16) try scalar.narrow(lowering);
                    try lowering.emitMove(lowering.loc[inst_index], register(.rax));
                }
            }
            std.debug.assert(held == .zero);
            std.debug.assert(!skip_next);
        }
        const exit = machine_code.items.len;
        if (lowering.fuel) try lowering.finish();
        for (lowering.edges.items) |e| {
            try patch(machine_code, e.end, if (e.block) |block_id| starts[block_id] else exit);
        }
        common.Landing.place(lowering.landings.items, starts);
        if (check.on) {
            try check.verify(
                lowering.a,
                lowering.f,
                if (lowering.strict) .strict else if (lowering.mode == .native_windows) .win64 else .sysv,
                lowering.loc,
                lowering.refs.items,
                .{
                    .code = machine_code.items,
                    .marks = marks.items,
                    .starts = starts,
                    .edges = lowering.edges.items,
                    .exit = exit,
                    .frame = @intCast(lowering.frame),
                    .alignment = lowering.alignment,
                    .landings = lowering.landings.items,
                },
                trace,
            );
        }
    }
};

test "x86 vector slots lower inline on both native ABIs" {
    const a = testing.allocator;
    var m = ssa.Module{};
    defer m.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "vectors", &.{ .u64, .ptr }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    try b.sealBlock(0);
    const n = try b.param(0);
    const ptr = try b.param(1);
    const x = try b.vector(.viota64, n, ssa.NONE, try b.stackAlloc(16, 16));
    const y = try b.vector(.vload128, ptr, ssa.NONE, try b.stackAlloc(16, 16));
    const z = try b.vector(.vsplat64, n, ssa.NONE, try b.stackAlloc(16, 16));
    for ([_]ssa.VectorOp{
        .vmul_u64x2,
        .vadd_u64x2,
        .vadd_u32x4,
        .vmul_u32x4,
        .vmla_u32x4,
        .vadd_f64x2,
        .vmla_f64x2,
    }) |op| {
        _ = try b.vector(op, x, y, z);
    }
    _ = try b.vector(.vstore128, z, ptr, ssa.NONE);
    const sum = try b.vector(.vsum_f64x2, z, ssa.NONE, ssa.NONE);
    _ = try b.vector(.vsplat64, sum, ssa.NONE, z);
    try b.ret(try b.vector(.vsum_u64x2, z, ssa.NONE, ssa.NONE));
    const id = try m.addFunction(a, try b.finish());
    for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        var c = try compileModule(a, &m, mode);
        defer c.deinit(a);
        const code = c.functionBytes(id);
        for ([_][]const u8{
            "\xf3\x0f\x7f", "\x66\x0f\xf4",         "\x66\x0f\xd4",     "\x66\x0f\xfe",
            "\x66\x0f\x58", "\xc4\xe2\xf1\xa8\xc3", "\xf2\x0f\x58\xc1",
        }) |opcode| {
            try testing.expect(mem.count(u8, code, opcode) > 0);
        }
    }
}

test "x86 MFunc keeps scalar banks across blocks and sign extends only representable immediates" {
    const t = testing;
    const a = t.allocator;
    var m = ssa.Module{};
    defer m.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "immediate", &.{.u64}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const x = try b.param(0);
    const y = try b.add(x, try b.constU64(127));
    const z = try b.sub(y, try b.constU64(128));
    try b.ret(try b.bitXor(z, try b.constU64(0x80000000)));
    const integer = try m.addFunction(a, try b.finish());

    var fp = try ssa.SsaBuilder.init(a, "root", &.{.f64}, .f64);
    defer fp.deinit();
    fp.switchToBlock(try fp.createBlock());
    const exit = try fp.createBlock();
    const root = try fp.fsqrt(try fp.param(0));
    try fp.jump(exit);
    fp.switchToBlock(exit);
    try fp.ret(try fp.fneg(try fp.fadd(root, root)));
    const double = try m.addFunction(a, try fp.finish());
    inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
        var code = try compileModule(a, &m, mode);
        defer code.deinit(a);
        const bytes = code.functionBytes(integer);
        try t.expect(mem.find(u8, bytes, "\x48\x83\xc0\x7f") != null);
        try t.expect(mem.find(u8, bytes, "\x48\x81\xe8\x80\x00\x00\x00") != null);
        try t.expect(mem.find(u8, bytes, "\x48\x81\xf0\x00\x00\x00\x80") == null);
        const fp_bytes = code.functionBytes(double);
        try t.expect(mem.find(u8, fp_bytes, "\xf2\x0f\x51") != null);
        try t.expect(mem.find(u8, fp_bytes, "\x66\x48\x0f\x7e") == null);
        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var arena = try @import("jit.zig").JitArena.load(a, &code);
            defer arena.deinit();
            const abi: std.lang.CallingConvention = if (mode == .native)
                .{ .x86_64_sysv = .{} }
            else
                .{ .x86_64_win = .{} };
            const run = try arena.getFn(*const fn (u64) callconv(abi) u64, integer);
            const neg = try arena.getFn(*const fn (f64) callconv(abi) f64, double);
            for ([_]u64{ 0, 1, math.maxInt(u64) }) |v| try t.expectEqual((v -% 1) ^ 0x80000000, run(v));
            try t.expectEqual(@as(f64, -6), neg(9));
        }
    }
}

test "x86 turns the bytes of a word round with one BSWAP, and not the halves alone" {
    const t = testing;
    const a = t.allocator;
    var m = ssa.Module{};
    defer m.deinit(a);
    const Case = struct { wide: bool, whole: bool };
    const cases = [_]Case{
        .{ .wide = true, .whole = true },
        .{ .wide = false, .whole = true },
        .{ .wide = true, .whole = false },
    };
    for (cases) |case| {
        const ones: u64 = if (case.wide) math.maxInt(u64) else math.maxInt(u32);
        var b = try ssa.SsaBuilder.init(a, "swap", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        var v = try b.param(0);
        var by: u64 = if (case.whole) 8 else 16;
        while (by < @as(u64, if (case.wide) 64 else 32)) : (by *= 2) {
            const mask = try b.constU64(ones & @as(u64, switch (by) {
                8 => 0x00ff_00ff_00ff_00ff,
                16 => 0x0000_ffff_0000_ffff,
                else => 0xffff_ffff,
            }));
            const k = try b.constU64(by);
            v = try b.bitOr(try b.bitAnd(try b.lsr(v, k), mask), try b.shl(try b.bitAnd(v, mask), k));
        }
        try b.ret(v);
        _ = try m.addFunction(a, try b.finish());
    }
    var code = try compileModule(a, &m, .native);
    defer code.deinit(a);
    for (cases, 0..) |case, i| {
        try t.expectEqual(@intFromBool(case.whole), mem.count(u8, code.functionBytes(@intCast(i)), "\x0f\xc8"));
        if (comptime @import("builtin").cpu.arch == .x86_64 and @import("builtin").os.tag != .windows) {
            if (case.whole) {
                var arena = try @import("jit.zig").JitArena.load(a, &code);
                defer arena.deinit();
                const run = try arena.getFn(*const fn (u64) callconv(.{ .x86_64_sysv = .{} }) u64, @intCast(i));
                for ([_]u64{ 0, 1, 1 << 31, 0x12345678_9abcdef0, math.maxInt(u64) }) |v| {
                    try t.expectEqual(if (case.wide) @byteSwap(v) else @byteSwap(@as(u32, @truncate(v))), run(v));
                }
            }
        }
    }
}

/// Checks each count again with another constant announced than the code holds.
const OtherConstant = struct {
    witness: check.Witness = .{ .see = see },
    refused: u32 = 0,
    passed: u32 = 0,

    fn see(w: *check.Witness, in: regalloc_check.Input, isa: check.Decoder) void {
        const self: *OtherConstant = @fieldParentPtr("witness", w);
        const marks = testing.allocator.dupe(@TypeOf(in.marks[0]), in.marks) catch unreachable;
        defer testing.allocator.free(marks);
        for (marks) |*m| {
            if (m.own) |*own| {
                own.* += 1;
            }
        }
        var arena = std.heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        var other = in;
        other.marks = marks;
        var fault: regalloc_check.Fault = .{};
        const answer = regalloc_check.For(check.Decoder).run(arena.allocator(), other, isa, &fault);
        if (answer) |_| self.passed += 1 else |_| self.refused += 1;
    }
};

test "x86 counts zeros with one scan and gives the width for zero" {
    const t = testing;
    const a = t.allocator;
    var m = ssa.Module{};
    defer m.deinit(a);
    const Case = struct { last: bool, wide: bool };
    const cases = [_]Case{
        .{ .last = true, .wide = true },   .{ .last = true, .wide = false }, .{ .last = false, .wide = true },
        .{ .last = false, .wide = false },
    };
    for (cases) |case| {
        const ones: u64 = if (case.wide) math.maxInt(u64) else math.maxInt(u32);
        const width: u64 = if (case.wide) 64 else 32;
        var b = try ssa.SsaBuilder.init(a, "count", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const mask = try b.constU64(ones);
        const cut = struct {
            fn cut(s: *ssa.SsaBuilder, wide: bool, v: u32, k: u32) !u32 {
                return if (wide) v else s.bitAnd(v, k);
            }
        }.cut;
        var v = try cut(&b, case.wide, try b.param(0), mask);
        if (case.last) {
            v = try b.bitAnd(try b.bitXor(v, mask), try cut(&b, case.wide, try b.sub(v, try b.constU64(1)), mask));
        } else {
            var by: u64 = 1;
            while (by < width) : (by *= 2) v = try b.bitOr(v, try b.lsr(v, try b.constU64(by)));
            v = try b.bitXor(v, mask);
        }
        const pairs = try b.constU64(0x3333333333333333 & ones);
        v = try cut(
            &b,
            case.wide,
            try b.sub(v, try b.bitAnd(try b.lsr(v, try b.constU64(1)), try b.constU64(0x5555555555555555 & ones))),
            mask,
        );
        v = try cut(
            &b,
            case.wide,
            try b.add(try b.bitAnd(v, pairs), try b.bitAnd(try b.lsr(v, try b.constU64(2)), pairs)),
            mask,
        );
        v = try b.bitAnd(
            try cut(&b, case.wide, try b.add(v, try b.lsr(v, try b.constU64(4))), mask),
            try b.constU64(0x0f0f0f0f0f0f0f0f & ones),
        );
        v = try cut(&b, case.wide, try b.mul(v, try b.constU64(0x0101010101010101 & ones)), mask);
        try b.ret(try b.lsr(v, try b.constU64(width - 8)));
        _ = try m.addFunction(a, try b.finish());
    }
    var other = OtherConstant{};
    var code = blk: {
        check.witness = &other.witness;
        defer check.witness = null;
        break :blk try compileModule(a, &m, .native);
    };
    defer code.deinit(a);
    if (check.on) try t.expectEqual([2]u32{ cases.len, 0 }, .{ other.refused, other.passed });
    for (cases, 0..) |case, i| {
        const bytes = code.functionBytes(@intCast(i));
        const scan = [_]u8{ 0x0f, if (case.last) 0xbc else 0xbd, 0xc0 };
        try t.expectEqual(1, mem.count(u8, bytes, &scan));
        // No multiplication is left of the sum of bits.
        try t.expectEqual(0, mem.count(u8, bytes, "\x0f\xaf"));
        if (comptime @import("builtin").cpu.arch == .x86_64 and @import("builtin").os.tag != .windows) {
            var arena = try @import("jit.zig").JitArena.load(a, &code);
            defer arena.deinit();
            const run = try arena.getFn(*const fn (u64) callconv(.{ .x86_64_sysv = .{} }) u64, @intCast(i));
            for ([_]u64{ 0, 1, 2, 40, 1 << 31, 1 << 32, 0x12345678_00000000, 1 << 63, math.maxInt(u64) }) |v| {
                const low: u32 = @truncate(v);
                const expected: u64 = if (case.wide)
                    (if (case.last) @ctz(v) else @clz(v))
                else if (case.last)
                    @ctz(low)
                else
                    @clz(low);
                try t.expectEqual(expected, run(v));
            }
        }
    }
}

fn countCrossBankMoves(bytes: []const u8) !usize {
    const dec = check.Decoder{ .code = bytes };
    var pos: u32 = 0;
    var count: usize = 0;
    while (pos < bytes.len) {
        const s = dec.decode(pos) orelse return error.Undecodable;
        if (s.kind == .move and s.rd < 64 and s.a < 64 and
            (s.rd >= regalloc_check.FP) != (s.a >= regalloc_check.FP))
        {
            count += 1;
        }
        pos = s.next;
    }
    return count;
}

test "x86 keeps scalar f64 and f32 loops and chains in XMM registers on both ABIs" {
    const t = testing;
    const a = t.allocator;
    inline for (.{ f64, f32 }) |F| {
        const ty: ssa.IrType = if (F == f64) .f64 else .f32;
        var m = ssa.Module{};
        defer m.deinit(a);

        // Dot product loop: sum += a[i] * b[i]
        var dot_b = try ssa.SsaBuilder.init(a, "dot", &.{ .ptr, .ptr, .u64 }, ty);
        defer dot_b.deinit();
        const entry = try dot_b.createBlock();
        const head = try dot_b.createBlock();
        const body = try dot_b.createBlock();
        const exit = try dot_b.createBlock();
        dot_b.switchToBlock(entry);
        const pa = try dot_b.param(0);
        const pb = try dot_b.param(1);
        const n = try dot_b.param(2);
        try dot_b.declareVar(0, .u64);
        try dot_b.declareVar(1, ty);
        try dot_b.writeVar(0, entry, try dot_b.constU64(0));
        try dot_b.writeVar(1, entry, try dot_b.constTyped(ty, 0));
        try dot_b.jump(head);
        dot_b.switchToBlock(head);
        const i = try dot_b.readVar(0, head);
        const sum = try dot_b.readVar(1, head);
        try dot_b.branch(try dot_b.cmp(.cmp_ult, i, n), body, exit);
        dot_b.switchToBlock(body);
        const off = try dot_b.shl(i, try dot_b.constU64(if (F == f64) 3 else 2));
        const raw_a = if (F == f64)
            try dot_b.load64(try dot_b.add(pa, off), 0)
        else
            try dot_b.load32(try dot_b.add(pa, off), 0);
        const fa = try dot_b.reinterpret(raw_a, ty);
        const raw_b = if (F == f64)
            try dot_b.load64(try dot_b.add(pb, off), 0)
        else
            try dot_b.load32(try dot_b.add(pb, off), 0);
        const fb = try dot_b.reinterpret(raw_b, ty);
        const next_sum = try dot_b.fadd(sum, try dot_b.fmul(fa, fb));
        try dot_b.writeVar(0, body, try dot_b.add(i, try dot_b.constU64(1)));
        try dot_b.writeVar(1, body, next_sum);
        try dot_b.jump(head);
        try dot_b.sealBlock(head);
        dot_b.switchToBlock(exit);
        try dot_b.sealBlock(exit);
        try dot_b.ret(sum);
        const dot_id = try m.addFunction(a, try dot_b.finish());

        // Horner polynomial chain: (((x * c3 + c2) * x + c1) * x + c0)
        var poly_b = try ssa.SsaBuilder.init(a, "poly", &.{ ty, ty, ty, ty, ty }, ty);
        defer poly_b.deinit();
        poly_b.switchToBlock(try poly_b.createBlock());
        const x = try poly_b.param(0);
        const c3 = try poly_b.param(1);
        const c2 = try poly_b.param(2);
        const c1 = try poly_b.param(3);
        const c0 = try poly_b.param(4);
        const r1 = try poly_b.fmul(x, c3);
        const r2 = try poly_b.fadd(r1, c2);
        const r3 = try poly_b.fmul(r2, x);
        const r4 = try poly_b.fadd(r3, c1);
        const r5 = try poly_b.fmul(r4, x);
        try poly_b.ret(try poly_b.fadd(r5, c0));
        const poly_id = try m.addFunction(a, try poly_b.finish());

        inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
            var code = try compileModule(a, &m, mode);
            defer code.deinit(a);
            for ([_]u32{ dot_id, poly_id }) |fn_id| {
                // Zero GPR<->XMM movq/movd transfers across all 16 GPRs and 16 XMMs.
                try t.expectEqual(@as(usize, 0), try countCrossBankMoves(code.functionBytes(fn_id)));
            }
            if (comptime @import("builtin").cpu.arch == .x86_64) {
                var arena = try @import("jit.zig").JitArena.load(a, &code);
                defer arena.deinit();
                const abi: std.lang.CallingConvention = if (mode == .native)
                    .{ .x86_64_sysv = .{} }
                else
                    .{ .x86_64_win = .{} };
                const run_dot = try arena.getFn(*const fn ([*]const F, [*]const F, u64) callconv(abi) F, dot_id);
                const run_poly = try arena.getFn(*const fn (F, F, F, F, F) callconv(abi) F, poly_id);
                const xs = [_]F{ 1.5, -2.0, 3.25, 4.0 };
                const ys = [_]F{ 2.0, 0.5, -4.0, 1.25 };
                try t.expectEqual(@as(F, -6.0), run_dot(&xs, &ys, xs.len));
                try t.expectEqual(@as(F, 2.0 * 8.0 + 3.0 * 4.0 + 4.0 * 2.0 + 5.0), run_poly(2.0, 2.0, 3.0, 4.0, 5.0));
            }
        }
    }
}

test "x86 handles FP pressure, Win64 callee-saved XMMs, f32/u16 reinterpret masking, sqrt chains and spilled quads" {
    const t = testing;
    const a = t.allocator;
    inline for (.{ f64, f32 }) |F| {
        const ty: ssa.IrType = if (F == f64) .f64 else .f32;
        var m = ssa.Module{};
        defer m.deinit(a);

        var id_b = try ssa.SsaBuilder.init(a, "id", &.{ty}, ty);
        defer id_b.deinit();
        id_b.switchToBlock(try id_b.createBlock());
        const one_bits: u64 = if (F == f64) @bitCast(@as(f64, 1.0)) else @as(u32, @bitCast(@as(f32, 1.0)));
        try id_b.ret(try id_b.fadd(try id_b.param(0), try id_b.constTyped(ty, one_bits)));
        const callee = try m.addFunction(a, try id_b.finish());

        // 16 simultaneously live values force spilling on both SysV (13 XMM) and Win64 (14 XMM),
        // exercising both f64 and f32 8-byte spill reloads and Win64 callee-saved xmm6..xmm15.
        var b = try ssa.SsaBuilder.init(a, "pressure", &.{ ty, ty }, ty);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        const y = try b.param(1);
        var vals: [16]u32 = undefined;
        vals[0] = try b.fadd(x, y);
        for (1..vals.len) |k| vals[k] = try b.fadd(vals[k - 1], y);
        const mid = try b.call(callee, ty, &.{x});
        var acc = mid;
        for (vals) |v| acc = try b.fadd(acc, v);
        try b.ret(acc);
        const caller = try m.addFunction(a, try b.finish());

        // 3 consecutive unary fsqrts where the third reuses the first's home, verifying chain home distinctness.
        var sq_b = try ssa.SsaBuilder.init(a, "roots", &.{ty}, ty);
        defer sq_b.deinit();
        sq_b.switchToBlock(try sq_b.createBlock());
        const s1 = try sq_b.fsqrt(try sq_b.param(0));
        const s2 = try sq_b.fsqrt(s1);
        const s3 = try sq_b.fsqrt(s2);
        try sq_b.ret(s3);
        const sq_id = try m.addFunction(a, try sq_b.finish());

        inline for ([_]CodegenMode{ .native, .native_windows }) |mode| {
            var code = try compileModule(a, &m, mode);
            defer code.deinit(a);
            if (comptime @import("builtin").cpu.arch == .x86_64) {
                var arena = try @import("jit.zig").JitArena.load(a, &code);
                defer arena.deinit();
                const abi: std.lang.CallingConvention = if (mode == .native)
                    .{ .x86_64_sysv = .{} }
                else
                    .{ .x86_64_win = .{} };
                const run = try arena.getFn(*const fn (F, F) callconv(abi) F, caller);
                try t.expectEqual(@as(F, 3.0 + 1.0 + 16.0 * 3.0 + 136.0 * 0.5), run(3.0, 0.5));
                const run_sq = try arena.getFn(*const fn (F) callconv(abi) F, sq_id);
                try t.expectEqual(@as(F, 2.0), run_sq(256.0));
            }
        }
    }

    // f64 -> f32 -> f64 reinterpret must zero bits 32..63, and reinterpret -> u16 must zero bits 16..63.
    var edge_m = ssa.Module{};
    defer edge_m.deinit(a);
    var mask_b = try ssa.SsaBuilder.init(a, "mask", &.{.f64}, .u64);
    defer mask_b.deinit();
    mask_b.switchToBlock(try mask_b.createBlock());
    const f32_v = try mask_b.reinterpret(try mask_b.param(0), .f32);
    const f64_v = try mask_b.reinterpret(f32_v, .f64);
    try mask_b.ret(try mask_b.reinterpret(f64_v, .u64));
    const mask_id = try edge_m.addFunction(a, try mask_b.finish());

    var u16_b = try ssa.SsaBuilder.init(a, "narrow16", &.{.u64}, .u64);
    defer u16_b.deinit();
    u16_b.switchToBlock(try u16_b.createBlock());
    const w16 = try u16_b.reinterpret(try u16_b.param(0), .u16);
    try u16_b.ret(try u16_b.reinterpret(w16, .u64));
    const u16_id = try edge_m.addFunction(a, try u16_b.finish());

    // Spilled SysV quad_lo parameter must extract word 0 cleanly under full register withholding.
    var quad_b = try ssa.SsaBuilder.init(a, "quad", &.{ .quad_lo, .quad_hi }, .u64);
    defer quad_b.deinit();
    quad_b.switchToBlock(try quad_b.createBlock());
    try quad_b.ret(try quad_b.add(try quad_b.param(0), try quad_b.param(1)));
    const quad_id = try edge_m.addFunction(a, try quad_b.finish());

    const regalloc = @import("regalloc.zig");
    const saved_withheld = regalloc.withheld;
    defer regalloc.withheld = saved_withheld;
    var code = try compileModule(a, &edge_m, .native);
    defer code.deinit(a);
    regalloc.withheld = math.maxInt(u32);
    var spilled_code = try compileModule(a, &edge_m, .native);
    defer spilled_code.deinit(a);
    regalloc.withheld = saved_withheld;
    if (comptime @import("builtin").cpu.arch == .x86_64) {
        for ([_]*const CompiledModule{ &code, &spilled_code }) |cm| {
            var arena = try @import("jit.zig").JitArena.load(a, cm);
            defer arena.deinit();
            const run_mask = try arena.getFn(*const fn (f64) callconv(.{ .x86_64_sysv = .{} }) u64, mask_id);
            const sample: u64 = 0xdeadbeef_12345678;
            try t.expectEqual(@as(u64, 0x12345678), run_mask(@bitCast(sample)));
            const run_u16 = try arena.getFn(*const fn (u64) callconv(.{ .x86_64_sysv = .{} }) u64, u16_id);
            try t.expectEqual(@as(u64, 0x5678), run_u16(sample));
            const run_quad = try arena.getFn(*const fn (f128) callconv(.{ .x86_64_sysv = .{} }) u64, quad_id);
            const q: f128 = @bitCast([2]u64{ 10, 27 });
            try t.expectEqual(@as(u64, 37), run_quad(q));
        }
    }

    // Negative verifier test: replacing a Win64 16-byte MOVUPS restore of xmm6 with an 8-byte MOVSD
    // across a block boundary (even via scratch xmm0 + MOVAPS) must be rejected by regalloc_check.
    if (check.on) {
        var win_m = ssa.Module{};
        defer win_m.deinit(a);
        var wb = try ssa.SsaBuilder.init(a, "win_restore", &.{ .f64, .f64, .f64, .f64, .f64 }, .f64);
        defer wb.deinit();
        const b0 = try wb.createBlock();
        const b1 = try wb.createBlock();
        wb.switchToBlock(b0);
        var sum = try wb.param(0);
        const p1 = try wb.param(1);
        const p2 = try wb.param(2);
        const p3 = try wb.param(3);
        const p4 = try wb.param(4);
        try wb.jump(b1);
        wb.switchToBlock(b1);
        sum = try wb.fadd(try wb.fadd(try wb.fadd(try wb.fadd(sum, p1), p2), p3), p4);
        try wb.ret(sum);
        _ = try win_m.addFunction(a, try wb.finish());

        // Second Win64 3-block function that never uses xmm6: inserting `movq rax, xmm6; movq xmm6, rax`
        // in middle block r1 destroys bits 64..127 (producing `.low(xmm6)`) and must be caught in r2.
        var rt_b = try ssa.SsaBuilder.init(a, "win_roundtrip", &.{.f64}, .f64);
        defer rt_b.deinit();
        const r0 = try rt_b.createBlock();
        const r1 = try rt_b.createBlock();
        const r2 = try rt_b.createBlock();
        rt_b.switchToBlock(r0);
        const rp0 = try rt_b.param(0);
        try rt_b.jump(r1);
        rt_b.switchToBlock(r1);
        try rt_b.jump(r2);
        rt_b.switchToBlock(r2);
        try rt_b.ret(rp0);
        _ = try win_m.addFunction(a, try rt_b.finish());

        const CorruptRestore = struct {
            witness: check.Witness = .{ .see = see },
            checked_restore: u32 = 0,
            refused_restore: u32 = 0,
            checked_half: u32 = 0,
            refused_half: u32 = 0,
            checked_rt: u32 = 0,
            refused_rt: u32 = 0,

            fn see(w: *check.Witness, in: regalloc_check.Input, isa: check.Decoder) void {
                const self: *@This() = @fieldParentPtr("witness", w);
                var arena = std.heap.ArenaAllocator.init(testing.allocator);
                defer arena.deinit();
                const aa = arena.allocator();
                var fault: regalloc_check.Fault = .{};
                if (mem.find(u8, isa.code, "\x0f\x10\xb4\x24\x00\x00\x00\x00")) |at| {
                    // Rewrite `movups xmm6, [rsp + 0]` to `movsd xmm1, [rsp]; movaps xmm6, xmm1`.
                    const patched = aa.dupe(u8, isa.code) catch unreachable;
                    @memcpy(patched[at..][0..8], "\xf2\x0f\x10\x0c\x24\x0f\x28\xf1");
                    self.checked_restore += 1;
                    if (regalloc_check.For(check.Decoder).run(
                        aa,
                        in,
                        .{ .code = patched },
                        &fault,
                    )) |_| {} else |_| if (fault.kind == .callee_register_lost) {
                        self.refused_restore += 1;
                    }
                    // Also corrupt the saved upper half `[rsp + 8]` after prologue `movups [rsp + 0], xmm6`: (a)
                    // overwrite with `movsd [rsp + 8], xmm6` (duplicates low half), and (b) truncate via `movsd xmm5,
                    // [rsp + 8]; movd eax, xmm5; mov [rsp + 8], rax` (clears bits 96..127).
                    if (mem.find(u8, isa.code, "\x0f\x11\xb4\x24\x00\x00\x00\x00")) |save_at| {
                        const split = save_at + 8;
                        for ([_][]const u8{
                            "\xf2\x0f\x11\x74\x24\x08",
                            "\xf2\x0f\x10\x6c\x24\x08\x66\x0f\x7e\xe8\x48\x89\x44\x24\x08",
                        }) |clobber| {
                            const patched_half = aa.alloc(u8, isa.code.len + clobber.len) catch unreachable;
                            @memcpy(patched_half[0..split], isa.code[0..split]);
                            @memcpy(patched_half[split..][0..clobber.len], clobber);
                            @memcpy(patched_half[split + clobber.len ..], isa.code[split..]);
                            const starts = aa.dupe(u32, in.starts) catch unreachable;
                            for (starts) |*s| s.* += @intCast(clobber.len);
                            const jumps = aa.dupe(regalloc_check.Jump, in.jumps) catch unreachable;
                            for (jumps) |*j| j.pos += @intCast(clobber.len);
                            const marks = aa.dupe(regalloc_check.Mark, in.marks) catch unreachable;
                            for (marks) |*mk| mk.pos += @intCast(clobber.len);
                            var pin = in;
                            pin.starts = starts;
                            pin.jumps = jumps;
                            pin.marks = marks;
                            pin.body_end += @intCast(clobber.len);
                            pin.end += @intCast(clobber.len);
                            var f2: regalloc_check.Fault = .{};
                            self.checked_half += 1;
                            if (regalloc_check.For(check.Decoder).run(
                                aa,
                                pin,
                                .{ .code = patched_half },
                                &f2,
                            )) |_| {} else |_| if (f2.kind == .value_lost_on_path or f2.kind == .callee_register_lost) {
                                self.refused_half += 1;
                            }
                        }
                    }
                } else if (in.starts.len == 3 and in.jumps.len == 2) {
                    // Insert `movq rax, xmm6; movq xmm6, rax` at start of middle block r1 before its jump to r2.
                    const ins = "\x66\x48\x0f\x7e\xf0\x66\x48\x0f\x6e\xf0";
                    const split = in.jumps[1].pos;
                    const patched = aa.alloc(u8, isa.code.len + ins.len) catch unreachable;
                    @memcpy(patched[0..split], isa.code[0..split]);
                    @memcpy(patched[split..][0..ins.len], ins);
                    @memcpy(patched[split + ins.len ..], isa.code[split..]);
                    const starts = aa.dupe(u32, in.starts) catch unreachable;
                    starts[2] += ins.len;
                    const jumps = aa.dupe(regalloc_check.Jump, in.jumps) catch unreachable;
                    jumps[1].pos += ins.len;
                    const marks = aa.dupe(regalloc_check.Mark, in.marks) catch unreachable;
                    for (marks) |*mk| {
                        if (mk.pos > split) {
                            mk.pos += ins.len;
                        }
                    }
                    var pin = in;
                    pin.starts = starts;
                    pin.jumps = jumps;
                    pin.marks = marks;
                    pin.body_end += ins.len;
                    pin.end += ins.len;
                    self.checked_rt += 1;
                    if (regalloc_check.For(check.Decoder).run(
                        aa,
                        pin,
                        .{ .code = patched },
                        &fault,
                    )) |_| {} else |_| if (fault.kind == .value_lost_on_path and fault.loc == regalloc_check.FP + 6) {
                        self.refused_rt += 1;
                    }
                }
            }
        };
        var corrupt = CorruptRestore{};
        var win_code = blk: {
            check.witness = &corrupt.witness;
            defer check.witness = null;
            break :blk try compileModule(a, &win_m, .native_windows);
        };
        defer win_code.deinit(a);
        try t.expectEqual(@as(u32, 1), corrupt.checked_restore);
        try t.expectEqual(@as(u32, 1), corrupt.refused_restore);
        try t.expectEqual(@as(u32, 2), corrupt.checked_half);
        try t.expectEqual(@as(u32, 2), corrupt.refused_half);
        try t.expectEqual(@as(u32, 1), corrupt.checked_rt);
        try t.expectEqual(@as(u32, 1), corrupt.refused_rt);
    }
}
