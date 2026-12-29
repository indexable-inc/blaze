//! The decoders are written from the manuals and share nothing with the
//! emitters, so that one mistake cannot hide in both. What ties them together
//! is here: every encoder and every operation is found by reflection, so a new
//! one fails by name on every host until its decoder reads it.
const std = @import("std");
const testing = std.testing;
const ssa = @import("../ir/ssa/mod.zig");
const check = @import("regalloc_check.zig");
const x86 = @import("x86_64.zig");
const arm = @import("aarch64.zig");
const x86_enc = @import("x86_64/enc.zig");
const arm_enc = arm.enc;
const x86_decode = @import("x86_64/regalloc_decode.zig");
const arm_decode = @import("aarch64/regalloc_decode.zig");
const Step = check.Step;
const FP = check.FP;
const SP = check.SP;

/// How an encoder's register arguments are used, in order.
/// w: written. r: read. u: both. W, R, U: the same for a vector register.
const Use = []const u8;
const debug = std.debug;
const enums = std.enums;
const heap = std.heap;
const mem = std.mem;
const Allocator = std.mem.Allocator;

fn mask(list: Use) u64 {
    var m: u64 = 0;
    for (list) |r| {
        if (r < 64) {
            m |= @as(u64, 1) << @intCast(r);
        }
    }
    return m;
}

const Seen = struct { reads: u64, writes: u64, sp: bool };

fn seen(s: Step) Seen {
    // The bits of a partial write that survive are read.
    const kept = if (s.kind == .insert) s.rd else check.NO;
    return .{
        .reads = mask(&.{ s.a, s.b, s.c, s.base, s.index, kept }),
        .writes = mask(&.{ s.rd, s.rd2 }),
        .sp = mem.findScalar(u8, &.{ s.a, s.base }, SP) != null,
    };
}

fn agree(name: Use, use: Use, given: Use, extra: Seen, s: ?Step) bool {
    const have = seen(s orelse {
        debug.print("{s}: the allocation check cannot decode this instruction\n", .{name});
        return false;
    });
    var want = extra;
    for (use[0..@min(use.len, given.len)], given[0..@min(use.len, given.len)]) |u, r| {
        const at = if (std.ascii.isUpper(u)) r + FP else r;
        const lower = std.ascii.toLower(u);
        if (lower != 'w') want.reads |= mask(&.{at});
        if (lower != 'r') want.writes |= mask(&.{at});
    }
    if (std.meta.eql(want, have)) return true;
    debug.print("{s}: reads {x} and writes {x}, decoded as {x} and {x}, stack {} and {}\n", .{
        name,
        want.reads,
        want.writes,
        have.reads,
        have.writes,
        want.sp,
        have.sp,
    });
    return false;
}

fn named(name: Use, comptime list: anytype) bool {
    inline for (list) |x| if (mem.eql(u8, name, x)) return true;
    return false;
}

fn starts(name: Use, comptime list: anytype) bool {
    inline for (list) |x| if (mem.startsWith(u8, name, x)) return true;
    return false;
}

test "every x86-64 encoder is decoded with the registers that it was given" {
    const a = testing.allocator;
    const Reg = x86_enc.Reg;
    var bad: usize = 0;
    var tried: usize = 0;
    @setEvalBranchQuota(1_000_000);
    inline for (@typeInfo(x86_enc).@"struct".decl_names) |name| {
        const F = @TypeOf(@field(x86_enc, name));
        if (@typeInfo(F) != .@"fn") continue;
        // Labels are bookkeeping; the SFI encoders write two instructions, which the sweeps read.
        if (comptime named(name, .{ "forward", "bind" }) or starts(name, .{"sfi"})) continue;
        const params = @typeInfo(F).@"fn".param_types;
        const registers: [4][3]Reg = .{
            .{ .rbx, .rsi, .r9 },
            .{ .r8, .rdi, .r12 },
            .{ .r13, .r12, .rbx },
            .{ .rdi, .r13, .rsi },
        };
        for (registers, [_]u4{ 0, 6, 9, 15 }) |regs, vector| {
            for ([_]i32{ 0, 5, 300 }) |number| {
                var args: std.meta.ArgsTuple(F) = undefined;
                var given: [3]u8 = undefined;
                var n: usize = 0;
                var buf: std.ArrayListUnmanaged(u8) = .empty;
                defer buf.deinit(a);
                args[0] = &buf;
                args[1] = a;
                inline for (params[2..], 2..) |T, k| switch (T.?) {
                    Reg => {
                        args[k] = regs[n];
                        given[n] = @backingInt(regs[n]);
                        n += 1;
                    },
                    x86_enc.Cond => args[k] = .ne,
                    x86_enc.Scale => args[k] = @fromBackingInt(@intCast(vector & 3)),
                    // Shift counts, bit positions, and narrow displacements.
                    u6, u8, i8 => args[k] = 7,
                    u4 => args[k] = vector,
                    else => args[k] = @intCast(number),
                };
                try @call(.auto, @field(x86_enc, name), args);
                const use: Use = comptime if (named(name, .{ "loadBase8", "loadRsp8" }))
                    "ur" // The upper bits stay.
                else if (starts(name, .{
                    "mov",  "load", "lea",  "pop",    "imulImm", "shlx",  "sarx",  "shrx", "rorx",
                    "andn", "blsr", "blsi", "blsmsk", "bzhi",    "tzcnt", "lzcnt", "bsf",  "bsr",
                }))
                    "wrr"
                else if (starts(name, .{ "cmp", "test", "bt", "push", "store", "call", "jmp" }))
                    "rrr"
                else if (starts(name, .{ "mulReg", "imulWide", "div", "idiv" }))
                    "r"
                else
                    "urr";
                var extra = Seen{ .reads = 0, .writes = 0, .sp = mem.find(u8, name, "Rsp") != null };
                if (comptime starts(name, .{ "mulReg", "imulWide" })) extra = .{ .reads = 1, .writes = 5, .sp = false };
                if (comptime starts(name, .{ "div", "idiv" })) extra = .{ .reads = 5, .writes = 5, .sp = false };
                if (comptime named(name, .{"cqo"})) extra = .{ .reads = 1, .writes = 4, .sp = false };
                if (comptime mem.endsWith(u8, name, "Cl64") or mem.endsWith(u8, name, "Cl32")) extra.reads = 2;
                if (comptime named(name, .{"storeRspXmm"})) extra.reads = @as(u64, 1) << (FP + @as(u6, vector));
                if (comptime named(name, .{"loadRspXmm"})) extra.writes = @as(u64, 1) << (FP + @as(u6, vector));
                const isa = x86_decode.Decoder{ .code = buf.items };
                const s = isa.decode(0);
                tried += 1;
                if (!agree(name, use, given[0..n], extra, s) or s.?.next != buf.items.len) bad += 1;
            }
        }
    }
    try testing.expectEqual(0, bad);
    try testing.expect(tried > 700);
}

/// Written only where the check does not look: by the linker, by the peephole
/// (whose own check reads words) or by a stub without an SSA function.
const outside = .{ "adr", "adrp", "bl", "retReg", "clrex", "stpPre", "ldpPost" };

fn armUse(comptime name: Use) Use {
    // A prefetch from a wrong address changes no result.
    if (named(name, .{"prfm"})) return "";
    return if (named(name, .{ "ldp64", "ldp32", "ldp", "ldaxp" }))
        "wwr"
    else if (named(name, .{ "stp64", "stp32", "stp" }))
        "rrr"
    else if (named(name, .{ "ldpQ", "ldpD" }))
        "WWr"
    else if (named(name, .{ "stpQ", "stpD" }))
        "RRr"
    else if (named(name, .{ "strQ", "strD" }))
        "Rr"
    else if (named(name, .{ "ldrQ", "ldrD" }))
        "Wr"
    else if (starts(name, .{"stlx"}))
        "wrrr"
    else if (starts(name, .{ "st", "cmp", "ccmp", "cbz", "cbnz", "blr" }) or named(name, .{"br"}))
        "rrr"
    else if (named(name, .{"movk"}))
        "u"
    else if (named(name, .{"fmovGprToHigh"}))
        "Ur"
    else if (named(name, .{ "fmovGprToD", "ucvtfD", "scvtfD", "dup16B" }))
        "Wr"
    else if (named(name, .{ "fmovDToGpr", "fmovHighToGpr", "fcvtzuD", "fcvtzsD", "umovW_B0", "umovX_D1" }))
        "wR"
    else if (named(name, .{"fcmpD"}))
        "RR"
    else if (name[0] == 'f' or named(name, .{ "orr16B", "eor16B", "cmeq16B", "umaxv16B" }))
        "WRRR"
    else
        "wrrr";
}

test "every aarch64 encoder is decoded with the registers that it was given" {
    // A renamed encoder must not leave its exemption behind.
    inline for (outside) |name| if (!@hasDecl(arm_enc, name)) @compileError(name);
    var bad: usize = 0;
    var tried: usize = 0;
    @setEvalBranchQuota(1_000_000);
    inline for (@typeInfo(arm_enc).@"struct".decl_names) |name| {
        const F = @TypeOf(@field(arm_enc, name));
        if (@typeInfo(F) != .@"fn" or @typeInfo(F).@"fn".return_type != u32) continue;
        // Transformations of another word, and lane words: the test of operations has them.
        if (comptime named(name, outside) or
            named(name, .{ "precision", "neonBinary", "umovHalf", "relink" }) or
            starts(name, .{"sfi"}))
        {
            continue;
        }
        const params = @typeInfo(F).@"fn".param_types;
        const widths = [_]ssa.IrType.AtomicWidth{ .byte, .half, .word, .double };
        const count = if (params.len != 0 and params[0] == ssa.IrType.AtomicWidth) widths.len else 1;
        for (widths[0..count]) |width| {
            for ([_][4]u5{ .{ 1, 2, 3, 4 }, .{ 30, 17, 9, 0 } }) |regs| {
                for ([_]bool{ false, true }) |flag| {
                    var args: std.meta.ArgsTuple(F) = undefined;
                    var given: [4]u8 = undefined;
                    var n: usize = 0;
                    inline for (params, 0..) |T, k| switch (T.?) {
                        // ROR W takes a five-bit immediate after its two registers, CCMP one after its first.
                        u5 => if (comptime (k == 2 and named(name, .{"rorW"})) or
                            (k == 1 and named(name, .{"ccmpImm"})))
                        {
                            args[k] = if (flag) 31 else 0;
                        } else {
                            args[k] = regs[n];
                            given[n] = regs[n];
                            n += 1;
                        },
                        bool => args[k] = flag,
                        arm.Cond => args[k] = .cc,
                        ssa.IrType.AtomicWidth => args[k] = width,
                        arm_enc.Precision => args[k] = if (flag) .double else .half,
                        arm_enc.ShiftKind => args[k] = if (flag) .ror else .lsl,
                        arm_enc.BitRange => args[k] = arm_enc.BitRange.init(3, 9).?,
                        arm_enc.LogicalImm64 => args[k] = arm_enc.LogicalImm64.lowMask(255).?,
                        else => args[k] = 1,
                    };
                    const words = [_]u32{@call(.auto, @field(arm_enc, name), args)};
                    const s = (arm_decode.Decoder{ .words = &words }).decode(0);
                    tried += 1;
                    if (!agree(name, armUse(name), given[0..n], .{ .reads = 0, .writes = 0, .sp = false }, s)) bad += 1;
                }
            }
        }
    }
    try testing.expectEqual(0, bad);
    try testing.expect(tried > 400);
}

test "arm64 saves and restores the last vector pair within reach of the stack pointer" {
    const frame = @import("aarch64/frame.zig");
    const allocation = @import("aarch64/regalloc.zig");
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var b = try ssa.SsaBuilder.init(a, "frame", &.{}, .void);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    try b.ret(ssa.NONE);
    const func = try b.finish();
    var alloc = try allocation.allocate(a, &func, .native, null);
    alloc.has_calls = true;
    alloc.lr_save_bytes = 16;
    alloc.saved_callee_len = 10;
    for (alloc.saved_callee[0..10], 19..) |*r, i| r.* = @intCast(i);
    alloc.saved_vectors = 0xff;
    // The frame record, ten words and eight halves take 160 bytes. At 512 bytes the last pair still fits.
    for ([_]u32{ 352, 368 }, [_]i64{ 496, 144 }) |outgoing, offset| {
        alloc.outgoing_bytes = outgoing;
        alloc.locals_base = outgoing + 160;
        alloc.frame_size = alloc.locals_base;
        var words: std.ArrayListUnmanaged(u32) = .empty;
        try frame.prologue(a, a, &words, &func, .native, &alloc);
        try frame.undo(a, &words, .native, &alloc);
        const decoder = arm_decode.Decoder{ .words = words.items };
        var seen_pair: u8 = 0;
        for (0..words.items.len) |pos| {
            const step = decoder.decode(@intCast(pos)).?;
            if (step.kind == .store and step.b == FP + 15) {
                seen_pair |= 1;
            } else if (step.kind == .load and step.rd2 == FP + 15) {
                seen_pair |= 2;
            } else {
                continue;
            }
            try testing.expectEqual(SP, step.base);
            try testing.expectEqual(offset, step.disp);
        }
        try testing.expectEqual(3, seen_pair);
    }
}

/// What one operand of the operation is instead of a parameter.
const Operand = union(enum) { param, constant: u64, result: ssa.Op };
const Inputs = struct {
    a: Allocator,
    b: *ssa.SsaBuilder,
    m: *ssa.Module,
    ty: ssa.IrType,
    params: [5]u32 = undefined,
    at: usize = 0,
    operand: Operand = .param,
    /// The operands that the operation asked for, one bit each.
    used: u8 = 0,

    fn param(in: *Inputs, k: usize) anyerror!u32 {
        in.used |= @as(u8, 1) << @intCast(k);
        if (k != in.at) return in.params[k];
        return switch (in.operand) {
            .param => in.params[k],
            .constant => |v| if (k < 3) in.b.constU64(v) else in.b.constTyped(in.ty, switch (in.ty) {
                .u8 => @as(u8, @truncate(v)),
                .u16 => @as(u16, @truncate(v)),
                .u32, .f32 => @as(u32, @truncate(v)),
                else => v,
            }),
            .result => |op| blk: {
                var from = Inputs{ .a = in.a, .b = in.b, .m = in.m, .ty = in.ty, .params = in.params };
                const v = (try apply(&from, op)) orelse return error.NoSuchOperation;
                const actual = in.b.insts.items(.ty)[in.b.resolve(v)];
                const want: ssa.IrType = if (k < 3) .u64 else in.ty;
                // Exercise mixed producers without inventing an untyped FP operation.
                if (actual.isFloat() != want.isFloat()) break :blk try in.b.reinterpret(v, want);
                if (actual.isFloat() and actual != want) break :blk try in.b.convertFloat(v, want, false);
                break :blk v;
            },
        };
    }

    fn p(in: *Inputs, k: usize) anyerror!u32 {
        return in.param(k);
    }

    fn x(in: *Inputs) !u32 {
        return in.param(3);
    }

    fn y(in: *Inputs) !u32 {
        return in.param(4);
    }
};

fn apply(in: *Inputs, op: ssa.Op) anyerror!?u32 {
    const a = in.a;
    const b = in.b;
    const m = in.m;
    const ty = in.ty;
    const width: u32 = if (ty == .f32) 4 else 8;
    return switch (op) {
        // Part of every function here, or erased before code generation.
        .param, .ret, .block, .const_u64, .nop, .copy, .trap => return null,
        // A landing pad is a whole graph: `regalloc_check_test.zig` builds one.
        .unwind, .caught => return null,
        .phi, .jump, .branch => blk: {
            if (op != .branch) return null;
            const ways = [_]u32{ try b.createBlock(), try b.createBlock(), try b.createBlock() };
            const values = [_]u32{ try in.x(), try in.y() };
            try b.branch(try in.p(0), ways[0], ways[1]);
            for (ways[0..2], values) |way, value| {
                b.switchToBlock(way);
                try b.writeVar(0, way, value);
                try b.jump(ways[2]);
            }
            b.switchToBlock(ways[2]);
            try b.sealBlock(ways[2]);
            break :blk try b.readVar(0, ways[2]);
        },
        .sfi_load8 => try b.sfiLoad8(try in.p(0)),
        .sfi_load64 => try b.sfiLoad64(try in.p(0)),
        .sfi_store8, .sfi_store64 => blk: {
            if (op == .sfi_store8) {
                try b.sfiStore8(try in.p(0), try in.p(1));
            } else {
                try b.sfiStore64(try in.p(0), try in.p(1));
            }
            break :blk try in.p(1);
        },
        .str_ptr => try b.strPtr(try m.addRodata(a, "text"), 4),
        .extern_addr => try b.externAddr(try m.internExternSym(a, "symbol")),
        .thread_addr => try b.threadAddr(0),
        .global_addr => try b.globalAddr(try m.addGlobal(a, "global", 8)),
        .add,
        .sub,
        .mul,
        .udiv,
        .sdiv,
        .urem,
        .bit_and,
        .bit_or,
        .bit_xor,
        .shl,
        .lsr,
        .asr,
        .ror,
        .ror32,
        .umulh,
        .smulh,
        .adds_c,
        .subs_b,
        .cmp_eq,
        .cmp_ne,
        .cmp_lt,
        .cmp_le,
        .cmp_ult,
        .cmp_ule,
        => if (ty != .u64) return null else try b.binop(op, if (op.isCompare()) .i1 else ty, try in.x(), try in.y()),
        .fadd, .fsub, .fmul, .fdiv => if (!ty.isFloat()) return null else try b.binop(op, ty, try in.x(), try in.y()),
        .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le => if (!ty.isFloat())
            return null
        else
            try b.cmp(op, try in.x(), try in.y()),
        .fneg => if (!ty.isFloat()) return null else try b.fneg(try in.x()),
        .fsqrt => if (!ty.isFloat()) return null else try b.fsqrt(try in.x()),
        .float_resize => if (!ty.isFloat())
            return null
        else
            try b.convertFloat(try in.x(), if (ty == .f32) .f64 else .f32, true),
        .f64_to_u64, .f64_to_i64 => if (!ty.isFloat())
            return null
        else
            try b.convertFloat(try in.x(), .u64, op == .f64_to_i64),
        .u64_to_f64, .i64_to_f64 => if (!ty.isFloat())
            return null
        else
            try b.convertFloat(try in.p(0), ty, op == .i64_to_f64),
        .reinterpret => if (ty != .f64) return null else try b.reinterpret(try in.x(), .u64),
        .select => try b.select(ty, try in.p(0), try in.x(), try in.y()),
        .stack_alloc => blk: {
            const slot = try b.stackAlloc(16, 16);
            try b.store64(slot, try in.p(0), 8);
            break :blk try b.load64(slot, 8);
        },
        .argument_area => try b.load64(try b.argumentArea(.incoming, 16, .system), 8),
        .load8 => try b.load8(try in.p(0), 1),
        .load16 => try b.load16(try in.p(0), 2),
        .load32 => try b.load32(try in.p(0), 4),
        .load64 => try b.load64(try in.p(0), 8),
        .store8, .store16, .store32, .store64 => blk: {
            switch (op) {
                .store8 => try b.store8(try in.p(0), try in.p(1), 1),
                .store16 => try b.store16(try in.p(0), try in.p(1), 2),
                .store32 => try b.store32(try in.p(0), try in.p(1), 4),
                else => try b.store64(try in.p(0), try in.p(1), 8),
            }
            break :blk try in.p(1);
        },
        .gep => try b.load64(try b.gep(try in.p(0), try in.p(1), width), 0),
        .call => blk: {
            const args = [_]u32{ try in.p(0), try in.p(1), try in.p(2), try in.x(), try in.y() };
            // A call of another signature is refused as a whole: `regalloc_check.signatures`.
            for (args, 0..) |v, k| {
                if (!b.insts.items(.ty)[b.resolve(v)].sameRegister(if (k < 3) .u64 else ty)) {
                    return error.NoSuchOperation;
                }
            }
            break :blk try b.call(0, .u64, &args);
        },
        .fn_ptr => try b.fnPtr(0),
        .call_indirect => try b.callIndirect(try in.p(2), .u64, &.{ try in.p(0), try in.p(1), try in.p(2) }),
        .vector => return null,
        // On words, for one processor: CRC32CX. The test below has it, and the other processor refuses it.
        .encoded => return null,
        .vfma => blk: {
            const vty: ssa.IrType = if (ty == .f32) .f32x4 else .f64x2;
            const a_v = try b.load128(vty, try in.p(0), 0);
            const b_v = try b.load128(vty, try in.p(1), 0);
            const c_v = try b.load128(vty, try in.p(2), 0);
            const r_v = try b.vfma(vty, a_v, b_v, c_v);
            break :blk try b.v128(.vword0, r_v, ssa.NONE);
        },
        .peek128 => blk: {
            const v = try b.load128(.u8x16, try in.p(0), 32);
            b.insts.items(.op)[v] = .peek128;
            break :blk try b.v128(.vword1, v, ssa.NONE);
        },
        .v128, .load128, .store128 => blk: {
            const v = try b.load128(.u8x16, try in.p(0), 32);
            try b.store128(try in.p(1), try b.v128(.vadd_u8x16, v, v), 16);
            break :blk try b.v128(.vword1, v, ssa.NONE);
        },
        .syscall => blk: {
            // Old caches carried SMULH in the reserved syscall namespace.
            const id = try b.syscall(0, &.{ try in.p(0), try in.p(1) });
            b.insts.items(.aux)[id] = ssa.SMULH;
            break :blk id;
        },
        .memchr => try b.memchr(try in.p(0), try in.p(1), try in.p(2)),
        .atomic_fence => blk: {
            try b.atomicFence();
            break :blk try in.p(0);
        },
        .atomic_load => if (ty.isFloat()) return null else try b.atomicLoad(ty, try in.p(0)),
        .atomic_store => blk: {
            if (ty.isFloat()) return null;
            try b.atomicStore(ty, try in.p(0), try in.x());
            break :blk try in.x();
        },
        .atomic_rmw_add => if (ty.isFloat()) return null else try b.atomicRmwAdd(ty, try in.p(0), try in.x()),
        .atomic_rmw_sub => if (ty.isFloat()) return null else try b.atomicRmwSub(ty, try in.p(0), try in.x()),
        .atomic_rmw_xchg => if (ty.isFloat()) return null else try b.atomicRmwXchg(ty, try in.p(0), try in.x()),
        .atomic_rmw_and => if (ty.isFloat()) return null else try b.atomicRmwAnd(ty, try in.p(0), try in.x()),
        .atomic_rmw_or => if (ty.isFloat()) return null else try b.atomicRmwOr(ty, try in.p(0), try in.x()),
        .atomic_rmw_xor => if (ty.isFloat()) return null else try b.atomicRmwXor(ty, try in.p(0), try in.x()),
        .atomic_cas => if (ty.isFloat()) return null else try b.atomicCas(ty, try in.p(0), try in.x(), try in.y()),
    };
}

/// One function around one operation, on memory and values that nothing folds.
/// Null when the operation has no form for `ty`; `used` tells which operands it has.
fn around(
    a: Allocator,
    op: ssa.Op,
    vector: ?ssa.VectorOp,
    ty: ssa.IrType,
    at: usize,
    operand: Operand,
    scratch: bool,
    used: *u8,
) !?ssa.Module {
    var m = ssa.Module{};
    var b = try ssa.SsaBuilder.init(a, "one", &.{ .u64, .u64, .u64, ty, ty }, .u64);
    b.switchToBlock(try b.createBlock());
    try b.sealBlock(0);
    var in = Inputs{ .a = a, .b = &b, .m = &m, .ty = ty, .at = at, .operand = operand };
    for (&in.params, 0..) |*v, k| v.* = try b.param(@intCast(k));
    if (scratch) {
        const next = try b.createBlock();
        try b.jump(next);
        b.switchToBlock(next);
        try b.sealBlock(next);
        // x86-64 reads the second operand through a scratch register. That was its last use, so its home is free.
        in.params[0] = try b.select(.u64, in.params[1], in.params[0], in.params[2]);
    }
    const v = if (vector) |lanes| blk: {
        const second = if (lanes.hasConstArg())
            try b.constU64(if (lanes == .shrn) 4 else 0x0e)
        else if (lanes.binary())
            try in.p(1)
        else
            ssa.NONE;
        const to = if (lanes.vectorResult()) try in.p(2) else ssa.NONE;
        const out = if (lanes.immediate()) turned: {
            if (lanes == .vwindow) {
                try b.windowAt(try in.p(0), second, 5, to);
            } else {
                try b.turnedAt(lanes, try in.p(0), .{ .width = 32, .by = 5 }, to);
            }
            break :turned to;
        } else if (lanes.sources()) |n| coded: {
            // CNT, UZP1, EOR3, AESE and SHA256H.
            const word: u32 = switch (lanes) {
                .vcode1 => 0x4e205800,
                .vcode2 => 0x4e001800,
                .vcode3 => 0xce000000,
                .vonto1 => 0x4e284801,
                .vonto2 => 0x5e004001,
                else => unreachable,
            };
            const all = [3]u32{
                try in.p(0),                          if (n > 1) try in.p(1) else ssa.NONE,
                if (n > 2) try in.p(0) else ssa.NONE,
            };
            try b.encodedAt(@bitCast(word), all[0..n], to);
            break :coded to;
        } else try b.vector(lanes, try in.p(0), second, to);
        break :blk if (lanes.resultType() == .void) in.params[0] else out;
    } else try apply(&in, op) orelse return null;
    used.* = in.used;
    const from = b.insts.items(.ty)[b.resolve(v)];
    try b.ret(if (from == .f64)
        try b.reinterpret(v, .u64)
    else if (from == .f32)
        try b.reinterpret(try b.convertFloat(v, .f64, true), .u64)
    else
        v);
    _ = try m.addFunction(a, try b.finish());
    return m;
}

const types = [_]ssa.IrType{ .u8, .u16, .u32, .u64, .f32, .f64 };

/// These have no x86-64 code to check.
fn neonOnly(op: ssa.VectorOp) bool {
    return switch (op) {
        .eq, .and_, .or_, .xor, .pmax, .rev16 => true,
        else => op.sources() != null,
    };
}

/// These require x86-64 AVX2 (256-bit YMM).
fn avx2Only(op: ssa.VectorOp) bool {
    return switch (op) {
        .vpair256, .vlo128, .vhi128, .vpair512, .vlo256, .vhi256 => true,
        else => false,
    };
}

/// Both sides of every bound of an immediate field, and the shapes that have a shorter form.
const constants = [_]u64{
    0,                     1,                     2,                     3,                     8,
    10,                    63,                    127,                   128,                   255,
    256,                   4095,                  4096,                  0x7ff8,                0x8000,
    0xffff,                0x10000,               0xff000,               0x7fff_ffff,           0x8000_0000,
    0xffff_ffff,           0x1_0000_0000,         0x1234_5678_9abc_def0, 0x3ff0_0000_0000_0000, 1 << 63,
    0xffff_ffff_ffff_0000, 0xffff_ffff_8000_0000, 0xffff_ffff_ffff_fff8, 0xffff_ffff_ffff_ffff,
};

/// Compiles in every mode of both targets. A target may refuse an operation; the checks may not.
const Sweep = struct {
    arena: heap.ArenaAllocator,
    bad: usize = 0,
    tried: usize = 0,
    /// Whether a scratch register still holds a value from before the block, whose home is free again.
    scratch: bool = false,

    fn run(s: *Sweep, op: ssa.Op, vector: ?ssa.VectorOp, ty: ssa.IrType, at: usize, operand: Operand) !u8 {
        _ = s.arena.reset(.retain_capacity);
        const a = s.arena.allocator();
        var used: u8 = 0;
        const m = (around(a, op, vector, ty, at, operand, s.scratch, &used) catch |err|
            return if (err == error.NoSuchOperation or err == error.VariableChangesType) 0 else err) orelse return 0;
        inline for (.{ arm.CodegenMode, x86.CodegenMode }) |Mode| {
            for (enums.values(Mode)) |mode| {
                // Confined memory has no meaning outside SFI.
                if (!mode.isSfi() and (confined(op) or operand == .result and confined(operand.result))) continue;
                s.tried += 1;
                const answer = if (Mode == arm.CodegenMode)
                    discard(arm.compileModule(a, &m, mode, .native()))
                else
                    discard(x86.compileModule(a, &m, mode));
                answer catch |err| {
                    if (mode.isSfi() and err != error.WrongAllocation and err != error.WrongPeephole) continue;
                    if (vector) |lanes| {
                        if (err == error.UnsupportedOp and avx2Only(lanes)) continue;
                        if (Mode == x86.CodegenMode and err == error.UnsupportedOp and neonOnly(lanes)) continue;
                    }
                    s.bad += 1;
                    debug.print("{s} of {t}, operand {d} {any}, {s} {t}: {t}\n", .{
                        if (vector) |lanes| @tagName(lanes) else @tagName(op),
                        ty,
                        at,
                        operand,
                        if (Mode == arm.CodegenMode) "aarch64" else "x86-64",
                        mode,
                        err,
                    });
                };
            }
        }
        return used;
    }

    fn confined(op: ssa.Op) bool {
        return switch (op) {
            .sfi_load8, .sfi_load64, .sfi_store8, .sfi_store64 => true,
            else => false,
        };
    }

    fn discard(result: anytype) !void {
        _ = try result;
    }

    /// Each operation with `others` in the place of each operand in turn.
    fn all(s: *Sweep, tys: []const ssa.IrType, others: []const Operand) !void {
        for (enums.values(ssa.Op)) |op| for (tys) |ty| try s.operands(op, null, ty, others);
        for (enums.values(ssa.VectorOp)) |op| try s.operands(.syscall, op, .u64, others);
        try testing.expectEqual(0, s.bad);
        try testing.expect(s.tried > 10_000);
    }

    fn operands(s: *Sweep, op: ssa.Op, vector: ?ssa.VectorOp, ty: ssa.IrType, others: []const Operand) !void {
        const used = try s.run(op, vector, ty, 0, .param);
        for (0..5) |at| {
            if (used >> @intCast(at) & 1 == 1) {
                for (others) |x| {
                    _ = try s.run(op, vector, ty, at, x);
                }
            }
        }
    }
};

test "an instruction of the processor passes the allocation check on words" {
    var arena: heap.ArenaAllocator = .init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    // More values than there are registers, so some operands and results are in memory.
    var m = ssa.Module{};
    var b = try ssa.SsaBuilder.init(a, "sums", &.{ .u64, .u64 }, .u64);
    b.switchToBlock(try b.createBlock());
    try b.sealBlock(0);
    const crc: ssa.Encoded = @bitCast(@as(u32, 0x9ac05c00));
    var all: [40]u32 = undefined;
    all[0] = try b.param(0);
    all[1] = try b.param(1);
    for (2..all.len) |i| all[i] = try b.encoded(crc, .u32, &.{ all[i - 1], all[i / 2] });
    var sum = all[0];
    for (all[1..]) |v| sum = try b.sub(v, sum);
    try b.ret(sum);
    _ = try m.addFunction(a, try b.finish());
    var planter = Planter(arm_decode){ .a = a };
    arm_decode.witness = &planter.witness;
    defer arm_decode.witness = null;
    try compile(a, &m, 0);
    try testing.expectEqual(0, planter.unread);
    try testing.expectError(error.UnsupportedOp, compile(a, &m, 1));
}

test "a register is saved in front of the address of a thread's own data" {
    var arena: heap.ArenaAllocator = .init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    // The input stays in the register that it comes in and that the call wants, but on one way the address comes there.
    var m = ssa.Module{};
    var b = try ssa.SsaBuilder.init(a, "counted", &.{.u64}, .u64);
    b.switchToBlock(try b.createBlock());
    const again = try b.createBlock();
    const x = try b.param(0);
    // Seldom.
    for (1..6) |bit| {
        const next = try b.createBlock();
        try b.branch(
            try b.cmp(.cmp_eq, try b.bitAnd(x, try b.constU64(@as(u64, 1) << @intCast(bit))), try b.constU64(0)),
            again,
            next,
        );
        b.switchToBlock(next);
    }
    const own = try b.threadAddr(0);
    // The input is wanted more in a register than the address, which waits.
    var sum = x;
    for (0..64) |k| sum = try b.bitXor(try b.mul(sum, x), try b.constU64(k));
    try b.store64(own, sum, 0);
    try b.jump(again);
    b.switchToBlock(again);
    try b.ret(try b.call(0, .u64, &.{x}));
    _ = try m.addFunction(a, try b.finish());
    for ([_]u32{ 0, 1 }) |processor| try compile(a, &m, processor);
}

test "every operation passes the allocation check with every kind of constant" {
    var s = Sweep{ .arena = .init(testing.allocator) };
    defer s.arena.deinit();
    var others: [constants.len]Operand = undefined;
    for (&others, constants) |*x, v| x.* = .{ .constant = v };
    try s.all(&types, &others);
}

test "every operation passes the allocation check while a scratch register holds a value from before the block" {
    var s = Sweep{ .arena = .init(testing.allocator), .scratch = true };
    defer s.arena.deinit();
    const ops = enums.values(ssa.Op);
    var others: [ops.len + 1]Operand = undefined;
    for (others[0..ops.len], ops) |*x, op| x.* = .{ .result = op };
    others[ops.len] = .{ .constant = 127 };
    try s.all(&.{ .u64, .f32, .f64 }, &others);
}

test "every operation passes the allocation check on the result of every other" {
    var s = Sweep{ .arena = .init(testing.allocator) };
    defer s.arena.deinit();
    const ops = enums.values(ssa.Op);
    var others: [ops.len]Operand = undefined;
    for (&others, ops) |*x, op| x.* = .{ .result = op };
    try s.all(&.{ .u64, .f64 }, &others);
}

/// Plants faults in what the check sees: each ordered lane instruction with its inputs exchanged, each word of a pair
/// in the other's place, an operation with a shared address at the other of its two addresses, and each instruction
/// unreadable, which shows that the check reads every one.
fn Planter(comptime D: type) type {
    return struct {
        const Self = @This();
        const Isa = struct {
            isa: D.Decoder,
            at: u32 = std.math.maxInt(u32),
            hide: bool = false,
            /// The store at `at` goes to the other half of 16 bytes.
            half: bool = false,
            bases: ?[2]u8 = null,

            pub fn decode(self: @This(), pos: u32) ?Step {
                return self.changed(pos, self.isa.decode(pos) orelse return null);
            }

            pub fn given(self: @This(), pos: u32, code: ssa.Encoded, sources: u8, words: bool) ?Step {
                if (!@hasDecl(D.Decoder, "given")) return null;
                return self.changed(pos, self.isa.given(pos, code, sources, words) orelse return null);
            }

            fn changed(self: @This(), pos: u32, step: Step) ?Step {
                var s = step;
                if (pos == self.at and self.hide) return null;
                if (pos == self.at) if (self.half) {
                    s.disp ^= 8;
                } else mem.swap(u8, &s.a, &s.b);
                if (self.bases) |p| {
                    if (mem.indexOfScalar(u8, &p, s.base)) |k| {
                        s.base = p[1 - k];
                    }
                }
                return s;
            }
        };
        witness: D.Witness = .{ .see = see },
        a: Allocator,
        /// The operation joins two words, which a target without vector registers stores one by one.
        words: bool = false,
        refused: u32 = 0,
        missed: u32 = 0,
        unread: u32 = 0,

        fn plant(self: *Self, in: check.Input, isa: Isa) void {
            var fault: check.Fault = .{};
            if (check.For(Isa).run(self.a, in, isa, &fault)) |_| self.missed += 1 else |_| self.refused += 1;
        }

        fn see(w: *D.Witness, in: check.Input, isa: D.Decoder) void {
            const self: *Self = @fieldParentPtr("witness", w);
            var pos: u32 = 0;
            var private: u8 = check.NO;
            while (pos < in.end) {
                const s = isa.decode(pos) orelse return;
                var hidden: check.Fault = .{};
                if (check.For(Isa).run(self.a, in, .{ .isa = isa, .at = pos, .hide = true }, &hidden)) |_| {
                    self.unread += 1;
                } else |_| {}
                if (s.shared) {
                    self.plant(in, .{ .isa = isa, .bases = .{ private, s.base } });
                } else if (s.kind == .load and s.base != check.NO) private = s.base;
                if (s.order == .arith and (s.a >= FP or s.b == 1) and s.a != s.b and s.b < 64) {
                    self.plant(in, .{ .isa = isa, .at = pos });
                }
                if (self.words and s.kind == .store and s.width == 8 and s.base != SP) {
                    self.plant(in, .{ .isa = isa, .at = pos, .half = true });
                }
                pos = s.next;
            }
        }
    };
}

test "the allocation check reads every instruction and the order of every lane operation" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var bad: usize = 0;
    var used: u8 = 0;
    inline for (.{ arm_decode, x86_decode }, 0..) |decode, isa| {
        for (enums.values(ssa.Op)) |op| {
            for (types) |ty| {
                if (Sweep.confined(op)) continue;
                const m = try around(a, op, null, ty, 0, .param, false, &used) orelse continue;
                var planter = Planter(decode){ .a = a };
                decode.witness = &planter.witness;
                defer decode.witness = null;
                // The sweeps above judge the answer.
                compile(a, &m, isa) catch continue;
                if (planter.unread == 0) continue;
                bad += 1;
                debug.print("{t} of {t}: {d} instructions unread\n", .{ op, ty, planter.unread });
            }
        }
        for (enums.values(ssa.VectorOp)) |op| {
            const m = (try around(a, .syscall, op, .u64, 0, .param, false, &used)).?;
            var planter = Planter(decode){ .a = a, .words = op == .vwords };
            decode.witness = &planter.witness;
            defer decode.witness = null;
            compile(a, &m, isa) catch |err| {
                if (err == error.UnsupportedOp and avx2Only(op)) continue;
                if (err == error.UnsupportedOp and isa == 1 and neonOnly(op)) continue;
                bad += 1;
                debug.print("{t}: {t}\n", .{ op, err });
                continue;
            };
            // On x86-64 windows, table lookups, and narrow per-lane shifts combine inputs without ordered vector ops.
            const ordered = op.ordered() and
                !((op == .vwindow or op == .tbl or (op.shifts() orelse 8) < 8) and isa == 1);
            if (planter.unread == 0 and (!ordered or planter.refused != 0 and planter.missed == 0)) continue;
            bad += 1;
            debug.print("{t}: {d} instructions unread, {d} exchanged inputs pass\n", .{
                op,
                planter.unread,
                planter.missed,
            });
        }
    }
    try testing.expectEqual(0, bad);
}

fn compile(a: Allocator, m: *const ssa.Module, isa: usize) !void {
    if (isa == 0) {
        var out = try arm.compileModule(a, m, .native, .native());
        out.deinit(a);
    } else {
        var out = try x86.compileModule(a, m, .native);
        out.deinit(a);
    }
}

test "promoted vector checker handles coalesced .load and rejects omitted binary arithmetic" {
    const a = testing.allocator;
    // Coalesced .load between two promoted vector slots whose lifetimes meet at the copy.
    {
        var m: ssa.Module = .{};
        defer m.deinit(a);
        var b = try ssa.SsaBuilder.init(a, "load_coalesce", &.{.ptr}, .void);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.sealBlock(0);
        const p = try b.param(0);
        const s0 = try b.stackAlloc(16, 16);
        const s1 = try b.stackAlloc(16, 16);
        _ = try b.vector(.vload128, p, ssa.NONE, s0);
        _ = try b.vector(.load, s0, ssa.NONE, s1);
        _ = try b.vector(.vstore128, s1, p, ssa.NONE);
        try b.ret(ssa.NONE);
        _ = try m.addFunction(a, try b.finish());
        var out = try x86.compileModule(a, &m, .native);
        out.deinit(a);
    }
    // Fault injection: keep s0 and s1 live so s2 gets a distinct register (`movdqa s2, s0; paddd s2, s1`),
    // then replace `paddd s2, s1` with `movdqa xmm1, s1` so both inputs are read and s2 holds a fresh temp
    // with only s0's dependency. The checker must reject the missing arithmetic dependency.
    {
        var m: ssa.Module = .{};
        defer m.deinit(a);
        var b = try ssa.SsaBuilder.init(a, "omit_arith", &.{.ptr}, .void);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.sealBlock(0);
        const p = try b.param(0);
        const s0 = try b.stackAlloc(16, 16);
        const s1 = try b.stackAlloc(16, 16);
        const s2 = try b.stackAlloc(16, 16);
        _ = try b.vector(.vload128, p, ssa.NONE, s0);
        _ = try b.vector(.vload128, try b.add(p, try b.constU64(16)), ssa.NONE, s1);
        _ = try b.vector(.vadd_u32x4, s0, s1, s2);
        _ = try b.vector(.vstore128, s2, p, ssa.NONE);
        _ = try b.vector(.vstore128, s0, try b.add(p, try b.constU64(32)), ssa.NONE);
        _ = try b.vector(.vstore128, s1, try b.add(p, try b.constU64(48)), ssa.NONE);
        try b.ret(ssa.NONE);
        _ = try m.addFunction(a, try b.finish());

        const DropArith = struct {
            const Isa = struct {
                isa: x86_decode.Decoder,
                at: u32,

                pub fn decode(self: @This(), pos: u32) ?Step {
                    const s = self.isa.decode(pos) orelse return null;
                    if (pos == self.at) return .{ .kind = .move, .rd = FP + 1, .a = s.b, .next = s.next };
                    return s;
                }
            };
            witness: x86_decode.Witness = .{ .see = see },
            refused: u32 = 0,
            missed: u32 = 0,

            fn see(w: *x86_decode.Witness, in: check.Input, isa: x86_decode.Decoder) void {
                const self: *@This() = @fieldParentPtr("witness", w);
                var arena: heap.ArenaAllocator = .init(testing.allocator);
                defer arena.deinit();
                var pos: u32 = 0;
                while (pos < in.end) {
                    const s = isa.decode(pos) orelse return;
                    if (s.kind == .op and s.rd >= FP + 4 and s.b >= FP + 4) {
                        var fault: check.Fault = .{};
                        if (check.For(Isa).run(arena.allocator(), in, .{ .isa = isa, .at = pos }, &fault)) |_| {
                            self.missed += 1;
                        } else |_| {
                            self.refused += 1;
                        }
                    }
                    pos = s.next;
                }
            }
        };
        var probe: DropArith = .{};
        x86_decode.witness = &probe.witness;
        defer x86_decode.witness = null;
        var out = try x86.compileModule(a, &m, .native);
        out.deinit(a);
        try testing.expect(probe.refused > 0);
        try testing.expectEqual(@as(u32, 0), probe.missed);
    }
}
