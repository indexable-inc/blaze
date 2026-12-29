//! AArch64 words as `regalloc_check.Step`. Written from the architecture's
//! encoding tables, not from `enc.zig`; a word outside them is refused.
const std = @import("std");
const check = @import("../regalloc_check.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const types = @import("types.zig");
pub const peephole_check = @import("peephole_check.zig");
pub const Mark = check.Mark;
pub const on = check.on;
const Step = check.Step;
const FP = check.FP;
const SP = check.SP;
const ZERO = check.ZERO;
const NO = check.NO;
const Allocator = std.mem.Allocator;

/// Lets a test plant faults in what the check is about to see.
pub const Witness = struct { see: *const fn (*Witness, check.Input, Decoder) void };
pub threadlocal var witness: ?*Witness = null;

pub const Decoder = struct {
    words: []const u32,

    pub fn decode(self: Decoder, pos: u32) ?Step {
        if (pos >= self.words.len) return null;
        var s = word(self.words[pos], pos) orelse return null;
        s.next = pos + 1;
        return s;
    }

    /// The instruction `code` with any registers, or null where the word is another one.
    pub fn given(self: Decoder, pos: u32, code: ssa.Encoded, sources: u8, words: bool) ?Step {
        if (pos >= self.words.len or sources == 0 or sources > ssa.Encoded.most) return null;
        const w = self.words[pos];
        const all = [ssa.Encoded.most]u5{ @truncate(w >> 5), @truncate(w >> 16), @truncate(w >> 10) };
        if (code.with(@truncate(w), all[0..sources]) != w) return null;
        const name = if (words) &gpr else &vec;
        var s: Step = .{ .kind = .op, .next = pos + 1, .rd = name(w), .a = name(all[0]) };
        if (sources > 1) {
            s.b = name(all[1]);
            s.order = .arith;
        }
        if (sources > 2) s.c = name(all[2]) else if (code.onto) s.c = s.rd;
        return s;
    }
};

pub const Emitted = struct {
    code: []const u32,
    marks: []const Mark,
    starts: []const u32,
    vectors: []const u5,
    branches: []const types.BranchPatch,
    trapped: bool,
    calls: []const types.CallPatch,
    functions: []const types.FnAddrPatch,
    rodata: []const types.RodataPatch,
    globals: []const types.GlobalPatch,
    externs: []const types.ExternPatch,
    landings: []const types.Landing = &.{},
};

fn regs(comptime list: []const u6) u64 {
    comptime var m: u64 = 0;
    inline for (list) |r| m |= @as(u64, 1) << r;
    return m;
}

const vectors_lost = @as(u64, 0xffff_ffff) << FP;
const vectors_high = @as(u64, 0xffff_0000) << FP;
/// The low halves of v8 to v15 are the caller's.
const vectors_kept = @as(u64, 0xff00) << FP;
const native = check.Abi{
    .args = &.{ 0, 1, 2, 3, 4, 5, 6, 7 },
    .sret = 8,
    .result = .{ 0, 1 },
    .link = 30,
    .volatiles = vectors_lost | 0x7ffff | regs(&.{30}),
    .preserved = vectors_kept | regs(&.{ 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30 }),
    .halves = vectors_kept,
    .linker = regs(&.{ 16, 17, 30 }),
    .thread = vectors_high | regs(&.{ 16, 17, 30 }),
    .syscall_args = &.{ 0, 1, 2, 3, 4, 5 },
    .syscall_number = 16,
    .memchr = .{ 0, 1, 2 },
    .atomic = .{ 0, 1, 2 },
};

/// Refuses the function when a register or slot does not hold what its
/// reader expects. `peephole_check` covers what changes the words afterwards.
pub fn verify(a: Allocator, in: check.Input, words: []const u32) types.CodegenError!void {
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const isa = Decoder{ .words = words };
    try check.For(Decoder).prove(arena.allocator(), in, isa);
    if (@import("builtin").is_test) if (witness) |w| w.see(w, in, isa);
}

/// What each call word reads and loses, from the signatures alone.
pub fn calls(a: Allocator, in: check.Input, words: []const u32) ![]const peephole_check.Call {
    var out: std.ArrayListUnmanaged(peephole_check.Call) = .empty;
    const isa = Decoder{ .words = words };
    const tys = in.f.insts.items(.ty);
    var direct: usize = 0;
    for (in.marks, 0..) |m, k| {
        const op = in.f.insts.items(.op)[m.inst];
        if (op != .call and op != .call_indirect and op != .syscall) continue;
        const until = if (k + 1 < in.marks.len) in.marks[k + 1].pos else in.body_end;
        for (m.pos..until) |pos| {
            const kind = isa.decode(@intCast(pos)).?.kind;
            const patched = direct < in.patches.call.len and in.patches.call[direct].pos == pos;
            direct += @intFromBool(patched);
            if (!patched and kind != .call_reg and kind != .syscall) continue;
            // A stack walk started in the callee follows the frame record.
            var reads: u64 = regs(&.{29});
            if (op == .syscall) {
                reads |= @as(u64, 1) << @intCast(in.abi.syscall_number);
                for (in.abi.syscall_args[0..in.f.callArgsOf(m.inst).len]) |r| reads |= @as(u64, 1) << @intCast(r);
            } else {
                var cursor = check.Cursor{ .abi = &in.abi };
                for (in.f.physicalArgs(m.inst)) |v| switch (cursor.next(tys[v])) {
                    .reg, .high => |r| reads |= @as(u64, 1) << @intCast(r),
                    .stack => {},
                };
            }
            try out.append(a, .{ .pos = @intCast(pos), .reads = reads, .lost = in.lost(m.inst) });
        }
    }
    return out.items;
}

/// What the caller may read after a return.
pub fn returned(in: check.Input) u64 {
    const ty = in.f.ret_type;
    if (ty == .void) return in.abi.preserved;
    var out = in.abi.preserved;
    // One register holds both words of a 128-bit float.
    for (0..if (ty.isPair() and ty != .pair_quad) ty.parts() else 1) |half| {
        const k: u6 = if (ty.isPair()) check.halfRegister(ty, @intCast(half)) else if (ty.isFloat()) 8 else 0;
        out |= @as(u64, 1) << (if (k >= 8) FP + k - 8 else k);
    }
    return out;
}

pub fn input(
    a: Allocator,
    f: *const ssa.Function,
    mode: types.CodegenMode,
    allocation: anytype,
    masks: ?[]const u32,
    e: Emitted,
    linux: bool,
) !check.Input {
    var abi = native;
    if (linux) abi.syscall_number = 8;
    if (mode.isSfi()) {
        abi.pinned = regs(&.{ 23, 24, 25, 26, 27 });
        abi.preserved &= ~abi.pinned;
        abi.volatiles &= ~@as(u64, regs(&.{18}));
    }
    const jumps = try a.alloc(check.Jump, e.branches.len);
    for (jumps, e.branches) |*j, b| j.* = .{ .pos = b.word_idx, .target = b.target_block };
    const end: u32 = @intCast(e.code.len);
    // The shared trap exit follows the last block.
    const tail: u32 = if (!e.trapped)
        0
    else if (mode != .sc_sfi_guard4g)
        1
    else
        1 + @as(u32, @intFromBool(allocation.has_calls)) +
            @intFromBool(allocation.frame_size >> 12 != 0) + @intFromBool(allocation.frame_size & 0xfff != 0);
    return .{
        .f = f,
        .locs = allocation.locs,
        .vectors = e.vectors,
        .marks = e.marks,
        .starts = e.starts,
        .jumps = jumps,
        .patches = try relocations(a, e),
        .landings = e.landings,
        .masks = masks,
        .abi = abi,
        .entry_sp = allocation.frame_size,
        .incoming = allocation.frame_size,
        .body_end = end - tail,
        .end = end,
        .sfi = mode.isSfi(),
    };
}

/// `e`: any struct with the five relocation lists.
pub fn relocations(a: Allocator, e: anytype) !check.Patches {
    return .{
        .call = try patches(a, e.calls, "callee"),
        .fn_ptr = try patches(a, e.functions, "target_fn"),
        .str_ptr = try patches(a, e.rodata, "rodata_offset"),
        .global_addr = try addresses(a, e.globals, .global),
        .thread_addr = try addresses(a, e.globals, .thread),
        .extern_addr = try patches(a, e.externs, "sym_id"),
    };
}

const Target = @FieldType(types.GlobalPatch, "target");

fn addresses(a: Allocator, list: []const types.GlobalPatch, comptime kind: std.meta.Tag(Target)) ![]const check.Patch {
    var out: std.ArrayListUnmanaged(check.Patch) = .empty;
    for (list) |x| {
        if (x.target == kind) {
            try out.append(a, .{ .pos = x.word_idx, .rd = x.rd, .value = @field(x.target, @tagName(kind)) });
        }
    }
    return out.items;
}

fn patches(a: Allocator, list: anytype, comptime value: []const u8) ![]const check.Patch {
    const out = try a.alloc(check.Patch, list.len);
    for (out, list) |*p, x| p.* = .{
        .pos = x.word_idx,
        .rd = if (@hasField(@TypeOf(x), "rd")) x.rd else NO,
        .value = @field(x, value),
    };
    return out;
}

fn gpr(n: u32) u8 {
    const r: u8 = @intCast(n & 31);
    return if (r == 31) ZERO else r;
}

fn base(n: u32) u8 {
    const r: u8 = @intCast(n & 31);
    return if (r == 31) SP else r;
}

fn vec(n: u32) u8 {
    return @intCast(FP + (n & 31));
}

fn signed(comptime bits: u6, v: u32) i64 {
    const U = @Int(.unsigned, bits);
    return @as(@Int(.signed, bits), @bitCast(@as(U, @truncate(v))));
}

/// DecodeBitMasks for a 64-bit logical immediate.
fn logical(w: u32) ?u64 {
    const n = w >> 22 & 1;
    const r = w >> 16 & 63;
    const m = w >> 10 & 63;
    const key = n << 6 | (~m & 63);
    if (key == 0) return null;
    const len: u6 = @intCast(31 - @clz(key));
    if (len == 0) return null;
    const size = @as(u32, 1) << @intCast(len);
    const ones = (m & (size - 1)) + 1;
    if (ones == size) return null;
    const turn = r & (size - 1);
    var out: u64 = 0;
    for (0..64) |i| {
        if ((i % size + turn) % size < ones) {
            out |= @as(u64, 1) << @intCast(i);
        }
    }
    return out;
}

fn word(w: u32, pos: u32) ?Step {
    const d = w;
    const n = w >> 5;
    const m = w >> 16;
    const x = w >> 31 == 1;
    const at: i64 = pos;
    // Hints and barriers.
    if (w & 0xFFFFF01F == 0xD503201F or w & 0xFFFFF01F == 0xD503301F or w & 0xFFC00000 == 0xF9800000) {
        return .{ .kind = .nop };
    }
    // A breakpoint, behind which the program may go on.
    if (w == 0xD43E0000) return .{ .kind = .nop };
    if (w & 0xFFE0001F == 0xD4200000) return .{ .kind = .trap };
    if (w & 0xFFE0001F == 0xD4000001) return .{ .kind = .syscall };
    if (w == 0xD65F03C0) return .{ .kind = .ret };
    if (w & 0xFFFFFC1F == 0xD63F0000) return .{ .kind = .call_reg, .a = gpr(n) };
    if (w & 0xFFFFFC1F == 0xD61F0000) return .{ .kind = .jump_reg, .a = gpr(n) };
    if (w & 0xFC000000 == 0x14000000) return .{ .kind = .jump, .target = at + signed(26, w) };
    if (w & 0xFF000000 == 0x54000000) return .{ .kind = .cond, .flags_in = true, .target = at + signed(19, n) };
    if (w & 0x7E000000 == 0x34000000) return .{ .kind = .cond, .a = gpr(d), .target = at + signed(19, n) };
    if (w & 0x7E000000 == 0x36000000) return .{ .kind = .cond, .a = gpr(d), .target = at + signed(14, n) };

    if (w & 0x9F800000 == 0x92800000) {
        const shift: u6 = @intCast((w >> 21 & 3) * 16);
        const v = @as(u64, w >> 5 & 0xffff) << shift;
        return switch (w >> 29 & 3) {
            0 => .{ .kind = .imm, .rd = gpr(d), .imm = ~v },
            2 => .{ .kind = .imm, .rd = gpr(d), .imm = v },
            3 => .{ .kind = .insert, .rd = gpr(d), .imm = v, .keep = ~(@as(u64, 0xffff) << shift) },
            else => null,
        };
    }
    if (w & 0x1F800000 == 0x12000000) {
        if (x and w >> 29 & 3 == 1 and n & 31 == 31) {
            return .{ .kind = .imm, .rd = base(d), .imm = logical(w) orelse return null };
        }
        const flags = w >> 29 & 3 == 3;
        return .{ .kind = .op, .rd = if (flags) gpr(d) else base(d), .a = gpr(n), .flags_out = flags };
    }
    if (w & 0x1F800000 == 0x11000000) {
        const v: i64 = @as(i64, w >> 10 & 0xfff) << @intCast((w >> 22 & 1) * 12);
        const disp = if (w >> 30 & 1 == 1) -v else v;
        if (w >> 29 & 1 == 1) {
            if (d & 31 == 31) return .{ .kind = .op, .a = base(n), .flags_out = true };
            return .{ .kind = .op, .rd = gpr(d), .a = base(n), .flags_out = true };
        }
        if (d & 31 == 31) return .{ .kind = .sp_set, .a = base(n), .disp = disp };
        return .{ .kind = .add, .rd = gpr(d), .a = base(n), .disp = disp };
    }
    // Minimum, maximum, and bit-field moves by an immediate.
    if (w & 0x1FC00000 == 0x11C00000 or w & 0x1F800000 == 0x13000000) {
        return .{ .kind = .op, .rd = gpr(d), .a = gpr(n) };
    }
    // Two halves of one word are a rotation of it.
    if (w & 0x1F800000 == 0x13800000 and gpr(n) == gpr(m)) return .{ .kind = .op, .rd = gpr(d), .a = gpr(n) };
    if (w & 0x1F800000 == 0x13800000) return .{ .kind = .op, .rd = gpr(d), .a = gpr(n), .b = gpr(m), .order = .arith };

    if (w & 0x1F000000 == 0x0A000000) {
        if (w & 0xFFE0FFE0 == 0xAA0003E0) return .{ .kind = .move, .rd = gpr(d), .a = gpr(m) };
        // Bit 21 inverts the second register.
        return .{
            .kind = .op,
            .rd = gpr(d),
            .a = gpr(n),
            .b = gpr(m),
            .order = if (w >> 10 & 63 != 0 or w >> 21 & 1 == 1) .arith else .none,
            .flags_out = w >> 29 & 3 == 3,
        };
    }
    if (w & 0x1F200000 == 0x0B000000) {
        const sub = w >> 30 & 1 == 1;
        const flags = w >> 29 & 1 == 1;
        return .{
            .kind = .op,
            .rd = gpr(d),
            .a = gpr(n),
            .b = gpr(m),
            .order = if (sub and flags and d & 31 == 31) .compare else if (sub or w >> 10 & 63 != 0) .arith else .none,
            .flags_out = flags,
        };
    }
    if (w & 0x1FE0FC00 == 0x1A000000) {
        return .{
            .kind = .op,
            .rd = gpr(d),
            .a = gpr(n),
            .b = gpr(m),
            .order = if (w >> 30 & 1 == 1) .arith else .none,
            .flags_in = true,
            .flags_out = w >> 29 & 1 == 1,
        };
    }
    // Conditional compare of a register with five bits, then of two registers.
    if (w & 0x3FE00C10 == 0x3A400800) return .{ .kind = .op, .a = gpr(n), .flags_in = true, .flags_out = true };
    if (w & 0x7FE00C10 == 0x7A400000) {
        return .{ .kind = .op, .a = gpr(n), .b = gpr(m), .order = .compare, .flags_in = true, .flags_out = true };
    }
    if (w & 0x3FE00800 == 0x1A800000) {
        return .{ .kind = .op, .rd = gpr(d), .a = gpr(n), .b = gpr(m), .order = .choose, .flags_in = true };
    }
    if (w & 0x7FE00000 == 0x1AC00000) return switch (w >> 10 & 63) {
        2, 3, 8...11 => .{ .kind = .op, .rd = gpr(d), .a = gpr(n), .b = gpr(m), .order = .arith },
        16...27 => .{ .kind = .op, .rd = gpr(d), .a = gpr(n), .b = gpr(m) },
        else => null,
    };
    if (w & 0x7FFF0000 == 0x5AC00000) return .{ .kind = .op, .rd = gpr(d), .a = gpr(n) };
    if (w & 0x7F000000 == 0x1B000000) {
        // Only the accumulator of a multiply-subtract is distinguished.
        if (w >> 15 & 1 == 1) {
            return .{ .kind = .op, .rd = gpr(d), .a = gpr(w >> 10), .b = gpr(m), .c = gpr(n), .order = .arith };
        }
        return .{ .kind = .op, .rd = gpr(d), .a = gpr(n), .b = gpr(m), .c = gpr(w >> 10) };
    }

    return memory(w) orelse float(w) orelse lanes(w);
}

fn memory(w: u32) ?Step {
    const load = w >> 22 & 1 == 1;
    const size: u2 = @intCast(w >> 30);
    const width = @as(u8, 1) << size;
    const rn = base(w >> 5);
    const wide = w & 0xFF800000 == 0xAD000000;
    const halves = w & 0xFF800000 == 0x6D000000;
    if (w & 0x7F800000 == 0x29000000 or wide or halves) {
        const each: u8 = if (wide) 16 else if (halves or w >> 31 == 1) 8 else 4;
        var s = Step{
            .kind = if (load) .load else .store,
            .base = rn,
            .disp = each * signed(7, w >> 15),
            .width = each,
        };
        const t = if (wide or halves) [2]u8{ vec(w), vec(w >> 10) } else [2]u8{ gpr(w), gpr(w >> 10) };
        if (load) {
            s.rd, s.rd2 = t;
        } else s.a, s.b = t;
        return s;
    }
    if (w & 0xFFA08000 == 0xC8208000) {
        // Exclusive pairs.
        if (load) return .{ .kind = .load, .rd = gpr(w), .rd2 = gpr(w >> 10), .base = rn, .shared = true };
        return .{ .kind = .store, .a = gpr(w), .b = gpr(w >> 10), .base = rn, .rd = gpr(w >> 16), .shared = true };
    }
    if (w & 0x3F20FC00 == 0x0800FC00) {
        // Acquire loads and release stores, exclusive when bit 23 is clear.
        const exclusive = w >> 23 & 1 == 0;
        if (load) return .{ .kind = .load, .rd = gpr(w), .base = rn, .width = width };
        return .{ .kind = .store, .a = gpr(w), .base = rn, .width = width, .rd = if (exclusive) gpr(w >> 16) else NO };
    }
    const vector = w >> 26 & 1 == 1;
    const opc = w >> 22 & 3;
    // Into a whole register. The two fields together have no such load of 8 bytes, but a prefetch.
    const sign = opc == 2 and !vector and size < 3;
    const reads = load or sign;
    if (w & 0x3B000000 == 0x39000000) {
        const imm: i64 = w >> 10 & 0xfff;
        if (vector) {
            if (size == 3 and opc < 2) {
                if (load) return .{ .kind = .load, .rd = vec(w), .base = rn, .disp = imm * 8, .width = 8 };
                return .{ .kind = .store, .a = vec(w), .base = rn, .disp = imm * 8, .width = 8 };
            }
            if (size != 0 or opc < 2) return null;
            if (opc == 3) return .{ .kind = .load, .rd = vec(w), .base = rn, .disp = imm * 16, .width = 16 };
            return .{ .kind = .store, .a = vec(w), .base = rn, .disp = imm * 16, .width = 16 };
        }
        if (opc > 1 and !sign) return null;
        if (reads) {
            return .{ .kind = .load, .rd = gpr(w), .base = rn, .disp = imm * width, .width = width, .signed = sign };
        }
        return .{ .kind = .store, .a = gpr(w), .base = rn, .disp = imm * width, .width = width };
    }
    if (vector or (opc > 1 and !sign)) return null;
    if (w & 0x3B200C00 == 0x38000000) {
        const disp = signed(9, w >> 12);
        if (reads) return .{ .kind = .load, .rd = gpr(w), .base = rn, .disp = disp, .width = width, .signed = sign };
        return .{ .kind = .store, .a = gpr(w), .base = rn, .disp = disp, .width = width };
    }
    if (w & 0x3B200C00 == 0x38200800) {
        const option = w >> 13 & 7;
        if (option != 2 and option != 3) return null;
        const order: check.Order = if (w >> 12 & 1 == 1) .arith else .none;
        if (reads) {
            return .{
                .kind = .load,
                .rd = gpr(w),
                .base = rn,
                .index = gpr(w >> 16),
                .width = width,
                .order = order,
                .signed = sign,
            };
        }
        return .{ .kind = .store, .a = gpr(w), .base = rn, .index = gpr(w >> 16), .width = width, .order = order };
    }
    return null;
}

fn expandFpImm8(imm8: u8, single: bool) u64 {
    const a: u64 = (imm8 >> 7) & 1;
    const b: u1 = @truncate(imm8 >> 6);
    const rest: u64 = imm8 & 0x3f;
    if (single) {
        const exp_hi: u64 = if (b == 1) 0x1f else 0x20;
        return (a << 31) | (exp_hi << 25) | (rest << 19);
    }
    const exp_hi: u64 = if (b == 1) 0x0ff else 0x100;
    return (a << 63) | (exp_hi << 54) | (rest << 48);
}

fn float(w: u32) ?Step {
    const d = vec(w);
    const n = vec(w >> 5);
    const m = vec(w >> 16);
    if (w & 0xFFFFFC00 == 0x9EAF0000) {
        return .{ .kind = .op, .rd = d, .a = d, .b = gpr(w >> 5), .order = .arith, .joins = true };
    }
    if (w & 0xFFFFFC00 == 0x9EAE0000) return .{ .kind = .op, .rd = gpr(w), .a = n, .upper = true };
    if (w & 0xFF201FE0 == 0x1E201000) {
        const ftype = w >> 22 & 3;
        if (ftype <= 1) return .{ .kind = .imm, .rd = d, .imm = expandFpImm8(@truncate(w >> 13), ftype == 0) };
    }
    if (w & 0x7F20FC00 == 0x1E200000) return switch (w >> 16 & 31) {
        6 => .{ .kind = .move, .rd = gpr(w), .a = n },
        7 => .{ .kind = .move, .rd = d, .a = gpr(w >> 5) },
        2, 3 => .{ .kind = .op, .rd = d, .a = gpr(w >> 5) },
        24, 25 => .{ .kind = .op, .rd = gpr(w), .a = n },
        else => null,
    };
    // Fused multiply-add and multiply-subtract, as for the integers above.
    if (w & 0xFF208000 == 0x1F000000) return .{ .kind = .op, .rd = d, .a = n, .b = m, .c = vec(w >> 10) };
    if (w & 0xFF208000 == 0x1F008000) {
        return .{ .kind = .op, .rd = d, .a = vec(w >> 10), .b = m, .c = n, .order = .arith };
    }
    if (w & 0xFF20FC1F == 0x1E202000) return .{ .kind = .op, .a = n, .b = m, .order = .compare, .flags_out = true };
    // Scalar FMOV Sd, Sn / Dd, Dn preserves the bit pattern across FP registers.
    if (w & 0xFFBFFC00 == 0x1E204000) return .{ .kind = .move, .rd = d, .a = n };
    if (w & 0xFF207C00 == 0x1E204000) return .{ .kind = .op, .rd = d, .a = n };
    if (w & 0xFF200C00 == 0x1E200800) return switch (w >> 12 & 15) {
        0, 2 => .{ .kind = .op, .rd = d, .a = n, .b = m },
        1, 3 => .{ .kind = .op, .rd = d, .a = n, .b = m, .order = .arith },
        else => null,
    };
    return null;
}

/// Vector operations matter only through the registers they join.
fn lanes(w: u32) ?Step {
    const d = vec(w);
    const n = vec(w >> 5);
    const m = vec(w >> 16);
    const one = Step{ .kind = .op, .rd = d, .a = n };
    const two = Step{ .kind = .op, .rd = d, .a = n, .b = m };
    const joined = Step{ .kind = .op, .rd = d, .a = n, .b = m, .order = .arith };
    const onto = Step{ .kind = .op, .rd = d, .a = n, .c = d };
    const accumulate = Step{ .kind = .op, .rd = d, .a = n, .b = m, .c = d };
    if (w & 0xBFE0FC00 == 0x0E000C00) return .{ .kind = .op, .rd = d, .a = gpr(w >> 5) };
    if (w & 0xFFFFFC00 == 0x4E080400) return one; // DUP Vd.2D, Vn.D[0]
    if (w & 0xFFE0FC00 == 0x4FC09000) {
        return .{ .kind = .op, .rd = d, .a = n, .b = m, .order = .arith, .rhs_lane_zero = true };
    }
    if (w & 0xBFE0FC00 == 0x0E003C00) return .{ .kind = .op, .rd = gpr(w), .a = n };
    // INS Vd.D[1], Xn: the low word was there before, so the two inputs have an order.
    if (w & 0xFFFFFC00 == 0x4E181C00) return .{ .kind = .op, .rd = d, .a = d, .b = gpr(w >> 5), .order = .arith };
    if (w & 0xFFE0FC00 == 0x4E001C00) return .{ .kind = .op, .rd = d, .a = gpr(w >> 5), .c = d };
    if (w & 0xFFE08400 == 0x6E000400) return onto;
    // EXT.
    if (w & 0xBFE08400 == 0x2E000000) return joined;
    if (w & 0x9F200400 == 0x0E200400) return switch (w & 0xFFE0FC00) {
        0x4EA09400, 0x4E60CC00, 0x4E20CC00 => accumulate,
        // BSL, BIT and BIF.
        0x6E601C00, 0x6EA01C00, 0x6EE01C00 => .{ .kind = .op, .rd = d, .a = n, .b = m, .c = d, .order = .arith },
        else => switch (w >> 11 & 31) {
            // SUB and CMTST share an opcode, as FADD and FSUB, FDIV and FRECPS do.
            0x05, 0x06, 0x07, 0x08 => joined,
            // ADDP.
            0x17 => joined,
            0x10 => if (w >> 29 & 1 == 1) joined else two,
            0x1A => if (w >> 23 & 1 == 1) joined else two,
            0x1F => joined,
            else => two,
        },
    };
    if (w & 0xBFE0FC00 == 0x2EA08000) return accumulate;
    if (w & 0x9F3E0C00 == 0x0E200800 or w & 0x9F3E0C00 == 0x0E300800 or w & 0xDF3E0C00 == 0x5E300800) return one;
    // MOVI has no register to read.
    if (w & 0x9FF80C00 == 0x0F000400) return .{ .kind = .op, .rd = d };
    // SRA, SRI and SLI keep some of what was there.
    if (w & 0x9F800400 == 0x0F000400) {
        return if (w >> 11 & 31 == 2 or w >> 29 & 1 == 1 and (w >> 11 & 31 == 8 or w >> 11 & 31 == 10)) onto else one;
    }
    if (w & 0xBF208C00 == 0x0E000800 or w & 0xBFE0FC00 == 0x0E000000) return joined;
    // EOR3, BCAX and SM3SS1 have four registers.
    if (w & 0xFF808000 == 0xCE000000) {
        return .{ .kind = .op, .rd = d, .a = n, .b = m, .c = vec(w >> 10), .order = .arith };
    }
    // A scalar float instruction may write a general register, and so may one that copies a lane.
    if (w & 0x5E000000 == 0x1E000000 or w & 0x9FE08400 == 0x0E000400) return null;
    // Any other one reads at most what its three fields say. More than it reads is no fault here: `given` is exact.
    if (w & 0x0E000000 == 0x0E000000) return .{ .kind = .op, .rd = d, .a = n, .b = m, .c = d, .order = .arith };
    return null;
}
