//! x86-64 bytes as `regalloc_check.Step`. Written from the architecture's
//! opcode maps, not from `enc.zig`; bytes outside them are refused.
const std = @import("std");
const check = @import("../regalloc_check.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const common = @import("../common.zig");
pub const Mark = check.Mark;
pub const on = check.on;
const Step = check.Step;
const FP = check.FP;
const SP = check.SP;
const NO = check.NO;

/// What a function follows unless it names a convention.
pub const Convention = enum { sysv, win64, strict };

pub const Emitted = struct {
    code: []const u8,
    marks: []const Mark,
    starts: []const usize,
    /// Ends of the `jmp rel32` of each edge; null targets the fuel exit.
    edges: []const Edge,
    /// Start of the shared fuel exit, or the end of the code.
    exit: usize,
    frame: u32,
    alignment: u32,
    framed: bool = true,
    landings: []const common.Landing = &.{},
    vectors: []const u5 = &.{},
    pub const Edge = struct { end: usize, block: ?u32 };
};

fn regs(comptime list: []const u6) u64 {
    comptime var m: u64 = 0;
    inline for (list) |r| m |= @as(u64, 1) << r;
    return m;
}

const RAX = 0;
const RCX = 1;
const RDX = 2;
const RBX = 3;
const RBP = 5;
const RSI = 6;
const RDI = 7;
const vectors_lost = @as(u64, 0xffff_ffff) << FP;
const sysv = check.Abi{
    .args = &.{ RDI, RSI, RDX, RCX, 8, 9 },
    .result = .{ RAX, RDX },
    .volatiles = vectors_lost | regs(&.{ RAX, RCX, RDX, RSI, RDI, 8, 9, 10, 11 }),
    .preserved = regs(&.{ RBX, RBP, 12, 13, 14, 15 }),
    .pinned = regs(&.{15}),
    .thread = regs(&.{RCX}),
    .syscall_args = &.{ RDI, RSI, RDX, 10, 8, 9 },
    .syscall_number = RAX,
    .memchr = .{ RCX, 10, 11 },
    .staged = null,
    .cas = .{ 10, RAX, RCX },
    .frame = RBP,
    .x86 = true,
};

fn convention(kind: Convention) check.Abi {
    var abi = sysv;
    switch (kind) {
        .sysv => {},
        .win64 => {
            abi.args = &.{ RCX, RDX, 8, 9 };
            abi.shared = true;
            abi.shadow = 32;
            const kept = regs(&.{ RSI, RDI }) | @as(u64, 0xffc0) << FP;
            abi.volatiles &= ~kept;
            abi.preserved |= kept;
        },
        .strict => {
            abi.pinned |= regs(&.{14});
            abi.preserved &= ~regs(&.{14});
            abi.staged = .{ RAX, 10, 11 };
            abi.frame = NO;
        },
    }
    return abi;
}

/// Whether a native function can safely allocate r15 as a callee-saved register.
/// Restrict to leaf functions without SFI accesses so callers never overwrite a callee's sandbox base.
pub fn canUseR15(f: *const ssa.Function) bool {
    for (f.insts.items(.op)) |op| switch (op) {
        .sfi_load8, .sfi_load64, .sfi_store8, .sfi_store64, .call, .call_indirect => return false,
        else => {},
    };
    return true;
}

/// Refuses the function when a register or slot does not hold what its
/// reader expects.
pub fn verify(
    a: std.mem.Allocator,
    f: *const ssa.Function,
    kind: Convention,
    locs: []const common.Loc,
    masks: ?[]const u32,
    refs: anytype,
    e: Emitted,
    trace: ?*@import("../../ir/explain.zig").Trace,
) check.Error!void {
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const in = try input(arena.allocator(), f, kind, locs, masks, refs, e);
    const isa = Decoder{ .code = e.code };
    if (@import("builtin").is_test) if (witness) |w| w.see(w, in, isa);
    try check.For(Decoder).prove(arena.allocator(), in, isa);
    if (trace) |t| try @import("../explain.zig").save(t, in, isa, e.code, &.{}, in.patches);
}

pub fn input(
    a: std.mem.Allocator,
    f: *const ssa.Function,
    kind: Convention,
    locs: []const common.Loc,
    masks: ?[]const u32,
    refs: anytype,
    e: Emitted,
) error{OutOfMemory}!check.Input {
    const named = [_]check.Abi{ convention(kind), convention(.sysv), convention(.win64) };
    const framed = e.framed and kind != .strict;
    var abi = named[@backingInt(f.convention)];
    if (kind != .strict and canUseR15(f)) abi.pinned = 0;
    if (!framed) abi.frame = NO;
    const starts = try a.alloc(u32, e.starts.len);
    for (starts, e.starts) |*to, from| to.* = @intCast(from);
    var jumps: std.ArrayListUnmanaged(check.Jump) = .empty;
    for (e.edges) |x| if (x.block) |target| try jumps.append(a, .{ .pos = @intCast(x.end - 5), .target = target });
    const List = std.ArrayListUnmanaged(check.Patch);
    var calls: List = .empty;
    var functions: List = .empty;
    var data: List = .empty;
    var globals: List = .empty;
    var externs: List = .empty;
    var threads: List = .empty;
    // The reference names the displacement, after `e8`, `48 8d 05` or, for an import's slot, `48 8b 05`, except a
    // thread-local's.
    for (refs) |ref| switch (ref) {
        .call => |p| try calls.append(a, .{ .pos = p.word_idx - 1, .value = p.callee }),
        .function => |p| try functions.append(a, .{ .pos = p.word_idx - 3, .rd = RAX, .value = p.target_fn }),
        .data => |p| try data.append(a, .{ .pos = p.word_idx - 3, .rd = RAX, .value = p.rodata_offset }),
        .global => |p| switch (p.target) {
            .global => |offset| try globals.append(a, .{ .pos = p.word_idx - 3, .rd = RAX, .value = offset }),
            .thread => |number| try threads.append(a, .{ .pos = p.word_idx, .rd = RAX, .value = number }),
        },
        .external => |p| try externs.append(a, .{ .pos = p.word_idx - 3, .rd = RAX, .value = p.sym_id }),
    };
    // Realigning SP leaves a gap of unknown size. Any size but zero tells an
    // SP-relative access from an RBP-relative one.
    const gap: u32 = if (e.alignment > 16) 16 else 0;
    const top = e.frame + gap;
    const link: u32 = if (framed) 8 else 0;
    return .{
        .f = f,
        .locs = locs,
        .vectors = e.vectors,
        .marks = e.marks,
        .starts = starts,
        .jumps = jumps.items,
        .landings = e.landings,
        .masks = masks,
        .patches = .{
            .call = calls.items,
            .fn_ptr = functions.items,
            .str_ptr = data.items,
            .global_addr = globals.items,
            .extern_addr = externs.items,
            .thread_addr = threads.items,
        },
        .abi = abi,
        .named = try a.dupe(check.Abi, &named),
        .entry_sp = top + link,
        .incoming = top + link + 8 + abi.shadow,
        .gap = gap,
        .frame = top,
        .body_end = @intCast(e.exit),
        .end = @intCast(e.code.len),
        .sfi = kind == .strict,
    };
}

/// Lets a test plant faults in what the check is about to see.
pub const Witness = struct { see: *const fn (*Witness, check.Input, Decoder) void };
pub threadlocal var witness: ?*Witness = null;

pub const Decoder = struct {
    code: []const u8,

    pub fn decode(self: Decoder, pos: u32) ?Step {
        var r = Reader{ .code = self.code, .at = pos };
        var s = instruction(&r) orelse return null;
        if (r.short) return null;
        s.next = r.at;
        return s;
    }
};

/// Decodes every GPR written by `code`, matching each direct `call rel32` against `refs` (in code order).
/// Indirect calls/jumps, syscalls, unmatched calls, or undecodable bytes saturate to `full_mask`.
pub fn clobberMask(code: []const u8, refs: anytype, full_mask: u32) u32 {
    if (code.len == 0) return full_mask;
    const decoder = Decoder{ .code = code };
    var mask: u32 = 0;
    var returns = false;
    var ref_idx: usize = 0;
    var pos: u32 = 0;
    while (pos < code.len) {
        const s = decoder.decode(pos) orelse return full_mask;
        std.debug.assert(s.next > pos);
        switch (s.kind) {
            .call_reg, .jump_reg, .syscall => return full_mask,
            .call => {
                const disp = pos + 1;
                while (ref_idx < refs.len and (refs[ref_idx] != .call or refs[ref_idx].call.word_idx < disp)) {
                    ref_idx += 1;
                }
                if (ref_idx >= refs.len or refs[ref_idx].call.word_idx != disp) return full_mask;
                ref_idx += 1;
            },
            .ret => returns = true,
            else => {},
        }
        if (s.rd < 16) mask |= @as(u32, 1) << @intCast(s.rd);
        if (s.rd2 < 16) mask |= @as(u32, 1) << @intCast(s.rd2);
        pos = s.next;
    }
    // A caller takes its result from rax (and rdx on SysV), even from a function that never returns.
    if (!returns) mask |= (1 << RAX) | (1 << RDX);
    return mask & full_mask;
}

const Reader = struct {
    code: []const u8,
    at: u32,
    short: bool = false,
    wide: bool = false,
    rex: ?u8 = null,

    fn byte(r: *Reader) u8 {
        if (r.at >= r.code.len) {
            r.short = true;
            return 0;
        }
        defer r.at += 1;
        return r.code[r.at];
    }

    fn int(r: *Reader, comptime T: type) T {
        const n = @sizeOf(T);
        if (r.code.len - r.at < n) {
            r.short = true;
            return 0;
        }
        defer r.at += n;
        return std.mem.readInt(T, r.code[r.at..][0..n], .little);
    }

    fn bit(r: *const Reader, k: u2) u8 {
        return ((r.rex orelse 0) >> k & 1) << 3;
    }

    fn branch(r: *Reader, comptime T: type) i64 {
        const delta: i64 = r.int(T);
        return @as(i64, r.at) + delta;
    }
};

/// Register field, then a register or `[base + index * scale + disp]`.
const Operands = struct {
    reg: u8,
    rm: u8 = NO,
    base: u8 = NO,
    index: u8 = NO,
    scale: u2 = 0,
    disp: i64 = 0,
    rip: bool = false,

    fn load(m: Operands, rd: u8, width: u8) ?Step {
        if (m.rm != NO or m.rip or rd == SP) return null;
        return .{
            .kind = .load,
            .rd = rd,
            .base = m.base,
            .index = m.index,
            .disp = m.disp,
            .width = width,
            .order = if (m.scale != 0) .arith else .none,
        };
    }

    fn store(m: Operands, a: u8, width: u8) ?Step {
        if (m.rm != NO or m.rip) return null;
        return .{
            .kind = .store,
            .a = a,
            .base = m.base,
            .index = m.index,
            .disp = m.disp,
            .width = width,
            .order = if (m.scale != 0) .arith else .none,
        };
    }
};

fn gpr(n: u8) u8 {
    return if (n == 4) SP else n;
}

fn vec(n: u8) u8 {
    return FP + n;
}

fn modrm(r: *Reader) ?Operands {
    const x = r.byte();
    const mod = x >> 6;
    var m = Operands{ .reg = (x >> 3 & 7) | r.bit(2) };
    const low = x & 7;
    if (mod == 3) {
        m.rm = low | r.bit(0);
        return m;
    }
    if (low == 4) {
        const sib = r.byte();
        const scale: u2 = @intCast(sib >> 6);
        const index = (sib >> 3 & 7) | r.bit(1);
        if (index == 4) {
            if (scale != 0) return null;
        } else {
            m.index = index;
            m.scale = scale;
        }
        if (sib & 7 == 5 and mod == 0) return null;
        m.base = gpr((sib & 7) | r.bit(0));
    } else if (low == 5 and mod == 0) {
        m.rip = true;
        m.disp = r.int(i32);
        return m;
    } else m.base = gpr(low | r.bit(0));
    if (mod == 1) m.disp = r.int(i8);
    if (mod == 2) m.disp = r.int(i32);
    return m;
}

const Prefix = enum { none, op16, f2, f3 };

fn instruction(r: *Reader) ?Step {
    var prefix: Prefix = .none;
    var lock = false;
    var op = r.byte();
    while (true) : (op = r.byte()) switch (op) {
        0x66 => prefix = .op16,
        0xf2 => prefix = .f2,
        0xf3 => prefix = .f3,
        0xf0 => lock = true,
        else => break,
    };
    if (op & 0xf0 == 0x40) {
        r.rex = op;
        r.wide = op & 8 != 0;
        op = r.byte();
    }
    if (op == 0x0f) return extended(r, prefix, lock);
    // `pause`.
    if (op == 0x90 and prefix == .f3) return .{ .kind = .nop };
    if (lock or prefix == .f2 or prefix == .f3) return null;
    const width: u8 = if (r.wide) 8 else if (prefix == .op16) 2 else 4;
    const low = (op & 7) | r.bit(0);
    switch (op) {
        0x50...0x57 => return .{ .kind = .push, .a = low },
        0x58...0x5f => return .{ .kind = .pop, .rd = low },
        0x90, 0xcc => return .{ .kind = .nop },
        0xc3 => return .{ .kind = .ret },
        0x99 => return if (r.wide) .{ .kind = .op, .rd = RDX, .a = RAX } else null,
        0xb8...0xbf => return .{ .kind = .imm, .rd = low, .imm = if (r.wide) r.int(u64) else r.int(u32) },
        0xeb => return .{ .kind = .jump, .target = r.branch(i8) },
        0xe9 => return .{ .kind = .jump, .target = r.branch(i32) },
        0xe8 => return .{ .kind = .call, .target = r.branch(i32) },
        0x70...0x7f => return .{ .kind = .cond, .flags_in = true, .target = r.branch(i8) },
        0xc4 => return if (prefix != .none or r.rex != null) null else decodeVex(r),
        0x01,
        0x29,
        0x21,
        0x09,
        0x31,
        0x39,
        0x85,
        0x20,
        0x08,
        0x38,
        0x89,
        0x88,
        0x8b,
        0x8a,
        0x8d,
        0x69,
        0x6b,
        0x81,
        0x83,
        0xc1,
        0xd3,
        0xf7,
        0xff,
        0x86,
        0x87,
        => {},
        else => return null,
    }
    const m = modrm(r) orelse return null;
    const reg = gpr(m.reg);
    const rm = if (m.rm == NO) NO else gpr(m.rm);
    switch (op) {
        0x89 => {
            if (rm == NO) return m.store(reg, width);
            if (width == 4) return .{ .kind = .mask, .rd = rm, .a = reg, .keep = 0xffff_ffff };
            if (width != 8) return null;
            return if (rm == SP) .{ .kind = .sp_set, .a = reg } else .{ .kind = .move, .rd = rm, .a = reg };
        },
        0x88 => return m.store(reg, 1),
        0x8b => return if (m.rip)
            (if (width == 8 and reg != SP) .{ .kind = .op, .rd = reg } else null)
        else
            m.load(reg, if (width == 2) return null else width),
        0x8a => {
            // Only the low byte changes, so the old register is an input.
            var s = m.load(reg, 1) orelse return null;
            s.c = reg;
            return s;
        },
        0x8d => {
            if (!r.wide or reg == SP) return null;
            if (m.rip) return .{ .kind = .op, .rd = reg };
            if (m.base == NO) return null;
            if (m.index != NO) {
                return .{
                    .kind = .op,
                    .rd = reg,
                    .a = m.base,
                    .b = m.index,
                    .order = if (m.scale != 0) .arith else .none,
                };
            }
            return .{ .kind = .add, .rd = reg, .a = m.base, .disp = m.disp };
        },
        0x38 => {
            var s = m.load(NO, 1) orelse return null;
            s.c = reg;
            s.flags_out = true;
            return s;
        },
        0x86, 0x87 => {
            var s = m.store(reg, if (op == 0x86) 1 else width) orelse return null;
            s.rd = reg;
            return s;
        },
        else => {},
    }
    if (rm == NO) return null;
    if (rm == SP) {
        if ((op != 0x81 and op != 0x83) or !r.wide) return null;
        const v: i64 = if (op == 0x83) r.int(i8) else r.int(i32);
        return switch (m.reg) {
            0 => .{ .kind = .sp_set, .a = SP, .disp = v },
            5 => .{ .kind = .sp_set, .a = SP, .disp = -v },
            4 => .{ .kind = .sp_align, .disp = v },
            else => null,
        };
    }
    switch (op) {
        0x01, 0x21, 0x09 => return .{ .kind = .op, .rd = rm, .a = rm, .b = reg, .flags_out = true },
        0x29 => return .{ .kind = .op, .rd = rm, .a = rm, .b = reg, .order = .arith, .flags_out = true },
        0x31 => {
            if (rm == reg) return .{ .kind = .imm, .rd = rm, .imm = 0, .flags_out = true };
            return .{ .kind = .op, .rd = rm, .a = rm, .b = reg, .flags_out = true };
        },
        0x39 => return .{ .kind = .op, .a = rm, .b = reg, .order = .compare, .flags_out = true },
        0x85 => return .{ .kind = .op, .a = rm, .b = reg, .flags_out = true },
        0x20, 0x08 => {
            const to = low8(r, m.rm);
            return .{ .kind = .op, .rd = to, .a = to, .b = low8(r, m.reg), .flags_out = true };
        },
        0x69, 0x6b => {
            if (!r.wide or reg == SP) return null;
            _ = if (op == 0x6b) @as(i64, r.int(i8)) else r.int(i32);
            return .{ .kind = .op, .rd = reg, .b = rm, .order = .arith, .flags_out = true };
        },
        0x81, 0x83 => {
            if (!r.wide) return null;
            const v: i64 = if (op == 0x83) r.int(i8) else r.int(i32);
            return switch (m.reg & 7) {
                0 => .{ .kind = .add, .rd = rm, .a = rm, .disp = v, .flags_out = true },
                5 => .{ .kind = .add, .rd = rm, .a = rm, .disp = -v, .flags_out = true },
                1, 4, 6 => .{ .kind = .op, .rd = rm, .a = rm, .flags_out = true },
                7 => .{ .kind = .op, .a = rm, .flags_out = true },
                else => null,
            };
        },
        0xc1, 0xd3 => {
            const kind = m.reg & 7;
            if (kind != 1 and (!r.wide or kind != 4 and kind != 5 and kind != 7)) return null;
            if (op == 0xd3) return .{ .kind = .op, .rd = rm, .a = rm, .b = RCX, .order = .arith, .flags_out = true };
            _ = r.byte();
            return .{ .kind = .op, .rd = rm, .a = rm, .flags_out = true };
        },
        0xf7 => {
            if (!r.wide) return null;
            return switch (m.reg & 7) {
                3 => .{ .kind = .op, .rd = rm, .a = rm, .flags_out = true },
                4, 5 => .{ .kind = .op, .rd = RAX, .rd2 = RDX, .a = RAX, .b = rm, .flags_out = true },
                6, 7 => .{
                    .kind = .op,
                    .rd = RAX,
                    .rd2 = RDX,
                    .a = RAX,
                    .b = rm,
                    .c = RDX,
                    .order = .arith,
                    .flags_out = true,
                },
                else => null,
            };
        },
        0xff => return switch (m.reg & 7) {
            2 => .{ .kind = .call_reg, .a = rm },
            4 => .{ .kind = .jump_reg, .a = rm },
            else => null,
        },
        else => return null,
    }
}

/// Without REX, byte registers 4..7 are the second bytes of 0..3.
fn low8(r: *const Reader, n: u8) u8 {
    return if (r.rex == null and n >= 4) n - 4 else n;
}

fn extended(r: *Reader, prefix: Prefix, lock: bool) ?Step {
    const op = r.byte();
    if (lock) {
        const m = modrm(r) orelse return null;
        const width: u8 = if (op & 1 == 0) 1 else if (r.wide) 8 else if (prefix == .op16) 2 else 4;
        switch (op) {
            0xc0, 0xc1 => {
                var s = m.store(gpr(m.reg), width) orelse return null;
                s.rd = s.a;
                s.flags_out = true;
                return s;
            },
            0xb0, 0xb1 => {
                var s = m.store(gpr(m.reg), width) orelse return null;
                s.c = RAX;
                s.rd = RAX;
                s.flags_out = true;
                return s;
            },
            // cmpxchg16b compares RDX:RAX and stores RCX:RBX.
            0xc7 => {
                if (!r.wide or m.reg != 1) return null;
                var s = m.store(RBX, 8) orelse return null;
                s.b = RCX;
                s.shared = true;
                s.c = RAX;
                s.rd = RAX;
                s.rd2 = RDX;
                s.flags_out = true;
                return s;
            },
            else => return null,
        }
    }
    switch (op) {
        0x05 => return .{ .kind = .syscall },
        0x0b => return .{ .kind = .trap },
        0xae => return if (prefix == .none) switch (r.byte()) {
            0xe8, 0xf0, 0xf8 => .{ .kind = .nop },
            else => null,
        } else null,
        0x80...0x8f => return .{ .kind = .cond, .flags_in = true, .target = r.branch(i32) },
        // BSWAP of RAX, the only one that is written.
        0xc8 => return if (prefix == .none and r.bit(0) == 0) .{ .kind = .op, .rd = RAX, .a = RAX } else null,
        // 3-byte 66 0F 38 opcodes (SSSE3 pshufb, SSE4.1 pmulld).
        0x38 => {
            if (prefix != .op16) return null;
            const op3 = r.byte();
            const m3 = modrm(r) orelse return null;
            if (m3.rm == NO) return null;
            const d3 = vec(m3.reg);
            const n3 = vec(m3.rm);
            return switch (op3) {
                0x00 => .{ .kind = .op, .rd = d3, .a = d3, .b = n3, .order = .arith },
                0x40 => .{ .kind = .op, .rd = d3, .a = d3, .b = n3 },
                else => null,
            };
        },
        else => {},
    }
    const m = modrm(r) orelse return null;
    if (prefix == .none or op == 0xb6 or op == 0xb7) switch (op) {
        0x40...0x4f => return if (m.rm == NO or gpr(m.reg) == SP)
            null
        else
            .{ .kind = .op, .rd = gpr(m.reg), .a = gpr(m.rm), .b = gpr(m.reg), .order = .choose, .flags_in = true },
        0x90...0x9f => {
            if (m.rm == NO) return null;
            const to = low8(r, m.rm);
            return .{ .kind = .op, .rd = to, .a = to, .flags_in = true };
        },
        0xaf => return if (m.rm == NO or gpr(m.reg) == SP)
            null
        else
            .{ .kind = .op, .rd = gpr(m.reg), .a = gpr(m.reg), .b = gpr(m.rm), .flags_out = true },
        0xb6, 0xb7 => {
            const byte = op == 0xb6;
            if (m.rm == NO) return m.load(gpr(m.reg), if (byte) 1 else 2);
            return .{
                .kind = .mask,
                .rd = gpr(m.reg),
                .a = if (byte) low8(r, m.rm) else gpr(m.rm),
                .keep = if (byte) 0xff else 0xffff,
            };
        },
        0xbf => return if (m.rm == NO) null else .{ .kind = .op, .rd = gpr(m.reg), .a = gpr(m.rm) },
        0xba => {
            if (m.rm == NO or m.reg & 7 != 5) return null;
            _ = r.byte();
            return .{ .kind = .op, .rd = gpr(m.rm), .a = gpr(m.rm), .flags_out = true };
        },
        // BSF and BSR.
        0xbc, 0xbd => return if (m.rm == NO)
            null
        else
            .{ .kind = .op, .rd = gpr(m.reg), .a = gpr(m.rm), .flags_out = true },
        0x10 => return m.load(vec(m.reg), 16),
        0x11 => return m.store(vec(m.reg), 16),
        0x28 => return if (m.rm == NO) null else .{ .kind = .move, .rd = vec(m.reg), .a = vec(m.rm) },
        0x2e => return comparison(m),
        0x57, 0x58, 0x59, 0x5c, 0x5e, 0xc6 => {},
        else => return null,
    };
    const d = vec(m.reg);
    if (prefix == .f2) switch (op) {
        0x10 => return m.load(d, 8),
        0x11 => return m.store(d, 8),
        else => {},
    };
    if (prefix == .f3) switch (op) {
        0x10 => return m.load(d, 4),
        0x11 => return m.store(d, 4),
        0x6f => return m.load(d, 16),
        0x7f => return m.store(d, 16),
        // POPCNT, TZCNT, LZCNT.
        0xb8, 0xbc, 0xbd => return if (m.rm == NO)
            null
        else
            .{ .kind = .op, .rd = gpr(m.reg), .a = gpr(m.rm), .flags_out = true },
        else => {},
    };
    if (m.rm == NO) return null;
    const n = vec(m.rm);
    const one = Step{ .kind = .op, .rd = d, .a = n };
    const two = Step{ .kind = .op, .rd = d, .a = d, .b = n };
    switch (op) {
        0x57 => if (prefix == .none or prefix == .op16) return two,
        0x58, 0x59 => return two,
        0x5c, 0x5e => {
            var s = two;
            s.order = .arith;
            return s;
        },
        0xc6 => if (prefix == .none) {
            _ = r.byte();
            var s = two;
            s.order = .arith;
            return s;
        },
        else => {},
    }
    if (prefix == .op16) switch (op) {
        0x2e => return comparison(m),
        0x6e => return .{ .kind = .move, .rd = d, .a = gpr(m.rm), .width = if (r.wide) 8 else 4 },
        0x7e => return .{ .kind = .move, .rd = gpr(m.rm), .a = d, .width = if (r.wide) 8 else 4 },
        0x6f => return .{ .kind = .move, .rd = d, .a = n },
        0x70 => {
            var s = one;
            s.upper = r.byte() == 0xee;
            return s;
        },
        0x71, 0x72, 0x73 => {
            const ext = m.reg & 7;
            const valid = ext == 2 or ext == 6 or (ext == 4 and op != 0x73) or ((ext == 3 or ext == 7) and op == 0x73);
            if (!valid) return null;
            const count = r.byte();
            // PSRLDQ by 8 bytes.
            return .{ .kind = .op, .rd = n, .a = n, .upper = op == 0x73 and ext == 3 and count == 8 };
        },
        0xd7 => return .{ .kind = .op, .rd = gpr(m.reg), .a = n },
        0xef => return if (m.reg == m.rm) .{ .kind = .imm, .rd = d, .imm = 0 } else two,
        0x74...0x76, 0xd4, 0xd5, 0xda, 0xdb, 0xdc, 0xdd, 0xde, 0xeb, 0xec, 0xed, 0xf4, 0xf6, 0xfc...0xfe => return two,
        0x60...0x62, 0x64...0x6b, 0x6c, 0x6d, 0xd8, 0xd9, 0xdf, 0xe8, 0xe9, 0xf8...0xfb => {
            var s = two;
            s.order = .arith;
            s.joins = op == 0x6c;
            return s;
        },
        else => return null,
    };
    return switch (op) {
        0x2a => .{ .kind = .op, .rd = d, .a = gpr(m.rm) },
        0x2c => .{ .kind = .op, .rd = gpr(m.reg), .a = n },
        0x51, 0x5a => one,
        0x5f => two,
        else => null,
    };
}

/// 3-byte 128-bit VEX (L=0): FMA3 `vfmadd213pd`, VEX loads/stores/moves, 3-op vector ALU, shifts, and AVX2 variable
/// shifts.
fn decodeVex(r: *Reader) ?Step {
    const x = r.byte();
    const y = r.byte();
    // Require X'=1 (no SIB index) and L=0 (128-bit XMM).
    if (x & 0x40 == 0 or y & 4 != 0) return null;
    const map = x & 0x1f;
    const pp = y & 3;
    const w = y >> 7 & 1;
    const vvvv: u8 = ~y >> 3 & 15;
    const r_bit: u8 = (~x >> 7 & 1) << 3;
    const b_bit: u8 = (~x >> 5 & 1) << 3;
    // Provide R/B extension bits to `modrm()` for memory bases (`vmovdqu`).
    r.rex = ((r_bit >> 3) << 2) | (b_bit >> 3);
    const op = r.byte();
    const m = modrm(r) orelse return null;
    if (map == 1 and pp == 2 and w == 0 and vvvv == 0) {
        if (op == 0x6f) return m.load(vec(m.reg), 16);
        if (op == 0x7f) return m.store(vec(m.reg), 16);
    }
    if (m.rm == NO) return null;
    const reg_x = vec(m.reg);
    const rm_x = vec(m.rm);
    const vvvv_x = vec(vvvv);
    if (map == 2 and pp == 1) {
        if (op == 0xa8 and w == 1) {
            return .{ .kind = .op, .rd = reg_x, .a = reg_x, .b = vvvv_x, .c = rm_x };
        }
        return switch (op) {
            0x00 => if (w == 0) .{ .kind = .op, .rd = reg_x, .a = vvvv_x, .b = rm_x, .order = .arith } else null,
            0x40 => if (w == 0) .{ .kind = .op, .rd = reg_x, .a = vvvv_x, .b = rm_x } else null,
            0x45, 0x47 => .{ .kind = .op, .rd = reg_x, .a = vvvv_x, .b = rm_x, .order = .arith },
            0x46 => if (w == 0) .{ .kind = .op, .rd = reg_x, .a = vvvv_x, .b = rm_x, .order = .arith } else null,
            else => null,
        };
    }
    if (map != 1) return null;
    if (pp == 1 and vvvv == 0) switch (op) {
        0x6e => return .{ .kind = .move, .rd = reg_x, .a = gpr(m.rm) },
        0x7e => return .{ .kind = .move, .rd = gpr(m.rm), .a = reg_x },
        0x6f => if (w == 0) return .{ .kind = .move, .rd = reg_x, .a = rm_x },
        0x70 => if (w == 0) return .{ .kind = .op, .rd = reg_x, .a = rm_x, .upper = r.byte() == 0xee },
        0xd7 => if (w == 0) return .{ .kind = .op, .rd = gpr(m.reg), .a = rm_x },
        else => {},
    };
    if (w != 0) return null;
    if (pp == 0 or pp == 1 or pp == 3) switch (op) {
        0x58, 0x59 => return .{ .kind = .op, .rd = reg_x, .a = vvvv_x, .b = rm_x },
        0x5c, 0x5e => return .{ .kind = .op, .rd = reg_x, .a = vvvv_x, .b = rm_x, .order = .arith },
        0xc6 => if (pp == 0) {
            _ = r.byte();
            return .{ .kind = .op, .rd = reg_x, .a = vvvv_x, .b = rm_x, .order = .arith };
        },
        else => {},
    };
    if (pp != 1) return null;
    return switch (op) {
        0x71, 0x72, 0x73 => blk: {
            const ext = m.reg & 7;
            const valid = ext == 2 or ext == 6 or (ext == 4 and op != 0x73) or ((ext == 3 or ext == 7) and op == 0x73);
            if (!valid) break :blk null;
            const count = r.byte();
            break :blk .{
                .kind = .op,
                .rd = vvvv_x,
                .a = rm_x,
                .upper = op == 0x73 and ext == 3 and count == 8,
            };
        },
        0xef => if (vvvv == m.rm) .{ .kind = .imm, .rd = reg_x, .imm = 0 } else .{
            .kind = .op,
            .rd = reg_x,
            .a = vvvv_x,
            .b = rm_x,
        },
        0x74...0x76, 0xd4, 0xd5, 0xda, 0xdb, 0xdc, 0xdd, 0xde, 0xeb, 0xec, 0xed, 0xf4, 0xf6, 0xfc...0xfe => .{
            .kind = .op,
            .rd = reg_x,
            .a = vvvv_x,
            .b = rm_x,
        },
        0x60...0x62, 0x64...0x6b, 0x6c, 0x6d, 0xd8, 0xd9, 0xdf, 0xe8, 0xe9, 0xf8...0xfb => .{
            .kind = .op,
            .rd = reg_x,
            .a = vvvv_x,
            .b = rm_x,
            .order = .arith,
            .joins = op == 0x6c,
        },
        else => null,
    };
}

fn comparison(m: Operands) ?Step {
    if (m.rm == NO) return null;
    return .{ .kind = .op, .a = vec(m.reg), .b = vec(m.rm), .order = .compare, .flags_out = true };
}

test "x86_64 decoder rejects malformed VEX prefixes and reserved fields" {
    const t = std.testing;
    // 66 or REX before C4 (#UD), L=1 (256-bit), and non-zero vvvv on unary vmovdqa must all fail to decode.
    for ([_][]const u8{
        "\x66\xc4\xe1\x59\xfe\xf5",
        "\x48\xc4\xe1\x59\xfe\xf5",
        "\xc4\xe1\x5d\xfe\xf5", // L=1
        "\xc4\xe1\x71\x6f\xc1", // vmovdqa with vvvv != 0
    }) |bad| {
        const d: Decoder = .{ .code = bad };
        try t.expectEqual(@as(?Step, null), d.decode(0));
    }
}
