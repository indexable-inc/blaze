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
const K0 = check.K0;
const SP = check.SP;
const NO = check.NO;
const math = std.math;
const mem = std.mem;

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
    allow_nonleaf_r15: bool = false,
    landings: []const common.Landing = &.{},
    vectors: []const u5 = &.{},
    shrink_wrap: ?check.Input.ShrinkWrap = null,
    jump_tables: []const check.Input.JumpTable = &.{},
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

/// Whether `f` contains any indexed sandbox (`sfi_*`) accesses, which read `r15` as the sandbox base.
pub fn hasSfiOps(f: *const ssa.Function) bool {
    for (f.insts.items(.op)) |op| switch (op) {
        .sfi_load8, .sfi_load64, .sfi_store8, .sfi_store64 => return true,
        else => {},
    };
    return false;
}

/// Whether any function in `m` uses indexed sandbox (`sfi_*`) accesses.
pub fn moduleHasSfi(m: *const ssa.Module) bool {
    for (m.functions.items) |*f| {
        if (hasSfiOps(f)) return true;
    }
    return false;
}

/// Whether a native function can safely allocate `r15` as a callee-saved register.
/// When `allow_nonleaf` is false (standalone compilation or a module containing SFI ops),
/// restrict to leaf functions so callers never overwrite a callee's sandbox base.
pub fn canUseR15(f: *const ssa.Function, allow_nonleaf: bool) bool {
    for (f.insts.items(.op)) |op| switch (op) {
        .sfi_load8, .sfi_load64, .sfi_store8, .sfi_store64 => return false,
        .call, .call_indirect => if (!allow_nonleaf) return false,
        else => {},
    };
    return true;
}

/// Whether a native function omits the frame pointer (`!c.has_fp` and `push_saves`) and can allocate rbp.
pub fn canUseRbp(f: *const ssa.Function) bool {
    const aux = f.insts.items(.aux);
    const rhs = f.insts.items(.rhs);
    for (f.insts.items(.op), 0..) |op, i| switch (op) {
        .call, .call_indirect, .unwind, .caught, .argument_area, .thread_addr => return false,
        .stack_alloc => if (aux[i] != ssa.NONE or rhs[i] > 16) return false,
        .syscall => if (ssa.VectorOp.decode(aux[i]) == null and aux[i] != ssa.SMULH) return false,
        else => {},
    };
    return true;
}

fn vectorUsesRcx(aux: u32) bool {
    const vop = ssa.VectorOp.decode(aux) orelse return false;
    return switch (vop) {
        .cas128, .tbl, .vshl_u64x2, .vshr_u64x2, .vshr_i64x2 => true,
        else => false,
    };
}

fn vectorUsesRdx(aux: u32) bool {
    const vop = ssa.VectorOp.decode(aux) orelse return false;
    return vop == .cas128 or vop == .tbl;
}

/// Whether no non-call instruction in `f` implicitly writes `rcx`
/// (variable shifts without BMI2, variable rotates, CAS/bit-RMW, memchr, TLS, syscall).
pub fn canUseRcx(f: *const ssa.Function, bmi2: bool) bool {
    const ops = f.insts.items(.op);
    const tys = f.insts.items(.ty);
    const lhs = f.insts.items(.lhs);
    const rhs = f.insts.items(.rhs);
    const aux = f.insts.items(.aux);
    for (ops, 0..) |op, i| switch (op) {
        .shl, .lsr, .asr => if (ops[rhs[i]] != .const_u64) {
            // BMI2 `shlx`/`shrx`/`sarx` avoid `rcx` except on `.u16` shifts or `.u16`-input `asr`.
            if (!bmi2 or tys[i] == .u16 or (op == .asr and tys[lhs[i]] == .u16)) return false;
        },
        .ror, .ror32 => if (ops[rhs[i]] != .const_u64) return false,
        .atomic_cas, .atomic_rmw_and, .atomic_rmw_or, .atomic_rmw_xor, .memchr, .thread_addr => return false,
        .syscall => if (ssa.VectorOp.decode(aux[i]) != null) {
            if (vectorUsesRcx(aux[i])) return false;
        } else if (aux[i] != ssa.SMULH) return false,
        .vector => if (vectorUsesRcx(aux[i])) return false,
        else => {},
    };
    return true;
}

/// Whether no non-call instruction in `f` implicitly writes `rdx` (div/rem, wide mul, memchr, cas128, tbl, syscall).
pub fn canUseRdx(f: *const ssa.Function) bool {
    const aux = f.insts.items(.aux);
    for (f.insts.items(.op), 0..) |op, i| switch (op) {
        .udiv, .urem, .sdiv, .umulh, .smulh, .memchr => return false,
        .syscall => if (ssa.VectorOp.decode(aux[i]) != null) {
            if (vectorUsesRdx(aux[i])) return false;
        } else return false,
        .vector => if (vectorUsesRdx(aux[i])) return false,
        else => {},
    };
    return true;
}

/// Refuses the function when a register or slot does not hold what its
/// reader expects.
pub fn verify(
    a: mem.Allocator,
    f: *const ssa.Function,
    kind: Convention,
    locs: []const common.Loc,
    masks: ?[]const u32,
    fp_masks: ?[]const u16,
    refs: anytype,
    e: Emitted,
    trace: ?*@import("../../ir/explain.zig").Trace,
) check.Error!void {
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const in = try input(arena.allocator(), f, kind, locs, masks, fp_masks, refs, e);
    const isa = Decoder{ .code = e.code };
    if (@import("builtin").is_test) if (witness) |w| w.see(w, in, isa);
    try check.For(Decoder).prove(arena.allocator(), in, isa);
    if (trace) |t| {
        const exec_code = if (in.jump_tables.len != 0) e.code[0..e.exit] else e.code;
        var explain_in = in;
        if (in.jump_tables.len != 0) explain_in.end = explain_in.body_end;
        try @import("../explain.zig").save(t, explain_in, Decoder{ .code = exec_code }, exec_code, &.{}, in.patches);
    }
}

/// Validates an x86-64 RIP-relative address patch (`48/4c 8d/8b /r disp32`) against `code`
/// and returns its instruction start offset, or `maxInt(u32)` so `regalloc_check` rejects it.
fn ripPatchPos(code: []const u8, word_idx: u32, rd: u5, expected_op: u8) u32 {
    if (word_idx < 3 or word_idx > code.len or code.len - word_idx < 4) return math.maxInt(u32);
    const start = word_idx - 3;
    const b = code[start..][0..3];
    if ((b[0] & 0xfb) != 0x48 or b[1] != expected_op or (b[2] & 0xc7) != 0x05) return math.maxInt(u32);
    const enc_rd: u5 = @intCast(((b[0] >> 2 & 1) << 3) | (b[2] >> 3 & 7));
    if (enc_rd == 4 or enc_rd != rd) return math.maxInt(u32);
    return start;
}

/// Validates an x86-64 `extern_addr` patch: either RIP-relative `call/jmp [rip + disp32]`
/// (`FF 15/25 disp32`, `rd == 0`) or `mov rd, [rip + disp32]` (`48/4c 8b /r disp32`).
fn externPatchPos(code: []const u8, word_idx: u32, rd: u5) u32 {
    if (word_idx >= 2 and word_idx <= code.len and code.len - word_idx >= 4) {
        const start = word_idx - 2;
        if (code[start] == 0xff and (code[start + 1] == 0x15 or code[start + 1] == 0x25)) {
            return if (rd == 0) start else math.maxInt(u32);
        }
    }
    return ripPatchPos(code, word_idx, rd, 0x8b);
}

pub fn input(
    a: mem.Allocator,
    f: *const ssa.Function,
    kind: Convention,
    locs: []const common.Loc,
    masks: ?[]const u32,
    fp_masks: ?[]const u16,
    refs: anytype,
    e: Emitted,
) error{OutOfMemory}!check.Input {
    const named = [_]check.Abi{ convention(kind), convention(.sysv), convention(.win64) };
    const framed = e.framed and kind != .strict;
    var abi = named[@backingInt(f.convention)];
    if (!framed) abi.frame = NO;
    if (kind != .strict and canUseR15(f, e.allow_nonleaf_r15)) abi.pinned = 0;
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
    // Each RIP-relative reference names the trailing disp32 of `48/4c 8d /r` (or `48/4c 8b /r` for an import's slot),
    // except a thread-local's NOP site. Validate the bytes and recorded `rd` here, and pass `.rd = NO` so the decoded
    // instruction performs the sole register write and relocation metadata cannot conceal a mismatched destination.
    for (refs) |ref| switch (ref) {
        .call => |p| try calls.append(a, .{
            .pos = if (p.word_idx >= 1 and p.word_idx <= e.code.len and e.code.len - p.word_idx >= 4)
                p.word_idx - 1
            else
                math.maxInt(u32),
            .value = p.callee,
        }),
        .function => |p| try functions.append(a, .{
            .pos = ripPatchPos(e.code, p.word_idx, p.rd, 0x8d),
            .rd = NO,
            .value = p.target_fn,
        }),
        .data => |p| try data.append(a, .{
            .pos = ripPatchPos(e.code, p.word_idx, p.rd, 0x8d),
            .rd = NO,
            .value = p.rodata_offset,
        }),
        .global => |p| switch (p.target) {
            .global => |offset| try globals.append(a, .{
                .pos = ripPatchPos(e.code, p.word_idx, p.rd, 0x8d),
                .rd = NO,
                .value = offset,
            }),
            .thread => |number| try threads.append(a, .{
                .pos = if (p.rd == RAX) p.word_idx else math.maxInt(u32),
                .rd = RAX,
                .value = number,
            }),
        },
        .external => |p| try externs.append(a, .{
            .pos = externPatchPos(e.code, p.word_idx, p.rd),
            .rd = NO,
            .value = p.sym_id,
        }),
    };
    // Validate every jump table's normalization, optional unsigned bounds guard, 4-instruction dispatch
    // sequence (`sub idx, min_val`, `cmp idx, span`, `ja default`, `lea base, [rip+disp]`,
    // `movsxd off, dword [base + idx*4]`, `add base, off`, `jmp base`), and every `i32` target offset
    // against `e.code`. Any mismatch sets `table_pos = maxInt(u32)` so `regalloc_check` rejects the function.
    const checked_tables = try a.alloc(check.Input.JumpTable, e.jump_tables.len);
    const dec = Decoder{ .code = e.code[0..e.exit] };
    for (e.jump_tables, checked_tables) |jt, *out_jt| {
        out_jt.* = jt;
        const validated_idx: ?u8 = blk: {
            if (jt.targets.len == 0 or jt.targets.len > 256) break :blk null;
            if (jt.exhaustive) {
                if (jt.min_val != 0 or jt.norm_pos != jt.lea_pos or jt.cmp_pos != jt.lea_pos) break :blk null;
            } else if (jt.norm_pos > jt.cmp_pos or jt.cmp_pos >= jt.lea_pos) break :blk null;

            if (jt.lea_pos + 7 > e.exit or jt.table_pos < e.exit or jt.table_pos % 4 != 0) break :blk null;
            const table_bytes = math.mul(usize, jt.targets.len, 4) catch break :blk null;
            if (jt.table_pos > e.code.len or e.code.len - jt.table_pos < table_bytes) break :blk null;
            // 1. `lea base, [rip + disp32]` pointing exactly to `jt.table_pos`.
            const b = e.code[jt.lea_pos..][0..7];
            if ((b[0] & 0xfb) != 0x48 or b[1] != 0x8d or (b[2] & 0xc7) != 0x05) break :blk null;
            const base_reg: u8 = ((b[0] >> 2 & 1) << 3) | (b[2] >> 3 & 7);
            if (base_reg == 4) break :blk null;
            const disp = mem.readInt(i32, b[3..7], .little);
            if (@as(i64, jt.lea_pos) + 7 + disp != jt.table_pos) break :blk null;
            // 2. `movsxd off, dword [base + idx*4]` (opcode 0x63, REX.W=1, SIB scale=2 (x4), disp=0).
            const load_pos = jt.lea_pos + 7;
            const s_load = dec.decode(load_pos) orelse break :blk null;
            if (s_load.kind != .load or
                !s_load.signed or
                s_load.width != 4 or
                s_load.base != base_reg or
                s_load.index == NO or
                s_load.index == base_reg or
                s_load.rd == NO or
                s_load.rd == base_reg or
                s_load.disp != 0) break :blk null;
            // Verify SIB scale bits == 0b10 (x4) directly on the encoded bytes (`REX 63 ModRM SIB`).
            const lb = e.code[load_pos..s_load.next];
            if (lb.len < 4 or (lb[0] & 0xf8) != 0x48 or lb[1] != 0x63 or (lb[2] & 7) != 4 or (lb[3] >> 6) != 2) {
                break :blk null;
            }
            const idx_reg = s_load.index;
            const off_reg = s_load.rd;
            // 3. `add base, off` (`4x 01/03 ModRM`).
            const s_add = dec.decode(s_load.next) orelse break :blk null;
            const ab = e.code[s_load.next..s_add.next];
            if (s_add.kind != .op or
                ab.len < 3 or
                (ab[0] & 0xf8) != 0x48 or
                (ab[1] != 0x01 and ab[1] != 0x03) or
                s_add.rd != base_reg or
                !((s_add.a == base_reg and s_add.b == off_reg) or (s_add.a == off_reg and s_add.b == base_reg)))
            {
                break :blk null;
            }
            // 4. `jmp base` at `jt.jmp_pos`.
            if (s_add.next != jt.jmp_pos) break :blk null;
            const s_jmp = dec.decode(jt.jmp_pos) orelse break :blk null;
            if (s_jmp.kind != .jump_reg or s_jmp.a != base_reg) break :blk null;
            // 5. Normalization (`jt.norm_pos .. jt.cmp_pos`) computes `idx_reg -% jt.min_val`.
            if (jt.min_val == 0) {
                if (jt.norm_pos != jt.cmp_pos) break :blk null;
            } else if (math.cast(i32, @as(i64, @bitCast(jt.min_val)))) |imm_min| {
                const sb = e.code[jt.norm_pos..jt.cmp_pos];
                if (sb.len < 4 or (sb[0] & 0xfe) != 0x48 or (sb[2] & 0xf8) != 0xe8) break :blk null;
                if ((((sb[0] & 1) << 3) | (sb[2] & 7)) != idx_reg) break :blk null;
                if (sb[1] == 0x83) {
                    if (sb.len != 4 or @as(i32, @as(i8, @bitCast(sb[3]))) != imm_min) break :blk null;
                } else if (sb[1] == 0x81) {
                    if (sb.len != 7 or mem.readInt(i32, sb[3..7], .little) != imm_min) break :blk null;
                } else {
                    break :blk null;
                }
            } else {
                const nb = e.code[jt.norm_pos..jt.cmp_pos];
                if (nb.len != 13) break :blk null;
                if ((nb[0] & 0xfe) != 0x48 or (nb[1] & 0xf8) != 0xb8) break :blk null;
                const tmp_reg: u8 = ((nb[0] & 1) << 3) | (nb[1] & 7);
                if (tmp_reg == idx_reg or mem.readInt(u64, nb[2..10], .little) != jt.min_val) break :blk null;
                const sb = nb[10..13];
                if ((sb[0] & 0xfa) != 0x48 or sb[1] != 0x29 or (sb[2] & 0xc0) != 0xc0) break :blk null;
                const sub_src: u8 = ((sb[0] >> 2 & 1) << 3) | (sb[2] >> 3 & 7);
                const sub_dst: u8 = ((sb[0] & 1) << 3) | (sb[2] & 7);
                if (sub_src != tmp_reg or sub_dst != idx_reg) break :blk null;
            }
            // 6. Unsigned bounds check (`cmp idx_reg, span; ja out_of_range`) immediately before `jt.lea_pos`
            //    for non-exhaustive tables. Exhaustive tables prove `0 <= scrutinee < targets.len` in
            //    `regalloc_check.validateJumpTables`.
            if (!jt.exhaustive) {
                const s_cmp = dec.decode(jt.cmp_pos) orelse break :blk null;
                const cb = e.code[jt.cmp_pos..s_cmp.next];
                if (cb.len < 4 or (cb[0] & 0xfe) != 0x48 or (cb[2] & 0xf8) != 0xf8) break :blk null;
                if ((((cb[0] & 1) << 3) | (cb[2] & 7)) != idx_reg) break :blk null;
                const span: i32 = @intCast(jt.targets.len - 1);
                if (cb[1] == 0x83) {
                    if (cb.len != 4 or @as(i32, @as(i8, @bitCast(cb[3]))) != span) break :blk null;
                } else if (cb[1] == 0x81) {
                    if (cb.len != 7 or mem.readInt(i32, cb[3..7], .little) != span) break :blk null;
                } else {
                    break :blk null;
                }
                const ja_pos = s_cmp.next;
                if (ja_pos + 6 != jt.lea_pos) break :blk null;
                if (e.code[ja_pos] != 0x0f or e.code[ja_pos + 1] != 0x87) break :blk null;
                const ja_disp = mem.readInt(i32, e.code[ja_pos + 2 ..][0..4], .little);
                if (@as(i64, jt.lea_pos) + ja_disp != s_jmp.next) break :blk null;
            }
            // 7. Every `i32` table entry equals `starts[target] - jt.table_pos`.
            for (jt.targets, 0..) |target, k| {
                if (target >= starts.len) break :blk null;
                const entry = mem.readInt(i32, e.code[jt.table_pos + k * 4 ..][0..4], .little);
                if (@as(i64, jt.table_pos) + entry != starts[target]) break :blk null;
            }
            break :blk idx_reg;
        };
        if (validated_idx) |idx_reg| {
            out_jt.idx_reg = idx_reg;
        } else {
            out_jt.table_pos = math.maxInt(u32);
            out_jt.idx_reg = NO;
        }
    }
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
        .fp_masks = fp_masks,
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
        .shrink_wrap = e.shrink_wrap,
        .jump_tables = checked_tables,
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
        if (r.short or r.at - pos > 15) return null;
        s.next = r.at;
        return s;
    }

    /// The x86-64 128-bit SSE (or VEX-128 for `66 0F 38` / `66 0F`) or 256-bit VEX (`vex256_*`) instruction `code`
    /// with any XMM/YMM0..15 registers, or null if the bytes do not match.
    pub fn given(self: Decoder, pos: u32, code: ssa.Encoded, sources: u8, words: bool) ?Step {
        if (words) return null;
        const x86 = ssa.Encoded.X86.decode(code) orelse return null;
        if (x86.isWide256()) {
            if (x86.onto or sources != 2) return null;
            var r = Reader{ .code = self.code, .at = pos };
            const first = r.byte();
            if (first != 0xc4 and first != 0xc5) return null;
            const want_map: u8 = if (x86.kind == .vex256_66_0f) 1 else 2;
            const want_w: u1 = if (x86.kind == .vex256_66_0f38_w1) 1 else 0;
            const v = readVex(&r, first);
            if (v.map != want_map or v.pp != 1 or v.w != want_w or !v.wide_vec) return null;
            if (v.op != x86.opcode) return null;
            r.rex = (@as(u8, v.r) << 2) | (@as(u8, v.x) << 1) | v.b;
            const m = modrm(&r) orelse return null;
            if (r.short or r.at - pos > 15) return null;
            if (m.index == NO and v.x != 0) return null;
            if (m.rm == NO) {
                var s = m.load(vec(m.reg), 32) orelse return null;
                s.next = r.at;
                s.c = vec(v.vvvv);
                s.mem_arith = .ordered;
                return s;
            }
            return .{
                .kind = .op,
                .next = r.at,
                .rd = vec(m.reg),
                .a = vec(v.vvvv),
                .b = vec(m.rm),
                .order = .arith,
                .width = 32,
            };
        }
        const want_sources: u8 = if (x86.kind == .op_0f38_xmm0) 2 else 1;
        if (sources != want_sources) return null;
        var r = Reader{ .code = self.code, .at = pos };
        const first = r.byte();
        if (first == 0xc4 or first == 0xc5) {
            const want_map: u8 = switch (x86.kind) {
                .op_66_0f38 => 2,
                .op_66_0f => 1,
                .op_0f38, .op_0f38_xmm0, .vex256_66_0f, .vex256_66_0f38, .vex256_66_0f38_w1 => return null,
            };
            const v = readVex(&r, first);
            if (v.map != want_map or v.pp != 1 or v.w != 0 or v.wide_vec or v.x != 0) return null;
            if (!x86.onto and v.vvvv != 0) return null;
            if (v.op != x86.opcode) return null;
            const modrm_byte = r.byte();
            if (r.short or (modrm_byte & 0xc0) != 0xc0 or r.at - pos > 15) return null;
            const rd = vec(((modrm_byte >> 3) & 7) | (v.r << 3));
            const rm = vec((modrm_byte & 7) | (v.b << 3));
            var s: Step = .{ .kind = .op, .next = r.at, .rd = rd, .a = rm, .width = 16 };
            if (x86.onto) {
                s.b = vec(v.vvvv);
                s.order = .arith;
            }
            return s;
        }
        var b = first;
        switch (x86.kind) {
            .op_66_0f38, .op_66_0f => {
                if (b != 0x66) return null;
                b = r.byte();
            },
            .op_0f38, .op_0f38_xmm0 => {},
            .vex256_66_0f, .vex256_66_0f38, .vex256_66_0f38_w1 => unreachable,
        }
        if ((b & 0xf0) == 0x40) {
            if ((b & 0x0a) != 0) return null;
            r.rex = b;
            b = r.byte();
        }
        if (b != 0x0f) return null;
        switch (x86.kind) {
            .op_0f38, .op_0f38_xmm0, .op_66_0f38 => if (r.byte() != 0x38) return null,
            .op_66_0f => {},
            .vex256_66_0f, .vex256_66_0f38, .vex256_66_0f38_w1 => unreachable,
        }
        if (r.byte() != x86.opcode) return null;
        const modrm_byte = r.byte();
        if (r.short or (modrm_byte & 0xc0) != 0xc0 or r.at - pos > 15) return null;
        const rd = vec(((modrm_byte >> 3) & 7) | r.bit(2));
        const rm = vec((modrm_byte & 7) | r.bit(0));
        var s: Step = .{ .kind = .op, .next = r.at, .rd = rd, .a = rm, .width = 16 };
        if (x86.kind == .op_0f38_xmm0) {
            s.b = vec(0);
            s.c = rd;
            s.order = .pick3;
        } else if (x86.onto) {
            s.b = rd;
            s.order = .arith;
        }
        return s;
    }
};

pub const ClobberMasks = struct {
    gp: u32,
    fp: u16,
};

/// Decodes every GPR (0..15) and XMM (0..15) register written by `code`, matching each direct `call rel32` against
/// `refs` (in code order). Indirect calls/jumps, syscalls, unmatched calls, or undecodable bytes saturate to
/// `{ full_gp, full_fp }`. `vzeroupper` preserves bits 0..127 of XMM0..15 (upper YMM/ZMM lanes are invalidated at
/// calls separately).
pub fn clobberMasks(code: []const u8, refs: anytype, full_gp: u32, full_fp: u16) ClobberMasks {
    const full: ClobberMasks = .{ .gp = full_gp, .fp = full_fp };
    if (code.len == 0) return full;
    const decoder = Decoder{ .code = code };
    var gp: u32 = 0;
    var fp: u16 = 0;
    var returns = false;
    var ref_idx: usize = 0;
    var pos: u32 = 0;
    while (pos < code.len) {
        const s = decoder.decode(pos) orelse return full;
        std.debug.assert(s.next > pos);
        switch (s.kind) {
            .call_reg, .jump_reg, .syscall => return full,
            .call => {
                const disp = pos + 1;
                while (ref_idx < refs.len and (refs[ref_idx] != .call or refs[ref_idx].call.word_idx < disp)) {
                    ref_idx += 1;
                }
                if (ref_idx >= refs.len or refs[ref_idx].call.word_idx != disp) return full;
                ref_idx += 1;
            },
            .ret => returns = true,
            else => {},
        }
        inline for (.{ s.rd, s.rd2 }) |dst| {
            if (dst < 16) {
                gp |= @as(u32, 1) << @intCast(dst);
            } else if (dst >= FP and dst < FP + 16) {
                fp |= @as(u16, 1) << @intCast(dst - FP);
            }
        }
        pos = s.next;
    }
    // A caller takes its result from rax/rdx or xmm0/xmm1, even from a function that never returns.
    if (!returns) {
        gp |= (1 << RAX) | (1 << RDX);
        fp |= 0x0003;
    }
    return .{ .gp = gp & full_gp, .fp = fp & full_fp };
}

/// Decodes every GPR written by `code`, matching each direct `call rel32` against `refs` (in code order).
/// Indirect calls/jumps, syscalls, unmatched calls, or undecodable bytes saturate to `full_mask`.
pub fn clobberMask(code: []const u8, refs: anytype, full_mask: u32) u32 {
    return clobberMasks(code, refs, full_mask, 0xffff).gp;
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
        return mem.readInt(T, r.code[r.at..][0..n], .little);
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
            .scale = m.scale,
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
            .scale = m.scale,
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
        0x66 => {
            if (prefix != .none) return null;
            prefix = .op16;
        },
        0xf2 => {
            if (prefix != .none) return null;
            prefix = .f2;
        },
        0xf3 => {
            if (prefix != .none) return null;
            prefix = .f3;
        },
        0xf0 => {
            if (lock) return null;
            lock = true;
        },
        else => break,
    };
    if (op & 0xf0 == 0x40) {
        r.rex = op;
        r.wide = op & 8 != 0;
        op = r.byte();
    }
    if (op == 0x0f) return extended(r, prefix, lock);
    // `pause`.
    if (op == 0x90 and prefix == .f3 and !lock and r.rex == null) return .{ .kind = .nop };
    if (lock or prefix == .f2 or prefix == .f3) return null;
    const width: u8 = if (r.wide) 8 else if (prefix == .op16) 2 else 4;
    const low = (op & 7) | r.bit(0);
    switch (op) {
        0x50...0x57 => return if (prefix == .none and low != 4) .{ .kind = .push, .a = low } else null,
        0x58...0x5f => return if (prefix == .none and low != 4) .{ .kind = .pop, .rd = low } else null,
        // `0x90` with REX.B=1 is `xchg rAX, r8`, not `nop`.
        0x90 => return if (r.bit(0) == 0) .{ .kind = .nop } else null,
        0xcc => return if (prefix == .none and r.rex == null) .{ .kind = .nop } else null,
        0xc3 => return if (prefix == .none and r.rex == null) .{ .kind = .ret } else null,
        0x99 => return if (r.wide and prefix == .none) .{ .kind = .op, .rd = RDX, .a = RAX } else null,
        0xb8...0xbf => return if (prefix == .none and low != 4)
            .{ .kind = .imm, .rd = low, .imm = if (r.wide) r.int(u64) else r.int(u32) }
        else
            null,
        0xeb => return if (prefix == .none and r.rex == null) .{ .kind = .jump, .target = r.branch(i8) } else null,
        0xe9 => return if (prefix == .none and r.rex == null) .{ .kind = .jump, .target = r.branch(i32) } else null,
        0xe8 => return if (prefix == .none and r.rex == null) .{ .kind = .call, .target = r.branch(i32) } else null,
        0x70...0x7f => return if (prefix == .none and r.rex == null)
            .{ .kind = .cond, .flags_in = true, .flags_need_all = (op & 0x0f) > 3, .target = r.branch(i8) }
        else
            null,
        0xa8 => {
            if (prefix != .none or r.rex != null) return null;
            _ = r.byte();
            return .{ .kind = .op, .a = RAX, .order = .compare, .flags_out = true };
        },
        0x62 => return if (prefix != .none or r.rex != null) null else decodeEvex(r),
        0xc4 => return if (prefix != .none or r.rex != null) null else decodeVex(r),
        0xc5 => return if (prefix != .none or r.rex != null) null else decodeVex2(r),
        0x01,
        0x03,
        0x11,
        0x19,
        0x29,
        0x2b,
        0x21,
        0x23,
        0x09,
        0x0b,
        0x31,
        0x33,
        0x39,
        0x3b,
        0x85,
        0x20,
        0x08,
        0x38,
        0x89,
        0x88,
        0x8b,
        0x8a,
        0x8d,
        0x63,
        0x69,
        0x6b,
        0x81,
        0x83,
        0xc1,
        0xc6,
        0x28,
        0x80,
        0xc7,
        0xd3,
        0xf6,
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
            if (width == 4) return if (rm == SP) null else .{ .kind = .mask, .rd = rm, .a = reg, .keep = 0xffff_ffff };
            if (width != 8) return null;
            return if (rm == SP) .{ .kind = .sp_set, .a = reg } else .{ .kind = .move, .rd = rm, .a = reg };
        },
        0x88 => return if (r.rex == null and m.reg >= 4) null else m.store(reg, 1),
        0x8b => return if (m.rip)
            (if (width == 8 and reg != SP) .{ .kind = .op, .rd = reg } else null)
        else
            m.load(reg, if (width == 2) return null else width),
        0x8a => {
            if (r.rex == null and m.reg >= 4) return null;
            // Only the low byte changes, so the old register is an input.
            var s = m.load(reg, 1) orelse return null;
            s.c = reg;
            return s;
        },
        0x63 => {
            if (!r.wide or prefix != .none or reg == SP) return null;
            if (rm == NO) {
                var s = m.load(reg, 4) orelse return null;
                s.signed = true;
                return s;
            }
            return .{ .kind = .op, .rd = reg, .a = rm, .signed = true };
        },
        0x8d => {
            if (prefix != .none or reg == SP) return null;
            if (m.rip) return if (r.wide) .{ .kind = .op, .rd = reg } else null;
            if (m.base == NO) return null;
            if (m.index != NO) {
                return .{
                    .kind = .op,
                    .rd = reg,
                    .a = m.base,
                    .b = m.index,
                    .scale = m.scale,
                    .disp = m.disp,
                    .order = if (m.scale != 0) .arith else .none,
                };
            }
            if (!r.wide) return .{ .kind = .op, .rd = reg, .a = m.base };
            return .{ .kind = .add, .rd = reg, .a = m.base, .disp = m.disp };
        },
        0x03, 0x0b, 0x23, 0x2b, 0x33 => {
            if (prefix != .none or rm != NO) return null;
            var s = m.load(reg, width) orelse return null;
            s.c = reg;
            s.mem_arith = if (op == 0x2b) .ordered else .any;
            s.flags_out = true;
            return s;
        },
        0x38 => {
            if (r.rex == null and m.reg >= 4) return null;
            var s = m.load(NO, 1) orelse return null;
            s.c = reg;
            s.flags_out = true;
            return s;
        },
        0x39 => if (rm == NO) {
            if (!r.wide) return null;
            var s = m.load(NO, 8) orelse return null;
            s.c = reg;
            s.mem_arith = .cmp_mem_reg;
            s.flags_out = true;
            return s;
        },
        0x3b => {
            if (!r.wide or rm != NO) return null;
            var s = m.load(NO, 8) orelse return null;
            s.c = reg;
            s.mem_arith = .cmp_reg_mem;
            s.flags_out = true;
            return s;
        },
        0x80 => if (rm == NO) {
            if (prefix != .none or r.wide or m.reg != 7) return null;
            const val: u64 = r.int(u8);
            var s = m.load(NO, 1) orelse return null;
            s.imm = val;
            s.mem_arith = .cmp_mem_imm;
            s.flags_out = true;
            return s;
        },
        0x01, 0x09, 0x21, 0x29, 0x31 => if (rm == NO) {
            if (prefix != .none or reg == SP) return null;
            var s = m.store(reg, if (r.wide) 8 else 4) orelse return null;
            s.mem_arith = .rmw_mem;
            s.flags_out = true;
            return s;
        },
        0x81, 0x83 => if (rm == NO) {
            if (prefix != .none) return null;
            const load_w: u8 = if (r.wide) 8 else 4;
            const val: u64 = if (op == 0x83)
                (if (r.wide) @bitCast(@as(i64, r.int(i8))) else @as(u32, @bitCast(@as(i32, r.int(i8)))))
            else
                (if (r.wide) @bitCast(@as(i64, r.int(i32))) else r.int(u32));
            if (m.reg == 7) {
                var s = m.load(NO, load_w) orelse return null;
                s.imm = val;
                s.mem_arith = .cmp_mem_imm;
                s.flags_out = true;
                return s;
            }
            if (m.reg != 0 and m.reg != 1 and m.reg != 4 and m.reg != 5 and m.reg != 6) return null;
            var s = m.store(NO, load_w) orelse return null;
            s.imm = val;
            s.mem_arith = .rmw_mem;
            s.flags_out = true;
            return s;
        },
        0xc6, 0xc7 => {
            if (m.reg != 0) return null;
            if (op == 0xc7 and rm != NO) {
                if (!r.wide or prefix != .none or rm == SP) return null;
                return .{ .kind = .imm, .rd = rm, .imm = @bitCast(@as(i64, r.int(i32))) };
            }
            if (rm != NO) return null;
            if (op == 0xc6 and (r.wide or prefix != .none)) return null;
            if (op == 0xc7 and r.wide and prefix != .none) return null;
            const store_width: u8 = if (op == 0xc6) 1 else width;
            const val: u64 = switch (store_width) {
                1 => r.int(u8),
                2 => r.int(u16),
                4 => r.int(u32),
                8 => @bitCast(@as(i64, r.int(i32))),
                else => return null,
            };
            var s = m.store(NO, store_width) orelse return null;
            s.imm = val;
            s.store_imm = true;
            return s;
        },
        0x86, 0x87 => {
            if (reg == SP or (op == 0x86 and r.rex == null and m.reg >= 4)) return null;
            var s = m.store(reg, if (op == 0x86) 1 else width) orelse return null;
            s.rd = reg;
            return s;
        },
        0xff => {
            if (prefix != .none) return null;
            if (rm == NO and (!m.rip or r.rex != null)) return null;
            if (rm == SP) return null;
            return switch (m.reg & 7) {
                2 => .{ .kind = .call_reg, .a = rm },
                4 => .{ .kind = .jump_reg, .a = rm },
                else => null,
            };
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
        0x11 => return if (prefix != .none) null else .{
            .kind = .op,
            .rd = rm,
            .a = rm,
            .b = reg,
            .flags_in = true,
            .flags_out = true,
        },
        0x19 => return if (prefix != .none) null else .{
            .kind = .op,
            .rd = rm,
            .a = rm,
            .b = reg,
            .order = .arith,
            .flags_in = true,
            .flags_out = true,
        },
        0x28 => {
            if (prefix != .none or r.wide or reg == SP) return null;
            if (r.rex == null and (m.rm >= 4 or m.reg >= 4)) return null;
            return .{ .kind = .op, .rd = rm, .a = rm, .b = reg, .order = .arith, .flags_out = true };
        },
        0x29 => return .{ .kind = .op, .rd = rm, .a = rm, .b = reg, .order = .arith, .flags_out = true },
        0x31 => {
            if (rm == reg and width >= 4) return .{ .kind = .imm, .rd = rm, .imm = 0, .flags_out = true };
            return .{ .kind = .op, .rd = rm, .a = rm, .b = reg, .flags_out = true };
        },
        0x39 => return .{ .kind = .op, .a = rm, .b = reg, .order = .compare, .flags_out = true },
        0x85 => return .{ .kind = .op, .a = rm, .b = reg, .flags_out = true },
        0x20, 0x08 => {
            const to = low8(r, m.rm);
            return .{ .kind = .op, .rd = to, .a = to, .b = low8(r, m.reg), .flags_out = true };
        },
        0x69, 0x6b => {
            if (prefix != .none or reg == SP) return null;
            _ = if (op == 0x6b) @as(i64, r.int(i8)) else r.int(i32);
            return .{ .kind = .op, .rd = reg, .b = rm, .order = .arith, .flags_clobber = true };
        },
        0x80 => {
            if (prefix != .none or r.wide or (m.reg & 7) != 3) return null;
            if (r.rex == null and m.rm >= 4) return null;
            _ = r.byte();
            return .{ .kind = .op, .rd = rm, .a = rm, .flags_in = true, .flags_out = true };
        },
        0x81, 0x83 => {
            if (prefix != .none) return null;
            const v: i64 = if (op == 0x83) r.int(i8) else r.int(i32);
            return switch (m.reg & 7) {
                0 => if (r.wide)
                    .{ .kind = .add, .rd = rm, .a = rm, .disp = v, .flags_out = true }
                else
                    .{ .kind = .op, .rd = rm, .a = rm, .flags_out = true },
                5 => if (r.wide)
                    .{ .kind = .add, .rd = rm, .a = rm, .disp = -v, .flags_out = true }
                else
                    .{ .kind = .op, .rd = rm, .a = rm, .flags_out = true },
                1, 4, 6 => .{ .kind = .op, .rd = rm, .a = rm, .flags_out = true },
                2, 3 => .{ .kind = .op, .rd = rm, .a = rm, .flags_in = true, .flags_out = true },
                7 => .{ .kind = .op, .a = rm, .flags_out = true },
                else => null,
            };
        },
        0xc1, 0xd3 => {
            if (op == 0xc1 and prefix == .op16 and !r.wide and m.reg == 1) {
                const eff = r.byte() & 31;
                return .{ .kind = .op, .rd = rm, .a = rm, .flags_clobber = eff != 0 };
            }
            if (prefix != .none) return null;
            const kind = m.reg & 7;
            if (kind != 1 and kind != 4 and kind != 5 and kind != 7) return null;
            // Variable shifts preserve flags when `(cl & mask) == 0` and overwrite them otherwise,
            // and immediate shifts preserve flags when the masked count is 0 (and leave OF undefined for > 1).
            if (op == 0xd3) return .{
                .kind = .op,
                .rd = rm,
                .a = rm,
                .b = RCX,
                .order = .arith,
                .flags_clobber = true,
            };
            const eff = r.byte() & (if (r.wide) @as(u8, 63) else 31);
            return .{ .kind = .op, .rd = rm, .a = rm, .flags_clobber = eff != 0 };
        },
        0xf6 => {
            if (prefix != .none or r.wide or m.reg != 0) return null;
            if (r.rex == null and m.rm >= 4) return null;
            _ = r.byte();
            return .{ .kind = .op, .a = rm, .order = .compare, .flags_out = true };
        },
        0xf7 => {
            if (prefix != .none) return null;
            if (m.reg == 0) {
                _ = r.int(u32);
                return .{ .kind = .op, .a = rm, .order = .compare, .flags_out = true };
            }
            if (m.reg == 3) return .{ .kind = .op, .rd = rm, .a = rm, .flags_out = true };
            if (!r.wide) return null;
            return switch (m.reg & 7) {
                4, 5 => .{
                    .kind = .op,
                    .rd = RAX,
                    .rd2 = RDX,
                    .a = RAX,
                    .b = rm,
                    .flags_out = true,
                    .flags_ovf_only = true,
                },
                6, 7 => .{
                    .kind = .op,
                    .rd = RAX,
                    .rd2 = RDX,
                    .a = RAX,
                    .b = rm,
                    .c = RDX,
                    .order = .arith,
                    .flags_clobber = true,
                },
                else => null,
            };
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
                const rd = gpr(m.reg);
                if (rd == SP or (op == 0xc0 and r.rex == null and m.reg >= 4)) return null;
                var s = m.store(rd, width) orelse return null;
                s.rd = s.a;
                s.flags_out = true;
                return s;
            },
            0xb0, 0xb1 => {
                if (op == 0xb0 and r.rex == null and m.reg >= 4) return null;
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
        // Multi-byte NOP (`0F 1F /0`, optionally with 0x66 prefix).
        0x1f => {
            if (prefix != .none and prefix != .op16) return null;
            const m_nop = modrm(r) orelse return null;
            return if (m_nop.reg & 7 == 0) .{ .kind = .nop } else null;
        },
        0xae => return if (prefix == .none) switch (r.byte()) {
            0xe8, 0xf0, 0xf8 => .{ .kind = .nop },
            else => null,
        } else null,
        0x80...0x8f => return if (prefix == .none and r.rex == null)
            .{ .kind = .cond, .flags_in = true, .flags_need_all = (op & 0x0f) > 3, .target = r.branch(i32) }
        else
            null,
        // BSWAP r32 / r64 for all GPRs except RSP.
        0xc8...0xcf => {
            if (prefix != .none) return null;
            const rd = gpr((op & 7) | r.bit(0));
            return if (rd == SP) null else .{ .kind = .op, .rd = rd, .a = rd };
        },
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
        // 3-byte 66 0F 3A opcodes (SSSE3 palignr).
        0x3a => {
            if (prefix != .op16) return null;
            if (r.byte() != 0x0f) return null;
            const m3 = modrm(r) orelse return null;
            if (m3.rm == NO) return null;
            _ = r.byte();
            const d3 = vec(m3.reg);
            const n3 = vec(m3.rm);
            // PALIGNR dst(hi), src(lo), imm8: vwindow expects `.arith` order (lo, hi).
            return .{ .kind = .op, .rd = d3, .a = n3, .b = d3, .order = .arith };
        },
        else => {},
    }
    const m = modrm(r) orelse return null;
    if (prefix == .none) switch (op) {
        0x40...0x4f => return if (m.rm == NO or gpr(m.reg) == SP)
            null
        else
            .{
                .kind = .op,
                .rd = gpr(m.reg),
                .a = gpr(m.rm),
                .b = gpr(m.reg),
                .order = .choose,
                .flags_in = true,
                .flags_need_all = (op & 0x0f) > 3,
            },
        0x90...0x9f => {
            if (m.rm == NO) return null;
            const to = low8(r, m.rm);
            if (to == 4) return null;
            return .{ .kind = .op, .rd = to, .a = to, .flags_in = true, .flags_need_all = (op & 0x0f) > 3 };
        },
        0xaf => return if (m.rm == NO or gpr(m.reg) == SP)
            null
        else
            .{
                .kind = .op,
                .rd = gpr(m.reg),
                .a = gpr(m.reg),
                .b = gpr(m.rm),
                .flags_out = true,
                .flags_ovf_only = true,
            },
        0xb6, 0xb7 => {
            const byte = op == 0xb6;
            if (m.rm == NO) return m.load(gpr(m.reg), if (byte) 1 else 2);
            const rd = gpr(m.reg);
            if (rd == SP) return null;
            if (byte and r.rex == null and m.rm >= 4) {
                return .{ .kind = .op, .rd = rd, .a = gpr(m.rm - 4) };
            }
            return .{
                .kind = .mask,
                .rd = rd,
                .a = gpr(m.rm),
                .keep = if (byte) 0xff else 0xffff,
            };
        },
        0xbe, 0xbf => {
            if (!r.wide) return null;
            const rd = gpr(m.reg);
            if (rd == SP) return null;
            const byte = op == 0xbe;
            if (m.rm == NO) {
                var s = m.load(rd, if (byte) 1 else 2) orelse return null;
                s.signed = true;
                return s;
            }
            return .{ .kind = .op, .rd = rd, .a = gpr(m.rm), .signed = true };
        },
        0xba => {
            if (m.rm == NO) return null;
            if (m.reg == 4) {
                if (!r.wide or gpr(m.rm) == SP) return null;
                _ = r.byte();
                return .{ .kind = .op, .a = gpr(m.rm), .order = .compare, .flags_out = true };
            }
            if (m.reg != 5 or gpr(m.rm) == SP) return null;
            _ = r.byte();
            return .{ .kind = .op, .rd = gpr(m.rm), .a = gpr(m.rm), .flags_out = true };
        },
        // BSF and BSR.
        0xbc, 0xbd => return if (m.rm == NO or gpr(m.reg) == SP)
            null
        else
            .{ .kind = .op, .rd = gpr(m.reg), .a = gpr(m.rm), .flags_out = true },
        0x10 => return m.load(vec(m.reg), 16),
        0x11 => return m.store(vec(m.reg), 16),
        0x28 => return if (m.rm == NO) null else .{ .kind = .move, .rd = vec(m.reg), .a = vec(m.rm) },
        0x2e => return comparison(m),
        0x57, 0x58, 0x59, 0x5a, 0x5c, 0x5e, 0xc6 => {},
        else => return null,
    };
    const d = vec(m.reg);
    if (prefix == .f2) switch (op) {
        0x10 => return m.load(d, 8),
        0x11 => return m.store(d, 8),
        0x58, 0x59, 0x5c, 0x5e => if (m.rm == NO) {
            var s = m.load(d, 8) orelse return null;
            s.c = d;
            s.mem_arith = if (op == 0x5c or op == 0x5e) .ordered else .any;
            return s;
        },
        else => {},
    };
    if (prefix == .f3) switch (op) {
        0x10 => return m.load(d, 4),
        0x11 => return m.store(d, 4),
        0x58, 0x59, 0x5c, 0x5e => if (m.rm == NO) {
            var s = m.load(d, 4) orelse return null;
            s.c = d;
            s.mem_arith = if (op == 0x5c or op == 0x5e) .ordered else .any;
            return s;
        },
        0x6f => return m.load(d, 16),
        0x7f => return m.store(d, 16),
        // POPCNT, TZCNT, LZCNT.
        0xb8, 0xbc, 0xbd => return if (m.rm == NO or gpr(m.reg) == SP)
            null
        else
            .{ .kind = .op, .rd = gpr(m.reg), .a = gpr(m.rm), .flags_out = true },
        else => {},
    };
    if (m.rm == NO) return null;
    const n = vec(m.rm);
    const one = Step{ .kind = .op, .rd = d, .a = n };
    const two = Step{ .kind = .op, .rd = d, .a = d, .b = n };
    const fp_width: u8 = if (prefix == .f3) 4 else if (prefix == .f2) 8 else 16;
    switch (op) {
        0x57 => if (prefix == .none or prefix == .op16) return two,
        0x58, 0x59 => {
            var s = two;
            s.width = fp_width;
            return s;
        },
        0x5a => if (prefix == .none) {
            var s = one;
            s.width = 16;
            return s;
        },
        0x5c, 0x5e => {
            var s = two;
            s.order = .arith;
            s.width = fp_width;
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
        0x7e => return if (gpr(m.rm) == SP) null else .{
            .kind = .move,
            .rd = gpr(m.rm),
            .a = d,
            .width = if (r.wide) 8 else 4,
        },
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
        0xd7 => return if (gpr(m.reg) == SP) null else .{ .kind = .op, .rd = gpr(m.reg), .a = n },
        0xef => return if (m.reg == m.rm) .{ .kind = .imm, .rd = d, .imm = 0, .width = 16 } else two,
        0x76 => return if (m.reg == m.rm) .{ .kind = .imm, .rd = d, .imm = math.maxInt(u64), .width = 16 } else two,
        0x74, 0x75, 0xd4, 0xd5, 0xda, 0xdb, 0xdc, 0xdd, 0xde, 0xeb, 0xec, 0xed, 0xf4, 0xf6, 0xfc...0xfe => return two,
        0x60...0x62, 0x64...0x6b, 0x6c, 0x6d, 0xd8, 0xd9, 0xdf, 0xe8, 0xe9, 0xf8...0xfb => {
            var s = two;
            s.order = .arith;
            s.joins = op == 0x6c;
            return s;
        },
        else => return null,
    };
    if (prefix != .f2 and prefix != .f3) return null;
    return switch (op) {
        0x2a => .{ .kind = .op, .rd = d, .a = gpr(m.rm) },
        0x2c => if (gpr(m.reg) == SP) null else .{ .kind = .op, .rd = gpr(m.reg), .a = n },
        0x51 => blk: {
            var s = one;
            s.width = fp_width;
            break :blk s;
        },
        0x5a => one,
        0x5f => two,
        else => null,
    };
}

const Vex = struct {
    map: u8,
    pp: u8,
    w: u8,
    wide_vec: bool,
    vvvv: u8,
    r: u8,
    x: u8,
    b: u8,
    op: u8,
};

/// Reads the prefix bytes and opcode following `0xC4` (3-byte VEX) or `0xC5` (2-byte VEX).
fn readVex(r: *Reader, lead: u8) Vex {
    std.debug.assert(lead == 0xc4 or lead == 0xc5);
    if (lead == 0xc5) {
        const b1 = r.byte();
        const op = r.byte();
        return .{
            .map = 1,
            .pp = b1 & 3,
            .w = 0,
            .wide_vec = (b1 & 4) != 0,
            .vvvv = (~b1 >> 3) & 15,
            .r = (~b1 >> 7) & 1,
            .x = 0,
            .b = 0,
            .op = op,
        };
    }
    const b1 = r.byte();
    const b2 = r.byte();
    const op = r.byte();
    return .{
        .map = b1 & 0x1f,
        .pp = b2 & 3,
        .w = (b2 >> 7) & 1,
        .wide_vec = (b2 & 4) != 0,
        .vvvv = (~b2 >> 3) & 15,
        .r = (~b1 >> 7) & 1,
        .x = (~b1 >> 6) & 1,
        .b = (~b1 >> 5) & 1,
        .op = op,
    };
}

/// 2-byte VEX (`0xC5`): `vzeroupper` (`C5 F8 77`) and compact `0F.W0` (`X=0, B=0`) encodings.
fn decodeVex2(r: *Reader) ?Step {
    const v = readVex(r, 0xc5);
    if (v.op == 0x77) {
        const canonical = v.r == 0 and v.vvvv == 0 and !v.wide_vec and v.pp == 0;
        return if (canonical) .{ .kind = .vzeroupper } else null;
    }
    return decodeVexBody(r, v.map, v.pp, v.w, v.wide_vec, v.vvvv, v.r, v.x, v.b, v.op);
}

/// 3-byte 128-bit (L=0) and 256-bit (L=1) VEX: BMI1/BMI2 GPR ops, FMA3, VEX loads/stores/moves,
/// broadcasts, 3-op scalar FP and vector ALU, conversions, shifts, AVX2 variable shifts, and
/// `vinserti128`/`vextracti128`.
fn decodeVex(r: *Reader) ?Step {
    const v = readVex(r, 0xc4);
    return decodeVexBody(r, v.map, v.pp, v.w, v.wide_vec, v.vvvv, v.r, v.x, v.b, v.op);
}

fn decodeVexBody(
    r: *Reader,
    map: u8,
    pp: u8,
    w: u8,
    wide_vec: bool,
    vvvv: u8,
    r_bit: u8,
    x_bit: u8,
    b_bit: u8,
    op: u8,
) ?Step {
    // L=0 is 128-bit XMM / scalar / GPR; L=1 is 256-bit YMM. X'=0 without a SIB index is rejected below.
    const vec_width: u8 = if (wide_vec) 32 else 16;
    // Provide R/X/B extension bits to `modrm()` for registers and SIB memory operands.
    r.rex = (r_bit << 2) | (x_bit << 1) | b_bit;
    const m = modrm(r) orelse return null;
    if (m.index == NO and x_bit != 0) return null;
    if (m.rm == NO) {
        if (map == 1 and w == 0) {
            if (vvvv == 0) switch (op) {
                0x10 => return switch (pp) {
                    0 => m.load(vec(m.reg), vec_width), // vmovups
                    2 => if (!wide_vec) m.load(vec(m.reg), 4) else null, // vmovss
                    3 => if (!wide_vec) m.load(vec(m.reg), 8) else null, // vmovsd
                    else => null,
                },
                0x11 => return switch (pp) {
                    0 => m.store(vec(m.reg), vec_width), // vmovups
                    2 => if (!wide_vec) m.store(vec(m.reg), 4) else null, // vmovss
                    3 => if (!wide_vec) m.store(vec(m.reg), 8) else null, // vmovsd
                    else => null,
                },
                0x6f => return if (pp == 2) m.load(vec(m.reg), vec_width) else null, // vmovdqu
                0x7f => return if (pp == 2) m.store(vec(m.reg), vec_width) else null, // vmovdqu
                0x5a => if (wide_vec and pp == 0) {
                    var s = m.load(vec(m.reg), 32) orelse return null;
                    s.mem_arith = .widen_f32_f64;
                    return s;
                },
                else => {},
            };
            if (!wide_vec and (pp == 2 or pp == 3)) switch (op) {
                0x58, 0x59, 0x5c, 0x5e => {
                    var s = m.load(vec(m.reg), if (pp == 2) 4 else 8) orelse return null;
                    s.c = vec(vvvv);
                    s.mem_arith = if (op == 0x5c or op == 0x5e) .ordered else .any;
                    return s;
                },
                else => {},
            };
            if (wide_vec) {
                if (pp == 0 or pp == 1) switch (op) {
                    0x58, 0x59, 0x5c, 0x5e => {
                        var s = m.load(vec(m.reg), 32) orelse return null;
                        s.c = vec(vvvv);
                        s.mem_arith = if (op == 0x5c or op == 0x5e) .ordered else .any;
                        return s;
                    },
                    else => {},
                };
                if (pp == 1) switch (op) {
                    0x74...0x76,
                    0xd4,
                    0xd5,
                    0xdb,
                    0xdc,
                    0xdd,
                    0xeb,
                    0xec,
                    0xed,
                    0xef,
                    0xfc...0xfe,
                    => {
                        var s = m.load(vec(m.reg), 32) orelse return null;
                        s.c = vec(vvvv);
                        s.mem_arith = .any;
                        return s;
                    },
                    0x60...0x6d, 0xd8, 0xd9, 0xe0, 0xe3, 0xe4, 0xe5, 0xe8, 0xe9, 0xf5, 0xf6, 0xf8...0xfb => {
                        var s = m.load(vec(m.reg), 32) orelse return null;
                        s.c = vec(vvvv);
                        s.mem_arith = .ordered;
                        return s;
                    },
                    else => {},
                };
            }
            return null;
        }
        if (wide_vec and map == 2 and pp == 1) {
            if (op == 0xb8) {
                var s = m.load(vec(m.reg), 32) orelse return null;
                s.a = vec(m.reg);
                s.c = vec(vvvv);
                s.mem_arith = if (w == 1) .fma3_f64 else .fma3_f32;
                return s;
            }
            if (op == 0x40 and w == 0) {
                var s = m.load(vec(m.reg), 32) orelse return null;
                s.c = vec(vvvv);
                s.mem_arith = .any;
                return s;
            }
            switch (op) {
                0x00,
                0x04,
                0x08,
                0x09,
                0x0a,
                0x0b,
                0x0c,
                0x0d,
                0x16,
                0x2b,
                0x36,
                0x46,
                0xcf,
                0xdc,
                0xdd,
                0xde,
                0xdf,
                => if (w == 0) {
                    var s = m.load(vec(m.reg), 32) orelse return null;
                    s.c = vec(vvvv);
                    s.mem_arith = .ordered;
                    return s;
                },
                0x45, 0x47 => {
                    var s = m.load(vec(m.reg), 32) orelse return null;
                    s.c = vec(vvvv);
                    s.mem_arith = .ordered;
                    return s;
                },
                else => {},
            }
        }
        // BMI1 `andn` (`0F38 F2`), `blsr`/`blsmsk`/`blsi` (`0F38 F3 /1..3`),
        // and BMI2 `bzhi` (`0F38 F5`), `shlx`/`sarx`/`shrx` (`66/F3/F2.0F38 F7`), L=0 only.
        if (!wide_vec and map == 2) {
            const width: u8 = if (w == 1) 8 else 4;
            if (pp == 0 and op == 0xf2) {
                var s = m.load(gpr(m.reg), width) orelse return null;
                s.c = gpr(vvvv);
                s.mem_arith = .bmi_mem;
                s.flags_out = true;
                return s;
            }
            if (pp == 0 and op == 0xf3) {
                if (r_bit != 0) return null;
                const ext = m.reg & 7;
                if (ext != 1 and ext != 2 and ext != 3) return null;
                var s = m.load(gpr(vvvv), width) orelse return null;
                s.mem_arith = .bmi_mem;
                s.flags_clobber = true;
                return s;
            }
            if (pp == 0 and op == 0xf5) {
                var s = m.load(gpr(m.reg), width) orelse return null;
                s.c = gpr(vvvv);
                s.mem_arith = .bmi_mem;
                s.flags_clobber = true;
                return s;
            }
            if ((pp == 1 or pp == 2 or pp == 3) and op == 0xf7) {
                var s = m.load(gpr(m.reg), width) orelse return null;
                s.c = gpr(vvvv);
                s.mem_arith = .bmi_mem;
                return s;
            }
        }
        // BMI2 `rorx` (`F2.0F3A.W0/W1 F0 /r ib`, requires L=0 and vvvv == 0).
        if (!wide_vec and map == 3 and pp == 3 and vvvv == 0 and op == 0xf0) {
            var s = m.load(gpr(m.reg), if (w == 1) 8 else 4) orelse return null;
            _ = r.byte();
            s.mem_arith = .bmi_mem;
            return s;
        }
        return null;
    }
    // BMI1 `andn` (`0F38 F2`), `blsr`/`blsmsk`/`blsi` (`0F38 F3 /1..3`),
    // and BMI2 `bzhi` (`0F38 F5`), `shlx`/`sarx`/`shrx` (`66/F3/F2.0F38 F7`), L=0 only.
    if (!wide_vec and map == 2) {
        if (pp == 0 and op == 0xf2) {
            const rd = gpr(m.reg);
            if (rd == SP) return null;
            return .{ .kind = .op, .rd = rd, .a = gpr(m.rm), .b = gpr(vvvv), .order = .arith, .flags_out = true };
        }
        if (pp == 0 and op == 0xf3) {
            if (r_bit != 0) return null;
            const ext = m.reg & 7;
            if (ext != 1 and ext != 2 and ext != 3) return null;
            const rd = gpr(vvvv);
            if (rd == SP) return null;
            return .{ .kind = .op, .rd = rd, .a = gpr(m.rm), .flags_clobber = true };
        }
        if (pp == 0 and op == 0xf5) {
            const rd = gpr(m.reg);
            if (rd == SP) return null;
            return .{ .kind = .op, .rd = rd, .a = gpr(m.rm), .b = gpr(vvvv), .order = .arith, .flags_clobber = true };
        }
        if ((pp == 1 or pp == 2 or pp == 3) and op == 0xf7) {
            const rd = gpr(m.reg);
            if (rd == SP) return null;
            return .{ .kind = .op, .rd = rd, .a = gpr(m.rm), .b = gpr(vvvv), .order = .arith };
        }
    }
    // BMI2 `rorx` (`F2.0F3A.W0/W1 F0 /r ib`, requires L=0 and vvvv == 0).
    if (!wide_vec and map == 3 and pp == 3 and vvvv == 0 and op == 0xf0) {
        const rd = gpr(m.reg);
        if (rd == SP) return null;
        _ = r.byte();
        return .{ .kind = .op, .rd = rd, .a = gpr(m.rm) };
    }
    // AVX-512 opmask `kmovd`/`kmovq r32/r64, k` (`VEX.L0.F2.0F.W0/W1 93 /r`, requires vvvv == 0, b == 0, x == 0).
    if (!wide_vec and map == 1 and pp == 3 and vvvv == 0 and op == 0x93) {
        if (b_bit != 0 or x_bit != 0) return null;
        const rd = gpr(m.reg);
        if (rd == SP) return null;
        return .{ .kind = .op, .rd = rd, .a = K0 + (m.rm & 7), .width = if (w == 1) 8 else 4 };
    }
    const reg_x = vec(m.reg);
    const rm_x = vec(m.rm);
    const vvvv_x = vec(vvvv);
    if (map == 3 and pp == 1 and w == 0) {
        if (op == 0x0f) {
            _ = r.byte();
            // VPALIGNR dst, src1(hi), src2(lo), imm8: vwindow expects `.arith` order (lo, hi).
            return .{ .kind = .op, .rd = reg_x, .a = rm_x, .b = vvvv_x, .width = vec_width, .order = .arith };
        }
        if (wide_vec) {
            if (op == 0x38 or op == 0x18) {
                _ = r.byte();
                return .{ .kind = .op, .rd = reg_x, .a = vvvv_x, .b = rm_x, .width = 32, .order = .arith };
            }
            if ((op == 0x39 or op == 0x19) and vvvv == 0) {
                _ = r.byte();
                return .{ .kind = .op, .rd = rm_x, .a = reg_x, .width = 16 };
            }
        }
        return null;
    }
    if (map == 2 and pp == 1) {
        if (op == 0xb8) {
            return .{
                .kind = .op,
                .rd = reg_x,
                .a = reg_x,
                .b = vvvv_x,
                .c = rm_x,
                .width = vec_width,
                .order = .fma3,
            };
        }
        if (op == 0xa8) {
            return .{
                .kind = .op,
                .rd = reg_x,
                .a = rm_x,
                .b = reg_x,
                .c = vvvv_x,
                .width = vec_width,
                .order = .fma3,
            };
        }
        if (w == 0 and vvvv == 0) switch (op) {
            0x18, 0x58, 0x59, 0x78, 0x79 => return .{ .kind = .op, .rd = reg_x, .a = rm_x, .width = vec_width },
            else => {},
        };
        return switch (op) {
            0xa9, 0xab, 0xad, 0xb9, 0xbb, 0xbd => if (!wide_vec)
                .{ .kind = .op, .rd = reg_x, .a = reg_x, .b = vvvv_x, .c = rm_x }
            else
                null,
            0x00,
            0x04,
            0x08,
            0x09,
            0x0a,
            0x0b,
            0x0c,
            0x0d,
            0x16,
            0x2b,
            0x36,
            0x46,
            0xcf,
            0xdc,
            0xdd,
            0xde,
            0xdf,
            => if (w == 0)
                .{ .kind = .op, .rd = reg_x, .a = vvvv_x, .b = rm_x, .width = vec_width, .order = .arith }
            else
                null,
            0x40 => if (w == 0) .{ .kind = .op, .rd = reg_x, .a = vvvv_x, .b = rm_x, .width = vec_width } else null,
            0x45, 0x47 => .{ .kind = .op, .rd = reg_x, .a = vvvv_x, .b = rm_x, .width = vec_width, .order = .arith },
            else => null,
        };
    }
    if (map != 1) return null;
    if (pp == 0 and w == 0 and vvvv == 0) switch (op) {
        0x28 => return .{ .kind = .move, .rd = reg_x, .a = rm_x, .width = vec_width },
        0x2e => if (!wide_vec) return comparison(m),
        else => {},
    };
    if (pp == 1 and vvvv == 0) switch (op) {
        0x2e => if (w == 0 and !wide_vec) return comparison(m),
        0x6e => if (!wide_vec) return .{ .kind = .move, .rd = reg_x, .a = gpr(m.rm), .width = if (w == 1) 8 else 4 },
        0x7e => if (!wide_vec) return if (gpr(m.rm) == SP) null else .{
            .kind = .move,
            .rd = gpr(m.rm),
            .a = reg_x,
            .width = if (w == 1) 8 else 4,
        },
        0x6f => if (w == 0) return .{ .kind = .move, .rd = reg_x, .a = rm_x, .width = vec_width },
        0x70 => if (w == 0) {
            const imm = r.byte();
            return .{ .kind = .op, .rd = reg_x, .a = rm_x, .width = vec_width, .upper = !wide_vec and imm == 0xee };
        },
        0xd7 => if (w == 0) return if (gpr(m.reg) == SP) null else .{
            .kind = .op,
            .rd = gpr(m.reg),
            .a = rm_x,
            .width = vec_width,
        },
        else => {},
    };
    if (!wide_vec and (pp == 2 or pp == 3) and w == 1) switch (op) {
        0x2a => return .{
            .kind = .op,
            .rd = reg_x,
            .a = gpr(m.rm),
            .b = if (vvvv == m.reg) NO else vvvv_x,
        },
        0x2c => if (pp == 3 and vvvv == 0 and gpr(m.reg) != SP) return .{ .kind = .op, .rd = gpr(m.reg), .a = rm_x },
        else => {},
    };
    if (w != 0) return null;
    const fp_width: u8 = if (pp == 2) 4 else if (pp == 3) 8 else vec_width;
    switch (op) {
        0x51 => if (!wide_vec and (pp == 2 or pp == 3)) return .{
            .kind = .op,
            .rd = reg_x,
            .a = rm_x,
            .b = if (vvvv == m.rm) NO else vvvv_x,
            .width = fp_width,
        },
        0x5a => if (pp == 0 and vvvv == 0) return .{
            .kind = .op,
            .rd = reg_x,
            .a = rm_x,
            .width = vec_width,
        } else if (!wide_vec and (pp == 2 or pp == 3)) return .{
            .kind = .op,
            .rd = reg_x,
            .a = rm_x,
            .b = if (vvvv == m.rm) NO else vvvv_x,
        },
        0x57 => if (pp == 0 or pp == 1) return if (vvvv == m.rm)
            .{ .kind = .imm, .rd = reg_x, .imm = 0, .width = vec_width }
        else
            .{ .kind = .op, .rd = reg_x, .a = vvvv_x, .b = rm_x, .width = vec_width },
        0x58, 0x59 => if (pp == 0 or pp == 1 or ((pp == 2 or pp == 3) and !wide_vec)) return .{
            .kind = .op,
            .rd = reg_x,
            .a = vvvv_x,
            .b = rm_x,
            .width = fp_width,
        },
        0x5c, 0x5e => if (pp == 0 or pp == 1 or ((pp == 2 or pp == 3) and !wide_vec)) return .{
            .kind = .op,
            .rd = reg_x,
            .a = vvvv_x,
            .b = rm_x,
            .width = fp_width,
            .order = .arith,
        },
        0x5f => if (!wide_vec and (pp == 2 or pp == 3)) return .{ .kind = .op, .rd = reg_x, .a = vvvv_x, .b = rm_x },
        0xc6 => if (pp == 0) {
            _ = r.byte();
            return .{ .kind = .op, .rd = reg_x, .a = vvvv_x, .b = rm_x, .width = vec_width, .order = .arith };
        },
        else => {},
    }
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
                .width = vec_width,
                .upper = !wide_vec and op == 0x73 and ext == 3 and count == 8,
            };
        },
        0xef => if (vvvv == m.rm) .{ .kind = .imm, .rd = reg_x, .imm = 0, .width = vec_width } else .{
            .kind = .op,
            .rd = reg_x,
            .a = vvvv_x,
            .b = rm_x,
            .width = vec_width,
        },
        0x76 => if (vvvv == m.rm) .{
            .kind = .imm,
            .rd = reg_x,
            .imm = math.maxInt(u64),
            .width = vec_width,
        } else .{
            .kind = .op,
            .rd = reg_x,
            .a = vvvv_x,
            .b = rm_x,
            .width = vec_width,
        },
        0x74,
        0x75,
        0xd4,
        0xd5,
        0xda,
        0xdb,
        0xdc,
        0xdd,
        0xde,
        0xe0,
        0xe3,
        0xe4,
        0xe5,
        0xeb,
        0xec,
        0xed,
        0xf4,
        0xf5,
        0xf6,
        0xfc...0xfe,
        => .{
            .kind = .op,
            .rd = reg_x,
            .a = vvvv_x,
            .b = rm_x,
            .width = vec_width,
        },
        0x60...0x6d, 0xd8, 0xd9, 0xdf, 0xe8, 0xe9, 0xf8...0xfb => .{
            .kind = .op,
            .rd = reg_x,
            .a = vvvv_x,
            .b = rm_x,
            .width = vec_width,
            .order = .arith,
            .joins = !wide_vec and op == 0x6c,
        },
        else => null,
    };
}

/// 4-byte EVEX (`0x62`): 128/256/512-bit AVX-512 vector ops, 5-bit vector registers (`xmm0..31` / `ymm0..31` /
/// `zmm0..31`), compressed `disp8*N` memory loads/stores, rotates, multiplies, shifts, popcounts, and ternary logic.
fn decodeEvex(r: *Reader) ?Step {
    const p0 = r.byte();
    const p1 = r.byte();
    const p2 = r.byte();
    const op = r.byte();
    // P0 bits 3..2 must be 00 for maps 1..3; P1 bit 2 must be 1; L'L == 3 is reserved without {er}.
    if ((p0 & 0x0c) != 0) return null;
    const map: u8 = p0 & 0x03;
    if (map == 0) return null;
    if ((p1 & 0x04) == 0) return null;
    const ll: u2 = @intCast((p2 >> 5) & 3);
    if (ll == 3) return null;
    // Reject masked (`k != 0`), zeroing (`z != 0`), and broadcast/SAE (`b != 0`) encodings.
    if ((p2 & 0x97) != 0) return null;

    const r3: u8 = (~p0 >> 7) & 1;
    const x_bit: u8 = (~p0 >> 6) & 1;
    const b3: u8 = (~p0 >> 5) & 1;
    const r4: u8 = (~p0 >> 4) & 1;
    const w: u8 = (p1 >> 7) & 1;
    const vvvv_lo: u8 = (~p1 >> 3) & 0xf;
    const pp: u8 = p1 & 3;
    const v4: u8 = (~p2 >> 3) & 1;
    const vvvv: u8 = (v4 << 4) | vvvv_lo;
    const vec_width: u8 = switch (ll) {
        0 => 16,
        1 => 32,
        2 => 64,
        3 => unreachable,
    };

    const mod_is_disp8 = r.at < r.code.len and (r.code[r.at] >> 6) == 1;
    r.rex = (r3 << 2) | (x_bit << 1) | b3;
    var m = modrm(r) orelse return null;
    const reg5: u8 = m.reg | (r4 << 4);
    if (m.rm == NO) {
        if (m.index == NO and x_bit != 0) return null;
        if (map == 1 and vvvv == 0) {
            const mem_info: ?struct { is_store: bool, width: u8 } = switch (op) {
                0x6f => if (pp == 1 or pp == 2 or pp == 3) .{ .is_store = false, .width = vec_width } else null,
                0x7f => if (pp == 1 or pp == 2 or pp == 3) .{ .is_store = true, .width = vec_width } else null,
                0x10 => switch (pp) {
                    0 => if (w == 0) .{ .is_store = false, .width = vec_width } else null,
                    1 => if (w == 1) .{ .is_store = false, .width = vec_width } else null,
                    2 => if (w == 0 and ll == 0) .{ .is_store = false, .width = 4 } else null,
                    3 => if (w == 1 and ll == 0) .{ .is_store = false, .width = 8 } else null,
                    else => null,
                },
                0x11 => switch (pp) {
                    0 => if (w == 0) .{ .is_store = true, .width = vec_width } else null,
                    1 => if (w == 1) .{ .is_store = true, .width = vec_width } else null,
                    2 => if (w == 0 and ll == 0) .{ .is_store = true, .width = 4 } else null,
                    3 => if (w == 1 and ll == 0) .{ .is_store = true, .width = 8 } else null,
                    else => null,
                },
                else => null,
            };
            if (mem_info) |info| {
                if (mod_is_disp8) m.disp *= info.width;
                return if (info.is_store) m.store(vec(reg5), info.width) else m.load(vec(reg5), info.width);
            }
            if (pp == 0 and w == 0 and op == 0x5a and ll == 1) {
                if (mod_is_disp8) m.disp *= 16;
                var s = m.load(vec(reg5), 32) orelse return null;
                s.mem_arith = .widen_f32_f64;
                return s;
            }
        }
        if (ll == 1) {
            if (mod_is_disp8) m.disp *= 32;
            if (map == 2 and pp == 1) {
                if (op == 0xb8) {
                    var s = m.load(vec(reg5), 32) orelse return null;
                    s.a = vec(reg5);
                    s.c = vec(vvvv);
                    s.mem_arith = if (w == 1) .fma3_f64 else .fma3_f32;
                    return s;
                }
                if (op == 0x40 and w == 0) {
                    var s = m.load(vec(reg5), 32) orelse return null;
                    s.c = vec(vvvv);
                    s.mem_arith = .any;
                    return s;
                }
                return null;
            }
            if (map == 1) {
                switch (op) {
                    0x58, 0x59, 0x5c, 0x5e => if ((pp == 0 and w == 0) or (pp == 1 and w == 1)) {
                        var s = m.load(vec(reg5), 32) orelse return null;
                        s.c = vec(vvvv);
                        s.mem_arith = if (op == 0x5c or op == 0x5e) .ordered else .any;
                        return s;
                    },
                    else => {},
                }
                if (pp == 1) {
                    const kind: ?@FieldType(Step, "mem_arith") = if (w == 1) switch (op) {
                        0xd4, 0xdb, 0xeb, 0xef => .any,
                        0x6c, 0x6d, 0xfb => .ordered,
                        else => null,
                    } else switch (op) {
                        0xd5, 0xdc, 0xdd, 0xec, 0xed, 0xfc...0xfe => .any,
                        0x60, 0x61, 0x62, 0x68, 0x69, 0x6a, 0xd8, 0xd9, 0xe8, 0xe9, 0xf8...0xfa => .ordered,
                        else => null,
                    };
                    if (kind) |ma| {
                        var s = m.load(vec(reg5), 32) orelse return null;
                        s.c = vec(vvvv);
                        s.mem_arith = ma;
                        return s;
                    }
                }
            }
        }
        return null;
    }

    const rm5: u8 = m.rm | (x_bit << 4);
    const reg_x = vec(reg5);
    const rm_x = vec(rm5);
    const vvvv_x = vec(vvvv);

    if (map == 3 and pp == 1) {
        if (w == 0 and op == 0x0f) {
            _ = r.byte();
            // EVEX VPALIGNR dst, src1(hi), src2(lo), imm8: vwindow expects `.arith` order (lo, hi).
            return .{ .kind = .op, .rd = reg_x, .a = rm_x, .b = vvvv_x, .width = vec_width, .order = .arith };
        }
        if (op == 0x25) {
            const imm = r.byte();
            if (imm == 0x00) return .{ .kind = .imm, .rd = reg_x, .imm = 0, .width = vec_width };
            if (imm == 0xff) return .{ .kind = .imm, .rd = reg_x, .imm = math.maxInt(u64), .width = vec_width };
            // Bitwise select `0xca`: `(reg & vvvv) | (~reg & rm)` where `reg` is mask, `vvvv` is yes, `rm` is no.
            if (imm == 0xca) {
                return .{
                    .kind = .op,
                    .rd = reg_x,
                    .a = reg_x,
                    .b = rm_x,
                    .c = vvvv_x,
                    .width = vec_width,
                    .order = .pick3,
                };
            }
            return .{ .kind = .op, .rd = reg_x, .a = reg_x, .b = vvvv_x, .c = rm_x, .width = vec_width };
        }
        if (w == 0 and ll == 1) {
            if (op == 0x38) {
                _ = r.byte();
                return .{ .kind = .op, .rd = reg_x, .a = vvvv_x, .b = rm_x, .width = 32, .order = .arith };
            }
            if (op == 0x39 and vvvv == 0) {
                _ = r.byte();
                return .{ .kind = .op, .rd = rm_x, .a = reg_x, .width = 16 };
            }
        }
        if (w == 1 and ll == 2) {
            if (op == 0x3a or op == 0x1a) {
                _ = r.byte();
                return .{ .kind = .op, .rd = reg_x, .a = vvvv_x, .b = rm_x, .width = 64, .order = .arith };
            }
            if ((op == 0x3b or op == 0x1b) and vvvv == 0) {
                _ = r.byte();
                return .{ .kind = .op, .rd = rm_x, .a = reg_x, .width = 32 };
            }
        }
        return null;
    }

    if (map == 2 and pp == 2 and vvvv == 0) {
        if ((op == 0x28 or op == 0x38) and x_bit == 0 and b3 == 0) {
            return .{ .kind = .op, .rd = reg_x, .a = K0 + (m.rm & 7), .width = vec_width };
        }
        if (op == 0x29 and w == 0 and r3 == 0 and r4 == 0) {
            return .{ .kind = .op, .rd = K0 + (m.reg & 7), .a = rm_x, .width = vec_width };
        }
        return null;
    }

    if (map == 2 and pp == 1) {
        if (op == 0xb8) {
            return .{
                .kind = .op,
                .rd = reg_x,
                .a = reg_x,
                .b = vvvv_x,
                .c = rm_x,
                .width = vec_width,
                .order = .fma3,
            };
        }
        if (op == 0xa8) {
            return .{
                .kind = .op,
                .rd = reg_x,
                .a = rm_x,
                .b = reg_x,
                .c = vvvv_x,
                .width = vec_width,
                .order = .fma3,
            };
        }
        if (vvvv == 0) switch (op) {
            0x54 => return if (w == 0) .{ .kind = .op, .rd = reg_x, .a = rm_x, .width = vec_width } else null,
            0x55 => return if (w == 1) .{ .kind = .op, .rd = reg_x, .a = rm_x, .width = vec_width } else null,
            0x58, 0x78, 0x79 => return if (w == 0) .{
                .kind = .op,
                .rd = reg_x,
                .a = rm_x,
                .width = vec_width,
            } else null,
            0x59 => return if (w == 1) .{ .kind = .op, .rd = reg_x, .a = rm_x, .width = vec_width } else null,
            0x7a => return if (w == 0 and x_bit == 0) .{
                .kind = .op,
                .rd = reg_x,
                .a = gpr(m.rm),
                .width = vec_width,
            } else null,
            0x7c => return if (x_bit == 0) .{
                .kind = .op,
                .rd = reg_x,
                .a = gpr(m.rm),
                .width = vec_width,
            } else null,
            else => {},
        };
        return switch (op) {
            0x00 => if (w == 0)
                .{ .kind = .op, .rd = reg_x, .a = vvvv_x, .b = rm_x, .width = vec_width, .order = .arith }
            else
                null,
            0x29 => if (w == 1 and r3 == 0 and r4 == 0)
                .{ .kind = .op, .rd = K0 + (m.reg & 7), .a = vvvv_x, .b = rm_x, .width = vec_width }
            else
                null,
            0x37 => if (w == 1 and r3 == 0 and r4 == 0)
                .{ .kind = .op, .rd = K0 + (m.reg & 7), .a = vvvv_x, .b = rm_x, .width = vec_width, .order = .arith }
            else
                null,
            0x39, 0x3b, 0x3d, 0x3f, 0x40 => .{ .kind = .op, .rd = reg_x, .a = vvvv_x, .b = rm_x, .width = vec_width },
            0x45, 0x46, 0x47 => .{
                .kind = .op,
                .rd = reg_x,
                .a = vvvv_x,
                .b = rm_x,
                .width = vec_width,
                .order = .arith,
            },
            else => null,
        };
    }

    if (map != 1) return null;
    if (pp == 0 and w == 0 and vvvv == 0 and op == 0x28) {
        return .{ .kind = .move, .rd = reg_x, .a = rm_x, .width = vec_width };
    }
    if (pp == 0 and w == 0 and vvvv == 0 and op == 0x5a) {
        return .{ .kind = .op, .rd = reg_x, .a = rm_x, .width = vec_width };
    }
    if (pp == 1 and vvvv == 0) switch (op) {
        0x6f => return .{ .kind = .move, .rd = reg_x, .a = rm_x, .width = vec_width },
        0x6e => return if (ll == 0 and x_bit == 0)
            .{ .kind = .move, .rd = reg_x, .a = gpr(m.rm), .width = if (w == 1) 8 else 4 }
        else
            null,
        0x7e => return if (ll == 0 and x_bit == 0 and gpr(m.rm) != SP)
            .{ .kind = .move, .rd = gpr(m.rm), .a = reg_x, .width = if (w == 1) 8 else 4 }
        else
            null,
        0x70 => if (w == 0) {
            const imm = r.byte();
            return .{ .kind = .op, .rd = reg_x, .a = rm_x, .width = vec_width, .upper = ll == 0 and imm == 0xee };
        },
        else => {},
    };
    switch (op) {
        0x58, 0x59, 0x5c, 0x5e => {
            const valid_fp = switch (pp) {
                0 => w == 0,
                1 => w == 1,
                2 => w == 0 and ll == 0,
                3 => w == 1 and ll == 0,
                else => false,
            };
            if (!valid_fp) return null;
            const fp_width: u8 = if (pp == 2) 4 else if (pp == 3) 8 else vec_width;
            return .{
                .kind = .op,
                .rd = reg_x,
                .a = vvvv_x,
                .b = rm_x,
                .width = fp_width,
                .order = if (op == 0x5c or op == 0x5e) .arith else .none,
            };
        },
        0xc6 => if (pp == 0 and w == 0) {
            _ = r.byte();
            return .{ .kind = .op, .rd = reg_x, .a = vvvv_x, .b = rm_x, .width = vec_width, .order = .arith };
        },
        else => {},
    }
    if (pp != 1) return null;
    switch (op) {
        0x71, 0x72, 0x73 => {
            if (r3 != 0 or r4 != 0) return null;
            const ext = m.reg & 7;
            const valid = switch (op) {
                0x71 => w == 0 and (ext == 2 or ext == 4 or ext == 6),
                0x72 => ext == 0 or ext == 1 or ext == 4 or (w == 0 and (ext == 2 or ext == 6)),
                0x73 => (w == 1 and (ext == 2 or ext == 6)) or (w == 0 and (ext == 3 or ext == 7)),
                else => false,
            };
            if (!valid) return null;
            const count = r.byte();
            return .{
                .kind = .op,
                .rd = vvvv_x,
                .a = rm_x,
                .width = vec_width,
                .upper = ll == 0 and op == 0x73 and ext == 3 and count == 8,
            };
        },
        0xef => return if (vvvv == rm5)
            .{ .kind = .imm, .rd = reg_x, .imm = 0, .width = vec_width }
        else
            .{ .kind = .op, .rd = reg_x, .a = vvvv_x, .b = rm_x, .width = vec_width },
        0xdb, 0xeb => return .{ .kind = .op, .rd = reg_x, .a = vvvv_x, .b = rm_x, .width = vec_width },
        0xdf => return .{ .kind = .op, .rd = reg_x, .a = vvvv_x, .b = rm_x, .width = vec_width, .order = .arith },
        0xd4, 0xf4 => return if (w == 1)
            .{ .kind = .op, .rd = reg_x, .a = vvvv_x, .b = rm_x, .width = vec_width }
        else
            null,
        0xfb, 0x6c, 0x6d => return if (w == 1) .{
            .kind = .op,
            .rd = reg_x,
            .a = vvvv_x,
            .b = rm_x,
            .width = vec_width,
            .order = .arith,
            .joins = ll == 0 and op == 0x6c,
        } else null,
        0x74, 0x75, 0x76 => return if (w == 0 and r3 == 0 and r4 == 0)
            .{ .kind = .op, .rd = K0 + (m.reg & 7), .a = vvvv_x, .b = rm_x, .width = vec_width }
        else
            null,
        0x64, 0x65, 0x66 => return if (w == 0 and r3 == 0 and r4 == 0)
            .{ .kind = .op, .rd = K0 + (m.reg & 7), .a = vvvv_x, .b = rm_x, .width = vec_width, .order = .arith }
        else
            null,
        0xd5, 0xda, 0xdc, 0xdd, 0xde, 0xec, 0xed, 0xf6, 0xfc, 0xfd, 0xfe => return if (w == 0)
            .{ .kind = .op, .rd = reg_x, .a = vvvv_x, .b = rm_x, .width = vec_width }
        else
            null,
        0x60, 0x61, 0x62, 0x67, 0x68, 0x69, 0x6a, 0x6b, 0xd8, 0xd9, 0xe8, 0xe9, 0xf8, 0xf9, 0xfa => return if (w == 0)
            .{ .kind = .op, .rd = reg_x, .a = vvvv_x, .b = rm_x, .width = vec_width, .order = .arith }
        else
            null,
        else => return null,
    }
}

fn comparison(m: Operands) ?Step {
    if (m.rm == NO) return null;
    return .{ .kind = .op, .a = vec(m.reg), .b = vec(m.rm), .order = .compare, .flags_out = true };
}

test "x86_64 decoder handles 256-bit VEX and vzeroupper and rejects malformed VEX prefixes" {
    const t = std.testing;
    // Valid 256-bit VEX (L=1) and vzeroupper:
    // vpaddd ymm6, ymm4, ymm5; vmovdqu ymm4, [rdi+32]; vinserti128 ymm4, ymm5, xmm6, 1;
    // vextracti128 xmm6, ymm4, 1; vzeroupper
    {
        const vpaddd = (Decoder{ .code = "\xc4\xe1\x5d\xfe\xf5" }).decode(0).?;
        try t.expectEqual(@as(@TypeOf(vpaddd.kind), .op), vpaddd.kind);
        try t.expectEqual(@as(u8, FP + 6), vpaddd.rd);
        try t.expectEqual(@as(u8, FP + 4), vpaddd.a);
        try t.expectEqual(@as(u8, FP + 5), vpaddd.b);

        const vload = (Decoder{ .code = "\xc4\xe1\x7e\x6f\x67\x20" }).decode(0).?;
        try t.expectEqual(@as(u8, 32), vload.width);
        try t.expectEqual(@as(u8, FP + 4), vload.rd);
        try t.expectEqual(@as(i64, 32), vload.disp);

        const vins = (Decoder{ .code = "\xc4\xe3\x55\x38\xe6\x01" }).decode(0).?;
        try t.expectEqual(@as(u8, FP + 4), vins.rd);
        try t.expectEqual(@as(u8, FP + 5), vins.a);
        try t.expectEqual(@as(u8, FP + 6), vins.b);

        const vext = (Decoder{ .code = "\xc4\xe3\x7d\x39\xe6\x01" }).decode(0).?;
        try t.expectEqual(@as(u8, FP + 6), vext.rd);
        try t.expectEqual(@as(u8, FP + 4), vext.a);

        const vzero = (Decoder{ .code = "\xc5\xf8\x77" }).decode(0).?;
        try t.expectEqual(@as(@TypeOf(vzero.kind), .vzeroupper), vzero.kind);
        try t.expectEqual(@as(u32, 3), vzero.next);

        // 256-bit vpshufd ymm2, ymm0, 0xb1 (must consume imm8 and advance by 6 bytes) followed by ret.
        const vshuf_stream = "\xc4\xe1\x7d\x70\xd0\xb1\xc3";
        const vshuf = (Decoder{ .code = vshuf_stream }).decode(0).?;
        try t.expectEqual(@as(@TypeOf(vshuf.kind), .op), vshuf.kind);
        try t.expectEqual(@as(u8, FP + 2), vshuf.rd);
        try t.expectEqual(@as(u8, FP + 0), vshuf.a);
        try t.expectEqual(@as(u8, 32), vshuf.width);
        try t.expect(!vshuf.upper);
        try t.expectEqual(@as(u32, 6), vshuf.next);
        try t.expectEqual(@as(@TypeOf(vshuf.kind), .ret), (Decoder{ .code = vshuf_stream }).decode(vshuf.next).?.kind);
        // Truncated 256-bit vpshufd without imm8 must be rejected.
        try t.expectEqual(@as(?Step, null), (Decoder{ .code = "\xc4\xe1\x7d\x70\xd0" }).decode(0));
        // 128-bit vpshufd xmm2, xmm0, 0xee sets `.upper`.
        const vshuf128 = (Decoder{ .code = "\xc4\xe1\x79\x70\xd0\xee" }).decode(0).?;
        try t.expectEqual(@as(u8, 16), vshuf128.width);
        try t.expect(vshuf128.upper);
        try t.expectEqual(@as(u32, 6), vshuf128.next);

        // 2-byte VEX (0xC5): vaddsd, vmulsd (with high dst/vvvv), vmovaps, vpaddd ymm, vmovdqu ymm.
        // vaddsd xmm0, xmm1, xmm2: R'=1, vvvv=1 (~1=0xe), L=0, pp=3 -> b1=0xf3, op=0x58, modrm=0xc2
        const c5_add = (Decoder{ .code = "\xc5\xf3\x58\xc2" }).decode(0).?;
        try t.expectEqual(@as(@TypeOf(c5_add.kind), .op), c5_add.kind);
        try t.expectEqual(@as(u32, 4), c5_add.next);
        try t.expectEqual(@as(u8, 8), c5_add.width);
        try t.expectEqual(@as(u8, FP + 0), c5_add.rd);
        try t.expectEqual(@as(u8, FP + 1), c5_add.a);
        try t.expectEqual(@as(u8, FP + 2), c5_add.b);

        // vmulsd xmm9, xmm10, xmm3: R'=0, vvvv=10 (~10=5), L=0, pp=3 -> b1=0x2b, op=0x59, modrm=0xcb
        const c5_mul = (Decoder{ .code = "\xc5\x2b\x59\xcb" }).decode(0).?;
        try t.expectEqual(@as(@TypeOf(c5_mul.kind), .op), c5_mul.kind);
        try t.expectEqual(@as(u32, 4), c5_mul.next);
        try t.expectEqual(@as(u8, 8), c5_mul.width);
        try t.expectEqual(@as(u8, FP + 9), c5_mul.rd);
        try t.expectEqual(@as(u8, FP + 10), c5_mul.a);
        try t.expectEqual(@as(u8, FP + 3), c5_mul.b);

        // vmovaps xmm9, xmm2: R'=0, vvvv=0 (~0=0xf), L=0, pp=0 -> b1=0x78, op=0x28, modrm=0xca
        const c5_mov = (Decoder{ .code = "\xc5\x78\x28\xca" }).decode(0).?;
        try t.expectEqual(@as(@TypeOf(c5_mov.kind), .move), c5_mov.kind);
        try t.expectEqual(@as(u32, 4), c5_mov.next);
        try t.expectEqual(@as(u8, 16), c5_mov.width);
        try t.expectEqual(@as(u8, FP + 9), c5_mov.rd);
        try t.expectEqual(@as(u8, FP + 2), c5_mov.a);

        // vpaddd ymm6, ymm4, ymm5: R'=1, vvvv=4 (~4=0xb), L=1, pp=1 -> b1=0xdd, op=0xfe, modrm=0xf5
        const c5_vpaddd = (Decoder{ .code = "\xc5\xdd\xfe\xf5" }).decode(0).?;
        try t.expectEqual(@as(@TypeOf(c5_vpaddd.kind), .op), c5_vpaddd.kind);
        try t.expectEqual(@as(u32, 4), c5_vpaddd.next);
        try t.expectEqual(@as(u8, 32), c5_vpaddd.width);
        try t.expectEqual(@as(u8, FP + 6), c5_vpaddd.rd);
        try t.expectEqual(@as(u8, FP + 4), c5_vpaddd.a);
        try t.expectEqual(@as(u8, FP + 5), c5_vpaddd.b);

        // vmovdqu ymm4, [rdi+32]: R'=1, vvvv=0 (~0=0xf), L=1, pp=2 -> b1=0xfe, op=0x6f, modrm=0x67, disp8=0x20
        const c5_vload = (Decoder{ .code = "\xc5\xfe\x6f\x67\x20" }).decode(0).?;
        try t.expectEqual(@as(@TypeOf(c5_vload.kind), .load), c5_vload.kind);
        try t.expectEqual(@as(u32, 5), c5_vload.next);
        try t.expectEqual(@as(u8, 32), c5_vload.width);
        try t.expectEqual(@as(u8, FP + 4), c5_vload.rd);
        try t.expectEqual(@as(u8, RDI), c5_vload.base);
        try t.expectEqual(@as(i64, 32), c5_vload.disp);
    }
    // 66 or REX before C4/C5 (#UD), L=1 on scalar/BMI1/BMI2/vmovd/vmovq/scalar FMA, L=0 on vextracti128,
    // non-zero vvvv on unary ops/rorx, truncated rorx imm8, X'=0 without SIB index, W=1 on vaddsd,
    // invalid vzeroupper encodings, and RSP destinations must all fail to decode.
    for ([_][]const u8{
        "\x66\xc4\xe1\x59\xfe\xf5",
        "\x48\xc4\xe1\x59\xfe\xf5",
        "\x66\xc5\xf8\x77",
        "\x48\xc5\xf8\x77",
        "\x66\xc5\xfb\x58\xc1", // 66 prefix before 2-byte VEX vaddsd (#UD)
        "\x48\xc5\xfb\x58\xc1", // REX prefix before 2-byte VEX vaddsd (#UD)
        "\xc5\xf9\x77", // noncanonical vzeroupper with pp != 0
        "\xc5\xfc\x77", // vzeroall (unsupported by checker)
        "\xc5\x78\x77", // noncanonical vzeroupper with R' != 1
        "\xc5\xf0\x77", // noncanonical vzeroupper with vvvv != 0
        "\xc5\xff\x58\xc1", // noncanonical C5 vaddsd with L=1
        "\xc5\xfe\x10\x07", // noncanonical C5 vmovss [rdi] with L=1
        "\xc5\xfd\x6e\xc0", // C5 vmovd with L=1 (#UD)
        "\xc5\xfd\x7e\xc0", // C5 vmovd gpr, xmm with L=1 (#UD)
        "\xc5\xf0\x28\xc1", // C5 vmovaps with vvvv != 0
        "\xc5\xf1\x6f\xc1", // C5 vmovdqa with vvvv != 0
        "\xc5\xf1\x2e\xc1", // C5 vucomisd with vvvv != 0
        "\xc5\xf9\x7e\xc4", // C5 vmovd rsp, xmm0
        "\xc5\xfb\x58", // truncated C5 vaddsd missing ModRM
        "\xc5\xfb\x10\x44", // truncated C5 vmovsd missing SIB
        "\xc5\xfe\x6f\x87\x01\x02", // truncated C5 vmovdqu missing disp32 bytes
        "\xc5\xf9\x72\xf0", // truncated C5 vpslld missing imm8
        "\xc4\xe1\x71\x6f\xc1", // vmovdqa with vvvv != 0
        "\xc4\xe3\xf3\xf0\xc7\x07", // rorx with vvvv != 0 (#UD)
        "\xc4\xe3\xfb\xf0\xc7", // rorx missing imm8
        "\xc4\xe2\xcd\xf7\xc7", // shlx with L=1 (#UD)
        "\xc4\xe2\xc4\xf2\xc6", // andn with L=1 (#UD)
        "\xc4\xe2\xc9\xf7\xe7", // shlx rsp, rdi, rsi
        "\xc4\xe2\xca\xf7\xe7", // sarx rsp, rdi, rsi
        "\xc4\xe2\xcb\xf7\xe7", // shrx rsp, rdi, rsi
        "\xc4\xe3\xfb\xf0\xe7\x07", // rorx rsp, rdi, 7
        "\xc4\xe2\xc0\xf2\xe6", // andn rsp, rdi, rsi
        "\xc4\xe1\x70\x28\xc1", // vmovaps with vvvv != 0
        "\xc4\xe1\x71\x2e\xc1", // vucomisd with vvvv != 0
        "\xc4\xe1\xf3\x2c\xc0", // vcvttsd2si with vvvv != 0
        "\xc4\xa1\x7b\x58\xc1", // X'=0 on reg-reg vaddsd
        "\xc4\xe1\xfb\x58\xc1", // W=1 on vaddsd
        "\xc4\xe1\xfb\x2c\xe0", // vcvttsd2si rsp, xmm0
        "\xc4\xe1\xf9\x7e\xc4", // vmovq rsp, xmm0
        "\xc4\xe1\xfd\x6e\xc0", // vmovq with L=1 (#UD)
        "\xc4\xe2\xf5\xa9\xc2", // vfmadd213sd with L=1 (#UD)
        "\xc4\xe3\x79\x39\xe6\x01", // vextracti128 with L=0 (#UD)
        "\xc4\xe3\x75\x39\xe6\x01", // vextracti128 with vvvv != 0 (#UD)
    }) |bad| {
        const d: Decoder = .{ .code = bad };
        try t.expectEqual(@as(?Step, null), d.decode(0));
    }
    // vmovd vs vmovq report width 4 vs 8, and SIB vmovsd with r12 index (X'=0) decodes cleanly.
    const vmovd = (Decoder{ .code = "\xc4\xe1\x79\x6e\xc0" }).decode(0).?;
    try t.expectEqual(@as(u8, 4), vmovd.width);
    const vmovq = (Decoder{ .code = "\xc4\xe1\xf9\x6e\xc0" }).decode(0).?;
    try t.expectEqual(@as(u8, 8), vmovq.width);
    // vmovsd xmm9, [r8 + r12*8]: R'=0, X'=0, B'=0, map=1 => b1=0x01, pp=3, vvvv=0 => b2=0x7b, modrm=0x0c, sib=0xe0
    const sib = (Decoder{ .code = "\xc4\x01\x7b\x10\x0c\xe0" }).decode(0).?;
    try t.expectEqual(.load, sib.kind);
    try t.expectEqual(@as(u8, FP + 9), sib.rd);
    try t.expectEqual(@as(u8, 8), sib.base);
    try t.expectEqual(@as(u8, 12), sib.index);
    try t.expectEqual(@as(u8, 8), sib.width);
    try t.expectEqual(check.Order.arith, sib.order);
}

test "x86_64 decoder handles test imm, direct bit counts, bswap, immediate stores, and mem cmp" {
    const t = std.testing;
    // testImm32 (`test r8d, 0x80000000`) and testImm64 (`test r15, -0x80000000`).
    {
        const t32 = (Decoder{ .code = "\x41\xf7\xc0\x00\x00\x00\x80" }).decode(0).?;
        try t.expectEqual(.op, t32.kind);
        try t.expectEqual(@as(u8, 8), t32.a);
        try t.expectEqual(check.Order.compare, t32.order);
        try t.expect(t32.flags_out);
        try t.expectEqual(@as(u32, 7), t32.next);

        const t64 = (Decoder{ .code = "\x49\xf7\xc7\x00\x00\x00\x80" }).decode(0).?;
        try t.expectEqual(.op, t64.kind);
        try t.expectEqual(@as(u8, 15), t64.a);
        try t.expectEqual(check.Order.compare, t64.order);
        try t.expect(t64.flags_out);
        try t.expectEqual(@as(u32, 7), t64.next);
    }
    // Direct popcnt/tzcnt/lzcnt/bsf/bsr across r8..r15 and bswap r12/r15 (32-bit and 64-bit).
    {
        // popcnt r12, r15 (`F3 4D 0F B8 E7`)
        const pop = (Decoder{ .code = "\xf3\x4d\x0f\xb8\xe7" }).decode(0).?;
        try t.expectEqual(@as(u8, 12), pop.rd);
        try t.expectEqual(@as(u8, 15), pop.a);
        try t.expect(pop.flags_out);
        // tzcnt r9d, r14d (`F3 45 0F BC CE`)
        const tzc = (Decoder{ .code = "\xf3\x45\x0f\xbc\xce" }).decode(0).?;
        try t.expectEqual(@as(u8, 9), tzc.rd);
        try t.expectEqual(@as(u8, 14), tzc.a);
        // lzcnt r8, r13 (`F3 4D 0F BD C5`)
        const lzc = (Decoder{ .code = "\xf3\x4d\x0f\xbd\xc5" }).decode(0).?;
        try t.expectEqual(@as(u8, 8), lzc.rd);
        try t.expectEqual(@as(u8, 13), lzc.a);
        // bswap r12d (`41 0F CC`) and bswap r15 (`49 0F CF`)
        const bs12 = (Decoder{ .code = "\x41\x0f\xcc" }).decode(0).?;
        try t.expectEqual(@as(u8, 12), bs12.rd);
        try t.expectEqual(@as(u8, 12), bs12.a);
        const bs15 = (Decoder{ .code = "\x49\x0f\xcf" }).decode(0).?;
        try t.expectEqual(@as(u8, 15), bs15.rd);
        try t.expectEqual(@as(u8, 15), bs15.a);
        // 16-bit ror imm8: ror ax, 8 (`66 C1 C8 08`), ror r12w, 8 (`66 41 C1 CC 08`), ror si, 0 (`66 C1 CE 00`).
        const r16_ax = (Decoder{ .code = "\x66\xc1\xc8\x08" }).decode(0).?;
        try t.expectEqual(.op, r16_ax.kind);
        try t.expectEqual(@as(u8, 0), r16_ax.rd);
        try t.expectEqual(@as(u8, 0), r16_ax.a);
        try t.expect(r16_ax.flags_clobber);
        const r16_r12 = (Decoder{ .code = "\x66\x41\xc1\xcc\x08" }).decode(0).?;
        try t.expectEqual(@as(u8, 12), r16_r12.rd);
        try t.expectEqual(@as(u8, 12), r16_r12.a);
        try t.expect(r16_r12.flags_clobber);
        const r16_zero = (Decoder{ .code = "\x66\xc1\xce\x00" }).decode(0).?;
        try t.expectEqual(@as(u8, 6), r16_zero.rd);
        try t.expect(!r16_zero.flags_clobber);
    }
    // Direct immediate stores: 8/16/32/64-bit with unsigned vs sign-extended 0x80000000.
    {
        // mov byte [rdi+4], 0xab
        const s8 = (Decoder{ .code = "\xc6\x47\x04\xab" }).decode(0).?;
        try t.expectEqual(.store, s8.kind);
        try t.expect(s8.store_imm);
        try t.expectEqual(NO, s8.a);
        try t.expectEqual(@as(u8, 7), s8.base);
        try t.expectEqual(@as(i64, 4), s8.disp);
        try t.expectEqual(@as(u8, 1), s8.width);
        try t.expectEqual(@as(u64, 0xab), s8.imm);
        // mov word [r8], 0xbeef
        const s16 = (Decoder{ .code = "\x66\x41\xc7\x00\xef\xbe" }).decode(0).?;
        try t.expect(s16.store_imm);
        try t.expectEqual(@as(u8, 2), s16.width);
        try t.expectEqual(@as(u64, 0xbeef), s16.imm);
        // mov dword [rdi], 0x80000000 (unsigned u32 -> 0x00000000_80000000)
        const s32 = (Decoder{ .code = "\xc7\x07\x00\x00\x00\x80" }).decode(0).?;
        try t.expect(s32.store_imm);
        try t.expectEqual(@as(u8, 4), s32.width);
        try t.expectEqual(@as(u64, 0x8000_0000), s32.imm);
        // mov qword [rdi], -0x80000000 (sign-extended i32 -> 0xffffffff_80000000)
        const s64 = (Decoder{ .code = "\x48\xc7\x07\x00\x00\x00\x80" }).decode(0).?;
        try t.expect(s64.store_imm);
        try t.expectEqual(@as(u8, 8), s64.width);
        try t.expectEqual(@as(u64, 0xffff_ffff_8000_0000), s64.imm);
    }
    // Compare-with-memory: `cmp r9, [rdi + r12*8]` (3B /r) and `cmp [rdi + 8], r9` (39 /r).
    {
        const cmp_rm = (Decoder{ .code = "\x4e\x3b\x0c\xe7" }).decode(0).?;
        try t.expectEqual(.load, cmp_rm.kind);
        try t.expectEqual(NO, cmp_rm.rd);
        try t.expectEqual(@as(u8, 9), cmp_rm.c);
        try t.expectEqual(@as(u8, 7), cmp_rm.base);
        try t.expectEqual(@as(u8, 12), cmp_rm.index);
        try t.expectEqual(.cmp_reg_mem, cmp_rm.mem_arith);
        try t.expectEqual(check.Order.arith, cmp_rm.order);
        try t.expect(cmp_rm.flags_out);

        const cmp_mr = (Decoder{ .code = "\x4c\x39\x4f\x08" }).decode(0).?;
        try t.expectEqual(.load, cmp_mr.kind);
        try t.expectEqual(NO, cmp_mr.rd);
        try t.expectEqual(@as(u8, 9), cmp_mr.c);
        try t.expectEqual(@as(u8, 7), cmp_mr.base);
        try t.expectEqual(@as(i64, 8), cmp_mr.disp);
        try t.expectEqual(.cmp_mem_reg, cmp_mr.mem_arith);
        try t.expect(cmp_mr.flags_out);

        const cmp_m8 = (Decoder{ .code = "\x80\x7f\x04\xff" }).decode(0).?; // cmp byte ptr [rdi+4], 0xff
        try t.expectEqual(.load, cmp_m8.kind);
        try t.expectEqual(NO, cmp_m8.rd);
        try t.expectEqual(NO, cmp_m8.c);
        try t.expectEqual(@as(u8, 1), cmp_m8.width);
        try t.expectEqual(@as(u64, 0xff), cmp_m8.imm);
        try t.expectEqual(.cmp_mem_imm, cmp_m8.mem_arith);
        try t.expect(cmp_m8.flags_out);

        const cmp_m64_i8 = (Decoder{ .code = "\x48\x83\x7c\x24\x10\x00" }).decode(0).?; // cmp qword ptr [rsp+0x10], 0
        try t.expectEqual(.load, cmp_m64_i8.kind);
        try t.expectEqual(@as(u8, 8), cmp_m64_i8.width);
        try t.expectEqual(@as(u64, 0), cmp_m64_i8.imm);
        try t.expectEqual(SP, cmp_m64_i8.base);
        try t.expectEqual(@as(i64, 0x10), cmp_m64_i8.disp);
        try t.expectEqual(.cmp_mem_imm, cmp_m64_i8.mem_arith);

        // cmp dword ptr [r8+8], 0x12345678
        const cmp_m32_i32 = (Decoder{ .code = "\x41\x81\x78\x08\x78\x56\x34\x12" }).decode(0).?;
        try t.expectEqual(.load, cmp_m32_i32.kind);
        try t.expectEqual(@as(u8, 4), cmp_m32_i32.width);
        try t.expectEqual(@as(u64, 0x12345678), cmp_m32_i32.imm);
        try t.expectEqual(@as(u8, 8), cmp_m32_i32.base);
        try t.expectEqual(.cmp_mem_imm, cmp_m32_i32.mem_arith);

        // Memory-operand BMI1/BMI2 GPR instructions: andn, blsr, bzhi, shrx, rorx.
        const andn_m64 = (Decoder{ .code = "\xc4\xe2\xf0\xf2\x47\x08" }).decode(0).?; // andn rax, rcx, [rdi+8]
        try t.expectEqual(.load, andn_m64.kind);
        try t.expectEqual(@as(u8, 0), andn_m64.rd);
        try t.expectEqual(@as(u8, 1), andn_m64.c);
        try t.expectEqual(@as(u8, 7), andn_m64.base);
        try t.expectEqual(@as(i64, 8), andn_m64.disp);
        try t.expectEqual(@as(u8, 8), andn_m64.width);
        try t.expectEqual(.bmi_mem, andn_m64.mem_arith);
        try t.expect(andn_m64.flags_out);

        const blsr_m32 = (Decoder{ .code = "\xc4\xc2\x48\xf3\x08" }).decode(0).?; // blsr esi, [r8]
        try t.expectEqual(.load, blsr_m32.kind);
        try t.expectEqual(@as(u8, 6), blsr_m32.rd);
        try t.expectEqual(NO, blsr_m32.c);
        try t.expectEqual(@as(u8, 8), blsr_m32.base);
        try t.expectEqual(@as(u8, 4), blsr_m32.width);
        try t.expectEqual(.bmi_mem, blsr_m32.mem_arith);
        try t.expect(blsr_m32.flags_clobber);

        const bzhi_m64 = (Decoder{ .code = "\xc4\xe2\xe8\xf5\x54\x24\x10" }).decode(0).?; // bzhi rdx, [rsp+0x10], rdx
        try t.expectEqual(.load, bzhi_m64.kind);
        try t.expectEqual(@as(u8, 2), bzhi_m64.rd);
        try t.expectEqual(@as(u8, 2), bzhi_m64.c);
        try t.expectEqual(SP, bzhi_m64.base);
        try t.expectEqual(@as(i64, 0x10), bzhi_m64.disp);
        try t.expectEqual(.bmi_mem, bzhi_m64.mem_arith);
        try t.expect(bzhi_m64.flags_clobber);

        const shrx_m64 = (Decoder{ .code = "\xc4\x02\xf3\xf7\x0c\xce" }).decode(0).?; // shrx r9, [r14+r9*8], rcx
        try t.expectEqual(.load, shrx_m64.kind);
        try t.expectEqual(@as(u8, 9), shrx_m64.rd);
        try t.expectEqual(@as(u8, 1), shrx_m64.c);
        try t.expectEqual(@as(u8, 14), shrx_m64.base);
        try t.expectEqual(@as(u8, 9), shrx_m64.index);
        try t.expectEqual(@as(u8, 8), shrx_m64.width);
        try t.expectEqual(.bmi_mem, shrx_m64.mem_arith);
        try t.expect(!shrx_m64.flags_out and !shrx_m64.flags_clobber);

        const rorx_m64 = (Decoder{ .code = "\xc4\xe3\xfb\xf0\x47\x08\x07" }).decode(0).?; // rorx rax, [rdi+8], 7
        try t.expectEqual(.load, rorx_m64.kind);
        try t.expectEqual(@as(u8, 0), rorx_m64.rd);
        try t.expectEqual(NO, rorx_m64.c);
        try t.expectEqual(@as(u8, 7), rorx_m64.base);
        try t.expectEqual(@as(i64, 8), rorx_m64.disp);
        try t.expectEqual(@as(u8, 8), rorx_m64.width);
        try t.expectEqual(@as(u32, 7), rorx_m64.next);
        try t.expectEqual(.bmi_mem, rorx_m64.mem_arith);
    }
    // Rejections: malformed testImm, rsp targets on bit counts / bswap, invalid storeImm / mem cmp encodings.
    for ([_][]const u8{
        "\x66\xf7\xc0\x01\x00", // 16-bit test imm
        "\x48\xf7\xc8\x01\x00\x00\x00", // f7 /1 (not /0)
        "\x4c\xf7\xc0\x01\x00\x00\x00", // spurious REX.R on f7 /0
        "\x48\xf7\xc4\x01\x00\x00\x00", // test rsp, imm32
        "\x48\xf7\xc0\x01\x00", // truncated test imm32
        "\xf3\x48\x0f\xb8\xe0", // popcnt rsp, rax
        "\xf3\x48\x0f\xbc\xe0", // tzcnt rsp, rax
        "\xf3\x48\x0f\xbd\xe0", // lzcnt rsp, rax
        "\x48\x0f\xbc\xe0", // bsf rsp, rax
        "\x48\x0f\xbd\xe0", // bsr rsp, rax
        "\x0f\xcc", // bswap esp
        "\x48\x0f\xcc", // bswap rsp
        "\x66\x0f\xc8", // 16-bit bswap (undefined)
        "\x66\x48\xc1\xc8\x08", // 66 + REX.W ror
        "\x66\x44\xc1\xc8\x08", // spurious REX.R on 16-bit ror
        "\x66\xc1\xcc\x08", // 16-bit ror sp
        "\x66\xc1\x08\x08", // 16-bit memory ror [rax]
        "\x66\xc1\xe0\x08", // 16-bit shl (unsupported /4)
        "\x66\xd3\xc8", // 16-bit variable ror cl
        "\xc6\xc0\x01", // reg-reg c6
        "\xc6\x4f\x00\x01", // c6 /1 (not /0)
        "\x48\xc6\x07\x01", // REX.W c6
        "\x66\xc6\x07\x01", // 66 c6
        "\x66\x48\xc7\x07\x01\x00\x00\x00", // 66 + REX.W c7
        "\x4c\xc7\x07\x01\x00\x00\x00", // spurious REX.R on c7 /0
        "\xc7\x07\x01\x00", // truncated c7 imm32
        "\x48\xc7\x05\x00\x00\x00\x00\x01\x00\x00\x00", // RIP-relative c7
        "\x3b\x07", // 32-bit cmp reg, [mem] (missing REX.W)
        "\x39\x07", // 32-bit cmp [mem], reg (missing REX.W)
        "\x48\x3b\x05\x00\x00\x00\x00", // RIP-relative cmp reg, [mem]
        "\x48\x39\x05\x00\x00\x00\x00", // RIP-relative cmp [mem], reg
        "\x48\x80\x3f\x01", // REX.W cmp byte [rdi], 1
        "\x4c\x83\x3f\x00", // spurious REX.R on cmp [rdi], 0
        "\x66\x83\x3f\x00", // 16-bit cmp [rdi], 0
        "\xc4\xe2\xf4\xf2\x07", // L=1 andn [rdi]
        "\xc4\xe2\xf0\xf2\x27", // andn rsp, rcx, [rdi]
        "\xc4\xe2\xf0\xf2\x05\x00\x00\x00\x00", // RIP-relative andn
        "\xc4\x62\x48\xf3\x07", // blsr with R=1
        "\xc4\xe2\x48\xf3\x07", // f3 /0 (invalid ext)
        "\xc4\xe2\xd8\xf3\x0f", // blsr rsp, [rdi]
        "\xc4\xe3\xfb\xf0\x07", // truncated rorx [rdi] (missing imm8)
        "\xc4\xe3\xf3\xf0\x07\x01", // rorx with vvvv != 0
        "\x48\x83\x3d\x00\x00\x00\x00\x00", // RIP-relative cmp [rip], 0
        "\x48\x81\x3f\x01\x00", // truncated cmp [rdi], imm32
        "\x66\xf3\x0f\xb8\xc1", // 16-bit popcnt ax, cx (conflicting 66 + F3)
        "\xf3\x66\x0f\xbc\xc1", // 16-bit tzcnt ax, cx (conflicting F3 + 66)
        "\x66\xf3\x0f\xbd\xc1", // 16-bit lzcnt ax, cx (conflicting 66 + F3)
        "\x66\x66\x90", // duplicate 0x66 prefix
        "\xf0\xf0\x0f\xb1\x07", // duplicate LOCK prefix
        "\xf0\xf3\x90", // LOCK + PAUSE
        "\xf0\xf2\x90", // LOCK + REPNE + NOP
    }) |bad| {
        try t.expectEqual(@as(?Step, null), (Decoder{ .code = bad }).decode(0));
    }
}

test "x86_64 decoder handles movsx/movsxd, sign-extending loads, and bt imm8" {
    const t = std.testing;
    // Register-to-register movsx8, movsx16, movsxd (including dil/bpl and r8..r15).
    {
        // movsx rax, dil (`48 0F BE C7`)
        const sx8 = (Decoder{ .code = "\x48\x0f\xbe\xc7" }).decode(0).?;
        try t.expectEqual(.op, sx8.kind);
        try t.expectEqual(@as(u8, RAX), sx8.rd);
        try t.expectEqual(@as(u8, RDI), sx8.a);
        try t.expectEqual(@as(u32, 4), sx8.next);

        // movsx r12, r15b (`4D 0F BE E7`)
        const sx8_hi = (Decoder{ .code = "\x4d\x0f\xbe\xe7" }).decode(0).?;
        try t.expectEqual(.op, sx8_hi.kind);
        try t.expectEqual(@as(u8, 12), sx8_hi.rd);
        try t.expectEqual(@as(u8, 15), sx8_hi.a);

        // movsx r9, r14w (`4D 0F BF CE`)
        const sx16 = (Decoder{ .code = "\x4d\x0f\xbf\xce" }).decode(0).?;
        try t.expectEqual(.op, sx16.kind);
        try t.expectEqual(@as(u8, 9), sx16.rd);
        try t.expectEqual(@as(u8, 14), sx16.a);

        // movsxd r12, r15d (`4D 63 E7`)
        const sxd = (Decoder{ .code = "\x4d\x63\xe7" }).decode(0).?;
        try t.expectEqual(.op, sxd.kind);
        try t.expectEqual(@as(u8, 12), sxd.rd);
        try t.expectEqual(@as(u8, 15), sxd.a);
        try t.expectEqual(@as(u32, 3), sxd.next);
    }
    // Sign-extending base and SIB-indexed loads (1/2/4-byte) report `.signed = true`.
    {
        // movsx rax, byte [rdi + 4] (`48 0F BE 47 04`)
        const l8 = (Decoder{ .code = "\x48\x0f\xbe\x47\x04" }).decode(0).?;
        try t.expectEqual(.load, l8.kind);
        try t.expect(l8.signed);
        try t.expectEqual(@as(u8, 1), l8.width);
        try t.expectEqual(@as(u8, RAX), l8.rd);
        try t.expectEqual(@as(u8, RDI), l8.base);
        try t.expectEqual(@as(i64, 4), l8.disp);

        // movsx r8, word [rbp + 0] (`4C 0F BF 45 00`)
        const l16 = (Decoder{ .code = "\x4c\x0f\xbf\x45\x00" }).decode(0).?;
        try t.expectEqual(.load, l16.kind);
        try t.expect(l16.signed);
        try t.expectEqual(@as(u8, 2), l16.width);
        try t.expectEqual(@as(u8, 8), l16.rd);
        try t.expectEqual(@as(u8, RBP), l16.base);

        // movsxd r12, dword [rsp + 16] (`4C 63 64 24 10`)
        const l32 = (Decoder{ .code = "\x4c\x63\x64\x24\x10" }).decode(0).?;
        try t.expectEqual(.load, l32.kind);
        try t.expect(l32.signed);
        try t.expectEqual(@as(u8, 4), l32.width);
        try t.expectEqual(@as(u8, 12), l32.rd);
        try t.expectEqual(SP, l32.base);
        try t.expectEqual(@as(i64, 16), l32.disp);

        // movsx r9, byte [r8 + r12*2 + 4] (`4F 0F BE 4C 60 04`)
        const li8 = (Decoder{ .code = "\x4f\x0f\xbe\x4c\x60\x04" }).decode(0).?;
        try t.expectEqual(.load, li8.kind);
        try t.expect(li8.signed);
        try t.expectEqual(@as(u8, 1), li8.width);
        try t.expectEqual(@as(u8, 9), li8.rd);
        try t.expectEqual(@as(u8, 8), li8.base);
        try t.expectEqual(@as(u8, 12), li8.index);
        try t.expectEqual(@as(i64, 4), li8.disp);
        try t.expectEqual(check.Order.arith, li8.order);

        // movsxd rax, dword [rdi + rsi*4] (`48 63 04 B7`)
        const li32 = (Decoder{ .code = "\x48\x63\x04\xb7" }).decode(0).?;
        try t.expectEqual(.load, li32.kind);
        try t.expect(li32.signed);
        try t.expectEqual(@as(u8, 4), li32.width);
        try t.expectEqual(@as(u8, RAX), li32.rd);
        try t.expectEqual(@as(u8, RDI), li32.base);
        try t.expectEqual(@as(u8, RSI), li32.index);
        try t.expectEqual(check.Order.arith, li32.order);
    }
    // 64-bit `bt r64, imm8` (`REX.W 0F BA /4 ib`).
    {
        // bt rax, 32 (`48 0F BA E0 20`)
        const bt0 = (Decoder{ .code = "\x48\x0f\xba\xe0\x20" }).decode(0).?;
        try t.expectEqual(.op, bt0.kind);
        try t.expectEqual(NO, bt0.rd);
        try t.expectEqual(@as(u8, RAX), bt0.a);
        try t.expectEqual(check.Order.compare, bt0.order);
        try t.expect(bt0.flags_out);
        try t.expectEqual(@as(u32, 5), bt0.next);

        // bt r15, 63 (`49 0F BA E7 3F`)
        const bt63 = (Decoder{ .code = "\x49\x0f\xba\xe7\x3f" }).decode(0).?;
        try t.expectEqual(.op, bt63.kind);
        try t.expectEqual(NO, bt63.rd);
        try t.expectEqual(@as(u8, 15), bt63.a);
        try t.expectEqual(check.Order.compare, bt63.order);
        try t.expect(bt63.flags_out);
        try t.expectEqual(@as(u32, 5), bt63.next);
    }
    // Rejections: non-REX.W movsx/movsxd/bt, rsp destinations, 66 prefix, RIP-relative, spurious REX.R, truncated bt.
    for ([_][]const u8{
        "\x0f\xbe\xc7", // 32-bit movsx
        "\x0f\xbf\xc7", // 32-bit movsx
        "\x63\xc7", // 32-bit movsxd
        "\x0f\xbe\x07", // 32-bit movsx load
        "\x0f\xbf\x07", // 32-bit movsx load
        "\x63\x07", // 32-bit movsxd load
        "\x48\x0f\xbe\xe0", // movsx rsp, al
        "\x48\x0f\xbf\xe0", // movsx rsp, ax
        "\x48\x63\xe0", // movsxd rsp, eax
        "\x48\x0f\xbe\x27", // movsx rsp, byte [rdi]
        "\x48\x0f\xbf\x27", // movsx rsp, word [rdi]
        "\x48\x63\x27", // movsxd rsp, dword [rdi]
        "\x66\x48\x0f\xbe\xc7", // 66 + REX.W movsx8
        "\x66\x48\x0f\xbf\xc7", // 66 + REX.W movsx16
        "\x66\x48\x63\xc7", // 66 + REX.W movsxd
        "\x48\x0f\xbe\x05\x00\x00\x00\x00", // RIP-relative movsx8
        "\x48\x0f\xbf\x05\x00\x00\x00\x00", // RIP-relative movsx16
        "\x48\x63\x05\x00\x00\x00\x00", // RIP-relative movsxd
        "\x0f\xba\xe0\x20", // 32-bit bt
        "\x66\x48\x0f\xba\xe0\x20", // 66 + bt
        "\x4c\x0f\xba\xe0\x20", // spurious REX.R on bt
        "\x48\x0f\xba\xe4\x20", // bt rsp, 32
        "\x48\x0f\xba\x27\x20", // memory bt
        "\x48\x0f\xba\xe0", // truncated bt imm8
        "\x48\x0f\xba\xc0\x20", // invalid 0F BA /0
        "\x48\x0f\xba\xd8\x20", // invalid 0F BA /3
        "\x48\x0f\xba\xf0\x20", // invalid 0F BA /6 (btr)
        "\x48\x0f\xba\xf8\x20", // invalid 0F BA /7 (btc)
        "\xf0\x48\x0f\xbe\xc7", // LOCK + movsx8
        "\xf2\x48\x0f\xbf\xc7", // F2 + movsx16
        "\xf3\x48\x63\xc7", // F3 + movsxd
        "\xf0\x48\x0f\xba\xe0\x20", // LOCK + bt
        "\xf2\x48\x0f\xba\xe0\x20", // F2 + bt
        "\xf3\x48\x0f\xba\xe0\x20", // F3 + bt
        "\x48\x0f\xbe\x44", // truncated SIB on movsx8 load
        "\x48\x63\x87\x01\x02", // truncated disp32 on movsxd load
    }) |bad| {
        try t.expectEqual(@as(?Step, null), (Decoder{ .code = bad }).decode(0));
    }
}

test "x86_64 decoder handles movzx r32, r8/r16 and rejects high-byte, prefixed, and rsp forms" {
    const t = std.testing;
    // Valid movzx8 (with and without REX, including sil/dil/bpl and r8..r15), movzx16, and mov r32, r32.
    {
        const m8_low = (Decoder{ .code = "\x0f\xb6\xfb" }).decode(0).?; // movzx edi, bl
        try t.expectEqual(.mask, m8_low.kind);
        try t.expectEqual(@as(u8, 7), m8_low.rd);
        try t.expectEqual(@as(u8, 3), m8_low.a);
        try t.expectEqual(@as(u64, 0xff), m8_low.keep);
        try t.expectEqual(@as(u32, 3), m8_low.next);

        const m8_sil = (Decoder{ .code = "\x40\x0f\xb6\xc6" }).decode(0).?; // movzx eax, sil
        try t.expectEqual(.mask, m8_sil.kind);
        try t.expectEqual(@as(u8, 0), m8_sil.rd);
        try t.expectEqual(@as(u8, 6), m8_sil.a);
        try t.expectEqual(@as(u64, 0xff), m8_sil.keep);
        try t.expectEqual(@as(u32, 4), m8_sil.next);

        const m8_spl = (Decoder{ .code = "\x40\x0f\xb6\xc4" }).decode(0).?; // movzx eax, spl
        try t.expectEqual(.mask, m8_spl.kind);
        try t.expectEqual(@as(u8, 0), m8_spl.rd);
        try t.expectEqual(SP, m8_spl.a);
        try t.expectEqual(@as(u64, 0xff), m8_spl.keep);
        try t.expectEqual(@as(u32, 4), m8_spl.next);

        const m8_hi = (Decoder{ .code = "\x45\x0f\xb6\xe7" }).decode(0).?; // movzx r12d, r15b
        try t.expectEqual(.mask, m8_hi.kind);
        try t.expectEqual(@as(u8, 12), m8_hi.rd);
        try t.expectEqual(@as(u8, 15), m8_hi.a);
        try t.expectEqual(@as(u64, 0xff), m8_hi.keep);

        const m16_si = (Decoder{ .code = "\x0f\xb7\xc6" }).decode(0).?; // movzx eax, si
        try t.expectEqual(.mask, m16_si.kind);
        try t.expectEqual(@as(u8, 0), m16_si.rd);
        try t.expectEqual(@as(u8, 6), m16_si.a);
        try t.expectEqual(@as(u64, 0xffff), m16_si.keep);
        try t.expectEqual(@as(u32, 3), m16_si.next);

        const m16_hi = (Decoder{ .code = "\x45\x0f\xb7\xc7" }).decode(0).?; // movzx r8d, r15w
        try t.expectEqual(.mask, m16_hi.kind);
        try t.expectEqual(@as(u8, 8), m16_hi.rd);
        try t.expectEqual(@as(u8, 15), m16_hi.a);
        try t.expectEqual(@as(u64, 0xffff), m16_hi.keep);

        const m32 = (Decoder{ .code = "\x45\x89\xf8" }).decode(0).?; // mov r8d, r15d
        try t.expectEqual(.mask, m32.kind);
        try t.expectEqual(@as(u8, 8), m32.rd);
        try t.expectEqual(@as(u8, 15), m32.a);
        try t.expectEqual(@as(u64, 0xffff_ffff), m32.keep);

        // High-8-bit `movzx r32, ah/ch/dh/bh` (no REX, rm=4..7) decodes as `.op` reading parent GPR 0..3.
        for ([_][3]u8{
            .{ 0x0f, 0xb6, 0xc4 }, // movzx eax, ah
            .{ 0x0f, 0xb6, 0xc5 }, // movzx eax, ch
            .{ 0x0f, 0xb6, 0xc6 }, // movzx eax, dh
            .{ 0x0f, 0xb6, 0xc7 }, // movzx eax, bh
        }, 0..) |enc, parent| {
            const hi = (Decoder{ .code = &enc }).decode(0).?;
            try t.expectEqual(.op, hi.kind);
            try t.expectEqual(@as(u8, 0), hi.rd);
            try t.expectEqual(@as(u8, @intCast(parent)), hi.a);
            try t.expectEqual(@as(u32, 3), hi.next);
        }
    }
    for ([_][]const u8{
        "\x0f\xb6\xe4", // movzx esp, ah
        "\x0f\xb6\xe0", // movzx esp, al
        "\x41\x0f\xb6\xe0", // movzx esp, r8b
        "\x0f\xb7\xe0", // movzx esp, ax
        "\x41\x0f\xb7\xe0", // movzx esp, r8w
        "\x66\x0f\xb6\xc0", // 16-bit movzx ax, al (leaves upper 48 bits intact)
        "\x66\x0f\xb7\xc0", // 16-bit movzx ax, ax
        "\xf3\x0f\xb6\xc0", // spurious F3 prefix on movzx8
        "\xf2\x0f\xb7\xc0", // spurious F2 prefix on movzx16
        "\x89\xc4", // mov esp, eax
        "\x66\x48\x0f\x7e\xc4", // SSE2 movq rsp, xmm0
        "\x66\x0f\xd7\xe0", // SSE2 pmovmskb esp, xmm0
    }) |bad| {
        try t.expectEqual(@as(?Step, null), (Decoder{ .code = bad }).decode(0));
    }
    // RIP-relative patch byte validation rejects mismatched REX.R, ModRM reg, recorded rd, opcode, and RSP.
    const lea_r8 = "\x4c\x8d\x05\x00\x00\x00\x00";
    const mov_r8 = "\x4c\x8b\x05\x00\x00\x00\x00";
    try t.expectEqual(@as(u32, 0), ripPatchPos(lea_r8, 3, 8, 0x8d));
    try t.expectEqual(@as(u32, 0), ripPatchPos(mov_r8, 3, 8, 0x8b));
    try t.expectEqual(math.maxInt(u32), ripPatchPos("\x48\x8d\x05\x00\x00\x00\x00", 3, 8, 0x8d)); // dropped REX.R
    try t.expectEqual(math.maxInt(u32), ripPatchPos("\x4c\x8d\x0d\x00\x00\x00\x00", 3, 8, 0x8d)); // wrong ModRM reg
    try t.expectEqual(math.maxInt(u32), ripPatchPos(lea_r8, 3, 0, 0x8d)); // wrong recorded rd
    try t.expectEqual(math.maxInt(u32), ripPatchPos(lea_r8, 3, 8, 0x8b)); // lea where slot load required
    try t.expectEqual(math.maxInt(u32), ripPatchPos(mov_r8, 3, 8, 0x8d)); // mov where lea required
    try t.expectEqual(math.maxInt(u32), ripPatchPos("\x48\x8d\x25\x00\x00\x00\x00", 3, 4, 0x8d)); // rsp target
    try t.expectEqual(math.maxInt(u32), ripPatchPos(lea_r8[0..6], 3, 8, 0x8d)); // truncated disp32
}

test "x86_64 decoder rejects REX.B 90 and prefixed/high-byte forms, decodes narrow32 ops" {
    const t = std.testing;
    // Valid NOP encodings (REX.B == 0 or no REX).
    for ([_][]const u8{ "\x90", "\x40\x90", "\x48\x90", "\x66\x90", "\x66\x48\x90", "\xf3\x90" }) |ok_nop| {
        const s = (Decoder{ .code = ok_nop }).decode(0).?;
        try t.expectEqual(.nop, s.kind);
        try t.expectEqual(@as(u32, @intCast(ok_nop.len)), s.next);
    }
    // `0x90` with REX.B=1 is `xchg rAX, r8` (not `nop`), plus 16-bit push/pop/mov-imm, prefixed jumps/int3, high-byte
    // reg.
    for ([_][]const u8{
        "\x41\x90", // xchg eax, r8d
        "\x49\x90", // xchg rax, r8
        "\x43\x90", // REX.XB xchg eax, r8d
        "\x45\x90", // REX.RB xchg eax, r8d
        "\x4f\x90", // REX.WRXB xchg rax, r8
        "\x66\x41\x90", // xchg ax, r8w
        "\x66\x49\x90", // 66 REX.WB xchg rax, r8
        "\xf3\x41\x90", // F3 + REX.B 90
        "\x66\x50", // 16-bit push ax
        "\x66\x58", // 16-bit pop ax
        "\x54", // push rsp
        "\x5c", // pop rsp
        "\xbc\x00\x00\x00\x00", // mov esp, 0
        "\x48\xbc\x00\x00\x00\x00\x00\x00\x00\x00", // mov rsp, 0
        "\x66\xb8\x01\x00", // 16-bit mov ax, imm16
        "\x0f\x2a\xc0", // unprefixed MMX cvtpi2ps
        "\x0f\x2c\xc0", // unprefixed MMX cvttps2pi
        "\x66\x0f\x2a\xc0", // 66 MMX cvtpi2pd
        "\x66\x0f\x2c\xc0", // 66 MMX cvttpd2pi
        "\xf2\x0f\x2c\xe0", // cvttsd2si esp, xmm0
        "\xf3\x0f\x2c\xe0", // cvttss2si esp, xmm0
        "\xf2\x48\x0f\x2c\xe0", // cvttsd2si rsp, xmm0
        "\x40\xcc", // REX + int3
        "\x66\xcc", // 66 + int3
        "\x48\xeb\x00", // REX + jmp rel8
        "\x66\xe9\x00\x00\x00\x00", // 66 + jmp rel32
        "\x48\x74\x00", // REX + jz rel8
        "\x66\x0f\x84\x00\x00\x00\x00", // 66 + jz rel32
        "\x88\x27", // mov [rdi], ah (no REX, reg=4)
        "\x8a\x27", // mov ah, [rdi]
        "\x38\x27", // cmp [rdi], ah
        "\x86\x27", // xchg [rdi], ah
        "\xf0\x0f\xc0\x27", // lock xadd [rdi], ah
        "\xf0\x0f\xb0\x27", // lock cmpxchg [rdi], ah
        "\x8d\x05\x00\x00\x00\x00", // 32-bit RIP-relative lea
        "\x8d\x27", // 32-bit lea esp, [rdi]
        "\x66\x8d\x47\x04", // 16-bit lea
        "\x66\x83\xc0\x01", // 16-bit add ax, 1
        "\x83\xec\x08", // 32-bit sub esp, 8
        "\x66\x6b\xc7\x03", // 16-bit imul ax, di, 3
        "\x6b\xe7\x03", // 32-bit imul esp, edi, 3
        "\x66\xc1\xe0\x03", // 16-bit shl ax, 3
        "\x66\xd3\xe0", // 16-bit shl ax, cl
        "\x66\xf7\xd8", // 16-bit neg ax
        "\x44\xf7\xd8", // spurious REX.R on neg eax
        "\xf7\xdc", // 32-bit neg esp
        "\xc4\xe2\x49\xf7\xe7", // 32-bit shlx esp, edi, esi
        "\xc4\xe2\x4d\xf7\xc7", // 32-bit shlx with L=1
        "\x48\x87\x27", // xchg [rdi], rsp
        "\xf0\x48\x0f\xc1\x27", // lock xadd [rdi], rsp
        "\x48\x0f\xba\xec\x01", // bts rsp, 1
        "\xc4\xe2\x48\xf2\xe7", // 32-bit andn esp, esi, edi
    }) |bad| {
        try t.expectEqual(@as(?Step, null), (Decoder{ .code = bad }).decode(0));
    }
    // `66 31 c0` (`xor ax, ax`) leaves upper 48 bits intact, so it must decode as `.op`, not `.imm = 0`.
    const xor16 = (Decoder{ .code = "\x66\x31\xc0" }).decode(0).?;
    try t.expectEqual(.op, xor16.kind);
    try t.expectEqual(@as(u8, RAX), xor16.rd);
    try t.expectEqual(@as(u8, RAX), xor16.a);

    // 32-bit narrow ALU, LEA, imul, shifts, neg, and BMI1/BMI2.
    const lea32 = (Decoder{ .code = "\x8d\x47\x05" }).decode(0).?; // lea eax, [rdi + 5]
    try t.expectEqual(.op, lea32.kind);
    try t.expectEqual(@as(u8, RAX), lea32.rd);
    try t.expectEqual(@as(u8, RDI), lea32.a);
    try t.expectEqual(NO, lea32.b);

    const lea32_sib = (Decoder{ .code = "\x44\x8d\x44\xb7\x08" }).decode(0).?; // lea r8d, [rdi + rsi*4 + 8]
    try t.expectEqual(.op, lea32_sib.kind);
    try t.expectEqual(@as(u8, 8), lea32_sib.rd);
    try t.expectEqual(@as(u8, RDI), lea32_sib.a);
    try t.expectEqual(@as(u8, RSI), lea32_sib.b);
    try t.expectEqual(check.Order.arith, lea32_sib.order);

    const add32_imm = (Decoder{ .code = "\x81\xc0\xb9\x79\x37\x9e" }).decode(0).?; // add eax, 0x9e3779b9
    try t.expectEqual(.op, add32_imm.kind);
    try t.expectEqual(@as(u8, RAX), add32_imm.rd);
    try t.expectEqual(@as(u8, RAX), add32_imm.a);
    try t.expect(add32_imm.flags_out);

    const cmp32_imm = (Decoder{ .code = "\x83\xff\xff" }).decode(0).?; // cmp edi, -1
    try t.expectEqual(.op, cmp32_imm.kind);
    try t.expectEqual(NO, cmp32_imm.rd);
    try t.expectEqual(@as(u8, RDI), cmp32_imm.a);
    try t.expect(cmp32_imm.flags_out);

    const imul32 = (Decoder{ .code = "\x69\xc7\x6b\xca\xeb\x85" }).decode(0).?; // imul eax, edi, 0x85ebca6b
    try t.expectEqual(.op, imul32.kind);
    try t.expectEqual(@as(u8, RAX), imul32.rd);
    try t.expectEqual(@as(u8, RDI), imul32.b);
    try t.expect(!imul32.flags_out);
    try t.expect(imul32.flags_clobber);

    // Valid REX.B encodings targeting R12 (opcode low bits == 4, REX.B == 1) remain accepted.
    const push_r12 = (Decoder{ .code = "\x41\x54" }).decode(0).?;
    try t.expectEqual(.push, push_r12.kind);
    try t.expectEqual(@as(u8, 12), push_r12.a);
    const pop_r12 = (Decoder{ .code = "\x41\x5c" }).decode(0).?;
    try t.expectEqual(.pop, pop_r12.kind);
    try t.expectEqual(@as(u8, 12), pop_r12.rd);
    const mov_r12d = (Decoder{ .code = "\x41\xbc\x07\x00\x00\x00" }).decode(0).?;
    try t.expectEqual(.imm, mov_r12d.kind);
    try t.expectEqual(@as(u8, 12), mov_r12d.rd);
    try t.expectEqual(@as(u64, 7), mov_r12d.imm);

    const shl32 = (Decoder{ .code = "\xc1\xe0\x05" }).decode(0).?; // shl eax, 5
    try t.expectEqual(.op, shl32.kind);
    try t.expectEqual(@as(u8, RAX), shl32.rd);
    try t.expectEqual(@as(u8, RAX), shl32.a);
    try t.expect(!shl32.flags_out);
    try t.expect(shl32.flags_clobber);

    const shl32_zero = (Decoder{ .code = "\xc1\xe0\x20" }).decode(0).?; // shl eax, 32 (masked count 0: preserves flags)
    try t.expectEqual(.op, shl32_zero.kind);
    try t.expect(!shl32_zero.flags_out);
    try t.expect(!shl32_zero.flags_clobber);

    const shr32_cl = (Decoder{ .code = "\xd3\xe8" }).decode(0).?; // shr eax, cl
    try t.expectEqual(.op, shr32_cl.kind);
    try t.expectEqual(@as(u8, RAX), shr32_cl.rd);
    try t.expectEqual(@as(u8, RAX), shr32_cl.a);
    try t.expectEqual(@as(u8, RCX), shr32_cl.b);
    try t.expect(!shr32_cl.flags_out);
    try t.expect(shr32_cl.flags_clobber);

    const neg32_s = (Decoder{ .code = "\x41\xf7\xd8" }).decode(0).?; // neg r8d
    try t.expectEqual(.op, neg32_s.kind);
    try t.expectEqual(@as(u8, 8), neg32_s.rd);
    try t.expectEqual(@as(u8, 8), neg32_s.a);

    const shlx32 = (Decoder{ .code = "\xc4\xe2\x49\xf7\xc7" }).decode(0).?; // shlx eax, edi, esi
    try t.expectEqual(.op, shlx32.kind);
    try t.expectEqual(@as(u8, RAX), shlx32.rd);
    try t.expectEqual(@as(u8, RDI), shlx32.a);
    try t.expectEqual(@as(u8, RSI), shlx32.b);

    const andn32 = (Decoder{ .code = "\xc4\xe2\x48\xf2\xc7" }).decode(0).?; // andn eax, esi, edi
    try t.expectEqual(.op, andn32.kind);
    try t.expectEqual(@as(u8, RAX), andn32.rd);
    try t.expectEqual(@as(u8, RDI), andn32.a);
    try t.expectEqual(@as(u8, RSI), andn32.b);
}

test "x86_64 decoder handles EVEX 128/256/512, xmm16..31, disp8*N, and rejects malformed EVEX prefixes" {
    const t = std.testing;
    // vprold xmm16, xmm17, 7 (`62 b1 7d 00 72 c9 07`)
    {
        const s = (Decoder{ .code = "\x62\xb1\x7d\x00\x72\xc9\x07" }).decode(0).?;
        try t.expectEqual(.op, s.kind);
        try t.expectEqual(@as(u8, FP + 16), s.rd);
        try t.expectEqual(@as(u8, FP + 17), s.a);
        try t.expectEqual(@as(u8, 16), s.width);
        try t.expectEqual(@as(u32, 7), s.next);
    }
    // vprorq zmm28, zmm29, 41 (`62 91 9d 40 72 c5 29`)
    {
        const s = (Decoder{ .code = "\x62\x91\x9d\x40\x72\xc5\x29" }).decode(0).?;
        try t.expectEqual(.op, s.kind);
        try t.expectEqual(@as(u8, FP + 28), s.rd);
        try t.expectEqual(@as(u8, FP + 29), s.a);
        try t.expectEqual(@as(u8, 64), s.width);
        try t.expectEqual(@as(u32, 7), s.next);
    }
    // vpmullq ymm20, ymm21, ymm22 (`62 a2 d5 20 40 e6`)
    {
        const s = (Decoder{ .code = "\x62\xa2\xd5\x20\x40\xe6" }).decode(0).?;
        try t.expectEqual(.op, s.kind);
        try t.expectEqual(@as(u8, FP + 20), s.rd);
        try t.expectEqual(@as(u8, FP + 21), s.a);
        try t.expectEqual(@as(u8, FP + 22), s.b);
        try t.expectEqual(@as(u8, 32), s.width);
    }
    // vpsraq zmm0, zmm31, 5 (`62 91 fd 48 72 e7 05`) and vpsravq zmm0, zmm16, zmm31 (`62 92 fd 40 46 c7`)
    {
        const s1 = (Decoder{ .code = "\x62\x91\xfd\x48\x72\xe7\x05" }).decode(0).?;
        try t.expectEqual(@as(u8, FP + 0), s1.rd);
        try t.expectEqual(@as(u8, FP + 31), s1.a);
        try t.expectEqual(@as(u8, 64), s1.width);
        const s2 = (Decoder{ .code = "\x62\x92\xfd\x40\x46\xc7" }).decode(0).?;
        try t.expectEqual(@as(u8, FP + 0), s2.rd);
        try t.expectEqual(@as(u8, FP + 16), s2.a);
        try t.expectEqual(@as(u8, FP + 31), s2.b);
        try t.expectEqual(@as(u8, 64), s2.width);
        try t.expectEqual(check.Order.arith, s2.order);
    }
    // vpopcntb ymm20, ymm21 (`62 a2 7d 28 54 e5`) and vpopcntq zmm0, zmm31 (`62 92 fd 48 55 c7`)
    {
        const pb = (Decoder{ .code = "\x62\xa2\x7d\x28\x54\xe5" }).decode(0).?;
        try t.expectEqual(@as(u8, FP + 20), pb.rd);
        try t.expectEqual(@as(u8, FP + 21), pb.a);
        try t.expectEqual(@as(u8, 32), pb.width);
        const pq = (Decoder{ .code = "\x62\x92\xfd\x48\x55\xc7" }).decode(0).?;
        try t.expectEqual(@as(u8, FP + 0), pq.rd);
        try t.expectEqual(@as(u8, FP + 31), pq.a);
        try t.expectEqual(@as(u8, 64), pq.width);
    }
    // vpternlogq ymm20, ymm21, ymm22, 0xca (`62 a3 d5 20 25 e6 ca`) enforces select order (`a=mask, b=no, c=yes`);
    // non-select immediate `0xe8` leaves `.order = .none`.
    {
        const s = (Decoder{ .code = "\x62\xa3\xd5\x20\x25\xe6\xca" }).decode(0).?;
        try t.expectEqual(@as(u8, FP + 20), s.rd);
        try t.expectEqual(@as(u8, FP + 20), s.a);
        try t.expectEqual(@as(u8, FP + 22), s.b);
        try t.expectEqual(@as(u8, FP + 21), s.c);
        try t.expectEqual(@as(u8, 32), s.width);
        try t.expectEqual(check.Order.pick3, s.order);
        try t.expectEqual(@as(u32, 7), s.next);

        const maj = (Decoder{ .code = "\x62\xa3\xd5\x20\x25\xe6\xe8" }).decode(0).?;
        try t.expectEqual(@as(u8, FP + 20), maj.a);
        try t.expectEqual(@as(u8, FP + 21), maj.b);
        try t.expectEqual(@as(u8, FP + 22), maj.c);
        try t.expectEqual(check.Order.none, maj.order);
    }
    // EVEX compressed disp8*N loads/stores: 16-byte (`disp8=1 -> 16`), 32-byte (`disp8=1 -> 32`),
    // 64-byte (`disp8=2 -> 128`), unscaled disp32 (`8`), and SIB (`[rdi + r12*8 + 32]`).
    {
        const l16 = (Decoder{ .code = "\x62\xe1\xfe\x08\x6f\x47\x01" }).decode(0).?;
        try t.expectEqual(.load, l16.kind);
        try t.expectEqual(@as(u8, FP + 16), l16.rd);
        try t.expectEqual(@as(u8, RDI), l16.base);
        try t.expectEqual(@as(u8, 16), l16.width);
        try t.expectEqual(@as(i64, 16), l16.disp);

        const l16_d32 = (Decoder{ .code = "\x62\xe1\xfe\x08\x6f\x87\x08\x00\x00\x00" }).decode(0).?;
        try t.expectEqual(.load, l16_d32.kind);
        try t.expectEqual(@as(i64, 8), l16_d32.disp);

        const l32 = (Decoder{ .code = "\x62\xe1\xfe\x28\x6f\x67\x01" }).decode(0).?;
        try t.expectEqual(.load, l32.kind);
        try t.expectEqual(@as(u8, FP + 20), l32.rd);
        try t.expectEqual(@as(u8, 32), l32.width);
        try t.expectEqual(@as(i64, 32), l32.disp);

        const l64 = (Decoder{ .code = "\x62\x61\xfe\x48\x6f\x7f\x02" }).decode(0).?;
        try t.expectEqual(.load, l64.kind);
        try t.expectEqual(@as(u8, FP + 31), l64.rd);
        try t.expectEqual(@as(u8, 64), l64.width);
        try t.expectEqual(@as(i64, 128), l64.disp);

        const sib_st = (Decoder{ .code = "\x62\xa1\xfe\x28\x7f\x64\xe7\x01" }).decode(0).?;
        try t.expectEqual(.store, sib_st.kind);
        try t.expectEqual(@as(u8, FP + 20), sib_st.a);
        try t.expectEqual(@as(u8, RDI), sib_st.base);
        try t.expectEqual(@as(u8, 12), sib_st.index);
        try t.expectEqual(@as(u8, 32), sib_st.width);
        try t.expectEqual(@as(i64, 32), sib_st.disp);
    }
    // EVEX moves, GPR transfers, insert/extract, and self-vpxorq zeroing.
    {
        const mv = (Decoder{ .code = "\x62\xa1\xfd\x28\x6f\xe5" }).decode(0).?;
        try t.expectEqual(.move, mv.kind);
        try t.expectEqual(@as(u8, FP + 20), mv.rd);
        try t.expectEqual(@as(u8, FP + 21), mv.a);
        try t.expectEqual(@as(u8, 32), mv.width);

        const g2x = (Decoder{ .code = "\x62\xe1\xfd\x08\x6e\xc0" }).decode(0).?;
        try t.expectEqual(.move, g2x.kind);
        try t.expectEqual(@as(u8, FP + 16), g2x.rd);
        try t.expectEqual(@as(u8, RAX), g2x.a);
        try t.expectEqual(@as(u8, 8), g2x.width);

        const x2g = (Decoder{ .code = "\x62\xe1\xfd\x08\x7e\xc0" }).decode(0).?;
        try t.expectEqual(.move, x2g.kind);
        try t.expectEqual(@as(u8, RAX), x2g.rd);
        try t.expectEqual(@as(u8, FP + 16), x2g.a);
        try t.expectEqual(@as(u8, 8), x2g.width);

        const vins = (Decoder{ .code = "\x62\xa3\x55\x20\x38\xe0\x01" }).decode(0).?;
        try t.expectEqual(@as(u8, FP + 20), vins.rd);
        try t.expectEqual(@as(u8, FP + 21), vins.a);
        try t.expectEqual(@as(u8, FP + 16), vins.b);
        try t.expectEqual(@as(u8, 32), vins.width);

        const vext = (Decoder{ .code = "\x62\xa3\x7d\x28\x39\xe0\x01" }).decode(0).?;
        try t.expectEqual(@as(u8, FP + 16), vext.rd);
        try t.expectEqual(@as(u8, FP + 20), vext.a);
        try t.expectEqual(@as(u8, 16), vext.width);

        // vpxorq xmm16, xmm16, xmm16 (`62 a1 fd 00 ef c0`) -> zero immediate.
        const z = (Decoder{ .code = "\x62\xa1\xfd\x00\xef\xc0" }).decode(0).?;
        try t.expectEqual(.imm, z.kind);
        try t.expectEqual(@as(u8, FP + 16), z.rd);
        try t.expectEqual(@as(u64, 0), z.imm);
        try t.expectEqual(@as(u8, 16), z.width);

        // Opmask compares, kmovq/kmovd, vpmovm2*, vmovdqu8, vpbroadcastb/d/q gpr, 512-bit insert/extract, vpmaxsd.
        const cmpb = (Decoder{ .code = "\x62\xf1\x75\x48\x74\xc8" }).decode(0).?;
        try t.expectEqual(.op, cmpb.kind);
        try t.expectEqual(@as(u8, K0 + 1), cmpb.rd);
        try t.expectEqual(@as(u8, FP + 1), cmpb.a);
        try t.expectEqual(@as(u8, FP + 0), cmpb.b);
        try t.expectEqual(@as(u8, 64), cmpb.width);

        const gtd = (Decoder{ .code = "\x62\xb1\x5d\x40\x66\xcd" }).decode(0).?;
        try t.expectEqual(@as(u8, K0 + 1), gtd.rd);
        try t.expectEqual(@as(u8, FP + 20), gtd.a);
        try t.expectEqual(@as(u8, FP + 21), gtd.b);
        try t.expectEqual(check.Order.arith, gtd.order);

        const m2d = (Decoder{ .code = "\x62\xe2\x7e\x48\x38\xf1" }).decode(0).?;
        try t.expectEqual(@as(u8, FP + 22), m2d.rd);
        try t.expectEqual(@as(u8, K0 + 1), m2d.a);
        try t.expectEqual(@as(u8, 64), m2d.width);

        const kq = (Decoder{ .code = "\xc4\xe1\xfb\x93\xd1" }).decode(0).?;
        try t.expectEqual(@as(u8, RDX), kq.rd);
        try t.expectEqual(@as(u8, K0 + 1), kq.a);
        try t.expectEqual(@as(u8, 8), kq.width);

        const kd = (Decoder{ .code = "\xc5\xfb\x93\xd1" }).decode(0).?;
        try t.expectEqual(@as(u8, RDX), kd.rd);
        try t.expectEqual(@as(u8, K0 + 1), kd.a);
        try t.expectEqual(@as(u8, 4), kd.width);

        const l8_64 = (Decoder{ .code = "\x62\xf1\x7f\x48\x6f\x0c\x01" }).decode(0).?;
        try t.expectEqual(.load, l8_64.kind);
        try t.expectEqual(@as(u8, FP + 1), l8_64.rd);
        try t.expectEqual(@as(u8, RCX), l8_64.base);
        try t.expectEqual(@as(u8, RAX), l8_64.index);
        try t.expectEqual(@as(u8, 64), l8_64.width);

        const bc_b = (Decoder{ .code = "\x62\xd2\x7d\x48\x7a\xc2" }).decode(0).?;
        try t.expectEqual(@as(u8, FP + 0), bc_b.rd);
        try t.expectEqual(@as(u8, 10), bc_b.a);
        try t.expectEqual(@as(u8, 64), bc_b.width);

        const ins64 = (Decoder{ .code = "\x62\xa3\xd5\x40\x3a\xe0\x01" }).decode(0).?;
        try t.expectEqual(@as(u8, FP + 20), ins64.rd);
        try t.expectEqual(@as(u8, FP + 21), ins64.a);
        try t.expectEqual(@as(u8, FP + 16), ins64.b);
        try t.expectEqual(@as(u8, 64), ins64.width);

        const ext64 = (Decoder{ .code = "\x62\x23\xfd\x48\x3b\xf8\x01" }).decode(0).?;
        try t.expectEqual(@as(u8, FP + 16), ext64.rd);
        try t.expectEqual(@as(u8, FP + 31), ext64.a);
        try t.expectEqual(@as(u8, 32), ext64.width);

        const pmax = (Decoder{ .code = "\x62\xf2\x75\x48\x3d\xc2" }).decode(0).?;
        try t.expectEqual(@as(u8, FP + 0), pmax.rd);
        try t.expectEqual(@as(u8, FP + 1), pmax.a);
        try t.expectEqual(@as(u8, FP + 2), pmax.b);
        try t.expectEqual(@as(u8, 64), pmax.width);
    }
    // Rejections: malformed EVEX fixed bits, L'L==3, 66/REX before 0x62, k/z/b set, non-zero vvvv on unary ops,
    // spurious R/R' on shift/rotate /ext, X'=0 without SIB index or on GPR vmovq, RSP dst, wrong W, truncated imm8.
    for ([_][]const u8{
        "\x66\x62\xf1\x7d\x08\x72\xc9\x07", // 66 before EVEX
        "\x48\x62\xf1\x7d\x08\x72\xc9\x07", // REX before EVEX
        "\x62\xf5\x7d\x08\x72\xc9\x07", // P0 bit 2 != 0
        "\x62\xf9\x7d\x08\x72\xc9\x07", // P0 bit 3 != 0
        "\x62\xf0\x7d\x08\x72\xc9\x07", // map == 0
        "\x62\xf1\x79\x08\x72\xc9\x07", // P1 bit 2 == 0
        "\x62\xf1\x7d\x68\x72\xc9\x07", // L'L == 3
        "\x62\xf1\x7d\x09\x72\xc9\x07", // k mask != 0
        "\x62\xf1\x7d\x88\x72\xc9\x07", // zeroing z == 1
        "\x62\xf1\x7d\x18\x72\xc9\x07", // broadcast b == 1
        "\x62\xa2\x75\x08\x54\xc1", // vpopcntb with vvvv != 0
        "\x62\xa2\xf5\x08\x55\xc1", // vpopcntq with vvvv != 0
        "\x62\xa1\xf5\x08\x6f\xc1", // vmovdqa64 with vvvv != 0
        "\x62\xe1\xf6\x08\x6f\x07", // vmovdqu64 load with vvvv != 0
        "\x62\xa3\x75\x28\x39\xe0\x01", // vextracti32x4 with vvvv != 0
        "\x62\xa2\xfd\x08\x54\xc1", // vpopcntb with W=1
        "\x62\xa2\x7d\x08\x55\xc1", // vpopcntq with W=0
        "\x62\xa1\x75\x00\xd4\xc2", // vpaddq with W=0
        "\x62\xa1\xf5\x00\xfe\xc2", // vpaddd with W=1
        "\x62\xe1\x7d\x08\x72\xc9\x07", // spurious R' on vprold /1
        "\x62\x71\x7d\x08\x72\xc9\x07", // spurious R on vprold /1
        "\x62\xa1\xfe\x08\x6f\x07", // X'=0 on EVEX memory load without SIB index
        "\x62\xa1\xfd\x08\x6e\xc0", // X'=0 on EVEX vmovq xmm16, gpr
        "\x62\xe1\xfd\x08\x7e\xc4", // EVEX vmovq rsp, xmm16
        "\x62\xe1\xfd\x28\x6e\xc0", // EVEX vmovq with L'L=1
        "\x62\xf1\x7d\x08\x72\xc9", // truncated vprold missing imm8
        "\x62\xa3\xd5\x20\x25\xe6", // truncated vpternlogq missing imm8
        "\x62\x71\x75\x48\x74\xc8", // vpcmpeqb with R=1 (invalid k reg >= 8)
        "\x62\xe1\x75\x48\x74\xc8", // vpcmpeqb with R'=1 (invalid k reg >= 16)
        "\x62\xf1\xf5\x48\x74\xc8", // vpcmpeqb with W=1
        "\x62\xc2\x7e\x48\x38\xf1", // vpmovm2d with B=1 (invalid k reg >= 8)
        "\x62\xa2\x7e\x48\x38\xf1", // vpmovm2d with X'=0 (invalid k reg >= 16)
        "\xc4\xe1\xfb\x93\xe1", // kmovq rsp, k1
        "\xc4\xc1\xfb\x93\xd1", // kmovq with B=1 (invalid k reg)
        "\xc4\xe1\xff\x93\xd1", // kmovq with L=1 (#UD)
        "\x62\xf3\x7d\x48\x3b\xc8\x01", // vextracti64x4 with W=0
        "\x62\xf3\xfd\x28\x3b\xc8\x01", // vextracti64x4 with L'L=1 (#UD)
    }) |bad| {
        try t.expectEqual(@as(?Step, null), (Decoder{ .code = bad }).decode(0));
    }
}

test "x86_64 decoder handles SSE/VEX/EVEX palignr and VEX given encodings" {
    const t = std.testing;
    // Legacy SSSE3 `palignr xmm10, xmm9, 4` (`66 45 0F 3A 0F D1 04`): a=lo(xmm9), b=hi(xmm10), rd=xmm10.
    {
        const s = (Decoder{ .code = "\x66\x45\x0f\x3a\x0f\xd1\x04" }).decode(0).?;
        try t.expectEqual(.op, s.kind);
        try t.expectEqual(@as(u8, FP + 10), s.rd);
        try t.expectEqual(@as(u8, FP + 9), s.a);
        try t.expectEqual(@as(u8, FP + 10), s.b);
        try t.expectEqual(check.Order.arith, s.order);
        try t.expectEqual(@as(u32, 7), s.next);
    }
    // VEX 128-bit `vpalignr xmm4, xmm10, xmm9, 4` (`C4 C3 29 0F E1 04`): a=lo(xmm9), b=hi(xmm10), rd=xmm4.
    {
        const s = (Decoder{ .code = "\xc4\xc3\x29\x0f\xe1\x04" }).decode(0).?;
        try t.expectEqual(.op, s.kind);
        try t.expectEqual(@as(u8, FP + 4), s.rd);
        try t.expectEqual(@as(u8, FP + 9), s.a);
        try t.expectEqual(@as(u8, FP + 10), s.b);
        try t.expectEqual(@as(u8, 16), s.width);
        try t.expectEqual(check.Order.arith, s.order);
        try t.expectEqual(@as(u32, 6), s.next);
    }
    // EVEX 128-bit `vpalignr xmm16, xmm18, xmm17, 4` (`62 A3 6D 00 0F C1 04`).
    {
        const s = (Decoder{ .code = "\x62\xa3\x6d\x00\x0f\xc1\x04" }).decode(0).?;
        try t.expectEqual(.op, s.kind);
        try t.expectEqual(@as(u8, FP + 16), s.rd);
        try t.expectEqual(@as(u8, FP + 17), s.a);
        try t.expectEqual(@as(u8, FP + 18), s.b);
        try t.expectEqual(@as(u8, 16), s.width);
        try t.expectEqual(check.Order.arith, s.order);
        try t.expectEqual(@as(u32, 7), s.next);
    }
    // Reject truncated imm8, memory ModRM, missing 0x66, wrong opcode, or W=1 on palignr/vpalignr.
    for ([_][]const u8{
        "\x66\x0f\x3a\x0f\xc1", // truncated legacy palignr
        "\x0f\x3a\x0f\xc1\x04", // missing 0x66
        "\x66\x0f\x3a\x0f\x07\x04", // memory ModRM
        "\x66\x0f\x3a\x0e\xc1\x04", // wrong 0F3A opcode
        "\xc4\xc3\x29\x0f\xe1", // truncated VEX vpalignr
        "\xc4\xc3\xa9\x0f\xe1\x04", // VEX W=1
        "\x62\xa3\x6d\x00\x0f\xc1", // truncated EVEX vpalignr
        "\x62\xa3\xed\x00\x0f\xc1\x04", // EVEX W=1
    }) |bad| {
        try t.expectEqual(@as(?Step, null), (Decoder{ .code = bad }).decode(0));
    }

    // VEX `Decoder.given` for `66 0F 38` (`vpshufb`, `vaesenc`, `vaesimc`) and `66 0F` (`vpackssdw` C5/C4).
    const sha256rnds2 = (ssa.Encoded.X86{ .kind = .op_0f38_xmm0, .opcode = 0xcb, .onto = true }).encode();
    const sha256msg1 = (ssa.Encoded.X86{ .kind = .op_0f38, .opcode = 0xcc, .onto = true }).encode();
    const pshufb = (ssa.Encoded.X86{ .kind = .op_66_0f38, .opcode = 0x00, .onto = true }).encode();
    const aesenc = (ssa.Encoded.X86{ .kind = .op_66_0f38, .opcode = 0xdc, .onto = true }).encode();
    const aesimc = (ssa.Encoded.X86{ .kind = .op_66_0f38, .opcode = 0xdb, .onto = false }).encode();
    const packssdw = (ssa.Encoded.X86{ .kind = .op_66_0f, .opcode = 0x6b, .onto = true }).encode();

    // `vpshufb xmm5, xmm5, xmm14` (`C4 C2 51 00 EE`)
    const s_shufb = (Decoder{ .code = "\xc4\xc2\x51\x00\xee" }).given(0, pshufb, 1, false).?;
    try t.expectEqual(@as(u8, FP + 5), s_shufb.rd);
    try t.expectEqual(@as(u8, FP + 14), s_shufb.a);
    try t.expectEqual(@as(u8, FP + 5), s_shufb.b);
    try t.expectEqual(check.Order.arith, s_shufb.order);
    try t.expectEqual(@as(u32, 5), s_shufb.next);

    // `vaesenc xmm8, xmm8, xmm9` (`C4 42 39 DC C1`)
    const s_vaes = (Decoder{ .code = "\xc4\x42\x39\xdc\xc1" }).given(0, aesenc, 1, false).?;
    try t.expectEqual(@as(u8, FP + 8), s_vaes.rd);
    try t.expectEqual(@as(u8, FP + 9), s_vaes.a);
    try t.expectEqual(@as(u8, FP + 8), s_vaes.b);
    try t.expectEqual(check.Order.arith, s_vaes.order);

    // `vaesimc xmm8, xmm9` (`C4 42 79 DB C1`)
    const s_vimc = (Decoder{ .code = "\xc4\x42\x79\xdb\xc1" }).given(0, aesimc, 1, false).?;
    try t.expectEqual(@as(u8, FP + 8), s_vimc.rd);
    try t.expectEqual(@as(u8, FP + 9), s_vimc.a);
    try t.expectEqual(NO, s_vimc.b);

    // 2-byte VEX `vpackssdw xmm1, xmm1, xmm2` (`C5 F1 6B CA`)
    const s_pack = (Decoder{ .code = "\xc5\xf1\x6b\xca" }).given(0, packssdw, 1, false).?;
    try t.expectEqual(@as(u8, FP + 1), s_pack.rd);
    try t.expectEqual(@as(u8, FP + 2), s_pack.a);
    try t.expectEqual(@as(u8, FP + 1), s_pack.b);
    try t.expectEqual(check.Order.arith, s_pack.order);
    try t.expectEqual(@as(u32, 4), s_pack.next);

    // Reject VEX on SHA-NI, L=1, W=1, X=1, pp!=1, wrong map, non-zero vvvv on unary, and memory ModRM.
    try t.expectEqual(@as(?Step, null), (Decoder{ .code = "\xc4\xe2\x59\xcc\xe5" }).given(0, sha256msg1, 1, false));
    try t.expectEqual(@as(?Step, null), (Decoder{ .code = "\xc4\xe2\x59\xcb\xe5" }).given(0, sha256rnds2, 2, false));
    try t.expectEqual(@as(?Step, null), (Decoder{ .code = "\xc4\xc2\x55\x00\xee" }).given(0, pshufb, 1, false)); // L=1
    try t.expectEqual(@as(?Step, null), (Decoder{ .code = "\xc4\xc2\xd1\x00\xee" }).given(0, pshufb, 1, false)); // W=1
    try t.expectEqual(@as(?Step, null), (Decoder{ .code = "\xc4\x82\x51\x00\xee" }).given(0, pshufb, 1, false)); // X=1
    try t.expectEqual(@as(?Step, null), (Decoder{ .code = "\xc4\xc2\x50\x00\xee" }).given(0, pshufb, 1, false)); // pp=0
    // vvvv!=0
    try t.expectEqual(@as(?Step, null), (Decoder{ .code = "\xc4\x42\x71\xdb\xc1" }).given(0, aesimc, 1, false));
    try t.expectEqual(@as(?Step, null), (Decoder{ .code = "\xc5\xf1\x00\xca" }).given(0, pshufb, 1, false)); // map=1!=2
    try t.expectEqual(@as(?Step, null), (Decoder{ .code = "\xc5\xf5\x6b\xca" }).given(0, packssdw, 1, false)); // C5 L=1
    try t.expectEqual(@as(?Step, null), (Decoder{ .code = "\xc5\xf1\x6b\x07" }).given(0, packssdw, 1, false)); // mem
}

test "x86 decode handles BMI1 blsr/blsmsk/blsi, BMI2 bzhi, and adc/sbb while rejecting invalid forms" {
    const t = std.testing;
    // `blsr r8, r15` (`C4 C2 B8 F3 CF`), `blsmsk r14, r11` (`C4 C2 88 F3 D3`), `blsi r15, r10` (`C4 C2 80 F3 DA`)
    const s_blsr = (Decoder{ .code = "\xc4\xc2\xb8\xf3\xcf" }).decode(0).?;
    try t.expectEqual(Step{ .kind = .op, .next = 5, .rd = 8, .a = 15, .flags_clobber = true }, s_blsr);
    const s_blsmsk = (Decoder{ .code = "\xc4\xc2\x88\xf3\xd3" }).decode(0).?;
    try t.expectEqual(Step{ .kind = .op, .next = 5, .rd = 14, .a = 11, .flags_clobber = true }, s_blsmsk);
    const s_blsi = (Decoder{ .code = "\xc4\xc2\x80\xf3\xda" }).decode(0).?;
    try t.expectEqual(Step{ .kind = .op, .next = 5, .rd = 15, .a = 10, .flags_clobber = true }, s_blsi);
    // `bzhi r8, r9, r10` (`C4 42 A8 F5 C1`) and `bzhi r11d, r12d, r13d` (`C4 42 10 F5 DC`)
    const s_bzhi64 = (Decoder{ .code = "\xc4\x42\xa8\xf5\xc1" }).decode(0).?;
    try t.expectEqual(
        Step{ .kind = .op, .next = 5, .rd = 8, .a = 9, .b = 10, .order = .arith, .flags_clobber = true },
        s_bzhi64,
    );
    const s_bzhi32 = (Decoder{ .code = "\xc4\x42\x10\xf5\xdc" }).decode(0).?;
    try t.expectEqual(
        Step{ .kind = .op, .next = 5, .rd = 11, .a = 12, .b = 13, .order = .arith, .flags_clobber = true },
        s_bzhi32,
    );
    // `adc r8, r9`, `adc rax, 0`, `sbb r10, r11`, `sbb r12, 0`
    const s_adc = (Decoder{ .code = "\x4d\x11\xc8" }).decode(0).?;
    try t.expectEqual(
        Step{ .kind = .op, .next = 3, .rd = 8, .a = 8, .b = 9, .flags_in = true, .flags_out = true },
        s_adc,
    );
    const s_adc0 = (Decoder{ .code = "\x48\x83\xd0\x00" }).decode(0).?;
    try t.expectEqual(Step{ .kind = .op, .next = 4, .rd = 0, .a = 0, .flags_in = true, .flags_out = true }, s_adc0);
    const s_sbb = (Decoder{ .code = "\x4d\x19\xda" }).decode(0).?;
    try t.expectEqual(
        Step{
            .kind = .op,
            .next = 3,
            .rd = 10,
            .a = 10,
            .b = 11,
            .order = .arith,
            .flags_in = true,
            .flags_out = true,
        },
        s_sbb,
    );
    const s_sbb0 = (Decoder{ .code = "\x49\x83\xdc\x00" }).decode(0).?;
    try t.expectEqual(Step{ .kind = .op, .next = 4, .rd = 12, .a = 12, .flags_in = true, .flags_out = true }, s_sbb0);
    // `sbb al, 0`, `sbb dil, 0`, `sbb r11b, 0`, `sub al, cl`, `sub dil, r11b`
    const s_sbb8_al = (Decoder{ .code = "\x80\xd8\x00" }).decode(0).?;
    try t.expectEqual(Step{ .kind = .op, .next = 3, .rd = 0, .a = 0, .flags_in = true, .flags_out = true }, s_sbb8_al);
    const s_sbb8_dil = (Decoder{ .code = "\x40\x80\xdf\x00" }).decode(0).?;
    try t.expectEqual(Step{ .kind = .op, .next = 4, .rd = 7, .a = 7, .flags_in = true, .flags_out = true }, s_sbb8_dil);
    const s_sbb8_r11 = (Decoder{ .code = "\x41\x80\xdb\x00" }).decode(0).?;
    try t.expectEqual(
        Step{ .kind = .op, .next = 4, .rd = 11, .a = 11, .flags_in = true, .flags_out = true },
        s_sbb8_r11,
    );
    const s_sub8_ac = (Decoder{ .code = "\x28\xc8" }).decode(0).?;
    try t.expectEqual(
        Step{ .kind = .op, .next = 2, .rd = 0, .a = 0, .b = 1, .order = .arith, .flags_out = true },
        s_sub8_ac,
    );
    const s_sub8_dr11 = (Decoder{ .code = "\x44\x28\xdf" }).decode(0).?;
    try t.expectEqual(
        Step{ .kind = .op, .next = 3, .rd = 7, .a = 7, .b = 11, .order = .arith, .flags_out = true },
        s_sub8_dr11,
    );
    // Reject invalid BMI encodings: R'=0 (r_bit=1) on F3, bad ext /0 or /4 on F3, L=1, dst=rsp, and 66-prefixed
    // adc/sbb or invalid 8-bit sub/sbb encodings.
    for ([_][]const u8{
        "\xc4\x62\xf8\xf3\xcf", // blsr with R=1
        "\xc4\xe2\xf8\xf3\xc7", // F3 /0
        "\xc4\xe2\xf8\xf3\xe7", // F3 /4
        "\xc4\xe2\xfc\xf3\xcf", // blsr with L=1
        "\xc4\xe2\xd8\xf3\xcf", // blsr rsp, rdi
        "\xc4\xe2\xf4\xf5\xc3", // bzhi with L=1
        "\xc4\xe2\xf0\xf5\xe3", // bzhi rsp, rbx, rcx
        "\x66\x11\xc8", // 16-bit adc
        "\x66\x19\xc8", // 16-bit sbb
        "\x80\xdc\x00", // sbb ah, 0 (no REX)
        "\x40\x80\xdc\x00", // sbb spl, 0
        "\x48\x80\xd8\x00", // REX.W sbb al, 0
        "\x80\xc0\x00", // add al, 0 (not /3)
        "\x28\xe0", // sub al, ah (no REX)
        "\x40\x28\xe0", // sub al, spl
        "\x48\x28\xc8", // REX.W sub al, cl
    }) |bad| try t.expectEqual(@as(?Step, null), (Decoder{ .code = bad }).decode(0));
}

test "x86_64 clobberMasks tracks legacy SSE, VEX, and EVEX XMM writes and fails closed on unknown ops" {
    const t = std.testing;
    const full_gp: u32 = 0x0fc7;
    const full_fp: u16 = 0xffff;
    const no_refs = [_]struct { call: struct { word_idx: u32 } }{};

    // Pure integer function (`lea rax, [rdi + rsi]; ret`): gp = {RAX}, fp = 0.
    try t.expectEqual(
        ClobberMasks{ .gp = 1 << RAX, .fp = 0 },
        clobberMasks("\x48\x8d\x04\x37\xc3", &no_refs, full_gp, full_fp),
    );
    // Legacy SSE writes xmm3 (`addsd xmm3, xmm2`), store (`movsd [rdi], xmm5` -> no write),
    // `ucomisd xmm6, xmm7` (flags only -> no write), `movq rax, xmm5` (GPR only), `movq xmm11, rsi` (xmm11), `ret`.
    const sse_seq = "\xf2\x0f\x58\xda" ++ // addsd xmm3, xmm2
        "\xf2\x0f\x11\x2f" ++ // movsd [rdi], xmm5
        "\x66\x0f\x2e\xf7" ++ // ucomisd xmm6, xmm7
        "\x66\x48\x0f\x7e\xe8" ++ // movq rax, xmm5
        "\x66\x4c\x0f\x6e\xde" ++ // movq xmm11, rsi
        "\xc3";
    try t.expectEqual(
        ClobberMasks{ .gp = 1 << RAX, .fp = (1 << 3) | (1 << 11) },
        clobberMasks(sse_seq, &no_refs, full_gp, full_fp),
    );
    // VEX 2-byte (`vmulsd xmm9, xmm10, xmm3`) + 3-byte (`vpaddd ymm6, ymm4, ymm5`) + `vzeroupper` + `ret`:
    // `vzeroupper` preserves bits 0..127 of XMM0..15, so only xmm6 and xmm9 are marked clobbered.
    const vex_seq = "\xc5\x2b\x59\xcb" ++ // vmulsd xmm9, xmm10, xmm3
        "\xc4\xe1\x5d\xfe\xf5" ++ // vpaddd ymm6, ymm4, ymm5
        "\xc5\xf8\x77" ++ // vzeroupper
        "\xc3";
    try t.expectEqual(
        ClobberMasks{ .gp = 0, .fp = (1 << 6) | (1 << 9) },
        clobberMasks(vex_seq, &no_refs, full_gp, full_fp),
    );
    // EVEX: `vprold xmm16, xmm17, 7` (xmm16 >= 16 -> not in u16 mask), `vpcmpeqb k1, zmm1, zmm0` (k-mask -> not XMM),
    // `vpmullq ymm12, ymm21, ymm22` (xmm12 -> bit 12), `ret`.
    const evex_seq = "\x62\xb1\x7d\x00\x72\xc9\x07" ++ // vprold xmm16, xmm17, 7
        "\x62\xf1\x75\x48\x74\xc8" ++ // vpcmpeqb k1, zmm1, zmm0
        "\x62\x32\xd5\x20\x40\xe6" ++ // vpmullq ymm12, ymm21, ymm22 (R=0, R'=1 -> reg5=12)
        "\xc3";
    try t.expectEqual(
        ClobberMasks{ .gp = 0, .fp = 1 << 12 },
        clobberMasks(evex_seq, &no_refs, full_gp, full_fp),
    );
    // Win64 full_fp mask (`0x003f`) strips callee-saved xmm6..xmm15 while keeping xmm0..xmm5.
    try t.expectEqual(
        ClobberMasks{ .gp = 1 << RAX, .fp = 1 << 3 },
        clobberMasks(sse_seq, &no_refs, full_gp, 0x003f),
    );
    // Fail-closed: undecodable byte, indirect call (`call r11`), syscall (`0f 05`), and empty code saturate both masks.
    for ([_][]const u8{ "", "\x0f\x05\xc3", "\x41\xff\xd3\xc3", "\x06\xc3" }) |opaque_seq| {
        try t.expectEqual(
            ClobberMasks{ .gp = full_gp, .fp = full_fp },
            clobberMasks(opaque_seq, &no_refs, full_gp, full_fp),
        );
    }
    // Non-returning function (`ud2`) conservatively marks rax/rdx and xmm0/xmm1.
    try t.expectEqual(
        ClobberMasks{ .gp = (1 << RAX) | (1 << RDX), .fp = 0x0003 },
        clobberMasks("\x0f\x0b", &no_refs, full_gp, full_fp),
    );
}

test "x86 decode 256-bit VEX and EVEX memory-operand ALU, FMA3, and given vcode2" {
    const t = std.testing;
    // 1. C5 VEX 256-bit `vaddps ymm4, ymm5, [rdi + 32]` (`C5 D4 58 67 20`).
    {
        const s = (Decoder{ .code = "\xc5\xd4\x58\x67\x20" }).decode(0).?;
        try t.expectEqual(Step{
            .kind = .load,
            .next = 5,
            .rd = FP + 4,
            .c = FP + 5,
            .base = 7,
            .disp = 32,
            .width = 32,
            .mem_arith = .any,
        }, s);
    }
    // 2. C5 VEX 256-bit SIB `vsubps ymm4, ymm5, [rdi + rcx*4 + 32]` (`C5 D4 5C 64 8F 20`).
    {
        const s = (Decoder{ .code = "\xc5\xd4\x5c\x64\x8f\x20" }).decode(0).?;
        try t.expectEqual(Step{
            .kind = .load,
            .next = 6,
            .rd = FP + 4,
            .c = FP + 5,
            .base = 7,
            .index = 1,
            .scale = 2,
            .disp = 32,
            .width = 32,
            .order = .arith,
            .mem_arith = .ordered,
        }, s);
    }
    // 3. C4 VEX 256-bit FMA3 `vfmadd231ps ymm6, ymm4, [r8 + r12*8]` (`C4 82 5D B8 34 E0`).
    {
        const s = (Decoder{ .code = "\xc4\x82\x5d\xb8\x34\xe0" }).decode(0).?;
        try t.expectEqual(Step{
            .kind = .load,
            .next = 6,
            .rd = FP + 6,
            .a = FP + 6,
            .c = FP + 4,
            .base = 8,
            .index = 12,
            .scale = 3,
            .disp = 0,
            .width = 32,
            .order = .arith,
            .mem_arith = .fma3_f32,
        }, s);
    }
    // 4. C4 VEX 256-bit FMA3 W=1 `vfmadd231pd ymm11, ymm12, [r13 + 256]` (`C4 42 9D B8 9D 00 01 00 00`).
    {
        const s = (Decoder{ .code = "\xc4\x42\x9d\xb8\x9d\x00\x01\x00\x00" }).decode(0).?;
        try t.expectEqual(Step{
            .kind = .load,
            .next = 9,
            .rd = FP + 11,
            .a = FP + 11,
            .c = FP + 12,
            .base = 13,
            .disp = 256,
            .width = 32,
            .mem_arith = .fma3_f64,
        }, s);
    }
    // 5. C4 VEX 256-bit `vpshufb ymm4, ymm5, [r8 + 64]` (`C4 C2 55 00 60 40`) via both `decode` and `given`.
    {
        const code = "\xc4\xc2\x55\x00\x60\x40";
        const vpshufb = (ssa.Encoded.X86{ .kind = .vex256_66_0f38, .opcode = 0x00, .onto = false }).encode();
        const want = Step{
            .kind = .load,
            .next = 6,
            .rd = FP + 4,
            .c = FP + 5,
            .base = 8,
            .disp = 64,
            .width = 32,
            .mem_arith = .ordered,
        };
        try t.expectEqual(want, (Decoder{ .code = code }).decode(0).?);
        try t.expectEqual(want, (Decoder{ .code = code }).given(0, vpshufb, 2, false).?);
    }
    // 6. EVEX 256-bit `vaddps ymm20, ymm21, [rdi + 32]` (`62 E1 54 20 58 67 01`) and
    //    `vfmadd231pd ymm22, ymm23, [r13 + r12*8 - 32]` (`62 82 C5 20 B8 74 E5 FF`).
    {
        const s_add = (Decoder{ .code = "\x62\xe1\x54\x20\x58\x67\x01" }).decode(0).?;
        try t.expectEqual(Step{
            .kind = .load,
            .next = 7,
            .rd = FP + 20,
            .c = FP + 21,
            .base = 7,
            .disp = 32,
            .width = 32,
            .mem_arith = .any,
        }, s_add);
        const s_fma = (Decoder{ .code = "\x62\x82\xc5\x20\xb8\x74\xe5\xff" }).decode(0).?;
        try t.expectEqual(Step{
            .kind = .load,
            .next = 8,
            .rd = FP + 22,
            .a = FP + 22,
            .c = FP + 23,
            .base = 13,
            .index = 12,
            .scale = 3,
            .disp = -32,
            .width = 32,
            .order = .arith,
            .mem_arith = .fma3_f64,
        }, s_fma);
    }
    // 7. Reject malformed encodings: X=1 without SIB index, W=1 on W0-only ops, L=0 on 256-bit `given`, EVEX mask/b.
    const vpshufb = (ssa.Encoded.X86{ .kind = .vex256_66_0f38, .opcode = 0x00, .onto = false }).encode();
    for ([_][]const u8{
        "\xc4\x82\x55\x00\x60\x40", // VEX.X=1 without SIB index
        "\xc4\xc2\xd5\x00\x60\x40", // W=1 on vpshufb
        "\xc4\xe1\xd4\x58\x67\x20", // W=1 on VEX vaddps
        "\xc4\xc2\xd5\x40\x60\x40", // W=1 on VEX vpmulld
        "\x62\xe1\x54\x21\x58\x67\x01", // EVEX k=1 mask
        "\x62\xe1\x54\x30\x58\x67\x01", // EVEX broadcast b=1
        "\x62\xe1\x54\x60\x58\x67\x01", // EVEX L'L=3
    }) |bad| {
        try t.expectEqual(@as(?Step, null), (Decoder{ .code = bad }).decode(0));
    }
    // L=0
    try t.expectEqual(@as(?Step, null), (Decoder{ .code = "\xc4\xc2\x51\x00\x60\x40" }).given(0, vpshufb, 2, false));
    // X=1
    try t.expectEqual(@as(?Step, null), (Decoder{ .code = "\xc4\x82\x55\x00\x60\x40" }).given(0, vpshufb, 2, false));
}

test "x86 canUseR15, hasSfiOps, moduleHasSfi, and input pinned mask" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // 1. Plain leaf.
    const leaf_fn = blk: {
        var b = try ssa.SsaBuilder.init(a, "leaf", &.{.u64}, .u64);
        b.switchToBlock(try b.createBlock());
        try b.ret(try b.add(try b.param(0), try b.constU64(1)));
        break :blk try b.finish();
    };
    try t.expect(!hasSfiOps(&leaf_fn));
    try t.expect(canUseR15(&leaf_fn, false));
    try t.expect(canUseR15(&leaf_fn, true));

    // 2. Non-leaf without SFI ops.
    const nonleaf_fn = blk: {
        var b = try ssa.SsaBuilder.init(a, "nonleaf", &.{.u64}, .u64);
        b.switchToBlock(try b.createBlock());
        try b.ret(try b.call(0, .u64, &.{try b.param(0)}));
        break :blk try b.finish();
    };
    try t.expect(!hasSfiOps(&nonleaf_fn));
    try t.expect(!canUseR15(&nonleaf_fn, false));
    try t.expect(canUseR15(&nonleaf_fn, true));

    // 3. Leaf with SFI ops and non-leaf with SFI ops.
    const sfi_leaf_fn = blk: {
        var b = try ssa.SsaBuilder.init(a, "sfi_leaf", &.{.u64}, .u64);
        b.switchToBlock(try b.createBlock());
        try b.ret(try b.sfiLoad64(try b.param(0)));
        break :blk try b.finish();
    };
    const sfi_nonleaf_fn = blk: {
        var b = try ssa.SsaBuilder.init(a, "sfi_nonleaf", &.{.u64}, .u64);
        b.switchToBlock(try b.createBlock());
        const v = try b.sfiLoad8(try b.param(0));
        try b.ret(try b.call(0, .u64, &.{v}));
        break :blk try b.finish();
    };
    try t.expect(hasSfiOps(&sfi_leaf_fn));
    try t.expect(hasSfiOps(&sfi_nonleaf_fn));
    try t.expect(!canUseR15(&sfi_leaf_fn, false));
    try t.expect(!canUseR15(&sfi_leaf_fn, true));
    try t.expect(!canUseR15(&sfi_nonleaf_fn, false));
    try t.expect(!canUseR15(&sfi_nonleaf_fn, true));

    // 4. moduleHasSfi distinguishes clean modules from modules with any SFI function.
    var clean_mod: ssa.Module = .{};
    _ = try clean_mod.addFunction(a, leaf_fn);
    _ = try clean_mod.addFunction(a, nonleaf_fn);
    try t.expect(!moduleHasSfi(&clean_mod));

    var sfi_mod: ssa.Module = .{};
    _ = try sfi_mod.addFunction(a, leaf_fn);
    _ = try sfi_mod.addFunction(a, sfi_leaf_fn);
    try t.expect(moduleHasSfi(&sfi_mod));

    // 5. `input` clears `abi.pinned` for non-leaf only when `allow_nonleaf_r15` is true and not `.strict`.
    const empty_refs = [_]@import("module.zig").Relocation{};
    const starts = [_]usize{0};
    const locs = try a.alloc(common.Loc, nonleaf_fn.insts.len);
    @memset(locs, .{});
    const in_blocked = try input(a, &nonleaf_fn, .sysv, locs, null, null, &empty_refs, .{
        .code = "\xc3",
        .marks = &.{},
        .starts = &starts,
        .edges = &.{},
        .exit = 1,
        .frame = 0,
        .alignment = 16,
        .allow_nonleaf_r15 = false,
    });
    try t.expectEqual(regs(&.{15}), in_blocked.abi.pinned);

    const in_allowed = try input(a, &nonleaf_fn, .sysv, locs, null, null, &empty_refs, .{
        .code = "\xc3",
        .marks = &.{},
        .starts = &starts,
        .edges = &.{},
        .exit = 1,
        .frame = 0,
        .alignment = 16,
        .allow_nonleaf_r15 = true,
    });
    try t.expectEqual(@as(u64, 0), in_allowed.abi.pinned);

    const in_strict = try input(a, &nonleaf_fn, .strict, locs, null, null, &empty_refs, .{
        .code = "\xc3",
        .marks = &.{},
        .starts = &starts,
        .edges = &.{},
        .exit = 1,
        .frame = 0,
        .alignment = 16,
        .allow_nonleaf_r15 = true,
    });
    try t.expectEqual(regs(&.{ 14, 15 }), in_strict.abi.pinned);
}

test "x86_64 decoder handles 32-bit mem-ALU, RSP SIB scale/disp on store and lea, and rejects 16-bit mem-ALU" {
    const t = std.testing;
    const enc = @import("enc.zig");
    var buf: std.ArrayListUnmanaged(u8) = .empty;
    defer buf.deinit(t.allocator);

    // 1. 32-bit base and RSP-indexed memory-operand ALU ops (`0x03`/`0x2b`/`0x23`/`0x0b`/`0x33`).
    const p_add = buf.items.len;
    try enc.addIndexed32(&buf, t.allocator, .r12, .rsp, .rdx, .x4, -60);
    const p_sub = buf.items.len;
    try enc.subBase32(&buf, t.allocator, .rcx, .rdi, 12);
    const p_and = buf.items.len;
    try enc.andBase32(&buf, t.allocator, .rax, .rsp, 32);
    const p_or = buf.items.len;
    try enc.orIndexed32(&buf, t.allocator, .rsi, .r13, .rdi, .x4, 0);
    const p_xor = buf.items.len;
    try enc.xorIndexed32(&buf, t.allocator, .r8, .r9, .rcx, .x4, 16);
    const p_st = buf.items.len;
    try enc.storeIndexed32(&buf, t.allocator, .rsi, .rsp, .rdx, .x4, 64);
    const p_lea = buf.items.len;
    try enc.leaIndexed64(&buf, t.allocator, .rdx, .rsp, .rdi, .x4, 0x400);

    const dec = Decoder{ .code = buf.items };
    const s_add = dec.decode(@intCast(p_add)).?;
    try t.expectEqual(@as(@FieldType(Step, "kind"), .load), s_add.kind);
    try t.expectEqual(@as(u8, 4), s_add.width);
    try t.expectEqual(@as(u8, 12), s_add.rd);
    try t.expectEqual(@as(u8, 12), s_add.c);
    try t.expectEqual(SP, s_add.base);
    try t.expectEqual(@as(u8, RDX), s_add.index);
    try t.expectEqual(@as(u2, 2), s_add.scale);
    try t.expectEqual(@as(i64, -60), s_add.disp);
    try t.expectEqual(@FieldType(Step, "mem_arith").any, s_add.mem_arith);
    try t.expect(s_add.flags_out);

    const s_sub = dec.decode(@intCast(p_sub)).?;
    try t.expectEqual(@as(u8, 4), s_sub.width);
    try t.expectEqual(@FieldType(Step, "mem_arith").ordered, s_sub.mem_arith);
    try t.expectEqual(@as(i64, 12), s_sub.disp);

    const s_and = dec.decode(@intCast(p_and)).?;
    try t.expectEqual(@as(u8, 4), s_and.width);
    try t.expectEqual(SP, s_and.base);
    try t.expectEqual(@as(i64, 32), s_and.disp);

    const s_or = dec.decode(@intCast(p_or)).?;
    try t.expectEqual(@as(u8, 4), s_or.width);
    try t.expectEqual(@as(u8, 13), s_or.base);
    try t.expectEqual(@as(u2, 2), s_or.scale);

    const s_xor = dec.decode(@intCast(p_xor)).?;
    try t.expectEqual(@as(u8, 4), s_xor.width);
    try t.expectEqual(@as(u8, 8), s_xor.rd);
    try t.expectEqual(@as(i64, 16), s_xor.disp);

    const s_st = dec.decode(@intCast(p_st)).?;
    try t.expectEqual(@as(@FieldType(Step, "kind"), .store), s_st.kind);
    try t.expectEqual(SP, s_st.base);
    try t.expectEqual(@as(u2, 2), s_st.scale);
    try t.expectEqual(@as(i64, 64), s_st.disp);

    const s_lea = dec.decode(@intCast(p_lea)).?;
    try t.expectEqual(@as(@FieldType(Step, "kind"), .op), s_lea.kind);
    try t.expectEqual(SP, s_lea.a);
    try t.expectEqual(@as(u8, RDI), s_lea.b);
    try t.expectEqual(@as(u2, 2), s_lea.scale);
    try t.expectEqual(@as(i64, 0x400), s_lea.disp);

    // 2. Reject 16-bit prefixed (`0x66`) memory-operand ALU ops.
    for ([_]u8{ 0x03, 0x0b, 0x23, 0x2b, 0x33 }) |op| {
        const bad = [_]u8{ 0x66, op, 0x07 };
        try t.expectEqual(@as(?Step, null), (Decoder{ .code = &bad }).decode(0));
    }
}
