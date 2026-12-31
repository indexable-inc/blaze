//! IXTV1 wire format. Packet verification checks framing, not translation equivalence.
const std = @import("std");
const Allocator = std.mem.Allocator;
const ssa = @import("../ir/ssa/mod.zig");
const math = std.math;
const mem = std.mem;
const testing = std.testing;

pub const MAGIC = "IXTV1";
pub const VERSION: u8 = 1;
pub const ISA_AARCH64: u8 = 1;
pub const ISA_X86_64: u8 = 2;
pub const FLAGS_STRICT_SFI: u8 = 1;

pub const PacketSummary = struct {
    version: u8,
    isa: u8,
    flags: u8,
    pre_entry: u16,
    post_entry: u16,
    pre_blocks: u16,
    post_blocks: u16,
    alloc_count: u16,
    saved_count: u8,
    frame_size: u16,
    spill_count: u16,
    perm_count: u16,
    code_len: u32,
};

/// Of a packet, from its start.
pub const Reader = struct {
    rest: []const u8,

    pub fn take(r: *Reader, n: usize) ![]const u8 {
        if (n > r.rest.len) return error.Truncated;
        const bytes = r.rest[0..n];
        r.rest = r.rest[n..];
        return bytes;
    }

    pub fn get(r: *Reader, comptime T: type) !T {
        const n = @sizeOf(T);
        return mem.readInt(T, (try r.take(n))[0..n], .little);
    }

    pub fn args(r: *Reader) !void {
        _ = try r.take(2 * @as(usize, try r.get(u8)));
    }

    fn graph(r: *Reader, visitor: anytype) !u16 {
        const count = try r.get(u16);
        for (0..count) |_| {
            const header = try r.take(5);
            if (header[2] > 1) return error.BadLoopMarker;
            const n = try r.get(u16);
            for (0..n) |_| {
                const inst = try r.take(16);
                switch (inst[0]) {
                    9 => if ((inst[7] >> 1) > 9) return error.BadComparison,
                    17 => if (inst[7] > 1) return error.BadOpcode,
                    18 => if (inst[7] > 7) return error.BadOpcode,
                    27...255 => return error.BadOpcode,
                    else => {},
                }
                if (@TypeOf(visitor) != @TypeOf(null)) try visitor.visit(inst[0..16]);
            }
            switch (try r.get(u8)) {
                0 => _ = try r.take(2),
                1 => {
                    _ = try r.take(2);
                    try r.args();
                },
                2 => {
                    _ = try r.take(6);
                    try r.args();
                    try r.args();
                },
                3 => {
                    _ = try r.take(4);
                    _ = try r.take(10 * @as(usize, try r.get(u16)));
                },
                else => return error.BadTerminator,
            }
        }
        return count;
    }
};

pub fn verifyPacket(bytes: []const u8) !PacketSummary {
    return verifyPacketForIsa(bytes, ISA_AARCH64);
}

pub fn verifyPacketForIsa(bytes: []const u8, expected_isa: u8) !PacketSummary {
    return verifyPacketWithVisitor(bytes, expected_isa, null);
}

/// Visit both graphs during validation. Discard visitor state on failure.
pub fn verifyPacketWithVisitor(bytes: []const u8, expected_isa: u8, visitor: anytype) !PacketSummary {
    if (expected_isa != ISA_AARCH64 and expected_isa != ISA_X86_64) return error.BadIsa;
    var r = Reader{ .rest = bytes };
    if (!mem.eql(u8, try r.take(MAGIC.len), MAGIC)) return error.BadMagic;
    if (try r.get(u8) != VERSION) return error.BadVersion;
    if (try r.get(u8) != expected_isa) return error.BadIsa;
    if (try r.get(u8) != FLAGS_STRICT_SFI) return error.BadFlags;
    var s = PacketSummary{
        .version = VERSION,
        .isa = expected_isa,
        .flags = FLAGS_STRICT_SFI,
        .pre_entry = try r.get(u16),
        .post_entry = try r.get(u16),
        .pre_blocks = try r.graph(visitor),
        .post_blocks = try r.graph(visitor),
        .alloc_count = try r.get(u16),
        .saved_count = 0,
        .frame_size = 0,
        .spill_count = 0,
        .perm_count = 0,
        .code_len = 0,
    };
    for (0..s.alloc_count) |_| {
        if ((try r.take(9))[2] > 1) return error.BadLocation;
    }
    s.saved_count = try r.get(u8);
    _ = try r.take(s.saved_count);
    s.frame_size = try r.get(u16);
    if (s.frame_size > 65520 or s.frame_size % 16 != 0) return error.BadFrame;
    s.spill_count = try r.get(u16);
    _ = try r.take(8 * @as(usize, s.spill_count));
    s.perm_count = try r.get(u16);
    _ = try r.take(4 * @as(usize, s.perm_count));
    s.code_len = try r.get(u32);
    _ = try r.take(s.code_len);
    if (r.rest.len != 0) return error.TrailingData;
    return s;
}

fn narrow(comptime T: type, x: anytype) !T {
    return math.cast(T, x) orelse error.PacketOverflow;
}

const Writer = struct {
    gpa: Allocator,
    isa: u8,
    bytes: std.ArrayList(u8) = .empty,

    fn put(w: *Writer, comptime T: type, x: anytype) !void {
        var buf: [@sizeOf(T)]u8 = undefined;
        mem.writeInt(T, &buf, try narrow(T, x), .little);
        try w.bytes.appendSlice(w.gpa, &buf);
    }

    fn inst(w: *Writer, op: u8, dst: usize, a: u32, b: u32, aux: u8, imm: u64) !void {
        try w.put(u8, op);
        try w.put(u16, dst);
        try w.put(u16, a);
        try w.put(u16, b);
        try w.put(u8, aux);
        try w.put(u64, imm);
    }
};

const Interval = struct {
    start: u32 = ssa.NONE,
    end: u32 = 0,
    loc: u16 = 0,
    spill: bool = false,

    fn touch(v: *Interval, pos: u32) void {
        v.start = @min(v.start, pos);
        v.end = @max(v.end, pos);
    }

    fn less(v: []Interval, a: u32, b: u32) bool {
        return if (v[a].start == v[b].start) a < b else v[a].start < v[b].start;
    }
};

const Graph = struct {
    w: *Writer,
    f: *const ssa.Function,
    live: []Interval,
    back: []u32,
    calls: []u32,
    vmap: ?[]const u32 = null,

    inline fn wire(g: Graph, id: u32) u32 {
        return if (g.vmap) |m| m[id] else id;
    }

    fn use(g: Graph, id: u32, pos: u32) !u32 {
        if (id >= g.live.len or !g.f.insts.items(.op)[id].producesValue()) return error.BadOperand;
        g.live[id].touch(pos);
        return g.wire(id);
    }

    fn edge(g: Graph, from: usize, target: u32, pos: u32) !void {
        if (target >= g.back.len) return error.BadTarget;
        if (target <= from) g.back[target] = @max(g.back[target], pos);
    }

    fn args(g: Graph, from: usize, target: u32, pos: u32) !void {
        const blk = g.f.blocks.items[target];
        const at = g.w.bytes.items.len;
        try g.w.put(u8, 0);
        for (blk.inst_start..blk.inst_end) |i| {
            const p = g.f.insts.get(i);
            if (p.op == .block or p.op == .nop) continue;
            if (p.op != .phi) break;
            if (@as(u64, p.lhs) + p.rhs > g.f.phi_incomings.items.len) return error.BadPhi;
            for (g.f.phiArgsOf(i)) |inc| {
                if (inc.block != from) continue;
                try g.w.put(u16, try g.use(inc.value, pos));
                break;
            } else return error.MissingIncoming;
        }
        const width = try narrow(u8, (g.w.bytes.items.len - at - 1) / 2);
        g.w.bytes.items[at] = width;
    }

    fn lower(g: Graph, i: u32, x: ssa.Inst, phi: u32) !void {
        const w = g.w;
        const dst = g.wire(i);
        if (x.op.producesValue()) g.live[i].touch(if (x.op == .param) 0 else i);
        switch (x.op) {
            .const_u64 => try w.inst(0, dst, 0, 0, 0, x.constVal()),
            .param => try w.inst(15, dst, x.aux, dst, 0, 0),
            .phi => try w.inst(15, dst, phi, dst, 0, 0),
            .copy => try w.inst(16, dst, try g.use(x.lhs, i), 0, 0, 0),
            .add,
            .sub,
            .mul,
            .bit_and,
            .bit_or,
            .bit_xor,
            .shl,
            .lsr,
            .cmp_eq,
            .cmp_ne,
            .cmp_lt,
            .cmp_le,
            .cmp_ult,
            .cmp_ule,
            .umulh,
            .adds_c,
            .gep,
            => {
                if (x.op == .gep and x.aux != 1) {
                    try w.inst(3, dst, try g.use(x.rhs, i), 0, 1, x.aux);
                    return w.inst(1, dst, try g.use(x.lhs, i), dst, 0, 0);
                }
                const op: u8 = switch (x.op) {
                    .add, .gep => 1,
                    .sub => 2,
                    .mul => 3,
                    .bit_and => 4,
                    .bit_or => 5,
                    .bit_xor => 6,
                    .shl => 7,
                    .lsr => 8,
                    .umulh => 17,
                    .adds_c => 18,
                    else => 9,
                };
                const aux: u8 = switch (x.op) {
                    .cmp_ne => 2,
                    .cmp_lt, .adds_c => 4,
                    .cmp_ult => 12,
                    .cmp_ule => 14,
                    .cmp_le => 6,
                    else => 0,
                };
                try w.inst(op, dst, try g.use(x.lhs, i), try g.use(x.rhs, i), aux, 0);
            },
            .load8, .load16, .load32, .load64, .sfi_load8, .sfi_load64 => try w.inst(
                10,
                dst,
                try g.use(x.lhs, i),
                0,
                0,
                if (x.op == .sfi_load8 or x.op == .sfi_load64) 0 else x.rhs,
            ),
            .store8, .store16, .store32, .store64, .sfi_store8, .sfi_store64 => try w.inst(
                11,
                0,
                try g.use(x.lhs, i),
                try g.use(x.rhs, i),
                0,
                if (x.op == .sfi_store8 or x.op == .sfi_store64) 0 else x.aux,
            ),
            .call => {
                if (x.rhs > 2) return error.UnsupportedCallArity;
                if (@as(u64, x.lhs) + x.rhs > g.f.call_args.items.len) return error.BadCall;
                const a = g.f.callArgsOf(i);
                try w.inst(
                    14,
                    dst,
                    if (a.len > 0) try g.use(a[0], i) else dst,
                    if (a.len > 1) try g.use(a[1], i) else dst,
                    @intCast(a.len),
                    x.aux,
                );
            },
            .block, .trap, .jump, .branch, .unwind, .ret, .nop => return error.BadLayout,
            .caught,
            .str_ptr,
            .fn_ptr,
            .global_addr,
            .extern_addr,
            .thread_addr,
            .argument_area,
            .stack_alloc,
            .udiv,
            .sdiv,
            .urem,
            .smulh,
            .asr,
            .ror,
            .ror32,
            .select,
            .syscall,
            .vector,
            .v128,
            .vfma,
            .encoded,
            .load128,
            .store128,
            .peek128,
            .memchr,
            .subs_b,
            .call_indirect,
            .fadd,
            .fsub,
            .fmul,
            .fdiv,
            .fcmp_eq,
            .fcmp_ne,
            .fcmp_lt,
            .fcmp_le,
            .reinterpret,
            .float_resize,
            .fneg,
            .fsqrt,
            .u64_to_f64,
            .i64_to_f64,
            .f64_to_u64,
            .f64_to_i64,
            .atomic_load,
            .atomic_store,
            .atomic_rmw_add,
            .atomic_rmw_sub,
            .atomic_rmw_xchg,
            .atomic_rmw_and,
            .atomic_rmw_or,
            .atomic_rmw_xor,
            .atomic_cas,
            .atomic_fence,
            => return error.UnsupportedOperation,
        }
    }

    fn write(g: Graph) !void {
        const w = g.w;
        const blocks = g.f.blocks.items;
        const ops = g.f.insts.items(.op);
        var next: u32 = 0;
        var last_call: u32 = 0;
        // A void return still needs an allocated operand on the wire.
        var void_operand: u32 = 0;
        var have_void_operand = false;
        for (blocks, 0..) |blk, b| {
            if (blk.inst_start != next or blk.inst_end <= next or blk.inst_end > ops.len) return error.BadLayout;
            next = blk.inst_end;
            const pos = next - 1;
            const term = g.f.insts.get(pos);
            switch (term.op.terminator() orelse return error.MissingTerminator) {
                .ret => {},
                .jump => try g.edge(b, term.aux, pos),
                .branch => {
                    try g.edge(b, term.aux, pos);
                    try g.edge(b, term.rhs, pos);
                },
                // The wire format has neither.
                .unwind, .trap => return error.MissingTerminator,
            }
            for (blk.inst_start..next) |i| {
                g.calls[i] = last_call;
                if (!have_void_operand and ops[i].producesValue()) {
                    void_operand = g.wire(@intCast(i));
                    have_void_operand = true;
                }
                if (ops[i] == .call) last_call = @intCast(i + 1);
            }
        }
        if (next != ops.len) return error.BadLayout;
        try w.put(u16, blocks.len);
        for (blocks, 0..) |blk, b| {
            try w.put(u16, b);
            try w.put(u8, @intFromBool(g.back[b] != 0));
            try w.put(u16, 1);
            const at = w.bytes.items.len;
            try w.put(u16, 0);
            const pos = blk.inst_end - 1;
            var phi: u32 = 0;
            var body = false;
            for (blk.inst_start..pos) |i| {
                const x = g.f.insts.get(i);
                if (x.op == .nop) continue;
                if (x.op == .block and i == blk.inst_start and x.aux == b) continue;
                if (x.op == .phi and body) return error.BadPhi;
                try g.lower(@intCast(i), x, phi);
                if (x.op == .phi) phi += 1 else body = true;
            }
            const count = try narrow(u16, (w.bytes.items.len - at - 2) / 16);
            mem.writeInt(u16, w.bytes.items[at..][0..2], count, .little);
            const t = g.f.insts.get(pos);
            switch (t.op.terminator() orelse return error.MissingTerminator) {
                .ret => {
                    try w.put(u8, 0);
                    try w.put(u16, if (t.lhs == ssa.NONE) void_operand else try g.use(t.lhs, pos));
                },
                .jump => {
                    try w.put(u8, 1);
                    try w.put(u16, t.aux);
                    try g.args(b, t.aux, pos);
                },
                .branch => {
                    try w.put(u8, 2);
                    try w.put(u16, try g.use(t.lhs, pos));
                    try w.put(u16, t.rhs);
                    try w.put(u16, t.aux);
                    try g.args(b, t.rhs, pos);
                    try g.args(b, t.aux, pos);
                },
                .unwind, .trap => return error.MissingTerminator,
            }
        }
    }

    fn wireLess(g: Graph, a: u32, b: u32) bool {
        return g.wire(a) < g.wire(b);
    }

    // No callee-saved registers are available on the direct fuel-exhaustion exit.
    fn allocation(g: Graph, frame: u16, extra_arm_regs: u32) !void {
        const w = g.w;
        const order = try w.gpa.alloc(u32, g.live.len);
        defer w.gpa.free(order);
        var n: usize = 0;
        for (g.live, 0..) |v, i| {
            if (v.start == ssa.NONE) continue;
            order[n] = @intCast(i);
            n += 1;
        }
        for (g.back, g.f.blocks.items) |end, blk| {
            if (end == 0) continue;
            for (order[0..n]) |id| {
                const v = &g.live[id];
                if (v.start < blk.inst_end and v.end >= blk.inst_start) v.end = @max(v.end, end);
            }
        }
        mem.sort(u32, order[0..n], g.live, Interval.less);
        var free: [7]u32 = @splat(0);
        var spills: u16 = 0;
        const arm = w.isa == ISA_AARCH64;
        const regs: []const u16 = if (arm) &.{ 9, 10, 11, 12, 13, 14, 15 } else &.{ 7, 6, 2, 1, 8, 9 };
        const base: u16 = @intFromBool(arm and mem.indexOfScalar(ssa.Op, g.f.insts.items(.op), .call) != null);
        for (order[0..n]) |id| {
            const v = &g.live[id];
            if (!arm or g.calls[v.end] <= v.start + 1) {
                for (free[0..regs.len], regs) |*available, reg| {
                    if (available.* > v.start) continue;
                    available.* = v.end + 1;
                    v.loc = reg;
                    break;
                }
            }
            if (v.loc == 0) {
                v.spill = true;
                v.loc = base + spills;
                if (v.loc >= 8190) return error.FrameTooLarge;
                spills += 1;
            }
        }
        const extra_mask: u32 = if (arm) extra_arm_regs else 0;
        const extra_count: usize = @popCount(extra_mask);
        try w.put(u16, n + extra_count);
        // Reuse last-call scratch for records, preserving allocation order for spills.
        const ids = g.calls[0..n];
        var next: usize = 0;
        var max_wire: u32 = 0;
        for (g.live, 0..) |v, id| {
            if (v.start == ssa.NONE) continue;
            ids[next] = @intCast(id);
            max_wire = @max(max_wire, g.wire(@intCast(id)));
            next += 1;
        }
        if (!arm) mem.sort(u32, ids, g, wireLess);
        for (ids, 0..) |id, i| {
            const v = g.live[id];
            if (i != 0 and g.wire(ids[i - 1]) == g.wire(id)) return error.DuplicateWireId;
            try w.put(u16, g.wire(id));
            try w.put(u8, @intFromBool(v.spill));
            try w.put(u16, v.loc);
            try w.put(u16, v.start);
            try w.put(u16, v.end);
        }
        if (extra_mask != 0) {
            var next_vreg: u32 = max_wire + 1;
            for (0..32) |r| {
                if ((extra_mask & (@as(u32, 1) << @intCast(r))) == 0) continue;
                try w.put(u16, next_vreg);
                try w.put(u8, 0);
                try w.put(u16, r);
                try w.put(u16, 0);
                try w.put(u16, 0);
                next_vreg += 1;
            }
        }
        try w.put(u8, 0);
        try w.put(u16, mem.alignForward(u32, @max(frame, (base + spills) * 8), 16));
        try w.put(u16, spills);
        for (order[0..n]) |id| {
            const v = g.live[id];
            if (!v.spill) continue;
            try w.put(u16, v.loc);
            try w.put(u16, g.wire(id));
            try w.put(u16, v.start);
            try w.put(u16, v.end);
        }
    }
};

/// Aligns `post_fn` vreg IDs back to matching `pre_fn` vreg IDs so cross-block
/// live-out values (`BlockArg`/phis, entry params, and unchanged constants)
/// preserve identical wire IDs after `aegraph` CSE/compaction.
fn buildPostVregMap(gpa: Allocator, pre_fn: *const ssa.Function, post_fn: *const ssa.Function) ![]u32 {
    const post_n = post_fn.insts.len;
    const pre_n = pre_fn.insts.len;
    const vmap = try gpa.alloc(u32, post_n);
    errdefer gpa.free(vmap);
    @memset(vmap, ssa.NONE);

    const used_cap = @max(pre_n, post_n);
    const used = try gpa.alloc(bool, used_cap);
    defer gpa.free(used);
    @memset(used, false);

    const pre_ops = pre_fn.insts.items(.op);
    const pre_auxs = pre_fn.insts.items(.aux);
    const post_ops = post_fn.insts.items(.op);
    const post_auxs = post_fn.insts.items(.aux);

    // 1. Align entry parameters by parameter ordinal (`aux`).
    for (0..post_n) |pi| {
        if (post_ops[pi] != .param) continue;
        for (0..pre_n) |qi| {
            if (pre_ops[qi] == .param and pre_auxs[qi] == post_auxs[pi] and !used[qi]) {
                vmap[pi] = @intCast(qi);
                used[qi] = true;
                break;
            }
        }
    }

    // 2. Align block-argument phis by `(block_id, phi_ordinal)` across shared blocks.
    const shared_blocks = @min(pre_fn.blocks.items.len, post_fn.blocks.items.len);
    for (0..shared_blocks) |b| {
        const pre_blk = pre_fn.blocks.items[b];
        const post_blk = post_fn.blocks.items[b];
        var pre_cur = pre_blk.inst_start;
        for (post_blk.inst_start..post_blk.inst_end) |pi| {
            if (post_ops[pi] != .phi) continue;
            while (pre_cur < pre_blk.inst_end and pre_ops[pre_cur] != .phi) : (pre_cur += 1) {}
            if (pre_cur < pre_blk.inst_end and !used[pre_cur]) {
                vmap[pi] = pre_cur;
                used[pre_cur] = true;
                pre_cur += 1;
            }
        }
    }

    // 3. Align matching constants in the same shared block so dominator-hoisted constants stay aligned.
    for (0..shared_blocks) |b| {
        const pre_blk = pre_fn.blocks.items[b];
        const post_blk = post_fn.blocks.items[b];
        for (post_blk.inst_start..post_blk.inst_end) |pi| {
            if (post_ops[pi] != .const_u64 or vmap[pi] != ssa.NONE) continue;
            const cval = post_fn.constValueAt(pi);
            for (pre_blk.inst_start..pre_blk.inst_end) |qi| {
                if (pre_ops[qi] == .const_u64 and !used[qi] and pre_fn.constValueAt(qi) == cval) {
                    vmap[pi] = @intCast(qi);
                    used[qi] = true;
                    break;
                }
            }
        }
    }

    // 4. Assign remaining post instructions to their own index if free (and not a pre param/phi), else fresh ID.
    var next_free: u32 = @intCast(used_cap);
    for (0..post_n) |pi| {
        if (vmap[pi] != ssa.NONE) continue;
        const pre_reserved = pi < pre_n and (pre_ops[pi] == .param or pre_ops[pi] == .phi);
        if (!used[pi] and !pre_reserved) {
            vmap[pi] = @intCast(pi);
            used[pi] = true;
        } else {
            if (next_free > math.maxInt(u16)) return error.PacketOverflow;
            vmap[pi] = next_free;
            next_free += 1;
        }
    }

    return vmap;
}

/// Record caller-saved ABI/scratch registers (x1..x8, x16, x17) written by
/// emitted AArch64 code so packet emission checks allow call argument moves
/// and spill-reload temporaries alongside the primary x9..x15 register pool.
fn scanArm64AbiScratchRegs(code_bytes: []const u8) u32 {
    const ABI_SCRATCH_MASK: u32 = 0x0003_01fe; // x1..x8, x16, x17
    var mask: u32 = 0;
    var off: usize = 0;
    while (off + 4 <= code_bytes.len) : (off += 4) {
        const w = mem.readInt(u32, code_bytes[off..][0..4], .little);
        const top6 = w >> 26;
        // Skip branches, system, compare-and-branch, and test-and-branch.
        if (top6 == 0b000101 or top6 == 0b100101 or top6 == 0b010101 or top6 == 0b110101 or
            top6 == 0b001101 or top6 == 0b011010 or top6 == 0b011011 or
            top6 == 0b101101 or top6 == 0b110100 or top6 == 0b101100) continue;
        // Skip stores (STR unsigned-offset, STR register-offset, STP; bit 22 = 0 for STR, 1 for LDR).
        if ((w & 0x3b40_0000) == 0x3900_0000 or
            (w & 0x3b40_0c00) == 0x3800_0800 or
            (w & 0x3a40_0000) == 0x2800_0000) continue;
        const rd: u5 = @truncate(w);
        const bit = @as(u32, 1) << rd;
        if ((bit & ABI_SCRATCH_MASK) != 0) mask |= bit;
    }
    return mask;
}

fn graph(w: *Writer, f: *const ssa.Function, frame: ?u16, vmap: ?[]const u32, extra_arm_regs: u32) !void {
    if (f.blocks.items.len == 0) return error.MissingEntry;
    if (f.insts.len > 65536 or f.blocks.items.len > 65535) return error.PacketOverflow;
    const live = try w.gpa.alloc(Interval, f.insts.len);
    defer w.gpa.free(live);
    @memset(live, .{});
    const back = try w.gpa.alloc(u32, f.blocks.items.len);
    defer w.gpa.free(back);
    @memset(back, 0);
    const calls = try w.gpa.alloc(u32, f.insts.len);
    defer w.gpa.free(calls);
    const g = Graph{ .w = w, .f = f, .live = live, .back = back, .calls = calls, .vmap = vmap };
    try g.write();
    if (frame) |size| try g.allocation(size, extra_arm_regs);
}

pub fn emitFromSsa(
    gpa: Allocator,
    pre_fn: *const ssa.Function,
    post_fn: *const ssa.Function,
    code_words: []const u32,
    frame_size: u32,
) ![]u8 {
    if (code_words.len > math.maxInt(u32) / 4) return error.PacketOverflow;
    const code = mem.sliceAsBytes(code_words);
    if (@import("builtin").target.cpu.arch.endian() == .little) {
        return emitFromSsaForIsa(gpa, ISA_AARCH64, pre_fn, post_fn, code, frame_size);
    }
    const le = try gpa.alloc(u8, code.len);
    defer gpa.free(le);
    for (code_words, 0..) |word, i| mem.writeInt(u32, le[i * 4 ..][0..4], word, .little);
    return emitFromSsaForIsa(gpa, ISA_AARCH64, pre_fn, post_fn, le, frame_size);
}

pub fn emitFromSsaForIsa(
    gpa: Allocator,
    isa: u8,
    pre_fn: *const ssa.Function,
    post_fn: *const ssa.Function,
    code_bytes: []const u8,
    frame_size: u32,
) ![]u8 {
    if (isa != ISA_AARCH64 and isa != ISA_X86_64) return error.BadIsa;
    if (frame_size > 65520) return error.FrameTooLarge;
    if (code_bytes.len > math.maxInt(u32)) return error.PacketOverflow;
    var w = Writer{ .gpa = gpa, .isa = isa };
    errdefer w.bytes.deinit(gpa);
    try w.bytes.appendSlice(gpa, MAGIC);
    try w.put(u8, VERSION);
    try w.put(u8, isa);
    try w.put(u8, FLAGS_STRICT_SFI);
    try w.put(u16, 0);
    try w.put(u16, 0);
    try graph(&w, pre_fn, null, null, 0);
    const vmap = try buildPostVregMap(gpa, pre_fn, post_fn);
    defer gpa.free(vmap);
    const extra_arm_regs: u32 = if (isa == ISA_AARCH64) scanArm64AbiScratchRegs(code_bytes) else 0;
    try graph(&w, post_fn, @intCast(frame_size), vmap, extra_arm_regs);
    const shared = @min(pre_fn.blocks.items.len, post_fn.blocks.items.len);
    try w.put(u16, shared);
    for (0..shared) |b| {
        try w.put(u16, b);
        try w.put(u16, b);
    }
    try w.put(u32, code_bytes.len);
    try w.bytes.appendSlice(gpa, code_bytes);
    return w.bytes.toOwnedSlice(gpa);
}

test "loop arguments, snapshot isolation and exact packet boundaries" {
    const a = testing.allocator;
    var f = ssa.Function{ .name = "loop" };
    defer f.deinit(a);
    try f.blocks.appendSlice(
        a,
        &.{ .{ .inst_end = 3 }, .{ .inst_start = 3, .inst_end = 6 }, .{ .inst_start = 6, .inst_end = 8 } },
    );
    try f.phi_incomings.appendSlice(a, &.{ .{ .block = 0, .value = 1 }, .{ .block = 1, .value = 4 } });
    for ([_]ssa.Inst{
        .{ .op = .block, .ty = .void, .aux = 0 },
        ssa.Inst.makeConst(.u64, 42),
        .{ .op = .jump, .ty = .void, .aux = 1 },
        .{ .op = .block, .ty = .void, .aux = 1 },
        .{ .op = .phi, .ty = .u64, .lhs = 0, .rhs = 2, .aux = 1 },
        .{ .op = .branch, .ty = .void, .lhs = 4, .rhs = 1, .aux = 2 },
        .{ .op = .block, .ty = .void, .aux = 2 },
        .{ .op = .ret, .ty = .void, .lhs = 4 },
    }) |x| try f.insts.append(a, x);
    var pre = try f.clone(a);
    defer pre.deinit(a);
    f.insts.items(.lhs)[1] = 43;
    try testing.expectEqual(@as(u64, 42), pre.constValueAt(1));
    const bytes = try emitFromSsa(a, &pre, &f, &.{0xd65f03c0}, 17);
    defer a.free(bytes);
    const s = try verifyPacket(bytes);
    try testing.expectEqual(@as(u16, 32), s.frame_size);
    try testing.expectEqualSlices(u8, &.{ 1, 1, 0, 1, 1, 0, 1, 0, 1 }, bytes[37..46]);
    try testing.expectEqualSlices(u8, &.{ 0xc0, 3, 0x5f, 0xd6 }, bytes[bytes.len - 4 ..]);
    for (0..bytes.len) |i| try testing.expectError(error.Truncated, verifyPacket(bytes[0..i]));
    bytes[bytes.len - 8] = 0;
    try testing.expectError(error.TrailingData, verifyPacket(bytes));
}

test "switch cases, saved registers, spills and invalid discriminants" {
    var packet = [_]u8{
        'I', 'X', 'T', 'V', '1', 1, 1,  1,  0, 0, 0, 0,
        1,   0,   0,   0,   0,   1, 0,  0,  0, 3, 0, 0,
        0,   0,   1,   0,   42,  0, 0,  0,  0, 0, 0, 0,
        0,   0,   1,   0,   0,   0, 0,  1,  0, 1, 0, 0,
        1,   0,   0,   0,   0,   0, 0,  42, 0, 0, 0, 0,
        0,   0,   0,   0,   1,   0, 1,  0,  1, 0, 1, 0,
        0,   0,   0,   1,   0,   1, 19, 16, 0, 1, 0, 0,
        0,   1,   0,   0,   0,   1, 0,  1,  0, 0, 0, 0,
        0,   0,   0,   0,   0,
    };
    const s = try verifyPacket(&packet);
    try testing.expectEqual(@as(u16, 1), s.spill_count);
    inline for (.{ 0, 5, 6, 7, 16, 21, 47, 70, 79 }, .{ 0, 2, 2, 0, 2, 4, 27, 2, 15 }, .{
        error.BadMagic,      error.BadVersion, error.BadIsa,      error.BadFlags, error.BadLoopMarker,
        error.BadTerminator, error.BadOpcode,  error.BadLocation, error.BadFrame,
    }) |offset, value, err| {
        const old = packet[offset];
        packet[offset] = value;
        try testing.expectError(err, verifyPacket(&packet));
        packet[offset] = old;
    }
    packet[47] = 9;
    for (12..20) |aux| {
        packet[54] = @intCast(aux);
        _ = try verifyPacket(&packet);
    }
    packet[54] = 20;
    try testing.expectError(error.BadComparison, verifyPacket(&packet));
    inline for (.{ 17, 18 }, .{ 1, 7 }) |op, limit| {
        packet[47] = op;
        packet[54] = limit;
        _ = try verifyPacket(&packet);
        packet[54] += 1;
        try testing.expectError(error.BadOpcode, verifyPacket(&packet));
    }
}

test "entry parameters compete for seven guard4g registers" {
    const a = testing.allocator;
    var f = ssa.Function{ .name = "pressure", .param_count = 8 };
    defer f.deinit(a);
    try f.blocks.append(a, .{ .inst_end = 10 });
    try f.insts.append(a, .{ .op = .block, .ty = .void, .aux = 0 });
    for (0..8) |p| try f.insts.append(a, .{ .op = .param, .ty = .u64, .aux = @intCast(p) });
    try f.insts.append(a, .{ .op = .ret, .ty = .void, .lhs = 8 });
    const packet = try emitFromSsa(a, &f, &f, &.{}, 16);
    defer a.free(packet);
    const s = try verifyPacket(packet);
    try testing.expectEqual(@as(u16, 8), s.alloc_count);
    try testing.expectEqual(@as(u16, 1), s.spill_count);
    try testing.expectError(error.FrameTooLarge, emitFromSsa(a, &f, &f, &.{}, 65521));
    const x86 = try emitFromSsaForIsa(a, ISA_X86_64, &f, &f, &.{0xc3}, 0);
    defer a.free(x86);
    const summary = try verifyPacketForIsa(x86, ISA_X86_64);
    try testing.expectEqual(@as(u16, 2), summary.spill_count);
    try testing.expectEqual(@as(u16, 16), summary.frame_size);
    try testing.expectError(error.BadIsa, verifyPacket(x86));
}

test "allocated padding operands and frameless leaf" {
    const a = testing.allocator;
    var f = ssa.Function{ .name = "padding", .param_count = 1 };
    defer f.deinit(a);
    try f.blocks.appendSlice(a, &.{ .{ .inst_end = 3 }, .{ .inst_start = 3, .inst_end = 6 } });
    try f.phi_incomings.append(a, .{ .block = 0, .value = 1 });
    for ([_]ssa.Inst{
        .{ .op = .block, .ty = .void, .aux = 0 },
        .{ .op = .param, .ty = .u64, .aux = 0 },
        .{ .op = .jump, .ty = .void, .aux = 1 },
        .{ .op = .block, .ty = .void, .aux = 1 },
        .{ .op = .phi, .ty = .u64, .lhs = 0, .rhs = 1 },
        .{ .op = .ret, .ty = .void, .lhs = ssa.NONE },
    }) |x| try f.insts.append(a, x);
    const leaf = try emitFromSsa(a, &f, &f, &.{}, 0);
    defer a.free(leaf);
    try testing.expectEqual(@as(u16, 0), (try verifyPacket(leaf)).frame_size);

    f.blocks.items[1].inst_end = 8;
    f.insts.set(5, .{ .op = .call, .ty = .u64, .lhs = 0, .rhs = 0, .aux = 2 });
    try f.call_args.append(a, 5);
    try f.insts.append(a, .{ .op = .call, .ty = .u64, .lhs = 0, .rhs = 1, .aux = 3 });
    try f.insts.append(a, .{ .op = .ret, .ty = .void, .lhs = ssa.NONE });
    const packet = try emitFromSsa(a, &f, &f, &.{}, 16);
    defer a.free(packet);
    try testing.expectEqual(@as(u16, 4), (try verifyPacket(packet)).alloc_count);
    var r = Reader{ .rest = packet[12..] };
    for (0..2) |_| {
        _ = try r.take(2 + 7); // graph count and entry header
        try testing.expectEqualSlices(u8, &.{ 15, 1, 0, 0, 0, 1, 0 }, (try r.take(16))[0..7]);
        _ = try r.take(6 + 7); // jump with one argument and successor header
        try testing.expectEqualSlices(u8, &.{ 15, 4, 0, 0, 0, 4, 0 }, (try r.take(16))[0..7]);
        try testing.expectEqualSlices(u8, &.{ 14, 5, 0, 5, 0, 5, 0 }, (try r.take(16))[0..7]);
        try testing.expectEqualSlices(u8, &.{ 14, 6, 0, 5, 0, 6, 0 }, (try r.take(16))[0..7]);
        try testing.expectEqualSlices(u8, &.{ 0, 1, 0 }, try r.take(3));
    }
}

test "loop CSE aligns post_cfg BlockArg and reg_alloc vreg IDs with pre_cfg" {
    const a = testing.allocator;
    // pre_fn mimics `sum_to(n)` before aegraph CSE: bb0 has duplicate Const(0) at v2 and v3,
    // so bb1's two loop phis sit at pre v6 and v7.
    var pre = ssa.Function{ .name = "sum_to", .param_count = 1 };
    defer pre.deinit(a);
    try pre.blocks.appendSlice(a, &.{
        .{ .inst_start = 0, .inst_end = 5 },
        .{ .inst_start = 5, .inst_end = 10 },
        .{ .inst_start = 10, .inst_end = 15 },
        .{ .inst_start = 15, .inst_end = 17 },
    });
    try pre.phi_incomings.appendSlice(a, &.{
        .{ .block = 0, .value = 2 }, .{ .block = 2, .value = 12 }, // phi 0 (i): pre v6
        .{ .block = 0, .value = 3 }, .{ .block = 2, .value = 13 }, // phi 1 (sum): pre v7
    });
    for ([_]ssa.Inst{
        // bb0 (0..5)
        .{ .op = .block, .ty = .void, .aux = 0 },
        .{ .op = .param, .ty = .u64, .aux = 0 },
        ssa.Inst.makeConst(.u64, 0),
        ssa.Inst.makeConst(.u64, 0), // duplicate CSE target
        .{ .op = .jump, .ty = .void, .aux = 1 },
        // bb1 (5..10)
        .{ .op = .block, .ty = .void, .aux = 1 },
        .{ .op = .phi, .ty = .u64, .lhs = 0, .rhs = 2, .aux = 1 }, // v6
        .{ .op = .phi, .ty = .u64, .lhs = 2, .rhs = 2, .aux = 1 }, // v7
        .{ .op = .cmp_lt, .ty = .i1, .lhs = 6, .rhs = 1 },
        .{ .op = .branch, .ty = .void, .lhs = 8, .rhs = 2, .aux = 3 },
        // bb2 (10..15)
        .{ .op = .block, .ty = .void, .aux = 2 },
        ssa.Inst.makeConst(.u64, 1),
        .{ .op = .add, .ty = .u64, .lhs = 6, .rhs = 11 }, // v12: next_i
        .{ .op = .add, .ty = .u64, .lhs = 7, .rhs = 6 }, // v13: next_sum
        .{ .op = .jump, .ty = .void, .aux = 1 },
        // bb3 (15..17)
        .{ .op = .block, .ty = .void, .aux = 3 },
        .{ .op = .ret, .ty = .void, .lhs = 7 },
    }) |x| try pre.insts.append(a, x);

    // post_fn after aegraph CSE'd v3 into v2: every downstream inst shifted down by 1 (phis now at 5, 6).
    var post = ssa.Function{ .name = "sum_to", .param_count = 1 };
    defer post.deinit(a);
    try post.blocks.appendSlice(a, &.{
        .{ .inst_start = 0, .inst_end = 4 },
        .{ .inst_start = 4, .inst_end = 9 },
        .{ .inst_start = 9, .inst_end = 14 },
        .{ .inst_start = 14, .inst_end = 16 },
    });
    try post.phi_incomings.appendSlice(a, &.{
        .{ .block = 0, .value = 2 }, .{ .block = 2, .value = 11 }, // phi 0 (i): post v5 -> must align to pre v6!
        .{ .block = 0, .value = 2 }, .{ .block = 2, .value = 12 }, // phi 1 (sum): post v6 -> must align to pre v7!
    });
    for ([_]ssa.Inst{
        // bb0 (0..4)
        .{ .op = .block, .ty = .void, .aux = 0 },
        .{ .op = .param, .ty = .u64, .aux = 0 },
        ssa.Inst.makeConst(.u64, 0),
        .{ .op = .jump, .ty = .void, .aux = 1 },
        // bb1 (4..9)
        .{ .op = .block, .ty = .void, .aux = 1 },
        .{ .op = .phi, .ty = .u64, .lhs = 0, .rhs = 2, .aux = 1 }, // post v5 -> pre v6
        .{ .op = .phi, .ty = .u64, .lhs = 2, .rhs = 2, .aux = 1 }, // post v6 -> pre v7
        .{ .op = .cmp_lt, .ty = .i1, .lhs = 5, .rhs = 1 },
        .{ .op = .branch, .ty = .void, .lhs = 7, .rhs = 2, .aux = 3 },
        // bb2 (9..14)
        .{ .op = .block, .ty = .void, .aux = 2 },
        ssa.Inst.makeConst(.u64, 1),
        .{ .op = .add, .ty = .u64, .lhs = 5, .rhs = 10 },
        .{ .op = .add, .ty = .u64, .lhs = 6, .rhs = 5 },
        .{ .op = .jump, .ty = .void, .aux = 1 },
        // bb3 (14..16)
        .{ .op = .block, .ty = .void, .aux = 3 },
        .{ .op = .ret, .ty = .void, .lhs = 6 },
    }) |x| try post.insts.append(a, x);

    const vmap = try buildPostVregMap(a, &pre, &post);
    defer a.free(vmap);
    try testing.expectEqual(@as(u32, 1), vmap[1]); // param 0 stays v1
    try testing.expectEqual(@as(u32, 2), vmap[2]); // Const(0) stays v2
    try testing.expectEqual(@as(u32, 6), vmap[5]); // bb1 phi 0 aligns to pre v6
    try testing.expectEqual(@as(u32, 7), vmap[6]); // bb1 phi 1 aligns to pre v7

    const packet = try emitFromSsa(a, &pre, &post, &.{0xd65f_03c0}, 16);
    defer a.free(packet);
    const s = try verifyPacket(packet);
    try testing.expectEqual(@as(u16, 4), s.pre_blocks);
    try testing.expectEqual(@as(u16, 4), s.post_blocks);
}
