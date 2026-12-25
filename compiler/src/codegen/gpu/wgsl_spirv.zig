const std = @import("std");
const ssa = @import("../../ir/ssa/mod.zig");
const mem = std.mem;
const Allocator = std.mem.Allocator;
const Module = struct {
    a: Allocator,
    w: std.ArrayList(u32) = .empty,
    next: u32 = 0,

    fn put(m: *Module, op: u32, args: []const u32) !void {
        if (args.len >= 65535) return error.KernelTooLarge;
        try m.w.append(m.a, (@as(u32, @intCast(args.len + 1)) << 16) | op);
        try m.w.appendSlice(m.a, args);
    }

    fn id(m: *Module) u32 {
        defer m.next += 1;
        return m.next;
    }

    fn read(m: *Module, v: u32) !u32 {
        const r = m.id();
        try m.put(61, &.{ 2, r, 64 + v });
        return r;
    }

    fn binary(m: *Module, op: u32, x: u32, y: u32) !u32 {
        const r = m.id();
        try m.put(op, &.{ if (op >= 170 and op <= 179) @as(u32, 3) else 2, r, x, y });
        return r;
    }

    fn choose(m: *Module, c: u32, x: u32, y: u32) !u32 {
        const r = m.id();
        try m.put(169, &.{ 2, r, c, x, y });
        return r;
    }
};

pub fn spirv(a: Allocator, f: *const ssa.Function) ![]u8 {
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const tmp = arena.allocator();
    var h = Module{ .a = tmp };
    const n: u32 = @intCast(f.insts.len);
    const labels = 64 + 2 * n;
    const blocks: u32 = @intCast(f.blocks.items.len);
    const buffers: u32 = f.param_count - 1;
    if (blocks == 0 or blocks > 32765) return error.UnsupportedGpuOp;
    var b = Module{ .a = tmp, .next = labels + 2 * blocks };
    try h.w.appendSlice(tmp, &.{ 0x07230203, 0x10600, 0, 0, 0 });
    try h.put(17, &.{1});
    try h.put(14, &.{ 0, 1 });
    const len = f.name.len / 4 + 1;
    const ep = try tmp.alloc(u32, 3 + len + buffers);
    @memset(ep, 0);
    ep[0] = 5;
    ep[1] = 13;
    @memcpy(mem.sliceAsBytes(ep[2..])[0..f.name.len], f.name);
    ep[2 + len] = 6;
    for (0..buffers) |i| ep[3 + len + i] = @intCast(32 + i);
    try h.put(15, ep);
    try h.put(16, &.{ 13, 17, 64, 1, 1 });
    try h.put(71, &.{ 6, 11, 28 });
    try h.put(71, &.{ 7, 6, 4 });
    try h.put(71, &.{ 8, 2 });
    try h.put(72, &.{ 8, 0, 35, 0 });
    for (0..buffers) |i| {
        const j: u32 = @intCast(i);
        try h.put(71, &.{ 32 + j, 34, 0 });
        try h.put(71, &.{ 32 + j, 33, j });
    }
    try h.put(19, &.{1});
    try h.put(21, &.{ 2, 32, 0 });
    try h.put(20, &.{3});
    try h.put(23, &.{ 4, 2, 3 });
    try h.put(32, &.{ 5, 1, 4 });
    try h.put(59, &.{ 5, 6, 1 });
    try h.put(29, &.{ 7, 2 });
    try h.put(30, &.{ 8, 7 });
    try h.put(32, &.{ 9, 12, 8 });
    try h.put(32, &.{ 10, 12, 2 });
    try h.put(32, &.{ 11, 7, 2 });
    try h.put(33, &.{ 12, 1 });
    for (0..buffers) |i| try h.put(59, &.{ 9, @intCast(32 + i), 12 });
    try h.put(43, &.{ 2, 21, 0 });
    try h.put(43, &.{ 2, 22, 1 });
    try b.put(54, &.{ 1, 13, 0, 12 });
    try b.put(248, &.{14});
    try b.put(59, &.{ 11, 15, 7, 21 });
    try b.put(59, &.{ 11, 25, 7, 21 });
    for (0..n) |i| try b.put(59, &.{ 11, @intCast(64 + i), 7, 21 });
    try b.put(61, &.{ 4, 24, 6 });
    try b.put(81, &.{ 2, 23, 24, 0 });
    try b.put(249, &.{16});
    try b.put(248, &.{16});
    try b.put(61, &.{ 2, 26, 15 });
    try b.put(61, &.{ 2, 27, 25 });
    try b.put(246, &.{ 18, 17, 0 });
    try b.put(249, &.{19});
    try b.put(248, &.{19});
    try b.put(247, &.{ 20, 0 });
    const cases = try tmp.alloc(u32, 2 + blocks * 2);
    cases[0] = 26;
    cases[1] = 28;
    for (0..blocks) |i| {
        const j: u32 = @intCast(i);
        cases[2 + 2 * i] = j;
        cases[3 + 2 * i] = labels + j;
        try h.put(43, &.{ 2, labels + blocks + j, j });
    }
    try b.put(251, cases);
    try b.put(248, &.{28});
    try b.put(249, &.{18});
    const base = labels + blocks;
    for (f.blocks.items, 0..) |block, k| {
        try b.put(248, &.{labels + @as(u32, @intCast(k))});
        // Stage phi results before changing any source slots.
        for (block.inst_start..block.inst_end) |i| {
            if (f.insts.items(.op)[i] != .phi) continue;
            var val: u32 = 21;
            for (f.phiArgsOf(i)) |p| {
                val = try b.choose(try b.binary(170, 27, base + p.block), try b.read(p.value), val);
            }
            try b.put(83, &.{ 2, @intCast(64 + n + i), val });
        }
        for (block.inst_start..block.inst_end) |i| {
            const t = f.insts.get(i);
            if (t.ty == .u8 or (t.ty == .u64 and t.op != .load32)) return error.UnsupportedGpuOp;
            const l = t.lhs;
            const r = t.rhs;
            const x = t.aux;
            const result: u32 = switch (t.op) {
                .block, .nop => continue,
                .phi => @intCast(64 + n + i),
                .param => if (x == buffers) 23 else 21,
                .const_u64 => blk: {
                    if (r != 0) return error.UnsupportedGpuOp;
                    const v = b.id();
                    try h.put(43, &.{ 2, v, l });
                    break :blk v;
                },
                .copy => try b.read(l),
                .select => try b.choose(try b.binary(171, try b.read(l), 21), try b.read(r), try b.read(x)),
                .gep => if (x == 4) try b.binary(128, try b.read(l), try b.read(r)) else return error.UnsupportedGpuOp,
                .load32, .store32 => blk: {
                    const binding = try wgBinding(f, l);
                    if (binding >= buffers) return error.UnsupportedGpuOp;
                    const off = if (t.op == .load32) r else x;
                    if (off % 4 != 0) return error.UnsupportedGpuOp;
                    var idx = try b.read(l);
                    if (off != 0) {
                        const c = b.id();
                        try h.put(43, &.{ 2, c, off / 4 });
                        idx = try b.binary(128, idx, c);
                    }
                    const addr = b.id();
                    try b.put(65, &.{ 10, addr, 32 + binding, 21, idx });
                    if (t.op == .store32) {
                        try b.put(62, &.{ addr, try b.read(r) });
                        continue;
                    }
                    const v = b.id();
                    try b.put(61, &.{ 2, v, addr });
                    break :blk v;
                },
                .jump, .branch => {
                    const dest = if (t.op == .jump)
                        base + x
                    else
                        try b.choose(try b.binary(171, try b.read(l), 21), base + r, base + x);
                    try b.put(62, &.{ 25, 26 });
                    try b.put(62, &.{ 15, dest });
                    try b.put(249, &.{20});
                    continue;
                },
                .ret => {
                    try b.put(253, &.{});
                    continue;
                },
                else => blk: {
                    if (t.ty == .u64) return error.UnsupportedGpuOp;
                    const op: u32 = switch (t.op) {
                        .add => 128,
                        .sub => 130,
                        .mul => 132,
                        .udiv => 134,
                        .sdiv => 135,
                        .urem => 137,
                        .bit_and => 199,
                        .bit_or => 197,
                        .bit_xor => 198,
                        .shl => 196,
                        .lsr => 194,
                        .asr => 195,
                        .cmp_eq => 170,
                        .cmp_ne => 171,
                        .cmp_ult => 176,
                        .cmp_lt => 177,
                        .cmp_ule => 178,
                        .cmp_le => 179,
                        else => return error.UnsupportedGpuOp,
                    };
                    const v = try b.binary(op, try b.read(l), try b.read(r));
                    break :blk if (op >= 170 and op <= 179) try b.choose(v, 22, 21) else v;
                },
            };
            try b.put(62, &.{ @intCast(64 + i), result });
        }
    }
    try b.put(248, &.{20});
    try b.put(249, &.{17});
    try b.put(248, &.{17});
    try b.put(249, &.{16});
    try b.put(248, &.{18});
    try b.put(253, &.{});
    try b.put(56, &.{});
    h.w.items[3] = b.next;
    try h.w.appendSlice(tmp, b.w.items);
    const bytes = mem.sliceAsBytes(h.w.items);
    try validateWith(tmp, bytes);
    return a.dupe(u8, bytes);
}

// Validate the instruction grammar of this emitter's compute profile.
pub fn validate(bytes: []const u8) !void {
    return validateWith(std.heap.page_allocator, bytes);
}

fn validateWith(alloc: Allocator, bytes: []const u8) !void {
    const bad = error.InvalidSpirv;

    if (bytes.len < 40 or bytes.len % 4 != 0) return bad;
    const w = mem.bytesAsSlice(u32, bytes);
    if (w[0] != 0x07230203 or w[1] != 0x10600 or w[2] != 0 or w[3] < 64 or w[3] > 0x3fffff or w[4] != 0) return bad;
    const defs = try alloc.alloc(u8, w[3]);
    defer alloc.free(defs);
    @memset(defs, 0);
    var i: usize = 5;

    var stage: usize = 0;
    const order = [_]u32{ 17, 14, 15, 16, 54, 246, 247, 251, 56 };
    var needs_label = false;
    var max_id: u32 = 0;
    while (i < w.len) {
        const len = w[i] >> 16;
        const op = w[i] & 65535;
        if (len == 0 or len > w.len - i) return bad;
        const a = w[i..][0..len];
        const valid = switch (op) {
            56, 253 => len == 1,
            17, 19, 20, 248, 249 => len == 2,
            14, 29, 30, 33, 62, 247 => len == 3,
            21, 23, 32, 43, 61, 83, 246 => len == 4,
            54, 72, 81, 128, 130, 132, 134, 135, 137, 170, 171, 176...179, 194...199 => len == 5,
            16, 65, 169 => len == 6,
            15 => len >= 5,
            251 => len >= 5 and len % 2 == 1,
            59 => len == 4 or len == 5,
            71 => len == 3 or len == 4,
            else => false,
        };
        if (!valid) return bad;
        if (stage >= order.len) return bad;
        if (op == order[stage]) stage += 1 else if (stage < 4 or mem.findScalar(u32, &order, op) != null) return bad;
        if (needs_label and op != 248 and op != 56) return bad;
        if (op == 248 and !needs_label) return bad;
        needs_label = op == 249 or op == 251 or op == 253 or op == 54;
        const result = switch (op) {
            19, 20, 21, 23, 29, 30, 32, 33, 248 => a[1],
            43, 54, 59, 61, 65, 81, 83, 128, 130, 132, 134, 135, 137, 169, 170, 171, 176...179, 194...199 => a[2],
            else => continue_check: {
                if ((op == 17 and a[1] != 1) or
                    (op == 14 and (a[1] != 0 or a[2] != 1)) or
                    (op == 15 and (a[1] != 5 or a[2] != 13)) or
                    (op == 16 and (a[1] != 13 or a[2] != 17 or a[3] != 64 or a[4] != 1 or a[5] != 1)))
                {
                    return bad;
                }
                break :continue_check 0;
            },
        };
        if (result != 0) {
            if (result >= defs.len or defs[result] != 0) return bad;
            defs[result] = @intCast(op);
        } else switch (op) {
            14, 15, 16, 17, 56, 62, 71, 72, 246, 247, 249, 251, 253 => {},
            else => return bad,
        }
        if (op == 56 and (i + len != w.len or w[i - 1] != 0x100fd)) return bad;

        max_id = @max(max_id, result);
        i += len;
    }
    if (stage != order.len or max_id + 1 != w[3]) return bad;
    // Resolve forward references only after collecting all definitions.
    i = 5;
    while (i < w.len) {
        const op = w[i] & 65535;
        const a = w[i..][0 .. w[i] >> 16];
        const ids: []align(1) const u32 = switch (op) {
            15 => a[2..3],
            16, 71, 72, 247, 249 => a[1..2],
            23, 29, 30, 33 => a[2..3],
            32 => a[3..4],
            43 => a[1..2],
            54, 59 => a[4..],
            61, 62, 65, 83, 128, 130, 132, 134, 135, 137, 169, 170, 171, 176...179, 194...199 => a[1..],
            81 => a[1..4],
            246, 251 => a[1..3],
            else => a[0..0],
        };
        for (ids) |v| {
            if (v >= defs.len or defs[v] == 0) return bad;
            if ((op == 246 or op == 247 or op == 249) and defs[v] != 248) return bad;
        }
        if ((op == 54 or op == 59) and (a[1] >= defs.len or defs[a[1]] == 0)) return bad;
        if (op == 251) {
            if (a[2] != 28 or defs[a[2]] != 248) return bad;
            var j: usize = 3;
            while (j < a.len) : (j += 2) {
                const v = a[j + 1];
                if (a[j] != (j - 3) / 2 or v >= defs.len or defs[v] != 248) return bad;
            }
        }
        i += a.len;
    }
}

// Storage pointers are a statically known binding plus a dynamic word index.
fn wgBinding(f: *const ssa.Function, ptr: u32) !u32 {
    var id = ptr;
    for (0..f.insts.len) |_| {
        const x = f.insts.get(id);
        switch (x.op) {
            .param => return x.aux,
            .gep, .copy => id = x.lhs,
            else => return error.UnsupportedGpuOp,
        }
    }
    return error.UnsupportedGpuOp;
}

// Only the elementwise store out[tid.x] bounds a float map. A kernel with
// multiple outputs or arbitrary indexing has no such dispatch bound.
fn floatMapOutput(f: *const ssa.Function) ?u32 {
    if (f.blocks.items.len != 1) return null;
    var output: ?u32 = null;
    for (f.insts.items(.op), 0..) |op, i| {
        if (op != .store32) continue;
        const store = f.insts.get(i);
        if (output != null or store.aux != 0 or f.insts.items(.ty)[store.rhs] != .f32) return null;
        const addr = f.insts.get(store.lhs);
        if (addr.op != .gep or addr.aux != 4) return null;
        const base = f.insts.get(addr.lhs);
        const index = f.insts.get(addr.rhs);
        if (base.op != .param or index.op != .param or index.aux != f.param_count - 1) return null;
        output = base.aux;
    }
    return output;
}

pub fn wgsl(a: Allocator, f: *const ssa.Function) ![]u8 {
    var out: std.ArrayList(u8) = .empty;
    errdefer out.deinit(a);
    for (0..f.param_count - 1) |n|
        try out.print(a, "@group(0) @binding({d}) var<storage, read_write> buf{d}: array<u32>;\n", .{ n, n });
    try out.print(
        a,
        "@compute @workgroup_size(64) fn {s}(@builtin(global_invocation_id) tid: vec3<u32>) {{\nvar pc:u32; var pred:u32;\n",
        .{f.name},
    );
    if (floatMapOutput(f)) |binding|
        try out.print(a, "if tid.x >= arrayLength(&buf{d}) {{ return; }}\n", .{binding});
    for (f.insts.items(.ty), 0..) |ty, i| {
        if (ty == .void) continue;
        const name = switch (ty) {
            .u32, .ptr, .i1 => "u32",
            .u64 => if (f.insts.items(.op)[i] == .load32) "u32" else return error.UnsupportedGpuOp,
            .f32 => "f32",
            else => return error.UnsupportedGpuOp,
        };
        try out.print(a, "var v{d}:{s};\n", .{ i, name });
    }
    try out.appendSlice(a, "loop { switch pc {\n");
    for (f.blocks.items, 0..) |blk, b| {
        try out.print(a, "case {d}u: {{\n", .{b});
        // Stage every incoming value before committing any loop-carried phi.
        for (blk.inst_start..blk.inst_end) |i| {
            if (f.insts.items(.op)[i] != .phi) continue;
            try out.print(a, "var p{d}:{s};\n", .{ i, if (f.insts.items(.ty)[i] == .f32) "f32" else "u32" });
            for (f.phiArgsOf(i)) |edge|
                try out.print(a, "if pred == {d}u {{ p{d} = v{d}; }}\n", .{ edge.block, i, edge.value });
        }
        for (blk.inst_start..blk.inst_end) |i| {
            const x = f.insts.get(i);
            const l = x.lhs;
            const r = x.rhs;
            const k = x.aux;
            if (x.ty != .void) try out.print(a, "v{d} = ", .{i});
            switch (x.op) {
                .block, .nop => continue,
                .param => try out.appendSlice(a, if (x.ty == .ptr) "0u" else "tid.x"),
                .const_u64 => if (x.ty == .f32)
                    try out.print(a, "bitcast<f32>({d}u)", .{l})
                else
                    try out.print(a, "{d}u", .{l}),
                .reinterpret => {
                    if (x.ty != .f32 or f.insts.items(.op)[l] != .load32) return error.UnsupportedGpuOp;
                    try out.print(a, "bitcast<f32>(v{d})", .{l});
                },
                .fneg => try out.print(a, "-v{d}", .{l}),
                .copy => try out.print(a, "v{d}", .{l}),
                .phi => try out.print(a, "p{d}", .{i}),
                .gep => {
                    if (k % 4 != 0) return error.UnsupportedGpuOp;
                    try out.print(a, "v{d} + v{d} * {d}u", .{ l, r, k / 4 });
                },
                .load32, .store32 => {
                    const offset = if (x.op == .load32) r else k;
                    if (offset % 4 != 0) return error.UnsupportedGpuOp;
                    try out.print(a, "buf{d}[v{d} + {d}u]", .{ try wgBinding(f, l), l, offset / 4 });
                    if (x.op == .store32) {
                        if (f.insts.items(.ty)[r] == .f32)
                            try out.print(a, " = bitcast<u32>(v{d})", .{r})
                        else
                            try out.print(a, " = v{d}", .{r});
                    }
                },
                .select => try out.print(a, "select(v{d}, v{d}, v{d} != 0u)", .{ k, r, l }),
                .branch => try out.print(a, "pred = pc; pc = select({d}u, {d}u, v{d} != 0u)", .{ k, r, l }),
                .jump => try out.print(a, "pred = pc; pc = {d}u", .{k}),
                .ret => try out.appendSlice(a, "return"),
                .cmp_lt, .cmp_le => try out.print(a, "select(0u, 1u, i32(v{d}) {s} i32(v{d}))", .{
                    l, if (x.op == .cmp_lt) "<" else "<=",
                    r,
                }),
                .sdiv => try out.print(a, "u32(i32(v{d}) / i32(v{d}))", .{ l, r }),
                .asr => try out.print(a, "u32(i32(v{d}) >> v{d})", .{ l, r }),
                else => {
                    const op: []const u8 = switch (x.op) {
                        .add, .fadd => "+",
                        .sub, .fsub => "-",
                        .mul, .fmul => "*",
                        .udiv, .fdiv => "/",
                        .urem => "%",
                        .shl => "<<",
                        .lsr => ">>",
                        .bit_and => "&",
                        .bit_or => "|",
                        .bit_xor => "^",
                        .cmp_eq => "==",
                        .cmp_ne => "!=",
                        .cmp_ult => "<",
                        .cmp_ule => "<=",
                        else => return error.UnsupportedGpuOp,
                    };
                    const cmp = x.op == .cmp_eq or x.op == .cmp_ne or x.op == .cmp_ult or x.op == .cmp_ule;
                    if (cmp) try out.appendSlice(a, "select(0u, 1u, ");
                    try out.print(a, "v{d} {s} v{d}", .{ l, op, r });
                    if (cmp) try out.append(a, ')');
                },
            }
            try out.appendSlice(a, ";\n");
        }
        try out.appendSlice(a, "}\n");
    }
    try out.appendSlice(a, "default: { return; }\n} } }\n");
    return out.toOwnedSlice(a);
}
