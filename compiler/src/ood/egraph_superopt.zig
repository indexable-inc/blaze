const supported = @import("builtin").os.tag == .macos and @import("builtin").cpu.arch == .aarch64;
extern "c" fn pthread_jit_write_protect_np(enabled: c_int) void;
extern "c" fn sys_icache_invalidate(start: *anyopaque, len: usize) void;
pub const JitFn = struct {
    mem: []align(std.heap.page_size_min) u8,
    pub fn load(bytes: []const u8) !JitFn {
        if (!supported) return error.UnsupportedPlatform;
        const m = try std.posix.mmap(null, bytes.len, .{ .READ = true, .WRITE = true, .EXEC = true }, .{ .TYPE = .PRIVATE, .ANONYMOUS = true, .JIT = true }, -1, 0);
        pthread_jit_write_protect_np(0);
        @memcpy(m, bytes);
        pthread_jit_write_protect_np(1);
        sys_icache_invalidate(m.ptr, m.len);
        return .{ .mem = m };
    }
    pub fn deinit(j: JitFn) void {
        if (!supported) return;
        std.posix.munmap(j.mem);
    }
    pub fn call(j: JitFn, a: u64, b: u64, c: u64, d: u64) u64 {
        const f: *const fn (u64, u64, u64, u64) callconv(.c) u64 = @ptrCast(j.mem.ptr);
        return f(a, b, c, d);
    }
};
pub fn emitArm64(a: Alloc, d: *const ExprDag) ![]u8 {
    return emitMachine(a, d, false);
}
pub fn emitArm64Loop(a: Alloc, d: *const ExprDag) ![]u8 {
    return emitMachine(a, d, true);
}
const Machine = struct {
    a: Alloc,
    bytes: std.ArrayList(u8) = .empty,
    fn put(m: *Machine, w: u32) !void {
        try m.bytes.appendSlice(m.a, std.mem.asBytes(&w));
    }
    fn mov(m: *Machine, r: u32, v: u64) !void {
        inline for (0..4) |i| {
            const h: u32 = @as(u16, @truncate(v >> (16 * i)));
            if (i == 0 or h != 0) try m.put((if (i == 0) @as(u32, 0xd2800000) else 0xf2800000) | @as(u32, i) << 21 | h << 5 | r);
        }
    }
    fn spill(m: *Machine, slot: u32, r: u32, store: bool) !void {
        const bit: u32 = if (store) 0 else 1 << 22;
        if (slot < 4096) return m.put(0xf90003e0 | bit | slot << 10 | r);
        try m.mov(8, @as(u64, slot) * 8);
        try m.put(0xf8286be0 | bit | r);
    }
};
fn emitMachine(a: Alloc, d: *const ExprDag, loop: bool) ![]u8 {
    var m = Machine{ .a = a };
    errdefer m.bytes.deinit(a);
    const ns = d.nodes.items;
    const loc = try a.alloc(u32, ns.len);
    defer a.free(loc);
    @memset(loc, 0);
    loc[d.root] = 1;
    var i = ns.len;
    while (i > 0) {
        i -= 1;
        if (loc[i] == 0) continue;
        const n = ns[i];
        for (n.kids()[0..arity(n.op)], 0..) |id, j| {
            if (ns[id].op == .konst and ((j == 1 and (n.op == .ror or n.op == .rotl)) or (j == 2 and (n.op == .add_lsl or n.op == .sub_lsl)))) continue;
            loc[id] = 1;
        }
    }
    var next: u32 = 9;
    for (ns, loc) |n, *l| {
        if (l.* == 0) continue;
        if (n.op == .param) l.* = if (loop and n.v == 3) 31 else @intCast(n.v) else {
            l.* = next;
            next += 1;
            if (next == 31) next = 32;
        }
    }
    const frame = std.mem.alignForward(u64, @as(u64, next -| 16) * 8, 16);
    if (loop) {
        try m.put(0xb5000043);
        try m.put(0xd65f03c0);
    }
    if (frame != 0) {
        try m.mov(8, frame);
        try m.put(0xcb2863ff);
    }
    const start = m.bytes.items.len;
    for (ns, loc, 0..) |n, l, id| {
        if (l == 0 or n.op == .param) continue;
        const rd: u32 = if (id == d.root) 0 else if (l < 16) l else 7;
        var regs = [_]u32{ 0, 0, 0 };
        for (n.kids()[0..arity(n.op)], 0..) |child, j| {
            const r = loc[child];
            regs[j] = if (r < 16 or r == 31) r else @intCast(4 + j);
            if (r >= 16 and r != 31) try m.spill(r - 16, regs[j], false);
        }
        const x, const y, const z = regs;
        const xy = x << 5 | y << 16;
        // zig fmt: off
        const w: u32 = switch (n.op) {
            .param => unreachable,
            .konst => blk: { try m.mov(rd, n.v); break :blk 0; },
            .neg => 0xcb0003e0 | x << 16, .not => 0xaa2003e0 | x << 16,
            .add => 0x8b000000 | xy, .sub => 0xcb000000 | xy, .mul => 0x9b007c00 | xy,
            .and_ => 0x8a000000 | xy, .or_ => 0xaa000000 | xy, .xor => 0xca000000 | xy,
            .bic => 0x8a200000 | xy, .orn => 0xaa200000 | xy, .eon => 0xca200000 | xy,
            .shl => 0x9ac02000 | xy, .lsr => 0x9ac02400 | xy, .asr => 0x9ac02800 | xy,
            .ror, .rotl => blk: {
                if (ns[n.y].op == .konst) { const k: u6 = @truncate(ns[n.y].v); break :blk 0x93c00000 | x << 16 | x << 5 | @as(u32, if (n.op == .ror) k else 0 -% k) << 10;
                }
                if (n.op == .rotl) try m.put(0xcb0003e8 | y << 16);
                break :blk 0x9ac02c00 | x << 5 | if (n.op == .ror) y << 16 else 8 << 16;
            },
            .madd, .msub => 0x9b000000 | xy | z << 10 | if (n.op == .msub) @as(u32, 0x8000) else 0,
            .add_lsl, .sub_lsl => blk: {
                const base: u32 = if (n.op == .add_lsl) 0x8b000000 else 0xcb000000;
                if (ns[n.z].op == .konst) break :blk base | xy | @as(u32, @truncate(ns[n.z].v & 63)) << 10;
                try m.put(0x9ac02008 | y << 5 | z << 16);
                break :blk base | x << 5 | 8 << 16;
            },
            .abs, .select => blk: {
                try m.put(0xf100001f | x << 5);
                break :blk if (n.op == .abs) 0xda805400 | x << 5 | x << 16 else 0x9a801000 | y << 5 | z << 16;
            },
            .min_s, .max_s, .lt_s, .gt_s, .eq => blk: {
                try m.put(0xeb00001f | xy);
                const cond: u32 = if (n.op == .eq) 0 else if (n.op == .min_s or n.op == .lt_s) 11 else 12;
                break :blk if (n.op == .min_s or n.op == .max_s) 0x9a800000 | xy | cond << 12 else 0x9a9f07e0 | (cond ^ 1) << 12;
            },
        };
        // zig fmt: on
        if (w != 0) try m.put(w | rd);
        if (l >= 16 and id != d.root) try m.spill(l - 16, rd, true);
    }
    if (ns[d.root].op == .param and loc[d.root] != 0) try m.put(0xaa0003e0 | loc[d.root] << 16);
    if (loop) {
        try m.put(0xd1000463);
        try m.put(0xb4000043);
        const delta = (m.bytes.items.len - start) / 4;
        if (delta > 1 << 25) return error.CodeTooLarge;
        try m.put(0x14000000 | ((0 -% @as(u32, @intCast(delta))) & 0x3ffffff));
    }
    if (frame != 0) {
        try m.mov(8, frame);
        try m.put(0x8b2863ff);
    }
    try m.put(0xd65f03c0);
    return m.bytes.toOwnedSlice(a);
}
const std = @import("std");
const Alloc = std.mem.Allocator;
pub const ValId = [32]u8;
pub const Op = enum(u8) { param, konst, neg, not, abs, add, sub, mul, and_, or_, xor, shl, lsr, asr, rotl, ror, min_s, max_s, lt_s, gt_s, eq, bic, orn, eon, select, madd, msub, add_lsl, sub_lsl };
pub fn arity(op: Op) u8 {
    return switch (op) {
        .param, .konst => 0,
        .neg, .not, .abs => 1,
        .add, .sub, .mul, .and_, .or_, .xor, .shl, .lsr, .asr, .rotl, .ror, .min_s, .max_s, .lt_s, .gt_s, .eq, .bic, .orn, .eon => 2,
        .select, .madd, .msub, .add_lsl, .sub_lsl => 3,
    };
}
pub const ExprNode = struct {
    op: Op,
    x: u32 = 0,
    y: u32 = 0,
    z: u32 = 0,
    v: u64 = 0,
    fn kids(n: ExprNode) [3]u32 {
        return .{ n.x, n.y, n.z };
    }
};
pub const ExprDag = struct {
    a: Alloc,
    nodes: std.ArrayList(ExprNode) = .empty,
    ids: std.ArrayList(ValId) = .empty,
    root: u32 = 0,
    pub fn init(a: Alloc) ExprDag {
        return .{ .a = a };
    }
    pub fn deinit(d: *ExprDag) void {
        d.nodes.deinit(d.a);
        d.ids.deinit(d.a);
    }
    pub fn param(d: *ExprDag, i: u32) !u32 {
        return d.push(.{ .op = .param, .v = i });
    }
    pub fn konst(d: *ExprDag, v: u64) !u32 {
        return d.push(.{ .op = .konst, .v = v });
    }
    pub fn add(d: *ExprDag, op: Op, x: u32, y: u32, z: u32) !u32 {
        if (arity(op) == 0) return error.InvalidOp;
        return d.push(.{ .op = op, .x = x, .y = y, .z = z });
    }
    fn push(d: *ExprDag, n: ExprNode) !u32 {
        if (n.op == .param and n.v >= 4) return error.InvalidParam;
        const id = std.math.cast(u32, d.nodes.items.len) orelse return error.DagTooLarge;
        var h = std.crypto.hash.Blake3.init(.{});
        h.update("Blaze.ExprDag.v1\x00");
        h.update(&.{@backingInt(n.op)});
        if (arity(n.op) == 0) h.update(std.mem.asBytes(&std.mem.nativeToLittle(u64, n.v)));
        for (n.kids()[0..arity(n.op)]) |child| {
            if (child >= id) return error.InvalidChild;
            h.update(&d.ids.items[child]);
        }
        try d.ids.ensureUnusedCapacity(d.a, 1);
        try d.nodes.append(d.a, n);
        h.final(d.ids.addOneAssumeCapacity());
        d.root = id;
        return id;
    }
    pub fn valId(d: *const ExprDag) ValId {
        return d.ids.items[d.root];
    }
};
fn scalar(op: Op, x: u64, y: u64, z: u64) u64 {
    const sx: i64 = @bitCast(x);
    const sy: i64 = @bitCast(y);
    const k: u6 = @truncate(y);
    // zig fmt: off
    return switch(op){
        .param,.konst=>unreachable,
        .neg=>0-%x, .not=>~x, .abs=>@abs(sx),
        .add=>x+%y, .sub=>x-%y, .mul=>x*%y,
        .and_=>x&y, .or_=>x|y, .xor=>x^y,
        .shl=>x<<k, .lsr=>x>>k, .asr=>@bitCast(sx>>k),
        .rotl=>(x<<k)|(x>>(0-%k)), .ror=>(x>>k)|(x<<(0-%k)),
        .min_s=>@bitCast(@min(sx,sy)), .max_s=>@bitCast(@max(sx,sy)),
        .lt_s=>@intFromBool(sx<sy), .gt_s=>@intFromBool(sx>sy), .eq=>@intFromBool(x==y),
        .bic=>x & ~y, .orn=>x | ~y, .eon=>x ^ ~y,
        .select=>if(x!=0) y else z,
        .madd=>z+%x*%y, .msub=>z-%x*%y,
        .add_lsl=>x+%(y<<@truncate(z)), .sub_lsl=>x-%(y<<@truncate(z)),
    };
    // zig fmt: on
}
pub fn evalReference(dag: *const ExprDag, args: [4]u64) u64 {
    var local: [2048]u64 = undefined;
    const count = @as(usize, dag.root) + 1;
    const vals = if (count <= local.len) local[0..count] else dag.a.alloc(u64, count) catch return recursive(dag, args, dag.root);
    defer if (count > local.len) dag.a.free(vals);
    for (dag.nodes.items[0..count], vals) |n, *out| {
        var inputs = [_]u64{ 0, 0, 0 };
        for (n.kids()[0..arity(n.op)], 0..) |id, j| inputs[j] = vals[id];
        out.* = if (n.op == .param) args[n.v] else if (n.op == .konst) n.v else scalar(n.op, inputs[0], inputs[1], inputs[2]);
    }
    return vals[dag.root];
}
fn recursive(dag: *const ExprDag, args: [4]u64, id: u32) u64 {
    const n = dag.nodes.items[id];
    var v = [_]u64{ 0, 0, 0 };
    for (n.kids()[0..arity(n.op)], 0..) |child, j| v[j] = recursive(dag, args, child);
    return if (n.op == .param) args[n.v] else if (n.op == .konst) n.v else scalar(n.op, v[0], v[1], v[2]);
}

// zig fmt: off
const Id = u32;
const none = std.math.maxInt(Id);
const ones = std.math.maxInt(u64);
const ENode = ExprNode;
fn make(op: Op, x: Id, y: Id, z: Id) ENode { return .{ .op = op, .x = x, .y = y, .z = z }; }
fn lit(v: u64) ENode { return .{ .op = .konst, .v = v }; }
pub const Budget = struct { max_nodes: Id = 2048, max_iters: Id = 12, max_matches_per_iter: Id = 512 };
pub const RuleId = enum(u8) { carry, partition, involution, masks, rotl, ror, power, scale, madd, msub, add_lsl, sub_lsl, bic, orn, eon, abs, min, max, identity, annihilate, mask, commute, associate, constant, congruence };
pub const RewriteStep = struct { rule: RuleId, from: Id, to: Id };
const EClass = struct {
    nodes: std.ArrayList(Id) = .empty, parents: std.ArrayList(Id) = .empty, value: ?u64 = null,
    cost: u64 = std.math.maxInt(u64), best: Id = none, output: Id = none,
};
const UnionFind = struct {
    links: []Id,
    fn find(u: UnionFind, i: Id) Id {
        var j = i;
        while (u.links[j] != j) { u.links[j] = u.links[u.links[j]]; j = u.links[j]; }
        return j;
    }
};
pub const EGraph = struct {
    a: Alloc, uf: UnionFind, classes: []EClass, nodes: std.ArrayList(ENode) = .empty,
    table: std.AutoHashMapUnmanaged(ENode, Id) = .{}, trace: std.ArrayList(RewriteStep) = .empty, left: Id = 0,
    fn cls(g: *EGraph, i: Id) *EClass { return &g.classes[g.uf.find(i)]; }
    fn val(g: *EGraph, i: Id) ?u64 { return g.cls(i).value; }
    fn intern(g: *EGraph, n: ENode) !Id {
        if (g.table.get(n)) |i| return g.uf.find(i);
        const i: Id = @intCast(g.nodes.items.len);
        if (i >= g.classes.len) return error.NodeLimit;
        try g.nodes.append(g.a, n); g.uf.links[i] = i; g.classes[i] = .{};
        try g.table.put(g.a, n, i);
        try g.classes[i].nodes.append(g.a, i);
        if (n.op == .konst) g.classes[i].value = n.v;
        return i;
    }
    fn merge(g: *EGraph, i: Id, j: Id, r: RuleId) !void {
        const x = g.uf.find(i); const y = g.uf.find(j);
        if (x == y or (r != .congruence and g.left == 0)) return;
        if (r != .congruence) g.left -= 1;
        try g.trace.append(g.a, .{ .rule = r, .from = i, .to = j });
        const dst = g.cls(x); const src = g.cls(y);
        if (dst.value == null) dst.value = src.value;
        g.uf.links[y] = x;
    }
    fn rw(g: *EGraph, i: Id, n: ENode, r: RuleId) !void {
        if (g.left != 0) try g.merge(i, try g.intern(n), r);
    }
    fn rebuild(g: *EGraph) !void {
        while (true) {
            const before = g.trace.items.len;
            g.table.clearRetainingCapacity();
            for (g.classes[0..g.nodes.items.len]) |*c| c.parents.clearRetainingCapacity();
            for (g.nodes.items, 0..) |*n, index| {
                const i: Id = @intCast(index);
                const fields = [_]*Id{ &n.x, &n.y, &n.z };
                for (fields[0..arity(n.op)]) |p| {
                    p.* = g.uf.find(p.*); try g.cls(p.*).parents.append(g.a, i);
                }
                const e = try g.table.getOrPut(g.a, n.*);
                if (e.found_existing) try g.merge(e.value_ptr.*, i, .congruence) else e.value_ptr.* = i;
            }
            if (before == g.trace.items.len) break;
        }
        for (g.classes[0..g.nodes.items.len]) |*c| c.nodes.clearRetainingCapacity();
        for (0..g.nodes.items.len) |i| try g.cls(@intCast(i)).nodes.append(g.a, @intCast(i));
    }

    fn pair(a: ENode, b: ENode) bool { return (a.x == b.x and a.y == b.y) or (a.x == b.y and a.y == b.x); }
    fn match(g: *EGraph, i: Id, n: ENode) !void {
        const op = n.op; const x = n.x; const y = n.y; const z = n.z;
        if (arity(op) == 0) return;
        var vs = [_]u64{ 0, 0, 0 };
        for (n.kids()[0..arity(op)], 0..) |k, j| { vs[j] = g.val(k) orelse break; }
        else return g.rw(i, lit(scalar(op, vs[0], vs[1], vs[2])), .constant);
        const m = g.val(y);
        const comm = op == .add or op == .mul or op == .or_ or op == .and_ or op == .xor;
        if (comm) try g.rw(i, make(op, y, x, 0), .commute);
        if ((m == 0 and (op == .add or op == .sub or op == .or_ or op == .xor or op == .shl or op == .lsr or op == .asr)) or
            (op == .mul and m == 1) or (op == .and_ and m == ones)) try g.merge(i, x, .identity);
        if ((m == 0 and (op == .mul or op == .and_)) or (op == .or_ and m == ones)) try g.merge(i, y, .annihilate);
        if (x == y and (op == .sub or op == .xor)) try g.rw(i, lit(0), .annihilate);
        if (x == y and (op == .and_ or op == .or_)) try g.merge(i, x, .identity);
        if (op == .mul and m != null and m.? > 1) {
            const v = m.?;
            if (@popCount(v) == 1) try g.rw(i, make(.shl, x, try g.intern(lit(@ctz(v))), 0), .power);
            if (v >= 3 and v <= 17 and @popCount(v - 1) == 1) try g.rw(i, make(.add_lsl, x, x, try g.intern(lit(@ctz(v - 1)))), .scale);
        }
        for (g.cls(y).nodes.items) |j| {
            if (g.left == 0) return;
            const b = g.nodes.items[j]; const p = b.x; const q = b.y;
            if (op == .add or op == .sub) {
                if (b.op == .mul) try g.rw(i, make(if (op == .add) .madd else .msub, p, q, x), if (op == .add) .madd else .msub);
                if (b.op == .shl and (g.val(q) orelse 64) < 64 and g.val(q) != 0)
                    try g.rw(i, make(if (op == .add) .add_lsl else .sub_lsl, x, p, q), if (op == .add) .add_lsl else .sub_lsl);
            }
            if (b.op == .not) switch (op) {
                .and_ => try g.rw(i, make(.bic, x, p, 0), .bic), .or_ => try g.rw(i, make(.orn, x, p, 0), .orn),
                .xor => try g.rw(i, make(.eon, x, p, 0), .eon), else => {},
            };
        }
        for (g.cls(x).nodes.items) |j| {
            if (g.left == 0) return;
            const a = g.nodes.items[j]; const p = a.x; const q = a.y;
            if ((op == .not or op == .neg) and a.op == op) try g.merge(i, p, .involution);
            if (op == .select and (a.op == .lt_s or a.op == .gt_s)) {
                const lo = if (a.op == .lt_s) p else q; const hi = if (a.op == .lt_s) q else p;
                if (y == lo and z == hi) try g.rw(i, make(.min_s, y, z, 0), .min);
                if (z == lo and y == hi) try g.rw(i, make(.max_s, y, z, 0), .max);
                if (z == lo and g.val(hi) == 0) for (g.cls(y).nodes.items) |t| {
                    const b = g.nodes.items[t];
                    if (b.op == .neg and b.x == z) try g.rw(i, make(.abs, z, 0, 0), .abs);
                };
            }
            if (comm and a.op == op) {
                if (op == .and_ and m != null and g.val(q) != null)
                    try g.rw(i, make(op, p, try g.intern(lit(m.? & g.val(q).?)), 0), .mask);
                if (p != x and q != x and y != x) try g.rw(i, make(op, p, try g.intern(make(op, q, y, 0)), 0), .associate);
            }
            if (op != .add and op != .or_) continue;
            for (g.cls(y).nodes.items) |k| {
                const b = g.nodes.items[k];
                if (op == .add and a.op == .or_ and b.op == .and_ and pair(a, b)) try g.rw(i, make(.add, p, q, 0), .partition);
                if (op == .add and a.op == .xor and b.op == .shl and g.val(b.y) == 1) for (g.cls(b.x).nodes.items) |t| {
                    const c = g.nodes.items[t];
                    if (c.op == .and_ and pair(a, c)) try g.rw(i, make(.add, p, q, 0), .carry);
                };
                if (op == .or_ and a.op == .and_ and b.op == .and_ and p == b.x) {
                    if (g.val(q) != null and g.val(b.y) == ~g.val(q).?) try g.merge(i, p, .masks);
                    for (g.cls(b.y).nodes.items) |t| {
                        const c = g.nodes.items[t];
                        if (c.op == .not and c.x == q) try g.merge(i, p, .masks);
                    }
                }
                if (op == .or_ and a.op == .shl and b.op == .lsr and p == b.x) {
                    const s = g.val(q) orelse continue;
                    if (s > 0 and s < 64 and g.val(b.y) == 64 - s) {
                        try g.rw(i, make(.rotl, p, q, 0), .rotl); try g.rw(i, make(.ror, p, b.y, 0), .ror);
                    }
                }
            }
        }
    }
    // Positive edge costs ensure a chosen child always precedes its parent.
    fn extractBest(g: *EGraph, d: *ExprDag, i: Id) anyerror!Id {
        const c = g.cls(i);
        if (c.output != none) return c.output;
        var n = g.nodes.items[c.best];
        const fields = [_]*Id{ &n.x, &n.y, &n.z };
        for (fields[0..arity(n.op)]) |p| p.* = try g.extractBest(d, p.*);
        c.output = try d.push(n);
        return c.output;
    }
    fn solve(g: *EGraph) void {
        var changed = true;
        while (changed) {
            changed = false;
            for (g.nodes.items, 0..) |n, index| {
                const i: Id = @intCast(index); const c = g.cls(i);
                var latency: u64 = 0; var size: u32 = 1;
                for (n.kids()[0..arity(n.op)], 0..) |k, j| {
                    if ((j > 0 and k == n.x) or (j == 2 and k == n.y)) continue;
                    if (immediate(n.op, j) and g.val(k) != null) continue;
                    const child = g.cls(k).cost; latency = @max(latency, child >> 32); size +|= @truncate(child);
                }
                if (latency == none) continue;
                const cost = ((latency + weight(n)) << 32) | size;
                if (cost < c.cost) { c.cost = cost; c.best = i; changed = true; }
            }
        }
    }
};
fn immediate(op: Op, j: usize) bool { return (j == 1 and (op == .ror or op == .rotl)) or (j == 2 and (op == .add_lsl or op == .sub_lsl)); }
// Estimated integer latency, with instruction count breaking ties.
fn weight(n: ENode) u32 {
    return switch (n.op) {
        .param => 0, .konst => if (n.v == 0) 0 else 1, .mul, .madd, .msub => 3,
        .abs, .select, .lt_s, .gt_s, .eq, .min_s, .max_s => 2, else => 1,
    };
}
fn cycles(a: Alloc, d: *const ExprDag) !u32 {
    const live = try a.alloc(bool, d.nodes.items.len); @memset(live, false); live[d.root] = true;
    var total: u32 = 0; var i = live.len;
    while (i > 0) {
        i -= 1; if (!live[i]) continue;
        const n = d.nodes.items[i]; total += weight(n);
        for (n.kids()[0..arity(n.op)], 0..) |k, j| {
            if (!immediate(n.op, j) or d.nodes.items[k].op != .konst) live[k] = true;
        }
    }
    return total;
}
pub const SuperoptResult = struct {
    best: ExprDag, trace: []RewriteStep, arm64_bytes: []u8,
    pre_ir_hash: ValId, post_ir_hash: ValId, witness_digest: ValId,
    pre_cycles: u32, post_cycles: u32, cycle_savings: u32,
    pub fn deinit(r: *SuperoptResult) void { r.best.a.free(r.trace); r.best.a.free(r.arm64_bytes); r.best.deinit(); }
};
pub fn witnessDigest(pre: ValId, post: ValId, trace: []const RewriteStep, bytes: []const u8) ValId {
    const Hash = std.crypto.hash.Blake3;
    var h = Hash.init(.{}); var out: ValId = undefined;
    h.update("IXTV1\x01\x01"); h.update(&pre); h.update(&post);
    for (trace) |s| {
        h.update(&.{@backingInt(s.rule)});
        h.update(std.mem.asBytes(&s.from)); h.update(std.mem.asBytes(&s.to));
    }
    Hash.hash(bytes, &out, .{}); h.update(&out); h.final(&out); return out;
}
pub fn superoptimize(a: Alloc, d: *const ExprDag, b: Budget) !SuperoptResult {
    var arena = std.heap.ArenaAllocator.init(a); defer arena.deinit();
    const tmp = arena.allocator();
    var g = EGraph{ .a = tmp, .classes = try tmp.alloc(EClass, b.max_nodes), .uf = .{ .links = try tmp.alloc(Id, b.max_nodes) } };
    const ids = try tmp.alloc(Id, d.nodes.items.len); @memset(ids, none);
    if (d.root >= ids.len) return error.EmptyDag;
    ids[d.root] = 0; var idx = ids.len;
    while (idx > 0) { idx -= 1; const n = d.nodes.items[idx]; if (ids[idx] != none) for (n.kids()[0..arity(n.op)]) |k| { ids[k] = 0; }; }
    for (d.nodes.items, ids) |orig, *id| {
        if (id.* == none) continue;
        var n = orig; const fields = [_]*Id{ &n.x, &n.y, &n.z };
        for (fields, 0..) |p, j| p.* = if (j < arity(n.op)) ids[p.*] else 0;
        id.* = try g.intern(n);
    }
    for (0..b.max_iters) |_| {
        const before = g.trace.items.len; g.left = b.max_matches_per_iter;
        for (0..g.nodes.items.len) |i| {
            if (g.left == 0) break;
            g.match(@intCast(i), g.nodes.items[i]) catch |err| switch (err) { error.NodeLimit => break, else => return err };
        }
        try g.rebuild();
        if (g.trace.items.len == before) break;
    }
    g.solve();
    var best = ExprDag.init(a); errdefer best.deinit();
    best.root = try g.extractBest(&best, ids[d.root]);
    const pre = try cycles(tmp, d); const post = try cycles(tmp, &best);
    const code = try emitArm64(a, &best); errdefer a.free(code);
    const trace = try a.dupe(RewriteStep, g.trace.items);
    return .{ .best = best, .trace = trace, .arm64_bytes = code, .pre_ir_hash = d.valId(), .post_ir_hash = best.valId(),
        .pre_cycles = pre, .post_cycles = post, .cycle_savings = pre -| post, .witness_digest = witnessDigest(d.valId(), best.valId(), trace, code) };
}
// zig fmt: on
