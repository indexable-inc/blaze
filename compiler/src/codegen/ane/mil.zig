//! MIL model export. Field numbers follow Apple's Model, FeatureTypes and MIL.proto.
const std = @import("std");
const math = std.math;
const Allocator = std.mem.Allocator;
pub const Node = struct {
    op: enum { input, add, sub, mul, real_div, relu, maximum, matmul, reduce_sum, cast, constant, identity },
    x: usize = 0,
    y: usize = 0,
    dtype: enum { fp16, fp32 } = .fp32,
    shape: [2]u32,
    value: f32 = 0,
};
const Bytes = []const u8;
const Proto = struct {
    a: Allocator,
    data: std.ArrayList(u8) = .empty,

    fn vi(p: *Proto, n: usize) !void {
        var v = n;
        while (v >= 128) : (v >>= 7) try p.data.append(p.a, @truncate(v | 128));
        try p.data.append(p.a, @intCast(v));
    }

    fn num(p: *Proto, field: usize, v: usize) !void {
        try p.vi(field << 3);
        try p.vi(v);
    }

    fn put(p: *Proto, field: usize, s: Bytes) !void {
        try p.vi(field << 3 | 2);
        try p.vi(s.len);
        try p.data.appendSlice(p.a, s);
    }

    fn wrap(p: Proto, field: usize, s: Bytes) !Bytes {
        var q = Proto{ .a = p.a };
        try q.put(field, s);
        return q.data.items;
    }

    fn pair(p: Proto, k: Bytes, v: Bytes) !Bytes {
        var q = Proto{ .a = p.a };
        try q.put(1, k);
        try q.put(2, v);
        return q.data.items;
    }

    fn ty(p: Proto, kind: usize, shape: []const u32) !Bytes {
        var t = Proto{ .a = p.a };
        try t.num(1, kind);
        try t.num(2, shape.len);
        for (shape) |dim| {
            var d = Proto{ .a = p.a };
            try d.num(1, dim);
            try t.put(3, try p.wrap(1, d.data.items));
        }
        return p.wrap(1, t.data.items);
    }

    fn immediate(p: Proto, typ: Bytes, variant: usize, raw: Bytes) !Bytes {
        var v = Proto{ .a = p.a };
        try v.put(2, typ);
        try v.put(3, try p.wrap(1, try p.wrap(variant, try p.wrap(1, raw))));
        return v.data.items;
    }

    fn start(p: Proto, name: Bytes, op: Bytes, typ: Bytes) !Proto {
        var o = Proto{ .a = p.a };
        try o.put(1, op);
        try o.put(3, try p.pair(name, typ));
        try o.put(5, try p.pair("name", try p.immediate(try p.ty(2, &.{}), 4, name)));
        return o;
    }

    fn bindName(o: *Proto, key: Bytes, name: Bytes) !void {
        try o.put(2, try o.pair(key, try o.wrap(1, try o.wrap(1, name))));
    }

    fn param(block: *Proto, o: *Proto, key: Bytes, i: usize, raw: Bytes, boolean: bool) !void {
        const name = try std.fmt.allocPrint(o.a, "{s}{d}", .{ key, i });
        const typ = try o.ty(if (boolean) 1 else 2, &.{});
        var c = try o.start(name, "const", typ);
        try c.put(5, try o.pair("val", try o.immediate(typ, if (boolean) 3 else 4, raw)));
        try block.put(3, c.data.items);
        try o.bindName(key, name);
    }

    fn ref(p: Proto, i: usize) !Bytes {
        return std.fmt.allocPrint(p.a, "v{d}", .{i});
    }
};

/// Spec 7 (iOS 16) uses the CoreML6 opset. All tensor payloads are inline.
pub fn encode(a: Allocator, nodes: []const Node) ![]u8 {
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const empty = Proto{ .a = arena.allocator() };
    var desc = empty;
    var function = empty;
    var block = empty;
    if (nodes.len == 0) return error.EmptyProgram;
    for (nodes, 0..) |n, i| {
        const name = try empty.ref(i);
        const half = n.dtype == .fp16;
        const typ = try empty.ty(if (half) 10 else 11, &n.shape);
        if (n.op == .input or i + 1 == nodes.len) {
            var arr = empty;
            for (n.shape) |dim| try arr.num(1, dim);
            try arr.num(2, if (half) 65552 else 65568);
            var feature = empty;
            try feature.put(1, name);
            try feature.put(3, try empty.wrap(5, arr.data.items));
            try desc.put(if (n.op == .input) 1 else 10, feature.data.items);
        }
        if (n.op == .input) {
            try function.put(1, try empty.pair(name, typ));
            continue;
        }
        var o = try empty.start(name, if (n.op == .constant) "const" else @tagName(n.op), typ);
        if (n.op != .constant) try o.bindName("x", try empty.ref(n.x));
        switch (n.op) {
            .input => unreachable,
            .constant => {
                var buf: [4]u8 = undefined;
                if (half) {
                    std.mem.writeInt(u16, buf[0..2], @bitCast(@as(f16, @floatCast(n.value))), .little);
                } else {
                    std.mem.writeInt(u32, &buf, @bitCast(n.value), .little);
                }
                try o.put(
                    5,
                    try o.pair("val", try empty.immediate(typ, if (half) 7 else 1, if (half) buf[0..2] else &buf)),
                );
            },
            .relu, .identity => {},
            .cast => try block.param(&o, "dtype", i, @tagName(n.dtype), false),
            .reduce_sum => try block.param(&o, "keep_dims", i, "\x01", true),
            .add, .sub, .mul, .real_div, .maximum, .matmul => {
                try o.bindName("y", try empty.ref(n.y));
                if (n.op == .matmul) {
                    try block.param(&o, "transpose_x", i, "\x00", true);
                    try block.param(&o, "transpose_y", i, "\x00", true);
                }
            },
        }
        try block.put(3, o.data.items);
    }
    try block.put(2, try empty.ref(nodes.len - 1));
    try function.put(2, "CoreML6");
    try function.put(3, try empty.pair("CoreML6", block.data.items));
    var program = empty;
    try program.num(1, 1);
    try program.put(2, try empty.pair("main", function.data.items));
    var model = Proto{ .a = a };
    errdefer model.data.deinit(a);
    try model.num(1, 7);
    try model.put(2, desc.data.items);
    try model.put(502, program.data.items);
    return model.data.toOwnedSlice(a);
}

const ssa = @import("../../ir/ssa/mod.zig");
pub const Dtype = @FieldType(Node, "dtype");
pub const Tensor = struct { shape: [2]u32, dtype: Dtype = .fp32 };
/// The scalar SSA has no matrix opcodes. Only explicitly bound call IDs
/// are tensor intrinsics. Never infer an operation from a function name.
pub const Binding = struct { callee: ssa.FnId, op: enum { matmul, maximum, relu, reduce_sum, fp16, fp32 } };

fn refId(ids: []const usize, id: ssa.ValueId) !usize {
    if (id >= ids.len or ids[id] == math.maxInt(usize)) return error.InvalidTensorReference;
    return ids[id];
}

pub fn lower(a: Allocator, f: *const ssa.Function, inputs: []const Tensor, bindings: []const Binding) ![]Node {
    return lowerScalar(f64, a, f, inputs, bindings);
}

// Rust passes f32 bits in the low word of a u64 at each call boundary.
pub fn lowerRust(a: Allocator, f: *const ssa.Function, inputs: []const Tensor, bindings: []const Binding) ![]Node {
    return lowerScalar(f32, a, f, inputs, bindings);
}

fn lowerScalar(
    comptime Scalar: type,
    a: Allocator,
    f: *const ssa.Function,
    inputs: []const Tensor,
    bindings: []const Binding,
) ![]Node {
    if (inputs.len == 0 or inputs.len != f.param_count) return error.InvalidInputs;
    var nodes: std.ArrayList(Node) = .empty;
    errdefer nodes.deinit(a);
    for (inputs) |t| {
        if (t.shape[0] == 0 or t.shape[1] == 0) return error.InvalidShape;
        try nodes.append(a, .{ .op = .input, .shape = t.shape, .dtype = t.dtype });
    }
    const ids = try a.alloc(usize, f.insts.len);
    defer a.free(ids);
    @memset(ids, math.maxInt(usize));
    for (0..f.insts.len) |i| {
        const inst = f.insts.get(i);
        const prev = ids[0..i];
        var n = Node{ .op = .identity, .shape = .{ 1, 1 }, .dtype = inputs[0].dtype };
        switch (inst.op) {
            .nop, .block => continue,
            .jump => {
                if (inst.aux >= f.blocks.items.len or f.blocks.items[inst.aux].inst_start != i + 1) {
                    return error.UnsupportedControlFlow;
                }
                continue;
            },
            .param => {
                if (inst.aux >= inputs.len) return error.InvalidInputs;
                ids[i] = inst.aux;
                continue;
            },
            .copy => {
                ids[i] = try refId(prev, inst.lhs);
                continue;
            },
            .reinterpret => {
                if (Scalar != f32 or inst.lhs >= i) return error.UnsupportedTensorOp;
                const from = f.insts.items(.ty)[inst.lhs];
                if (!(from == .u64 and inst.ty == .f32) and !(from == .f32 and inst.ty == .u64)) {
                    return error.UnsupportedTensorOp;
                }
                ids[i] = try refId(prev, inst.lhs);
                continue;
            },
            .const_u64 => {
                const bits = math.cast(if (Scalar == f32) u32 else u64, inst.constVal()) orelse
                    return error.InvalidConstant;
                const v: Scalar = @bitCast(bits);
                n.op = .constant;
                n.value = @floatCast(v);
                if (!math.isFinite(n.value) or (n.dtype == .fp16 and !math.isFinite(@as(f16, @floatCast(v))))) {
                    return error.InvalidConstant;
                }
            },
            .fadd, .fsub, .fmul, .fdiv => {
                n.x = try refId(prev, inst.lhs);
                n.y = try refId(prev, inst.rhs);
                n.op = if (inst.op == .fadd)
                    .add
                else if (inst.op == .fsub)
                    .sub
                else if (inst.op == .fmul)
                    .mul
                else
                    .real_div;
            },
            .call => {
                const op = for (bindings) |b| {
                    if (b.callee == inst.aux) break b.op;
                } else return error.UnboundTensorCall;
                if (inst.lhs > f.call_args.items.len or inst.rhs > f.call_args.items.len - inst.lhs) {
                    return error.InvalidTensorReference;
                }
                const args = f.callArgsOf(i);
                const binary = op == .matmul or op == .maximum;
                if (args.len != @as(usize, if (binary) 2 else 1)) return error.InvalidArity;
                n.x = try refId(prev, args[0]);
                if (binary) n.y = try refId(prev, args[1]);
                n.op = switch (op) {
                    .matmul => .matmul,
                    .maximum => .maximum,
                    .relu => .relu,
                    .reduce_sum => .reduce_sum,
                    .fp16, .fp32 => .cast,
                };
                n.dtype = if (op == .fp16) .fp16 else .fp32;
            },
            .ret => {
                const id = try refId(prev, inst.lhs);
                if (id + 1 != nodes.items.len or id < inputs.len) {
                    const src = nodes.items[id];
                    try nodes.append(a, .{ .op = .identity, .x = id, .dtype = src.dtype, .shape = src.shape });
                }
                return nodes.toOwnedSlice(a);
            },
            else => return error.UnsupportedTensorOp,
        }
        const x = nodes.items[n.x];
        const y = nodes.items[n.y];
        if (n.op != .cast and n.op != .constant) n.dtype = x.dtype;
        switch (n.op) {
            .input, .identity => unreachable,
            .constant, .reduce_sum => {},
            .cast, .relu => n.shape = x.shape,
            .matmul => {
                if (x.dtype != y.dtype or x.shape[1] != y.shape[0]) return error.InvalidShape;
                n.shape = .{ x.shape[0], y.shape[1] };
            },
            .maximum, .add, .sub, .mul, .real_div => {
                if (x.dtype != y.dtype) return error.TypeMismatch;
                for (x.shape, y.shape, 0..) |l, r, k| {
                    if (l != r and l != 1 and r != 1) return error.InvalidShape;
                    n.shape[k] = @max(l, r);
                }
            },
        }
        ids[i] = nodes.items.len;
        try nodes.append(a, n);
    }
    return error.MissingKernelReturn;
}

fn decl(w: *std.Io.Writer, n: Node, i: usize) !void {
    try w.print("tensor<{s}, [{d}, {d}]> v{d}", .{ @tagName(n.dtype), n.shape[0], n.shape[1], i });
}

pub fn emit(a: Allocator, nodes: []const Node) ![]u8 {
    if (nodes.len == 0) return error.EmptyProgram;
    var buf: std.Io.Writer.Allocating = .init(a);
    defer buf.deinit();
    const w = &buf.writer;
    try w.writeAll(
        "program(1.3)\n[buildInfo = dict<string, string>({{\"source\", \"Blaze\"}})]\n{\n    func main<ios16>(",
    );
    for (nodes, 0..) |n, i| {
        if (n.op == .input) {
            if (i != 0) try w.writeAll(", ");
            try decl(w, n, i);
            continue;
        }
        if (i != 0 and nodes[i - 1].op == .input) try w.writeAll(") {\n");
        if (n.op == .matmul) {
            try w.print(
                "        bool noTranspose{d} = const()[name = string(\"noTranspose{d}\"), val = bool(false)];\n",
                .{ i, i },
            );
        }
        if (n.op == .reduce_sum) {
            try w.print("        bool keep{d} = const()[name = string(\"keep{d}\"), val = bool(true)];\n", .{ i, i });
        }
        if (n.op == .cast) {
            try w.print("        string dtype{d} = const()[name = string(\"dtype{d}\"), val = string(\"{s}\")];\n", .{
                i,
                i,
                @tagName(n.dtype),
            });
        }
        try w.writeAll("        ");
        try decl(w, n, i);
        if (n.op == .constant) {
            try w.print(" = const()[name = string(\"v{d}\"), val = tensor<{s}, [1, 1]>([{d}])];\n", .{
                i,
                @tagName(n.dtype),
                n.value,
            });
            continue;
        }
        try w.print(" = {s}(x = v{d}", .{ @tagName(n.op), n.x });
        switch (n.op) {
            .constant, .input => unreachable,
            .identity, .relu => {},
            .cast => try w.print(", dtype = dtype{d}", .{i}),
            .reduce_sum => try w.print(", keep_dims = keep{d}", .{i}),
            .matmul => try w.print(", y = v{d}, transpose_x = noTranspose{d}, transpose_y = noTranspose{d}", .{
                n.y,
                i,
                i,
            }),
            .maximum, .add, .sub, .mul, .real_div => try w.print(", y = v{d}", .{n.y}),
        }
        try w.print(")[name = string(\"v{d}\")];\n", .{i});
    }
    try w.print("    }} -> (v{d});\n}}\n", .{nodes.len - 1});
    return buf.toOwnedSlice();
}
