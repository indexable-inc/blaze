//! A call of an operation of one processor, which the library declares under the name of LLVM's intrinsic.
//! It becomes a call of a function that has only this instruction, as a block of inline assembly does.
const std = @import("std");
const g = @import("../flow/graph.zig");
const ty = @import("../types/ty.zig");
const code = @import("../code/lower.zig");
const assembly = @import("assembly.zig");
const asmr = @import("../../codegen/assembler.zig");
const maker = @import("../../codegen/inline_asm.zig");
const arm = @import("../../codegen/aarch64/vendor.zig");
const Rewrite = @import("intrinsics.zig").Rewrite;
const Lanes = @import("vectors.zig").Shape;
const T = ty.Ty;

pub fn call(queue: anytype, r: *Rewrite, index: usize, depth: u32) !void {
    try r.start();
    const block = &r.blocks[index];
    const c = block.terminator.call;
    const a = r.a;
    const link = try @import("dispatch.zig").linkName(queue.q, queue.ts.get(c.callee.constant.ty).fn_def.def);
    const target = queue.out.target orelse return error.GapAssemblyTarget;
    const row = (if (target == .aapcs64 or target == .apple_arm64) arm.find(link) else null) orelse return refuse(queue, link, "");

    // An argument that the instruction holds does not travel.
    var inputs: std.ArrayList(g.Operand) = .empty;
    const all = try a.dupe(g.Operand, try code.range(g.Operand, r.operands.items, c.args));
    const shapes = try a.alloc(arm.Shape, all.len);
    for (all, shapes, 0..) |op, *to, i| if (row.immediate(i, all.len)) {
        to.* = .{ .constant = try known(queue, r, op, 8) orelse return refuse(queue, link, " needs a constant argument") };
    } else {
        to.* = try shape(queue, try r.typeOf(op));
        try inputs.append(a, op);
    };
    const in = try assembly.tuple(queue, r, inputs.items);
    const result = try r.typeOf(.{ .copy = c.dest });
    const out: ?T = if (result == T.unit) null else result;

    var slots: std.ArrayList(maker.Slot) = .empty;
    var results: std.ArrayList(arm.Shape) = .empty;
    if (out) |t| if (shape(queue, t)) |s| {
        try results.append(a, s);
        try slots.append(a, .{ .offset = 0, .size = std.math.cast(u8, (try queue.layout.get(t)).size) orelse return error.InvalidVector });
    } else |_| {
        // Several registers come back as a struct of them.
        const rec = try code.records_api.lookup(&queue.records, t);
        for (rec.fields, 0..) |f, i| {
            try results.append(a, try shape(queue, f));
            try slots.append(a, try assembly.slot(queue, t, @intCast(i)));
        }
    };
    const text = row.text(a, shapes, results.items) catch |err| switch (err) {
        error.OutOfMemory => return err,
        error.InvalidVendorIntrinsic => return refuse(queue, link, " with these types"),
    };

    // One operand for each register, whichever way it goes.
    const Reg = @FieldType(maker.Operand, "reg");
    var regs: [2][32]?Reg = @splat(@splat(null));
    var next: [2]usize = .{ 0, 0 };
    var given: u32 = 0;
    for (shapes) |s| {
        if (s == .constant) continue;
        const general = s == .pointer or (s != .vector and !text.scalars);
        const at = &regs[@intFromBool(general)][next[@intFromBool(general)]];
        at.* = .{ .name = undefined, .explicit = true, .in = try assembly.slot(queue, in.?, given) };
        next[@intFromBool(general)] += 1;
        given += 1;
    }
    for (slots.items, 0..) |slot, i| {
        const at = &regs[@intFromBool(text.general_result)][i];
        if (at.* == null) at.* = .{ .name = undefined, .explicit = true };
        at.*.?.out = slot;
        at.*.?.written = true;
    }
    var operands: std.ArrayList(maker.Operand) = .empty;
    for (&regs, "vx") |*file, letter| for (file, 0..) |*reg, n| if (reg.*) |*x| {
        x.name = try std.fmt.allocPrint(a, "{c}{d}", .{ letter, n });
        try operands.append(a, .{ .reg = x.* });
    };
    var o: asmr.Output = .{ .a = a, .underscore = assembly.underscored(queue.out.target.?) };
    const frame = maker.make(&o, target, .{ .template = &.{.{ .text = text.text }}, .operands = operands.items }) catch |err| return assembly.refuse(queue, &o, err);
    const alignment = o.alignment(0, o.here()) catch |err| return assembly.refuse(queue, &o, err);
    try assembly.invoke(queue, r, block, .{ .code = o.bytes.items, .alignment = alignment, .refs = &.{}, .frame = frame }, inputs.items, in, out, depth);
}

fn refuse(queue: anytype, link: []const u8, why: []const u8) anyerror {
    queue.out.fault = try std.fmt.allocPrint(queue.a, "GapVendorIntrinsic {s}{s}", .{ link, why });
    return error.GapVendorIntrinsic;
}

fn shape(queue: anytype, t: T) !arm.Shape {
    const ts = queue.ts;
    switch (ts.tag(t)) {
        .ptr, .ref => return .pointer,
        .prim => {
            const size: u8 = @intCast((try queue.layout.get(t)).size);
            return switch (ts.get(t).prim) {
                .f16, .f32, .f64, .f128 => .{ .float = size },
                .str, .never => error.InvalidVector,
                else => .{ .int = size },
            };
        },
        else => {
            const s = try Lanes.of(queue, t);
            return .{ .vector = .{ .size = std.math.cast(u8, s.width) orelse return error.InvalidVector, .count = std.math.cast(u8, s.len) orelse return error.InvalidVector } };
        },
    }
}

/// The value of an operand if it is a constant, or a local that only ever holds one. A vector counts if
/// its lanes are equal. `fuel` bounds the locals on the way.
fn known(queue: anytype, r: *Rewrite, op: g.Operand, fuel: u32) !?i128 {
    const p = switch (op) {
        .copy, .move => |p| p,
        .constant => |k| {
            const t = shape(queue, k.ty) catch return null;
            if (t == .int) return try signed(queue, k.ty, try code.constants.bits(queue.ts, &queue.pool, k));
            if (t != .vector) return null;
            const value = try code.constants.find(&queue.pool, k) orelse return null;
            const image = queue.pool.image(value.image);
            const n: usize = t.vector.size;
            if (image.undef.len != 0 or image.pointers.len != 0 or n > 8) return null;
            const lanes = image.bytes[0 .. n * t.vector.count];
            for (1..t.vector.count) |i| if (!std.mem.eql(u8, lanes[0..n], lanes[i * n ..][0..n])) return null;
            return std.mem.readVarInt(u64, lanes[0..n], .little);
        },
    };
    if (p.path.len != 0 or fuel == 0) return null;
    var found: ?g.Rvalue = null;
    for (r.blocks) |block| {
        if (block.terminator == .call and block.terminator.call.dest.local == p.local) return null;
        for (try code.range(g.Statement, r.statements.items, block.statements)) |s| if (s == .assign) {
            const written = s.assign;
            switch (written.value) {
                inline .ref, .raw_ref => |x| if (x.place.local == p.local) return null,
                else => {},
            }
            if (written.place.local != p.local) continue;
            if (found != null or written.place.path.len != 0) return null;
            found = written.value;
        };
    }
    return switch (found orelse return null) {
        .use => |from| try known(queue, r, from, fuel - 1),
        .cast => |x| if (x.kind != .int_to_int) null else try signed(queue, x.ty, @bitCast(try known(queue, r, x.value, fuel - 1) orelse return null)),
        else => null,
    };
}

/// These bits as a number of the type `t`.
fn signed(queue: anytype, t: T, bits: u128) !?i128 {
    const x = code.Integer.of(queue.ts, t) catch return null;
    const unused: u7 = @intCast(128 - @as(u32, x.bits));
    return if (x.signed) @as(i128, @bitCast(bits << unused)) >> unused else @bitCast(bits << unused >> unused);
}
