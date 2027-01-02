//! A call of an operation of one processor, which the library declares under the name of LLVM's intrinsic.
//! It becomes a call of a function that has only this instruction, as a block of inline assembly does.
const std = @import("std");
const g = @import("../flow/graph.zig");
const ty = @import("../types/ty.zig");
const numbers = @import("../types/numbers.zig");
const code = @import("../code/lower.zig");
const assembly = @import("assembly.zig");
const asmr = @import("../../codegen/assembler.zig");
const processor = @import("../items/processor.zig");
const maker = @import("../../codegen/inline_asm.zig");
const vendor = @import("../../codegen/vendor.zig");
const Rewrite = @import("intrinsics.zig").Rewrite;
const Lanes = @import("vectors.zig").Shape;
const ssa = @import("../../ir/ssa/mod.zig");
const T = ty.Ty;
const ArrayList = std.ArrayList;

pub fn call(queue: anytype, r: *Rewrite, index: usize, depth: u32) !void {
    try r.start();
    const block = &r.blocks[index];
    const c = block.terminator.call;
    const a = r.a;
    const link = try @import("dispatch.zig").linkName(queue.q, queue.ts.get(c.callee.constant.ty).fn_def.def);
    const target = queue.out.target orelse return error.GapAssemblyTarget;
    const row = vendor.find(target, link) orelse return refuse(queue, link, "");

    // An argument that the instruction holds does not travel.
    var inputs: ArrayList(g.Operand) = .empty;
    const all = try a.dupe(g.Operand, try code.range(g.Operand, r.operands.items, c.args));
    const shapes = try a.alloc(vendor.Shape, all.len);
    for (all, shapes, 0..) |op, *to, i| {
        if (row.immediate(i, all.len)) {
            to.* = .{ .constant = try known(queue, r, op, 8) orelse
                return refuse(queue, link, " needs a constant argument") };
        } else {
            to.* = try shape(queue, try r.typeOf(op));
            try inputs.append(a, op);
        }
    }
    const in = try assembly.tuple(queue, r, inputs.items);
    const result = try r.typeOf(.{ .copy = c.dest });
    const out: ?T = if (result == T.unit) null else result;

    var slots: ArrayList(maker.Slot) = .empty;
    var results: ArrayList(vendor.Shape) = .empty;
    if (out) |t| {
        if (shape(queue, t)) |s| {
            try results.append(a, s);
            try slots.append(a, .{
                .offset = 0,
                .size = std.math.cast(u8, (try queue.layout.get(t)).size) orelse return error.InvalidVector,
            });
        } else |_| {
            // Several registers come back as a struct of them.
            const rec = try code.records_api.lookup(&queue.records, t);
            for (rec.fields, 0..) |f, i| {
                try results.append(a, try shape(queue, f));
                try slots.append(a, try assembly.slot(queue, t, @intCast(i)));
            }
        }
    }
    if (row == .wasm) {
        if (shapes.len == 0 or shapes[0].constant != 0) return refuse(queue, link, " needs memory zero");
        if (slots.items.len != 1) return refuse(queue, link, " needs one result");
        const places = try a.alloc(maker.Slot, inputs.items.len);
        for (places, 0..) |*to, i| to.* = try assembly.slot(queue, in.?, @intCast(i));
        const body = vendor.wasm.body(a, row.wasm, places, slots.items[0]) catch |err| switch (err) {
            error.OutOfMemory => return err,
            error.InvalidVendorIntrinsic => return refuse(queue, link, " with these types"),
        };
        return assembly.invoke(
            queue,
            r,
            block,
            .{ .code = body, .refs = &.{}, .frame = 0, .vendor = true, .touches = switch (row.wasm) {
                .size => .state,
                .grow => .storage,
            } },
            inputs.items,
            in,
            out,
            depth,
        );
    }
    // Only the function around the call says which processor it is for.
    const vex = if (row.older()) |feature| blk: {
        if (processor.has(queue.q, r.owner, feature)) break :blk true;
        if (!processor.has(queue.q, r.owner, "avx512vl")) {
            return refuse(queue, link, " without a processor that has it");
        }
        break :blk false;
    } else false;
    const made = row.call(a, shapes, results.items, vex) catch |err| switch (err) {
        error.OutOfMemory => return err,
        error.InvalidVendorIntrinsic => return refuse(queue, link, " with these types"),
    };

    // A result may take the register of an argument, which the instruction has read by then.
    var operands: ArrayList(maker.Operand) = .empty;
    for (made.in, 0..) |name, i| {
        try operands.append(a, .{ .reg = .{
            .name = name,
            .explicit = true,
            .in = try assembly.slot(queue, in.?, @intCast(i)),
        } });
    }
    for (made.out, slots.items) |name, slot| {
        try operands.append(a, .{ .reg = .{
            .name = name,
            .explicit = true,
            .written = true,
            .late = true,
            .out = slot,
        } });
    }
    var o: asmr.Output = .{ .a = a, .underscore = assembly.underscored(queue.out.target.?) };
    const function = maker.make(&o, target, .{
        .template = &.{.{ .text = made.text }},
        .operands = operands.items,
    }) catch |err| return assembly.refuse(queue, &o, err);
    const alignment = o.alignment(0, o.here()) catch |err| return assembly.refuse(queue, &o, err);
    const register_only = switch (row) {
        .arm => |arm| arm.registerOnly(),
        .x86 => |x| x.registerOnly(),
        .wasm => false,
    };
    var one = if (register_only) try vendor.single(a, target, made) else null;
    if (one) |*x| {
        for (x.in[0..x.count], 0..) |*part, i| part.* = try piece(assembly.slot(queue, in.?, @intCast(i)));
        if (x.swapped and x.count == 2) std.mem.swap(ssa.Machine.One.Part, &x.in[0], &x.in[1]);
        x.out = try piece(slots.items[0]);
        if (target == .sysv or target == .win64) {
            const want: u8 = if (ssa.Encoded.X86.decode(x.code)) |enc_x|
                (if (enc_x.isWide256()) 32 else 16)
            else
                16;
            var all_ok = x.out.size == want;
            for (x.in[0..x.count]) |part| all_ok = all_ok and part.size == want;
            if (!all_ok) one = null;
        }
    }
    const pure_registers = switch (row) {
        .arm => register_only,
        .x86 => one != null,
        .wasm => false,
    };
    try assembly.invoke(
        queue,
        r,
        block,
        .{
            .code = o.bytes.items,
            .alignment = alignment,
            .refs = &.{},
            .frame = function.frame,
            .text = function.text,
            .vendor = true,
            .touches = if (pure_registers) .registers else .unknown,
            .one = one,
        },
        inputs.items,
        in,
        out,
        depth,
    );
}

fn piece(slot: anyerror!maker.Slot) !ssa.Machine.One.Part {
    const s = try slot;
    return .{ .offset = s.offset, .size = s.size };
}

fn refuse(queue: anytype, link: []const u8, why: []const u8) anyerror {
    queue.out.said.fault = try std.fmt.allocPrint(queue.a, "GapVendorIntrinsic {s}{s}", .{ link, why });
    return error.GapVendorIntrinsic;
}

fn shape(queue: anytype, t: T) !vendor.Shape {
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
            return .{ .vector = .{
                .size = std.math.cast(u8, s.width) orelse return error.InvalidVector,
                .count = std.math.cast(u8, s.len) orelse return error.InvalidVector,
            } };
        },
    }
}

/// The value of an operand if it is a constant, a local that only ever holds one, or a calculation with such
/// integers. A vector counts if its lanes are equal. `fuel` bounds the locals on the way.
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
    // A calculation that checks for overflow makes a pair, and has checked before anyone reads the number in it.
    const steps = try code.range(g.Projection, r.projections.items, p.path);
    const first = steps.len == 1 and steps[0] == .field and steps[0].field.index == 0;
    if ((steps.len != 0 and !first) or fuel == 0) return null;
    var found: ?g.Rvalue = null;
    for (r.blocks) |block| {
        if (block.terminator == .call and block.terminator.call.dest.local == p.local) return null;
        for (try code.range(g.Statement, r.statements.items, block.statements)) |s| {
            if (s == .assign) {
                const written = s.assign;
                switch (written.value) {
                    inline .ref, .raw_ref => |x| if (x.place.local == p.local) return null,
                    else => {},
                }
                if (written.place.local != p.local) continue;
                if (found != null or written.place.path.len != 0) return null;
                found = written.value;
            }
        }
    }
    const value = found orelse return null;
    if (first != (value == .checked)) return null;
    return switch (value) {
        inline .binary, .checked, .unchecked => |x| {
            const lhs = try known(queue, r, x.lhs, fuel - 1) orelse return null;
            const rhs = try known(queue, r, x.rhs, fuel - 1) orelse return null;
            const t = try r.typeOf(x.lhs);
            const bits = (code.Integer.of(queue.ts, t) catch return null).bits;
            if (bits > 64) return null;
            const amount: u7 = @intCast(@mod(rhs, bits));
            return signed(queue, t, @bitCast(switch (x.op) {
                .add => lhs + rhs,
                .sub => lhs - rhs,
                .mul => lhs *% rhs,
                .bit_and => lhs & rhs,
                .bit_or => lhs | rhs,
                .bit_xor => lhs ^ rhs,
                .shl => lhs << amount,
                .shr => lhs >> amount,
                else => return null,
            }));
        },
        .use => |from| try known(queue, r, from, fuel - 1),
        .cast => |x| if (x.kind != .int_to_int)
            null
        else
            try signed(queue, x.ty, @bitCast(try known(queue, r, x.value, fuel - 1) orelse return null)),
        else => null,
    };
}

/// These bits as a number of the type `t`.
fn signed(queue: anytype, t: T, bits: u128) !?i128 {
    // `code.Integer.of` refuses a type that the code has no register for, and takes a `bool` and a `char`.
    const k = code.Integer.of(queue.ts, t) catch return null;
    return @intCast((numbers.Integer{ .bits = k.bits, .signed = k.signed }).wrap(bits));
}

/// Use the IR meaning when it is known so vector optimizations see the operands.
pub fn instruction(b: *ssa.SsaBuilder, x: ssa.Machine.One, args: []const ssa.ValueId) !ssa.ValueId {
    if (vendor.binaryVector(x)) |op| return b.v128(op, args[0], args[1]);
    const word: ssa.IrType = if (x.out.size == 8) .u64 else .u32;
    return b.encoded(x.code, if (x.words) word else .u8x16, args);
}
